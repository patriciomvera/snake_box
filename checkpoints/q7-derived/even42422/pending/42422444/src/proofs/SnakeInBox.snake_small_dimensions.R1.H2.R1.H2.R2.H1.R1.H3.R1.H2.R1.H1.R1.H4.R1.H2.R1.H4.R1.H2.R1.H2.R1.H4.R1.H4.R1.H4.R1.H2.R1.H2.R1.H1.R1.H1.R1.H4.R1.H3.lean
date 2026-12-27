import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s32090 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3490133) (lf 1106053) (lf 1106053)) (node (lf 128104984289447) (lf 7896125284738862252062) (lf 128104984289447) (lf 128104984289447)) (node (lf 128106595147913) (lf 17248141326) (lf 128106595147913) (lf 128106595147913)) (node (lf 15369543845) (lf 1062958370958917654) (lf 15369543845) (lf 15369543845))) (node (node (lf 42334217707533) (lf 1144021518205829148) (lf 42334217707533) (lf 42334217707533)) (node (lf 105015105904807) (lf 9298276000423524368428) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912858300559) (lf 1157552660737228868) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727597867093) (lf 108862791794726) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 114908697059469) (lf 9150404794865009737744) (lf 114908697059469) (lf 114908697059469)) (node (lf 12416622761) (lf 9150512912042392404040) (lf 12416622761) (lf 12416622761)) (node (lf 65427317907479) (lf 8707493781512778776584) (lf 65427317907479) (lf 65427317907479)) (node (lf 1135045110511911098) (lf 8560235114981610897478) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 1286285) (lf 7896125281440327368728) (lf 1286285) (lf 1286285)) (node (lf 1564857) (lf 88519813021704) (lf 1564857) (lf 1564857)) (node (lf 16980353243) (lf 9076563773175485513740) (lf 16980353243) (lf 16980353243)) (lf 3490073))) (node (node (node (lf 13221798021) (lf 3285391) (lf 13221798021) (lf 13221798021)) (node (lf 163830319906859) (lf 9150368779262130241576) (lf 163830319906859) (lf 163830319906859)) (node (lf 181424653697099) (lf 141303753916438) (lf 181424653697099) (lf 181424653697099)) (node (lf 62129453998121) (lf 6272640672762163413028) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 112711552868493) (lf 5756068777307456864272) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702701) (lf 9371909855430677545006) (lf 11879702701) (lf 11879702701)) (node (lf 5436448785) (lf 17248600134) (lf 5436448785) (lf 5436448785)) (node (lf 1135041811574325428) (lf 7305793452179133595690) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 14295441541) (lf 6198808653873847435288) (lf 14295441541) (lf 14295441541)) (node (lf 12819325099) (lf 9150566957436944203852) (lf 12819325099) (lf 12819325099)) (node (lf 5973401685) (lf 7453250292487068925960) (lf 5973401685) (lf 5973401685)) (node (lf 115457138711704186634616894) (lf 127556905664586) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 270353) (lf 7895918118056491204636) (lf 270353) (lf 270353)) (node (lf 1630403) (lf 1157540562082611208) (lf 1630403) (lf 1630403)) (node (lf 6375989279) (lf 115458116829196) (lf 6375989279) (lf 6375989279)) (lf 3506473))) (node (node (node (lf 92918464454791) (lf 3449251) (lf 92918464454791) (lf 92918464454791)) (node (lf 59927477723173) (lf 9298239969427482083368) (lf 59927477723173) (lf 59927477723173)) (node (lf 59928551710733) (lf 1157559255659610148) (lf 59928551710733) (lf 59928551710733)) (node (lf 1126029664986939562) (lf 108862657576996) (lf 1126029664986939562) (lf 1126029664986939562))) (node (node (lf 1216014782356914191) (lf 6862891436130552741904) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 64325524299813) (lf 9372026952319524274228) (lf 64325524299813) (lf 64325524299813)) (node (lf 1522266157846528083) (lf 1157554860700041298) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 66528440393833) (lf 9076707904856236048426) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 47830836387863) (lf 7379409281792660979736) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685107373) (lf 9372062995410194464846) (lf 12685107373) (lf 12685107373)) (node (lf 16711884953) (lf 127552476479496) (lf 16711884953) (lf 16711884953)) (node (lf 2105585) (lf 135255768875116) (lf 2105585) (lf 2105585))) (node (node (lf 125906229469349) (lf 7896044218846057807900) (lf 125906229469349) (lf 125906229469349)) (node (lf 8412634141899923931268) (lf 882794047046451212) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 729169) (lf 93468018163726) (lf 729169) (lf 729169)) (lf 3522875))) (node (node (node (lf 7379454317793297612932) (lf 3473791) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130304812884133) (lf 7600977387255553949740) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323533) (lf 909820594022334506) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127393965) (lf 8560054953404329705510) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 6420178585566483398790) (lf 9297870661063897497616) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12416639143) (lf 9298077849736501100602) (lf 12416639143) (lf 12416639143)) (node (lf 134705007206611) (lf 15839010924) (lf 134705007206611) (lf 134705007206611)) (node (lf 2056315) (lf 8560181070686570725444) (lf 2056315) (lf 2056315))) (node (node (lf 14698373277) (lf 7822194189957278826520) (lf 14698373277) (lf 14698373277)) (node (lf 12819325087) (lf 9298276025712291807322) (lf 12819325087) (lf 12819325087)) (node (lf 16846151899) (lf 7748371178268217606156) (lf 16846151899) (lf 16846151899)) (lf 3244301)) (node (node (lf 100067236446375) (lf 8855211861385427648542) (lf 100067236446375) (lf 100067236446375)) (node (lf 1646665) (lf 1157515273717448718) (lf 1646665) (lf 1646665)) (node (lf 2105553) (lf 1044926379994693654) (lf 2105553) (lf 2105553)) (lf 3457353)))) (node (node (node (node (lf 1597575) (lf 3490139) (lf 1597575) (lf 1597575)) (node (lf 97318121808009) (lf 9150512888952648220702) (lf 97318121808009) (lf 97318121808009)) (node (lf 119310502109321) (lf 1157562552718147598) (lf 119310502109321) (lf 119310502109321)) (node (lf 860199) (lf 1126008766681628694) (lf 860199) (lf 860199))) (node (node (lf 1207006484530167821) (lf 954870333990141982) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 855780697969082534) (lf 9371765740242601426990) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 122609439694991) (lf 1098986069003108385) (lf 122609439694991) (lf 122609439694991)) (node (lf 1675407239156768852) (lf 8707809049979369701414) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 97316510998665) (lf 9371846788543219826704) (lf 97316510998665) (lf 97316510998665)) (node (lf 16711622825) (lf 9371900862525073948744) (lf 16711622825) (lf 16711622825)) (node (lf 135804250415315) (lf 747672307484508168) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727329366077) (lf 9003056051943247773766) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14832345229) (lf 8043744270026546003992) (lf 14832345229) (lf 14832345229)) (node (lf 1548473) (lf 747686057956655112) (lf 1548473) (lf 1548473)) (node (lf 14832803997) (lf 107761535320076) (lf 14832803997) (lf 14832803997)) (lf 3473693))) (node (node (node (lf 11208351879) (lf 3457393) (lf 11208351879) (lf 11208351879)) (node (lf 129204361732267) (lf 8043618178033072422952) (lf 129204361732267) (lf 129204361732267)) (node (lf 129206509478091) (lf 1157516374705487908) (lf 129206509478091) (lf 129206509478091)) (node (lf 1117024664621449416) (lf 8707610890496253411364) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 112711552966797) (lf 6420151563962208682000) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879686313) (lf 9298239972726016966702) (lf 11879686313) (lf 11879686313)) (node (lf 14027448521) (lf 1157552661139882058) (lf 14027448521) (lf 14027448521)) (node (lf 69827109511255) (lf 7453376411968333201450) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 14295670941) (lf 7526974227183351070744) (lf 14295670941) (lf 14295670941)) (node (lf 1532075) (lf 9298239989218691383372) (lf 1532075) (lf 1532075)) (node (lf 5973385241) (lf 93467615510536) (lf 5973385241) (lf 5973385241)) (node (lf 1153061709118619838) (lf 135253487173706) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1319057) (lf 9371657643955939688476) (lf 1319057) (lf 1319057)) (node (lf 46734412161093) (lf 10805641224) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070879) (lf 9003056020057410568204) (lf 14967070879) (lf 14967070879)) (lf 3244331))) (node (node (node (lf 110512261111943) (lf 3219847) (lf 110512261111943) (lf 110512261111943)) (node (lf 97318390292645) (lf 9372080988917983051816) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939109294114947084) (lf 945847192018108454) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722466349) (lf 8707908128071660404772) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 96216999387275) (lf 7895909104260166680592) (lf 96216999387275) (lf 96216999387275)) (node (lf 1515701) (lf 9371846809433940754486) (lf 1515701) (lf 1515701)) (node (lf 119860996235458) (lf 1157559258746617938) (lf 119860996235458) (lf 119860996235458)) (node (lf 66528305946681) (lf 8707908131370195288106) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1253401) (lf 8043492068447412797464) (lf 1253401) (lf 1253401)) (node (lf 12685058205) (lf 9150666041026793046100) (lf 12685058205) (lf 12685058205)) (node (lf 67626072694859) (lf 135249057988616) (lf 67626072694859) (lf 67626072694859)) (lf 3318163)) (node (node (lf 1026919682631073957) (lf 9371864809538799108124) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 47834058006599) (lf 1157540562351046668) (lf 47834058006599) (lf 47834058006599)) (node (lf 1827037) (lf 108861181181966) (lf 1827037) (lf 1827037)) (lf 3473729))) (node (node (node (lf 1155211) (lf 878288798419763216) (lf 1155211) (lf 1155211)) (node (lf 8707709976289488486564) (lf 9371864818334892130348) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8117504253868195217548) (lf 1062942981353209898) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298240007368015970476) (lf 9224137740059081523238) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 7600842271574581174406) (lf 6420241635954756255760) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 16577454263) (lf 9371909862027747311674) (lf 16577454263) (lf 16577454263)) (node (lf 16443416787) (lf 1126029657402867745) (lf 16443416787) (lf 16443416787)) (node (lf 69827243499579) (lf 8707908145663846449220) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 14698373259) (lf 7379481339386699038744) (lf 14698373259) (lf 14698373259)) (node (lf 17114325175) (lf 9372063014101892137072) (lf 17114325175) (lf 17114325175)) (node (lf 16846119115) (lf 6272640659568023879692) (lf 16846119115) (lf 16846119115)) (lf 3244303)) (node (node (lf 1384489) (lf 7822203200455068467230) (lf 1384489) (lf 1384489)) (node (lf 40136939708425) (lf 1157532865903755278) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876163) (lf 1125991174495322134) (lf 1876163) (lf 1876163)) (lf 3195211)))) (node (node (node (node (lf 1122437) (lf 3440993) (lf 1122437) (lf 1122437)) (node (lf 8560118009301034123428) (lf 9372026940224896368670) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7969930299079227113608) (lf 141301337702422) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1908841) (lf 15570108438) (lf 1908841) (lf 1908841))) (node (node (lf 95118293049483) (lf 954870335869190202) (lf 95118293049483) (lf 95118293049483)) (node (lf 855780147877691534) (lf 9371846805035894243374) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 936862535504150670) (lf 945864784204152902) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 136905641205941) (lf 127554489745446) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 7674638256168252850316) (lf 9150512881256066826256) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1414164371881812010) (lf 9372062992111659581512) (lf 1414164371881812010) (lf 1414164371881812010)) (node (lf 135804116164807) (lf 6125057697579801018376) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792886373586534460) (lf 9003074066341757288518) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 52228882882575) (lf 6198817663272125448220) (lf 52228882882575) (lf 52228882882575)) (node (lf 1515697) (lf 882794046778015752) (lf 1515697) (lf 1515697)) (node (lf 6376087639) (lf 8707754992490189996044) (lf 6376087639) (lf 6376087639)) (lf 3178789))) (node (node (node (lf 1122313) (lf 3178869) (lf 1122313) (lf 1122313)) (node (lf 837765199746654346) (lf 7896107275837910876200) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 8634058124478226456770) (lf 909817295487451172) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1117024664621220008) (lf 7453250307880231714852) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 7527046286980976582794) (lf 7895891089861657165840) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16174686377) (lf 9372080992216517935150) (lf 16174686377) (lf 16174686377)) (node (lf 16174948557) (lf 17248632906) (lf 16174948557) (lf 16174948557)) (node (lf 136905775308983) (lf 108863060230186) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 116560313417880) (lf 8855139800492854706200) (lf 116560313417880) (lf 116560313417880)) (node (lf 4094124061) (lf 9372081008709192351820) (lf 4094124061) (lf 4094124061)) (node (lf 14564384969) (lf 7748524298456525225992) (lf 14564384969) (lf 14564384969)) (node (lf 2105473) (lf 9076843034835289964626) (lf 2105473) (lf 2105473))) (node (node (lf 1315079681447624741) (lf 9371720694350722990108) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 178126521434181) (lf 639588115115261964) (lf 178126521434181) (lf 178126521434181)) (node (lf 17114587343) (lf 9076861010750892507148) (lf 17114587343) (lf 17114587343)) (lf 3457325))) (node (node (node (lf 110512261111941) (lf 3375485) (lf 110512261111941) (lf 110512261111941)) (node (lf 95119232770189) (lf 9371756731943835041836) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082829) (lf 11141390374) (lf 114912724082829) (lf 114912724082829)) (node (lf 1639378441399271468) (lf 129753378816036) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 113809185431687) (lf 6346391609265000529936) (lf 113809185431687) (lf 113809185431687)) (node (lf 16443220149) (lf 9371873831031705026614) (lf 16443220149) (lf 16443220149)) (node (lf 64327403610181) (lf 1157554862176436328) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905775554793) (lf 129753781469226) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12416393353) (lf 9371657641756916432920) (lf 12416393353) (lf 12416393353)) (node (lf 16980091037) (lf 9298140915524447191126) (lf 16980091037) (lf 16980091037)) (node (lf 138003542139091) (lf 882782497342144524) (lf 138003542139091) (lf 138003542139091)) (lf 3482023)) (node (node (lf 1368103) (lf 9372062967922403770396) (lf 1368103) (lf 1368103)) (node (lf 113812943986823) (lf 10805673996) (lf 113812943986823) (lf 113812943986823)) (node (lf 1826977) (lf 9003056021156922195982) (lf 1826977) (lf 1826977)) (lf 3195205))) (node (node (node (lf 11476787339) (lf 878297595049787416) (lf 11476787339) (lf 11476787339)) (node (lf 8707709976289488437388) (lf 9371900847131911159852) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898083468) (lf 1098971775351734305) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13577380161132188991568) (lf 8560172046994641551398) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 26939175837705) (lf 7600833256674315042832) (lf 26939175837705) (lf 26939175837705)) (node (lf 3825639465) (lf 9298239979323086733370) (lf 3825639465) (lf 3825639465)) (node (lf 16443416773) (lf 17248993398) (lf 16443416773) (lf 16443416773)) (node (lf 139105067163867) (lf 9003074065242245660740) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 119859250954378) (lf 8855220865286147522584) (lf 119859250954378) (lf 119859250954378)) (node (lf 516157) (lf 141302814277665) (lf 516157) (lf 516157)) (node (lf 6241869853) (lf 8560036924712169029644) (lf 6241869853) (lf 6241869853)) (lf 3440913)) (node (node (lf 57727112224777) (lf 9371765731446508404766) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485861384) (lf 1157536164438687758) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443580645) (lf 1044928579017981974) (lf 16443580645) (lf 16443580645)) (lf 3342667)))) (node (node (node (node (lf 11074117765) (lf 3178861) (lf 11074117765) (lf 11074117765)) (node (lf 8560118009301034107016) (lf 9371720700947792756776) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8560262142083443753096) (lf 1318934) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8121032745) (lf 1099008059235991574) (lf 8121032745) (lf 8121032745))) (node (node (lf 95117487743109) (lf 1135039060579942512) (lf 95117487743109) (lf 95117487743109)) (node (lf 7583703085) (lf 9371864819434403758126) (lf 7583703085) (lf 7583703085)) (node (lf 5436465229) (lf 1157552660871446598) (lf 5436465229) (lf 5436465229)) (node (lf 1135043461982748884) (lf 9076861025044543668262) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 10537345157) (lf 9372026932528314974224) (lf 10537345157) (lf 10537345157)) (node (lf 1548475) (lf 8855392030659290234956) (lf 1548475) (lf 1548475)) (node (lf 1108007568621101266) (lf 7748380183268449107976) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 9445872513900345131196) (lf 137452242026566) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1318945) (lf 6862900449926877265948) (lf 1318945) (lf 1318945)) (node (lf 2105521) (lf 891787501667663880) (lf 2105521) (lf 2105521)) (node (lf 6376054863) (lf 8707773006888699510796) (lf 6376054863) (lf 6376054863)) (lf 3326245))) (node (node (node (lf 40134926082057) (lf 3342709) (lf 40134926082057) (lf 40134926082057)) (node (lf 1417261) (lf 9150512894450206359592) (lf 1417261) (lf 1417261)) (node (lf 8634058124478159274122) (lf 1157554857613033508) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726059) (lf 107763145932836) (lf 15906726059) (lf 15906726059))) (node (node (lf 25840603766799) (lf 9297843639466133225488) (lf 25840603766799) (lf 25840603766799)) (node (lf 1491124) (lf 9371864822732938641460) (lf 1491124) (lf 1491124)) (node (lf 16174948497) (lf 1126010965704917025) (lf 16174948497) (lf 16174948497)) (node (lf 1144050661371592886) (lf 8560199070791429079082) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 2080579607) (lf 6346391613663047041048) (lf 2080579607) (lf 2080579607)) (node (lf 4094009373) (lf 9371909873022863589454) (lf 4094009373) (lf 4094009373)) (node (lf 16711885013) (lf 111059801817096) (lf 16711885013) (lf 16711885013)) (node (lf 1056881) (lf 135254024044626) (lf 1056881) (lf 1056881))) (node (node (lf 99517413531813) (lf 7895990175650529263644) (lf 99517413531813) (lf 99517413531813)) (node (lf 117111478853765) (lf 738678858970333196) (lf 117111478853765) (lf 117111478853765)) (node (lf 778329) (lf 90169483231246) (lf 778329) (lf 778329)) (lf 3506485))) (node (node (node (lf 110512261243017) (lf 3473789) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318390243469) (lf 7527172396562072010796) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306960629963) (lf 882798996258062378) (lf 130306960629963) (lf 130306960629963)) (node (lf 139104396091597) (lf 137449960325156) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 113810124955787) (lf 7526983229984559317008) (lf 113810124955787) (lf 113810124955787)) (node (lf 12416622757) (lf 9372026953419035902006) (lf 12416622757) (lf 12416622757)) (node (lf 12544308438262711230532) (lf 1157559260223012968) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 136905641238713) (lf 137450362978346) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12550660253) (lf 7379454317788934766616) (lf 12550660253) (lf 12550660253)) (node (lf 4228243487) (lf 9372081014206750490710) (lf 4228243487) (lf 4228243487)) (node (lf 122610245066955) (lf 9395421196) (lf 122610245066955) (lf 122610245066955)) (lf 3211529)) (node (node (lf 96218610196615) (lf 9150341752166807830558) (lf 96218610196615) (lf 96218610196615)) (node (lf 7896134315035445444742) (lf 1157562552583929868) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1810593) (lf 11006148630) (lf 1810593) (lf 1810593)) (lf 3162439))) (node (node (node (lf 13624500363) (lf 927848736091652124) (lf 13624500363) (lf 13624500363)) (node (lf 11142112670088899674126) (lf 9371927868729675431980) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 43435743043599) (lf 1157533969039278148) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507057856721) (lf 9224254833649393369126) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 82209907429036952849072136) (lf 7527055287578597376016) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416639157) (lf 8855355999663247949896) (lf 12416639157) (lf 12416639157)) (node (lf 52232641470487) (lf 1157562559563251828) (lf 52232641470487) (lf 52232641470487)) (node (lf 1144052860663447770) (lf 8707773038774536716358) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 1279072873855819788) (lf 7600896311467144855576) (lf 1279072873855819788) (lf 1279072873855819788)) (node (lf 466977) (lf 630578716837249032) (lf 466977) (lf 466977)) (node (lf 6241755165) (lf 7305676342096147333132) (lf 6241755165) (lf 6241755165)) (lf 3375385)) (node (node (lf 101716168335525) (lf 7600959365160463040542) (lf 101716168335525) (lf 101716168335525)) (node (lf 110514274869385) (lf 1062938032275816462) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676933) (lf 1125993373518610454) (lf 15906676933) (lf 15906676933)) (lf 3457359))))) (node (node (node (node (node (lf 1138821) (lf 3539285) (lf 1138821) (lf 1138821)) (node (lf 101716168335497) (lf 9150503881753393463326) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107132035269) (lf 1157559254183215118) (lf 128107132035269) (lf 128107132035269)) (node (lf 9003074085041038983332) (lf 13288128534) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 42334217805837) (lf 878296495940796446) (lf 42334217805837) (lf 42334217805837)) (node (lf 96218744414351) (lf 9372080991117006307372) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912858267791) (lf 1157554859760517188) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727597867061) (lf 111061815083046) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 97316511015049) (lf 9371765723749927010320) (lf 97316511015049) (lf 97316511015049)) (node (lf 12416622745) (lf 9371873840927309676616) (lf 12416622745) (lf 12416622745)) (node (lf 65426780905495) (lf 76974940848136) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144052309766652090) (lf 115462009143366) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 1548445) (lf 9371864807339775852568) (lf 1548445) (lf 1548445)) (node (lf 1564849) (lf 141296371154952) (lf 1564849) (lf 1564849)) (node (lf 14832853149) (lf 7305793435686459179020) (lf 14832853149) (lf 14832853149)) (lf 3375389))) (node (node (node (lf 9597689991) (lf 3375473) (lf 9597689991) (lf 9597689991)) (node (lf 163831125213227) (lf 9371729708147047514152) (lf 163831125213227) (lf 163831125213227)) (node (lf 181425459003467) (lf 141304022384662) (lf 181425459003467) (lf 181425459003467)) (node (lf 66527500509225) (lf 7231871364596804927524) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 95118293049477) (lf 5829855753602429288464) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702697) (lf 9298140893534214635566) (lf 11879702697) (lf 11879702697)) (node (lf 7583965257) (lf 1157559257941311558) (lf 7583965257) (lf 7583965257)) (node (lf 9298276040562678857908) (lf 7453367404769078444074) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14295670937) (lf 6346382606463792283672) (lf 14295670937) (lf 14295670937)) (node (lf 1564859) (lf 9298140910026889052236) (lf 1564859) (lf 1564859)) (node (lf 8120901719) (lf 7748398197666958622728) (lf 8120901719) (lf 8120901719)) (node (lf 14093889002893577273406) (lf 9003056054142271029322) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 1319071) (lf 8855148809891132719132) (lf 1319071) (lf 1319071)) (node (lf 1663171) (lf 1044923633363648520) (lf 1663171) (lf 1663171)) (node (lf 14967070935) (lf 9002956940865608237068) (lf 14967070935) (lf 14967070935)) (lf 3522857))) (node (node (node (lf 110510650499207) (lf 3473785) (lf 110510650499207) (lf 110510650499207)) (node (lf 59926403915789) (lf 9372026945722454507560) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162629) (lf 1157560355171254308) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 111061680865316) (lf 1941613) (lf 1941613))) (node (node (lf 1216014783430656015) (lf 7379400270195359711248) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 1387172460931514421) (lf 9372062981116543303732) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 120410953392339) (lf 14094180434) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528440393817) (lf 9224281857446180896810) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 47832447000599) (lf 7526983234382605828120) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685107357) (lf 9372081009808703979598) (lf 12685107357) (lf 12685107357)) (node (lf 1794139) (lf 9003056017858387312648) (lf 1794139) (lf 1794139)) (lf 3187075)) (node (node (lf 99517413499013) (lf 7527172387765978988572) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670170696942895236) (lf 1157533965281181708) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 729121) (lf 107761669537806) (lf 729121) (lf 729121)) (lf 3350935))) (node (node (node (lf 7379454317793767399558) (lf 3539327) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 130303739076749) (lf 8043699245025388494892) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 945849385739436065) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007368016167116) (lf 8707628905994274553894) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7600770206283894702214) (lf 9371657637358869921808) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16577405111) (lf 9371864826031473524794) (lf 16577405111) (lf 16577405111)) (node (lf 14832804051) (lf 17248911468) (lf 14832804051) (lf 14832804051)) (node (lf 69827377979483) (lf 108864805060676) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 12550660235) (lf 7895981166252251250712) (lf 12550660235) (lf 12550660235)) (node (lf 17114325179) (lf 9372063002007264231514) (lf 17114325179) (lf 17114325179)) (node (lf 138003407855819) (lf 8560027917512914272268) (lf 138003407855819) (lf 138003407855819)) (lf 3293453)) (node (node (lf 95668787273862) (lf 9371720695450234617886) (lf 95668787273862) (lf 95668787273862)) (node (lf 44535120453701) (lf 765700456868823054) (lf 44535120453701) (lf 44535120453701)) (node (lf 1712289) (lf 1062940778772611094) (lf 1712289) (lf 1712289)) (lf 3490121)))) (node (node (node (node (lf 1597579) (lf 3318163) (lf 1597579) (lf 1597579)) (node (lf 101716168319113) (lf 9298086841542593069086) (lf 101716168319113) (lf 101716168319113)) (node (lf 128106595131529) (lf 93461307203606) (lf 128106595131529) (lf 128106595131529)) (node (lf 974919) (lf 13556596758) (lf 974919) (lf 974919))) (node (node (lf 86321394720907) (lf 927848737299611694) (lf 86321394720907) (lf 86321394720907)) (node (lf 792729753094504590) (lf 7600959373956556062766) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 122609439662223) (lf 1157559257807093828) (lf 122609439662223) (lf 122609439662223)) (node (lf 1675407239156768820) (lf 115459861659686) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 114908697043081) (lf 7600977371862391160848) (lf 114908697043081) (lf 114908697043081)) (node (lf 16711622809) (lf 9371927884122838220872) (lf 16711622809) (lf 16711622809)) (node (lf 135804250415303) (lf 882780298318888968) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727329235005) (lf 9076843028238220197958) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14832607389) (lf 9372026936926361485336) (lf 14832607389) (lf 14832607389)) (node (lf 1548465) (lf 1157516372826439688) (lf 1548465) (lf 1548465)) (node (lf 16980353229) (lf 9002893890470824935436) (lf 16980353229) (lf 16980353229)) (lf 3490077))) (node (node (node (lf 13355835527) (lf 3482023) (lf 13355835527) (lf 13355835527)) (node (lf 102815948431499) (lf 9297996775047603634216) (lf 102815948431499) (lf 102815948431499)) (node (lf 113813212455051) (lf 1157518573728776228) (lf 113813212455051) (lf 113813212455051)) (node (lf 1117024664621449384) (lf 91270471270436) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 6346382602072256233604) (lf 6862873421732043227152) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879686289) (lf 9372026949020989390894) (lf 11879686289) (lf 11879686289)) (node (lf 16174948559) (lf 1062960573539254346) (lf 16174948559) (lf 16174948559)) (node (lf 69827109511223) (lf 7748524317148222898218) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14295670917) (lf 7600761203478323494936) (lf 14295670917) (lf 14295670917)) (node (lf 16845856939) (lf 9372026965513663807564) (lf 16845856939) (lf 16845856939)) (node (lf 8120901705) (lf 9002776794681489833992) (lf 8120901705) (lf 8120901705)) (node (lf 9445881521099733975230) (lf 8707908153360427843666) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1351717) (lf 7379472334386467536924) (lf 1351717) (lf 1351717)) (node (lf 1459212463857270853) (lf 17248092168) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967038159) (lf 9076842996352382992396) (lf 14967038159) (lf 14967038159)) (lf 3309867))) (node (node (node (lf 84122371432581) (lf 3244411) (lf 84122371432581) (lf 84122371432581)) (node (lf 97318390292621) (lf 7527055302971760164908) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939109294114897932) (lf 1044926383820439590) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792233005) (lf 127554355527716) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 113809185431691) (lf 8043483056850111528976) (lf 113809185431691) (lf 113809185431691)) (node (lf 16443187381) (lf 9371864823832450269238) (lf 16443187381) (lf 16443187381)) (node (lf 119861130453186) (lf 1157560358258262098) (lf 119861130453186) (lf 119861130453186)) (node (lf 113643749955258445950812216) (lf 127554758180906) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10330573028833030774806) (lf 8855148807692109463576) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 16980091061) (lf 9372026969911710318676) (lf 16980091061) (lf 16980091061)) (node (lf 12765570287955625001034) (lf 8707502790911056789516) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3350935)) (node (node (lf 1026915284316102788) (lf 9371900838335818137628) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 5302198343) (lf 1157552656979132428) (lf 5302198343) (lf 5302198343)) (node (lf 1827033) (lf 111060204470286) (lf 1827033) (lf 1827033)) (lf 3506497))) (node (node (node (lf 11476770955) (lf 878287699444989976) (lf 11476770955) (lf 11476770955)) (node (lf 8707655931444491223180) (lf 8855364991469339918380) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707800064226900869260) (lf 1157554858015686698) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9298226494919463764140) (lf 7305793449980110340134) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7600842271574514024582) (lf 6715389541134645952528) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 16577388711) (lf 8855419042361449857082) (lf 16577388711) (lf 16577388711)) (node (lf 14564368581) (lf 1157562559026380908) (lf 14564368581) (lf 14564368581)) (node (lf 1702429936701104186) (lf 127556503011396) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 102265185861770) (lf 7600842268271616311320) (lf 102265185861770) (lf 102265185861770)) (node (lf 12819226783) (lf 9372081028500401651824) (lf 12819226783) (lf 12819226783)) (node (lf 9224371956933029675210) (lf 7231871351402665394188) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3293455)) (node (node (lf 22542605918217) (lf 7527091324072197799966) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259986953) (lf 891790796242821134) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925315) (lf 882798990016725014) (lf 1925315) (lf 1925315)) (lf 3244363)))) (node (node (node (node (lf 11074084997) (lf 3473761) (lf 11074084997) (lf 11074084997)) (node (lf 8560081976655523119240) (lf 9372062969021915398174) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8560226109437932765320) (lf 127554154201110) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8121098345) (lf 1099005860212703254) (lf 8121098345) (lf 8121098345))) (node (node (lf 112710479093899) (lf 1144024269602144328) (lf 112710479093899) (lf 112710479093899)) (node (lf 3288719401) (lf 8043699246124900122670) (lf 3288719401) (lf 3288719401)) (node (lf 999913480378728590) (lf 945864782056669254) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 136905641074869) (lf 9003056034351061729318) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 7674638256168252850312) (lf 9371873810140984098832) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1414197357364871227) (lf 9372081006510169096264) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 135804653068487) (lf 90169080578056) (lf 135804653068487) (lf 135804653068487)) (node (lf 139105067245805) (lf 9076861042636729712710) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10551960982613844549646) (lf 6346391615862070296604) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1515681) (lf 1157532865501102088) (lf 1515681) (lf 1515681)) (node (lf 6376087631) (lf 108861046964236) (lf 6376087631) (lf 6376087631)) (lf 3195173))) (node (node (node (lf 22541666230281) (lf 3195253) (lf 22541666230281) (lf 22541666230281)) (node (lf 1053937981860438154) (lf 9371846801737359360040) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 8043708269824413548682) (lf 945846092506480676) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9150666052578913616040) (lf 8560054952304818077732) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 7527046286980775231620) (lf 8043465042451602014224) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16174686353) (lf 9371765743541136310324) (lf 16174686353) (lf 16174686353)) (node (lf 14027432081) (lf 1098989367538040865) (lf 14027432081) (lf 14027432081)) (node (lf 140204310192311) (lf 9076689890457726533674) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 116560313385092) (lf 9297861658262689251352) (lf 116560313385092) (lf 116560313385092)) (node (lf 8389107771) (lf 8043744299713359953998) (lf 8389107771) (lf 8389107771)) (node (lf 16711885015) (lf 8707754990291166740488) (lf 16711885015) (lf 16711885015)) (node (lf 1056895) (lf 129756465823826) (lf 1056895) (lf 1056895))) (node (node (lf 160531650773029) (lf 7379481341585722294300) (lf 160531650773029) (lf 160531650773029)) (node (lf 178126521466949) (lf 725157614727577612) (lf 178126521466949) (lf 178126521466949)) (node (lf 14966972575) (lf 134149814779916) (lf 14966972575) (lf 14966972575)) (lf 3359023))) (node (node (node (lf 92919001391241) (lf 3391869) (lf 92919001391241) (lf 92919001391241)) (node (lf 130303739125925) (lf 9371765739143089799212) (lf 130303739125925) (lf 130303739125925)) (node (lf 121509793849541) (lf 17248337958) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507057873101) (lf 9003074047650059616292) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 96217938927759) (lf 6641539514444890226704) (lf 96217938927759) (lf 96217938927759)) (node (lf 1482917) (lf 9371900852629469298742) (lf 1482917) (lf 1482917)) (node (lf 64327672045637) (lf 15570575464) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905775456473) (lf 9003074050948594499626) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14563877001) (lf 6346436649659320827928) (lf 14563877001) (lf 14563877001)) (node (lf 4228341807) (lf 9371927891819419615318) (lf 4228341807) (lf 4228341807)) (node (lf 14832853203) (lf 891789696731103244) (lf 14832853203) (lf 14832853203)) (lf 3514795)) (node (node (lf 3154452519) (lf 9372080982320913285148) (lf 3154452519) (lf 3154452519)) (node (lf 118210990497927) (lf 17248124940) (lf 118210990497927) (lf 118210990497927)) (node (lf 1810649) (lf 9003074035555431710734) (lf 1810649) (lf 1810649)) (lf 3227973))) (node (node (node (lf 13624270987) (lf 878304192119652376) (lf 13624270987) (lf 13624270987)) (node (lf 1433647) (lf 9298122878036193493036) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 1157559256062263338) (lf 1695823) (lf 1695823)) (node (lf 13577380161132188794928) (lf 8707745999584586399782) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 44531361882121) (lf 8043555114444149587984) (lf 44531361882121) (lf 44531361882121)) (node (lf 8120639541) (lf 9372026955618059157562) (lf 8120639541) (lf 8120639541)) (node (lf 9003002018649834406084) (lf 16778215457) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139105067163835) (lf 135253084520516) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 119859250970762) (lf 7527091320773662916632) (lf 119859250970762) (lf 119859250970762)) (node (lf 516129) (lf 141303082745889) (lf 516129) (lf 516129)) (node (lf 8389369941) (lf 8707610877302113878028) (lf 8389369941) (lf 8389369941)) (lf 3457297)) (node (node (lf 89464347826477860678582280) (lf 7379535385880762466334) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 114912455614661) (lf 945844441963970574) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241477) (lf 11408850966) (lf 15638241477) (lf 15638241477)) (lf 3391821)))) (node (node (node (node (lf 13221601413) (lf 3244397) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 7379481348182792060968) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 2105366) (lf 1663051) (lf 1663051)) (node (lf 7047028777) (lf 16375513110) (lf 7047028777) (lf 7047028777))) (node (node (lf 112709673787525) (lf 1144046259834699888) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288670225) (lf 9371873826633658515502) (lf 3288670225) (lf 3288670225)) (node (lf 5436465225) (lf 1157554859894734918) (lf 5436465225) (lf 5436465225)) (node (lf 1135043461982748852) (lf 134151559610406) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 12147990681) (lf 9372062961325334003728) (lf 12147990681) (lf 12147990681)) (node (lf 16845873339) (lf 9298113888429124780108) (lf 16845873339) (lf 16845873339)) (node (lf 1108004270019068102) (lf 8707610875103090622472) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 9445872513900345000124) (lf 8560235117180634153034) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 270367) (lf 7379409283991684235292) (lf 270367) (lf 270367)) (node (lf 2105505) (lf 1157533965012746248) (lf 2105505) (lf 2105505)) (node (lf 8523604055) (lf 111060070252556) (lf 8523604055) (lf 8523604055)) (lf 3162407))) (node (node (node (lf 1188989886728896521) (lf 3252619) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 24741897609229) (lf 9298140890235679752232) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 11006148641) (lf 1679437) (lf 1679437)) (node (lf 16846250187) (lf 7453376408669798318116) (lf 16846250187) (lf 16846250187))) (node (node (lf 43432789811215) (lf 9371630615761105649680) (lf 43432789811215) (lf 43432789811215)) (node (lf 1523892) (lf 9371873829932193398836) (lf 1523892) (lf 1523892)) (node (lf 1728595) (lf 1044950573076250706) (lf 1728595) (lf 1728595)) (node (lf 136356019486902) (lf 8707773023381373927466) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 3691192343) (lf 6420178589958019465240) (lf 3691192343) (lf 3691192343)) (node (lf 8389107757) (lf 9371927887421373104206) (lf 8389107757) (lf 8389107757)) (node (lf 14564368537) (lf 8707809033486695284744) (lf 14564368537) (lf 14564368537)) (node (lf 2105599) (lf 137453047332946) (lf 2105599) (lf 2105599))) (node (node (lf 95119098552453) (lf 9371765730346996776988) (lf 95119098552453) (lf 95119098552453)) (node (lf 125908377247941) (lf 1157515273583230988) (lf 125908377247941) (lf 125908377247941)) (node (lf 778273) (lf 7231871352502177021966) (lf 778273) (lf 778273)) (lf 3359035))) (node (node (node (lf 6198790635083801870468) (lf 3506557) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 130304007577765) (lf 7896107278036934131756) (lf 130304007577765) (lf 130304007577765)) (node (lf 121509793849485) (lf 1157532867782803498) (lf 121509793849485) (lf 121509793849485)) (node (lf 139104396091565) (lf 7231889380094826070054) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 113811198697611) (lf 7822131135164449013776) (lf 113811198697611) (lf 113811198697611)) (node (lf 12685058213) (lf 9372062982216054931510) (lf 12685058213) (lf 12685058213)) (node (lf 119311307530437) (lf 1157560359734657128) (lf 119311307530437) (lf 119311307530437)) (node (lf 9445854497302812229816) (lf 9076897056040585953322) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14698143901) (lf 6420241640352802766872) (lf 14698143901) (lf 14698143901)) (node (lf 8523341871) (lf 9150666044325327929434) (lf 8523341871) (lf 8523341871)) (node (lf 138003676356819) (lf 1107962482066112524) (lf 138003676356819) (lf 138003676356819)) (lf 3227913)) (node (node (lf 100616656707719) (lf 7379472335485979164702) (lf 100616656707719) (lf 100616656707719)) (node (lf 927851487757353094) (lf 141296773808142) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1777873) (lf 765703198936973334) (lf 1777873) (lf 1777873)) (lf 3211591))) (node (node (node (lf 1155085) (lf 963877533110681628) (lf 1155085) (lf 1155085)) (node (lf 11142112670088899641358) (lf 9150666019036560490540) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 12322848423588720623630) (lf 909834887673495620) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 1153054011597390000) (lf 7748524314949199642662) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 82209907429036952849055752) (lf 9371729694952907980816) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416639145) (lf 9298077857433082495048) (lf 12416639145) (lf 12416639145)) (node (lf 65426781003847) (lf 6124949611188743929864) (lf 65426781003847) (lf 65426781003847)) (node (lf 1144052860663447738) (lf 111063962566726) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 1279072875734892573) (lf 7896044216647034552344) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 401441) (lf 630578723279699976) (lf 401441) (lf 401441)) (node (lf 8389369885) (lf 7748398199865981878284) (lf 8389369885) (lf 8389369885)) (lf 3408153)) (node (node (lf 92919941079177) (lf 9150485867354883948574) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107132035271) (lf 1157554856136638478) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676901) (lf 891820483057057814) (lf 15906676901) (lf 15906676901)) (lf 3342675))))) (node (node (node (node (node (lf 1597573) (lf 3359063) (lf 1597573) (lf 1597573)) (node (lf 128105521160359) (lf 9298077834343338311710) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912455598217) (lf 1157560353694859278) (lf 114912455598217) (lf 114912455598217)) (node (lf 974953) (lf 1098987168514752534) (lf 974953) (lf 974953))) (node (node (lf 1206988891270283277) (lf 900827138461597726) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 105015105872015) (lf 7896026214343152943150) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609439695047) (lf 13154656324) (lf 122609439695047) (lf 122609439695047)) (node (lf 66528305913909) (lf 9076707902657212792870) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 114908697059465) (lf 7527172381168909221904) (lf 114908697059465) (lf 114908697059465)) (node (lf 16711622837) (lf 8855392028460266979400) (lf 16711622837) (lf 16711622837)) (node (lf 103367511432038939215052822) (lf 9002641686692668473352) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2072701) (lf 8707908146763358076998) (lf 2072701) (lf 2072701))) (node (node (lf 1810589) (lf 9371873814539030609944) (lf 1810589) (lf 1810589)) (node (lf 1564833) (lf 738678858701897736) (lf 1564833) (lf 1564833)) (node (lf 14832804045) (lf 8560172032700990390284) (lf 14832804045) (lf 14832804045)) (lf 3391773))) (node (node (node (lf 11208302727) (lf 3408241) (lf 11208302727) (lf 11208302727)) (node (lf 163831125229611) (lf 9371756729744811786280) (lf 163831125229611) (lf 163831125229611)) (node (lf 181425459019851) (lf 747687700647411745) (lf 181425459019851) (lf 181425459019851)) (node (lf 128108474212521) (lf 7305658340891777351716) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 112710479093893) (lf 6198790635077291409424) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702673) (lf 9371927869829187059758) (lf 11879702673) (lf 11879702673)) (node (lf 7583965201) (lf 1157560357452955718) (lf 7583965201) (lf 7583965201)) (node (lf 2023543) (lf 7748515309948968140842) (lf 2023543) (lf 2023543))) (node (node (lf 12147990661) (lf 6420169582758764707864) (lf 12147990661) (lf 12147990661)) (node (lf 16845889723) (lf 9371927886321861476428) (lf 16845889723) (lf 16845889723)) (node (lf 5973385289) (lf 8560054936911655288840) (lf 5973385289) (lf 5973385289)) (node (lf 14093889002893308837950) (lf 9076843030437243453514) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1319069) (lf 9150296715071022415900) (lf 1319069) (lf 1319069)) (node (lf 1728707) (lf 1157552656710696968) (lf 1728707) (lf 1728707)) (node (lf 14967070927) (lf 8707908114877520871436) (lf 14967070927) (lf 14967070927)) (lf 3162411))) (node (node (node (lf 92919001325703) (lf 3506553) (lf 92919001325703) (lf 92919001325703)) (node (lf 59927477723149) (lf 9298275998224501112872) (lf 59927477723149) (lf 59927477723149)) (node (lf 59928551661581) (lf 891803990382395425) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930637) (lf 8707809048879858073636) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1216014783430770703) (lf 7600761199080276983824) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 11363716799950966136868) (lf 9372080995515052818484) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 981902380739748034) (lf 17248698450) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 66528440393785) (lf 8560235099588448108586) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 3691241495) (lf 7600770210677578252312) (lf 3691241495) (lf 3691241495)) (node (lf 16980091067) (lf 9371909876321398472788) (lf 16980091067) (lf 16980091067)) (node (lf 67626206978123) (lf 129751499767816) (lf 67626206978123) (lf 67626206978123)) (lf 3219847)) (node (node (lf 125906229502117) (lf 9371846795140289593372) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172895966150788) (lf 909815644810723340) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 663585) (lf 7453376396575170412558) (lf 663585) (lf 663585)) (lf 3375425))) (node (node (node (lf 7379454317793767399556) (lf 878285499884830736) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 130304812884109) (lf 9150503889449974857772) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306960629901) (lf 945849391041364010) (lf 130306960629901) (lf 130306960629901)) (node (lf 9298240007368016167084) (lf 93469628776486) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7600842263877932630150) (lf 6346436645261274316816) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135802102669479) (lf 8043744288718243676218) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470319301) (lf 1157559260491448428) (lf 134704470319301) (lf 134704470319301)) (node (lf 69827377979451) (lf 8560235113882099269700) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 14698143883) (lf 8043555118842196099096) (lf 14698143883) (lf 14698143883)) (node (lf 12819292335) (lf 9372081016405773746266) (lf 12819292335) (lf 12819292335)) (node (lf 14698569931) (lf 8707601870102859120652) (lf 14698569931) (lf 14698569931)) (lf 3326221)) (node (node (lf 100066833784966) (lf 7379481342685233922078) (lf 100066833784966) (lf 100066833784966)) (node (lf 48933166964805) (lf 1157518572252381198) (lf 48933166964805) (lf 48933166964805)) (node (lf 9445732885817342951584) (lf 11140382742) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3539273)))) (node (node (node (node (lf 106661890015364) (lf 3375457) (lf 106661890015364) (lf 106661890015364)) (node (lf 128104447385737) (lf 9371900839435329765406) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107668906121) (lf 108856349040662) (lf 128107668906121) (lf 128107668906121)) (node (lf 974887) (lf 1107996566926999574) (lf 974887) (lf 974887))) (node (node (lf 95117487743115) (lf 954870335063883822) (lf 95117487743115) (lf 95117487743115)) (node (lf 855780697969082510) (lf 8855337970971087274030) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 999913480378728646) (lf 1157560357318737988) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 1675407238955171892) (lf 9076743931454231822374) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 114910844559501) (lf 7822338300747308433424) (lf 114910844559501) (lf 114910844559501)) (node (lf 1531963) (lf 9298239987019668127816) (lf 1531963) (lf 1531963)) (node (lf 122609976631495) (lf 909801896485765128) (lf 122609976631495) (lf 122609976631495)) (node (lf 114852675792889672658288700) (lf 9224416980828165046342) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14832345229) (lf 9372062965723380514840) (lf 14832345229) (lf 14832345229)) (node (lf 1548449) (lf 765700456466169864) (lf 1548449) (lf 1548449)) (node (lf 14832738461) (lf 7748524300655548481548) (lf 14832738461) (lf 14832738461)) (lf 3522845))) (node (node (node (lf 13356032135) (lf 3506545) (lf 13356032135) (lf 13356032135)) (node (lf 129205167038635) (lf 9371783751342576058408) (lf 129205167038635) (lf 129205167038635)) (node (lf 129207314784459) (lf 882795691481792545) (lf 129207314784459) (lf 129207314784459)) (node (lf 1080992018976014504) (lf 9224119724561060380708) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 7526974222789667537028) (lf 7526956208386795044880) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16174686381) (lf 9298276001523035996206) (lf 16174686381) (lf 16174686381)) (node (lf 14027448465) (lf 1157554860163170378) (lf 14027448465) (lf 14027448465)) (node (lf 66528440148023) (lf 8560181056392919564330) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 98966516727940) (lf 7895909108658213191704) (lf 98966516727940) (lf 98966516727940)) (node (lf 2056379) (lf 9298276018015710412876) (lf 2056379) (lf 2056379)) (node (lf 8120901657) (lf 107761266884616) (lf 8120901657) (lf 8120901657)) (node (lf 1153061709118423230) (lf 127557442535506) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 29140078370853) (lf 7600833263271384809500) (lf 29140078370853) (lf 29140078370853)) (node (lf 1459212463857270853) (lf 1157559253780561928) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 17114587351) (lf 129751768203276) (lf 17114587351) (lf 17114587351)) (lf 3326251))) (node (node (node (lf 92918464454789) (lf 3277179) (lf 92918464454789) (lf 92918464454789)) (node (lf 130304007577771) (lf 8855220876281263800364) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912724082885) (lf 1157552658723962918) (lf 114912724082885) (lf 114912724082885)) (node (lf 1639378441600868428) (lf 9003056033251550101540) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 87420906365063) (lf 9371648630159615164432) (lf 87420906365063) (lf 87420906365063)) (node (lf 12685058213) (lf 7896134305132256542774) (lf 12685058213) (lf 12685058213)) (node (lf 1744981) (lf 1126015366369067090) (lf 1744981) (lf 1744981)) (node (lf 113643749955258445145505848) (lf 9003056036550084984874) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 84628054252200188107210760) (lf 9150296712871999160344) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12684992669) (lf 9372062998708729348180) (lf 12684992669) (lf 12684992669)) (node (lf 12765696389844770185298) (lf 747674506507763724) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 3416479)) (node (node (lf 1026919682362613892) (lf 9371909845535072895004) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1468220762757857351) (lf 1157554856002420748) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1827025) (lf 115458251046926) (lf 1827025) (lf 1827025)) (lf 3547567))) (node (node (node (lf 13624254603) (lf 878288798956634136) (lf 13624254603) (lf 13624254603)) (node (lf 8707709976289488486540) (lf 9298086849239174463532) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898132620) (lf 11409825834) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298240007367613317292) (lf 7453367402570055188518) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1187857) (lf 7379472327789397770256) (lf 1187857) (lf 1187857)) (node (lf 1107989974287311014) (lf 9150566947541339553850) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16443449557) (lf 17248977012) (lf 16443449557) (lf 16443449557)) (node (lf 1702428837122097210) (lf 9003056050843736145988) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 119857371906186) (lf 7895990173451506008088) (lf 119857371906186) (lf 119857371906186)) (node (lf 17114325167) (lf 9372081032898448162936) (lf 17114325167) (lf 17114325167)) (node (lf 6241869909) (lf 7305658327697637818380) (lf 6241869909) (lf 6241869909)) (lf 3375377)) (node (node (lf 57727112241189) (lf 7896026205547059920926) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259970569) (lf 1157533965415399438) (lf 57729259970569) (lf 57729259970569)) (node (lf 15705342146) (lf 891806189405683734) (lf 15705342146) (lf 15705342146)) (lf 3260747)))) (node (node (node (node (lf 13221568645) (lf 3514795) (lf 13221568645) (lf 13221568645)) (node (lf 8560118005452542083208) (lf 9372080983420424912926) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8560262138234951729288) (lf 141302814277654) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7584161865) (lf 1108013059601661974) (lf 7584161865) (lf 7584161865))) (node (node (lf 112711552835723) (lf 1144026468625399884) (lf 112711552835723) (lf 112711552835723)) (node (lf 3288719377) (lf 9150503890549486485550) (lf 3288719377) (lf 3288719377)) (node (lf 999913480378695822) (lf 1157540566243360838) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 139104664330421) (lf 129753513033766) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7674638256168252833928) (lf 9371900831738748370960) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11585104751533025091626) (lf 9150512914241415659596) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 9076798002144061571270) (lf 6272640657369000624136) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139105067180253) (lf 134153707094086) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14966579343) (lf 6420178592157042720796) (lf 14966579343) (lf 14966579343)) (node (lf 2105529) (lf 891787497707937800) (lf 2105529) (lf 2105529)) (node (lf 8523604059) (lf 9002902897670079692812) (lf 8523604059) (lf 8523604059)) (lf 3227941))) (node (node (node (lf 40133852274697) (lf 3228021) (lf 40133852274697) (lf 40133852274697)) (node (lf 1053944578930204810) (lf 9371864816135868874792) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 8634004080183119200394) (lf 1044925284308811812) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846266603) (lf 93469494558756) (lf 16846266603) (lf 16846266603))) (node (node (lf 7527046286980976582788) (lf 8855121781696298680336) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12550856885) (lf 9371846808334429126708) (lf 12550856885) (lf 12550856885)) (node (lf 16174948553) (lf 1157559258209747018) (lf 16174948553) (lf 16174948553)) (node (lf 139654621749462) (lf 9224263843047671382058) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 116560313417860) (lf 9371648634557661675544) (lf 116560313417860) (lf 116560313417860)) (node (lf 4094074925) (lf 9150548944137946316878) (lf 4094074925) (lf 4094074925)) (node (lf 14564384921) (lf 9002902895471056437256) (lf 14564384921) (lf 14564384921)) (node (lf 1056893) (lf 9003074072938827055186) (lf 1056893) (lf 1056893))) (node (node (lf 160532187643941) (lf 7527055294175667142684) (lf 160532187643941) (lf 160532187643941)) (node (lf 117111747322053) (lf 1157503178955145228) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587295) (lf 135249326424076) (lf 17114587295) (lf 17114587295)) (lf 3391797))) (node (node (node (lf 110511187435657) (lf 3416479) (lf 110511187435657) (lf 110511187435657)) (node (lf 130304812884139) (lf 8043618180232095678508) (lf 130304812884139) (lf 130304812884139)) (node (lf 130305886871749) (lf 1157559255793827878) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057873069) (lf 134151425392676) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 113810124972175) (lf 6862900443329807499280) (lf 113810124972175) (lf 113810124972175)) (node (lf 16443154597) (lf 8043744286519220420662) (lf 16443154597) (lf 16443154597)) (node (lf 12544200349672429731908) (lf 17248878696) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 136905775456441) (lf 134151828045866) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 972878685320454280) (lf 6420223625954293252120) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4228341791) (lf 9372026971011221946454) (lf 4228341791) (lf 4228341791)) (node (lf 14832853195) (lf 1044912086343401484) (lf 14832853195) (lf 14832853195)) (lf 3547567)) (node (node (lf 1324087980348211239) (lf 6346436652957855711262) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 118211393151111) (lf 1098955282677243916) (lf 118211393151111) (lf 118211393151111)) (node (lf 1810641) (lf 135249460641806) (lf 1810641) (lf 1810641)) (lf 3293509))) (node (node (node (lf 1400971) (lf 878288799225069596) (lf 1400971) (lf 1400971)) (node (lf 25841409253391) (lf 9371909854331165917228) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535523139655) (lf 1125993373518610465) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577380161131920359472) (lf 107763280150566) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 82209907356971112272592904) (lf 9371720687753653223440) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 8120639529) (lf 9298276008120105762874) (lf 8120639529) (lf 8120639529)) (node (lf 1761367) (lf 17249026170) (lf 1761367) (lf 1761367)) (node (lf 139105067032763) (lf 7748542346939895201862) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1286173) (lf 9371765728147973521432) (lf 1286173) (lf 1286173)) (node (lf 499745) (lf 2105377) (lf 499745) (lf 499745)) (node (lf 6241820701) (lf 91268860657676) (lf 6241820701) (lf 6241820701)) (lf 3490065)) (node (node (lf 89464347826477860678565896) (lf 7527109338470707314718) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 119310502125765) (lf 1157540562485264398) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638241445) (lf 1098971775351734294) (lf 15638241445) (lf 15638241445)) (lf 3457357)))) (node (node (node (node (lf 1351813) (lf 3309933) (lf 1351813) (lf 1351813)) (node (lf 32438747504683) (lf 7895990182247599030312) (lf 32438747504683) (lf 32438747504683)) (node (lf 50033081294923) (lf 134148203487254) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528037642313) (lf 16509747222) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 95118293082253) (lf 1144050657881211000) (lf 95118293082253) (lf 95118293082253)) (node (lf 7583703081) (lf 8855401021365870575662) (lf 7583703081) (lf 7583703081)) (node (lf 7583965263) (lf 13288128545) (lf 7583965263) (lf 7583965263)) (node (lf 1135043461982617780) (lf 135251071254566) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 14295474329) (lf 9372080975723843518480) (lf 14295474329) (lf 14295474329)) (node (lf 12685107371) (lf 9371900864724097204300) (lf 12685107371) (lf 12685107371)) (node (lf 1108007568621101254) (lf 91268592222216) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 9445872513899808129212) (lf 115462277578826) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 270365) (lf 7526983236581629083676) (lf 270365) (lf 270365)) (node (lf 9445588753034933305504) (lf 909815644542287880) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376054815) (lf 8560235083095773691916) (lf 6376054815) (lf 6376054815)) (lf 3424553))) (node (node (node (lf 1188989886728962057) (lf 3408249) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 59926403964965) (lf 9371927866530652176424) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928551710789) (lf 11007172644) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846250155) (lf 8560181053094384680996) (lf 16846250155) (lf 16846250155))) (node (node (lf 43433863553039) (lf 5829873768000938803216) (lf 43433863553039) (lf 43433863553039)) (node (lf 1523894) (lf 9371909858729212428340) (lf 1523894) (lf 1523894)) (node (lf 50033618231379) (lf 1157552661676752978) (lf 50033618231379) (lf 50033618231379)) (node (lf 139654554370230) (lf 111062083518506) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 5838675991) (lf 6641539518842936737816) (lf 5838675991) (lf 5838675991)) (node (lf 8389107741) (lf 9150666037728258162766) (lf 8389107741) (lf 8389107741)) (node (lf 16711885001) (lf 115457848393736) (lf 16711885001) (lf 16711885001)) (node (lf 2105597) (lf 9003074085033454960744) (lf 2105597) (lf 2105597))) (node (node (lf 125905692598437) (lf 7379535384781250838556) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412670172896167502018) (lf 765700456734605324) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 761937) (lf 8707610878401625505806) (lf 761937) (lf 761937)) (lf 3473723))) (node (node (node (lf 7379382255801213173892) (lf 3359103) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130304007577741) (lf 9150485875051465343020) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886871693) (lf 891806195512819754) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127590573) (lf 7305676356389798494246) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 96217938911367) (lf 7895918111459421437968) (lf 96217938911367) (lf 96217938911367)) (node (lf 16443154597) (lf 9372080996614564446262) (lf 16443154597) (lf 16443154597)) (node (lf 14564368595) (lf 1157562558757945448) (lf 14564368595) (lf 14564368595)) (node (lf 9445854497302006923448) (lf 9224480015829785559082) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 12550643851) (lf 6862963498122637312024) (lf 12550643851) (lf 12550643851)) (node (lf 12819325111) (lf 9298239996915272777818) (lf 12819325111) (lf 12819325111)) (node (lf 14967070931) (lf 6125057699778824273932) (lf 14967070931) (lf 14967070931)) (lf 3326217)) (node (node (lf 100617059360903) (lf 7527046288075924013086) (lf 100617059360903) (lf 100617059360903)) (node (lf 963880284776317062) (lf 738668406630522894) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 2105561) (lf 882796790993436694) (lf 2105561) (lf 2105561)) (lf 3342663))) (node (node (node (lf 24740957921293) (lf 981891931620196380) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318524510375) (lf 9298239971626505338924) (lf 97318524510375) (lf 97318524510375)) (node (lf 12322848423588720590862) (lf 945863684692525124) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1153054011328954544) (lf 8560181054193896308774) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 79724190736521) (lf 9371756716550672252944) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416639129) (lf 9371864833728054919240) (lf 12416639129) (lf 12416639129)) (node (lf 47834326425623) (lf 6272523563778688778248) (lf 47834326425623) (lf 47834326425623)) (node (lf 1144052860663316666) (lf 9002920943954426413126) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 10478164998020239958028) (lf 8855274908481676066840) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 96718788214909369626001440) (lf 1157502079175065608) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832853205) (lf 8707628891700623392780) (lf 14832853205) (lf 14832853205)) (lf 3424537)) (node (node (lf 128104447402149) (lf 9371846796239801221150) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912455614601) (lf 9529729038) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443547845) (lf 13153894422) (lf 16443547845) (lf 16443547845)) (lf 3391829))))) (node (node (node (node (node (lf 1138823) (lf 3359067) (lf 1138823) (lf 1138823)) (node (lf 128104447402121) (lf 9371864810638310735902) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668906181) (lf 1125977980355747854) (lf 128107668906181) (lf 128107668906181)) (node (lf 860231) (lf 1107994367903711254) (lf 860231) (lf 860231))) (node (node (lf 1207006484530069517) (lf 918841536971112478) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 7010555477762724118670) (lf 9150404811357684154414) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 113813078204559) (lf 17248583748) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727329169461) (lf 8560235097389424853030) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 114910844559503) (lf 9150485859658302554128) (lf 114910844559503) (lf 114910844559503)) (node (lf 12416524441) (lf 9150539933640156676168) (lf 12416524441) (lf 12416524441)) (node (lf 119311441748167) (lf 78074452492296) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727732084845) (lf 127556637229126) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12684861581) (lf 9371900836136794882072) (lf 12684861581) (lf 12684861581)) (node (lf 2105535) (lf 1157515273314795528) (lf 2105535) (lf 2105535)) (node (lf 16980353237) (lf 8707745985290935238668) (lf 16980353237) (lf 16980353237)) (lf 3440925))) (node (node (node (lf 13355786375) (lf 3441009) (lf 13355786375) (lf 13355786375)) (node (lf 102816082665643) (lf 9371765736944066543656) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410416455883) (lf 747687708901818404) (lf 120410416455883) (lf 120410416455883)) (node (lf 136904835670185) (lf 7748380198661611896868) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 112711552835717) (lf 6346364587667236257808) (lf 112711552835717) (lf 112711552835717)) (node (lf 16174686383) (lf 9150666020136072118318) (lf 16174686383) (lf 16174686383)) (node (lf 14027448525) (lf 1126008766681628705) (lf 14027448525) (lf 14027448525)) (node (lf 8523817079) (lf 107763548586026) (lf 8523817079) (lf 8523817079))) (node (node (lf 14295474309) (lf 7379400274593406222360) (lf 14295474309) (lf 14295474309)) (node (lf 16845889723) (lf 9150666036628746534988) (lf 16845889723) (lf 16845889723)) (node (lf 8120901717) (lf 8707628889501600137224) (lf 8120901717) (lf 8120901717)) (node (lf 1153061709118619870) (lf 9003074068540780544074) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 1319065) (lf 9297870667660967264284) (lf 1319065) (lf 1319065)) (node (lf 1613893) (lf 1157554855733985288) (lf 1613893) (lf 1613893)) (node (lf 17114587355) (lf 127552744914956) (lf 17114587355) (lf 17114587355)) (lf 3195179))) (node (node (node (lf 110511187370119) (lf 3187075) (lf 110511187370119) (lf 110511187370119)) (node (lf 90673421238059478307602444) (lf 9372062974519473537064) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827939109294114947140) (lf 1157536166049300518) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68727060930605) (lf 115459727441956) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 87420906365067) (lf 7822122127965194256400) (lf 87420906365067) (lf 87420906365067)) (node (lf 12416622757) (lf 7600959378354602573878) (lf 12416622757) (lf 12416622757)) (node (lf 117661972979906) (lf 1098993768604794962) (lf 117661972979906) (lf 117661972979906)) (node (lf 66528306077785) (lf 115460130095146) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5838725143) (lf 7822131139562495524888) (lf 5838725143) (lf 5838725143)) (node (lf 12685058221) (lf 9371927890719907987540) (lf 12685058221) (lf 12685058221)) (node (lf 67626341195851) (lf 9003074032256896827400) (lf 67626341195851) (lf 67626341195851)) (lf 3252619)) (node (node (lf 810742502202318980) (lf 7600977378459460927516) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1630279) (lf 945844441829752844) (lf 1630279) (lf 1630279)) (node (lf 106390194915959185433296928) (lf 8707754993589701623822) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3408193))) (node (node (node (lf 9597722763) (lf 878287698908119056) (lf 9597722763) (lf 9597722763)) (node (lf 6936768500368374268044) (lf 9298077842039919706156) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854109071898132676) (lf 1157552658992398378) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8855504637150434525356) (lf 9076563787469136674854) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7600842271574581174410) (lf 6420223621556246741008) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12819292327) (lf 9298122885732774887482) (lf 12819292327) (lf 12819292327)) (node (lf 14295916741) (lf 1157560360003092588) (lf 14295916741) (lf 14295916741)) (node (lf 68727731871803) (lf 115461874925636) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 14698373279) (lf 9371720692151699734552) (lf 14698373279) (lf 14698373279)) (node (lf 12819292319) (lf 9298276037806919712880) (lf 12819292319) (lf 12819292319)) (node (lf 16846119123) (lf 90169349013516) (lf 16846119123) (lf 16846119123)) (lf 3211535)) (node (node (lf 100067236438150) (lf 7527055295275178770462) (lf 100067236438150) (lf 100067236438150)) (node (lf 57729259987013) (lf 882794047180668942) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925349) (lf 1107976775717404694) (lf 1925349) (lf 1925349)) (lf 3162443)))) (node (node (node (node (lf 9463472261) (lf 3408225) (lf 9463472261) (lf 9463472261)) (node (lf 6789194545579406164104) (lf 8043744273325080887326) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8560262142083443769540) (lf 141300532297750) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 581671) (lf 1062977062656868374) (lf 581671) (lf 581671))) (node (node (lf 112709673787531) (lf 1144021519950659638) (lf 112709673787531) (lf 112709673787531)) (node (lf 855780697969049742) (lf 9150485876150976970798) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8191291231262545068174) (lf 945864778902454305) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104933028021) (lf 8707908129171172032550) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7674566190327676371080) (lf 9371864802941729341456) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 67624193450027) (lf 9372026963314640552008) (lf 67624193450027) (lf 67624193450027)) (node (lf 135804653068499) (lf 9126985736) (lf 135804653068499) (lf 135804653068499)) (node (lf 114852675792889672121417788) (lf 129755660517446) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 34636696838159) (lf 9372080980121890029592) (lf 34636696838159) (lf 34636696838159)) (node (lf 2105533) (lf 1157518571849728008) (lf 2105533) (lf 2105533)) (node (lf 16980353181) (lf 8560181039900245147660) (lf 16980353181) (lf 16980353181)) (lf 3359007))) (node (node (node (lf 891803995215036551) (lf 3539313) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 102816082649227) (lf 7600959370658021179432) (lf 102816082649227) (lf 102816082649227)) (node (lf 129207314768011) (lf 882795697723179044) (lf 129207314768011) (lf 129207314768011)) (node (lf 1117020815994978472) (lf 7305676355290286866468) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 7527046280383705464964) (lf 7600743184681767469072) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879653521) (lf 9372062977818008420398) (lf 11879653521) (lf 11879653521)) (node (lf 14027432137) (lf 13557309514) (lf 14027432137) (lf 14027432137)) (node (lf 69826975031351) (lf 8707755008982864412714) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 116558702772356) (lf 8043483061248158040088) (lf 116558702772356) (lf 116558702772356)) (node (lf 16845856939) (lf 9372062994310682837068) (lf 16845856939) (lf 16845856939)) (node (lf 14564384981) (lf 7453376393276635529224) (lf 14564384981) (lf 14564384981)) (node (lf 1153061708849987774) (lf 9003056058540317540434) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1315079681447624741) (lf 7895981168451274506268) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 178125984563269) (lf 1157560353292206088) (lf 178125984563269) (lf 178125984563269)) (node (lf 14967038111) (lf 9003074034455920082956) (lf 14967038111) (lf 14967038111)) (lf 3391789))) (node (node (node (lf 110510650499205) (lf 3342715) (lf 110510650499205) (lf 110510650499205)) (node (lf 103915460059301) (lf 9297942734051098345516) (lf 103915460059301) (lf 103915460059301)) (node (lf 130306155323595) (lf 1157554857747251238) (lf 130306155323595) (lf 130306155323595)) (node (lf 1639371844329504812) (lf 9076843009546522525732) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 96216999387271) (lf 6198817656675055681552) (lf 96216999387271) (lf 96216999387271)) (node (lf 1548469) (lf 9150512902146787754038) (lf 1548469) (lf 1548469)) (node (lf 64327135158341) (lf 1157562557281550418) (lf 64327135158341) (lf 64327135158341)) (node (lf 113643749955257345633878072) (lf 9076843012845057409066) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10330573028833030774792) (lf 9297870665461944008728) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 16980091053) (lf 9372081013107238862932) (lf 16980091053) (lf 16980091053)) (node (lf 121510733439179) (lf 765688905285681164) (lf 121510733439179) (lf 121510733439179)) (lf 3449251)) (node (node (lf 1026919682631049348) (lf 9372026939125384740892) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 118211393167559) (lf 9395511308) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105567) (lf 8707908115977032499214) (lf 2105567) (lf 2105567)) (lf 3178821))) (node (node (node (lf 1171595) (lf 878296495538143256) (lf 1171595) (lf 1171595)) (node (lf 8707709974640019669132) (lf 9371873825534146887724) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854107422429315212) (lf 17248370730) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1974385) (lf 7748515307749944885286) (lf 1974385) (lf 1974385))) (node (node (lf 9346855575561) (lf 7527046280379342618640) (lf 9346855575561) (lf 9346855575561)) (node (lf 8120639543) (lf 9150666026733141884986) (lf 8120639543) (lf 8120639543)) (node (lf 14832804037) (lf 16510099574) (lf 14832804037) (lf 14832804037)) (node (lf 1702429936633724986) (lf 9076843027138708570180) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 119859250970780) (lf 8043564126041450856472) (lf 119859250970780) (lf 119859250970780)) (node (lf 17114325151) (lf 141296773898254) (lf 17114325151) (lf 17114325151)) (node (lf 8389369947) (lf 7748380185467472363532) (lf 8389369947) (lf 8389369947)) (lf 3408145)) (node (node (lf 57727112241161) (lf 9150404802561591132190) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485877768) (lf 909815644944941070) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906709733) (lf 909820588183601174) (lf 15906709733) (lf 15906709733)) (lf 3293515)))) (node (node (node (node (lf 1155205) (lf 3539297) (lf 1155205) (lf 1155205)) (node (lf 8560118009301034123400) (lf 6420241649148895789096) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560262142083443769480) (lf 141303082745878) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8121032777) (lf 15838576662) (lf 8121032777) (lf 8121032777))) (node (node (lf 86321394720901) (lf 1117024662070427760) (lf 86321394720901) (lf 86321394720901)) (node (lf 7583703087) (lf 9298077843139431333934) (lf 7583703087) (lf 7583703087)) (node (lf 999912930287337614) (lf 1044943976006484038) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 134705544077493) (lf 9003074048749571244070) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 679959) (lf 9298239956233342550032) (lf 679959) (lf 679959)) (node (lf 12685107371) (lf 9371873843126332932172) (lf 12685107371) (lf 12685107371)) (node (lf 999917878962176198) (lf 7231871349203642138632) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 9445872513900345131228) (lf 135253218738246) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 999903581619609742) (lf 6641539521041959993372) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1450145) (lf 891801246032773128) (lf 1450145) (lf 1450145)) (node (lf 6376087583) (lf 9076689873965052117004) (lf 6376087583) (lf 6376087583)) (lf 3309861))) (node (node (node (lf 40134926016521) (lf 3309941) (lf 40134926016521) (lf 40134926016521)) (node (lf 1053944579064422538) (lf 8855364989270316662824) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 8634058123378647646346) (lf 1157552658589745188) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15906726091) (lf 9002776810074652622884) (lf 15906726091) (lf 15906726091))) (node (node (lf 1171471) (lf 9150269686876188377104) (lf 1171471) (lf 1171471)) (node (lf 12483739828) (lf 8855355988668131672116) (lf 12483739828) (lf 12483739828)) (node (lf 14027399313) (lf 1157560357721391178) (lf 14027399313) (lf 14027399313)) (node (lf 139654621749430) (lf 7748542331546732412970) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 954862087519273092) (lf 6198817661073102192664) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 8389107765) (lf 9298122896727891165262) (lf 8389107765) (lf 8389107765)) (node (lf 14564368585) (lf 7748542312855034740744) (lf 14564368585) (lf 14564368585)) (node (lf 1056889) (lf 134154512400466) (lf 1056889) (lf 1056889))) (node (node (lf 160532187676709) (lf 7600842270470639566876) (lf 160532187676709) (lf 160532187676709)) (node (lf 125907840344261) (lf 738667307118895116) (lf 125907840344261) (lf 125907840344261)) (node (lf 9371950412022486253726) (lf 9529638926) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3424565))) (node (node (node (lf 110512261177481) (lf 3441021) (lf 110512261177481) (lf 110512261177481)) (node (lf 130303739125901) (lf 9297996777246626889772) (lf 130303739125901) (lf 130303739125901)) (node (lf 112713566560397) (lf 1125991174495322145) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307900154029) (lf 135250937036836) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 113811198713999) (lf 7379409277394614468624) (lf 113811198713999) (lf 113811198713999)) (node (lf 2007221) (lf 9371909859828724056118) (lf 2007221) (lf 2007221)) (node (lf 12544308438262711230546) (lf 1099005860212703265) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 136905641238745) (lf 135251339690026) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10671595659) (lf 6862945483724127797272) (lf 10671595659) (lf 10671595659)) (node (lf 4228309023) (lf 9372062999808240975958) (lf 4228309023) (lf 4228309023)) (node (lf 16846135515) (lf 1062926485121318924) (lf 16846135515) (lf 16846135515)) (lf 3383707)) (node (node (lf 100617059377319) (lf 7379454321087469649950) (lf 100617059377319) (lf 100617059377319)) (node (lf 963883583378350274) (lf 1157559254048997388) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 2105565) (lf 747687700647411734) (lf 2105565) (lf 2105565)) (lf 3342661))) (node (node (node (lf 1663115) (lf 900827138327379996) (lf 1663115) (lf 1663115)) (node (lf 34637770743823) (lf 9298140892434703007788) (lf 34637770743823) (lf 34637770743823)) (node (lf 52232104534087) (lf 891820489163980868) (lf 52232104534087) (lf 52232104534087)) (node (lf 111225898279994892218925104) (lf 9076680881059448520742) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 82209907429036952849072140) (lf 7379481334988652527632) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8120639513) (lf 9372062984415078187066) (lf 8120639513) (lf 8120639513)) (node (lf 48934106587159) (lf 1126034055449444385) (lf 48934106587159) (lf 48934106587159)) (node (lf 140204578660539) (lf 8560199086184591867974) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1279055281669775372) (lf 7379535382582227583000) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 466993) (lf 141303619682337) (lf 466993) (lf 466993)) (node (lf 8389369933) (lf 9076545758776975998988) (lf 8389369933) (lf 8389369933)) (lf 3522833)) (node (node (lf 97318121824421) (lf 7822257243650597011486) (lf 97318121824421) (lf 97318121824421)) (node (lf 128106595147973) (lf 1157552657113350158) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443613413) (lf 1107978974740693014) (lf 16443613413) (lf 16443613413)) (lf 3359055)))) (node (node (node (node (lf 1613957) (lf 3342701) (lf 1613957) (lf 1613957)) (node (lf 1342104577880981547) (lf 8855220874082240544808) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1486237360290627659) (lf 141303619682326) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 66528037642281) (lf 16778215446) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 112710479126669) (lf 1144052856904466556) (lf 112710479126669) (lf 112710479126669)) (node (lf 7583703057) (lf 9150548926545760272430) (lf 7583703057) (lf 7583703057)) (node (lf 7583965261) (lf 13288874054) (lf 7583965261) (lf 7583965261)) (node (lf 1117027413064843444) (lf 137450094542886) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 12147957893) (lf 5829873772398985314328) (lf 12147957893) (lf 12147957893)) (node (lf 16845873339) (lf 8855419052257054507084) (lf 16845873339) (lf 16845873339)) (node (lf 1108007568553951430) (lf 7305676339897124077576) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445872510601273245884) (lf 8707908148962381332554) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 270361) (lf 7600770212876601507868) (lf 270361) (lf 270361)) (node (lf 1614019) (lf 945844441561317384) (lf 1614019) (lf 1614019)) (node (lf 8523604047) (lf 8707809035685718540300) (lf 8523604047) (lf 8523604047)) (lf 3457321))) (node (node (node (lf 84122371432583) (lf 3424633) (lf 84122371432583) (lf 84122371432583)) (node (lf 59926403964941) (lf 9150666016837537234984) (lf 59926403964941) (lf 59926403964941)) (node (lf 42336231399437) (lf 17248321572) (lf 42336231399437) (lf 42336231399437)) (node (lf 15772246187) (lf 8707755005684329529380) (lf 15772246187) (lf 15772246187))) (node (node (lf 43433863667727) (lf 6420169578360718196752) (lf 43433863667727) (lf 43433863667727)) (node (lf 1482805) (lf 9371927873127721943092) (lf 1482805) (lf 1482805)) (node (lf 6107603027) (lf 1062964971585765458) (lf 6107603027) (lf 6107603027)) (node (lf 2039929) (lf 9002920928561263624234) (lf 2039929) (lf 2039929))) (node (node (lf 30238650343447) (lf 6862900447727854010392) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685107381) (lf 9372026966613175435342) (lf 12685107381) (lf 12685107381)) (node (lf 14564270233) (lf 8707908112678497615880) (lf 14564270233) (lf 14564270233)) (node (lf 2105593) (lf 135255500439656) (lf 2105593) (lf 2105593))) (node (node (lf 99517145063557) (lf 7600896313666168111132) (lf 99517145063557) (lf 99517145063557)) (node (lf 7822338331541218279556) (lf 882782497342234636) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 761889) (lf 91268994875406) (lf 761889) (lf 761889)) (lf 3506491))) (node (node (node (lf 7379454313395251101828) (lf 3383707) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 103915460010125) (lf 9371846803936382615596) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724033677) (lf 1157533967294447658) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307497500845) (lf 7748398214159633039398) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 113810124955783) (lf 8855148803294062952464) (lf 113810124955783) (lf 113810124955783)) (node (lf 65424633159703) (lf 8043699252721969889338) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510330785989) (lf 15838576673) (lf 121510330785989) (lf 121510330785989)) (node (lf 9445854496202495295672) (lf 7748524331441874059332) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14698127499) (lf 7527046284777389129752) (lf 14698127499) (lf 14698127499)) (node (lf 12819325103) (lf 9372026973210245202010) (lf 12819325103) (lf 12819325103)) (node (lf 14967070923) (lf 7231862344203410636812) (lf 14967070923) (lf 14967070923)) (lf 3178765)) (node (node (lf 819750800968704134) (lf 7822194193255813709854) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 963883583311200390) (lf 738678859104550926) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1777825) (lf 891803990382395414) (lf 1777825) (lf 1777825)) (lf 3424585))) (node (node (node (lf 42333143965709) (lf 1135014318951071772) (lf 42333143965709) (lf 42333143965709)) (node (lf 97318524477583) (lf 9372026947921477763116) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858300615) (lf 1044942876494856260) (lf 114912858300615) (lf 114912858300615)) (node (lf 2007157) (lf 8707755006783841157158) (lf 2007157) (lf 2007157))) (node (node (lf 97316511015053) (lf 7896026197850478526480) (lf 97316511015053) (lf 97316511015053)) (node (lf 16711622839) (lf 8855365006862502707272) (lf 16711622839) (lf 16711622839)) (node (lf 65426781003799) (lf 7305541231908302716936) (lf 65426781003799) (lf 65426781003799)) (node (lf 9372081034554964132026) (lf 9224281872839343685702) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10478164998020239958028) (lf 9371846792941266337816) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1564861) (lf 1157503178686709768) (lf 1564861) (lf 1564861)) (node (lf 14832853197) (lf 93467883945996) (lf 14832853197) (lf 14832853197)) (lf 3473689)) (node (node (lf 97318121824393) (lf 7600977379558972555294) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107668906183) (lf 10805690382) (lf 128107668906183) (lf 128107668906183)) (node (lf 16443547813) (lf 909835981346619414) (lf 16443547813) (lf 16443547813)) (lf 3424597))))))
set_option maxRecDepth 524288 in
private def p32090 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a0c2f3869b19d931ce31b86390bce1d0439f873d0bc2175c1cc838f04ce19b42348c7309e21a62639c639208231ca4f8c5e70e7e1cf44f88699208233b24f8c0170e76048c09489f112e9410631c85e70e761cfc56d873d15ba17841cd8399072a1a043418ad31566048c094812b12ea26ec0cf82f70a5a15ec19e817b0f0a1d343bd814f006227c482081150432240c0198a2693e31cec39f8adb0a5a0bdc0cf873d15ba26ec2bd833d02f61e143a6877b029e00c4407874115b2223c39885e107360e64034800d2086195c56580ad093e044c2e380d1019a2b442d089f0a08700c431c85e70e821cf439d85e10bba0e641ca866d2086118c827c41904322b2401c8a26a09b0b4c0e7504b8af605fa824c5c710261d444148672a08f0cf4388885b0ea61e2c0be5043a08201ec308873b0e7e2b6c39e8add0e821cc4529866d067618ac314904319da1a6434d8123025225d44dd819f05ee14b42bd90458d9e05fc7dd883ca0871cec39f8adb0e7a2b7444785e10bba0e6c1cc86810d062b4c559812900d23ff40068057022600ac80550418e761cfc56d873d15ba1d042f085d707320e3c13386650cda18dc3148469076a1a64569868118e531ae6358bcd047630e281fc7410e7a17842eb85fb00421994336863708d140ee19482b698e731cc5eb873b07320e3c81d8c40a07b01d4006503b84ce08ec5295039865a0af281bc5ff149d40d60378172a067045c60b5031865a05aa814c06900193db621f8f6c964b17842ee801b001e1062477c43f047603bc4774a9387320e1c016802b050d1fbe5498b250e821cf46378cb119c6198c33685eb047208843d287ab0e861d243c887cf0fde40a4643801f078a139c817ccc5205b045c60d502b80de0032814c7410e7a19b411c873f205233b434d82bf149e06dc61f50298e821cf4331863519ea19b411c873f0e7640a461f826317a610fc21183b30dc61a0459750298e821cfc0d981b703d21a1c31583b10c363352592c7410e7a179c6378ce30bf217bc2fb85fb0cd2321c66a8ced187e08e411087a50e861e443e781b3036e1a1c30d83b095271d0439e8ce30c722b7c3348a930bf217dc2fd823904ae150c6438ced187e2f4c658843f164a1d0c3f38422a04f0cac37d4b258f221f3c0db868707652b7e3a0873d0c72198a549c7410e7a1cec2f386f91962338c67a86690bf2095c6438bd3087e2a4c5928a990dce089c5714a938dca1b8c56f82271525409615481b9041d408e39b85230b22171a1efc3a107bd402e257900a94bb29740bf50218b9e125280fc15d001940762f983c4a03701a405750198b8e3efc42e880ca02f1ed41625015834a0d0c1ae839ca02717d40e65011817a02ec49d500f854209b2805c3b50821400e1cf84a90b4a402c80185e5084e14dc1e2500d876a1614234500b8afa15fc1e25009884e123a4a2c945017225aa801c4a920061792545c077092527e64fc80bd017627924fcc9f901722a2a803c39f078540160dc8218a0070fd4247500187420f440064fff8c8217b27fec06901553fee3a7883e94bb171c3c28855101d296e2b68ffa89f3296c52e873709f13fee2c88521097a171c26a880f1ff321543fe485d90be21727fbc217005a105a7fac5d308313fce2f983c29fe318d43354325864a3fbe17382bc8c4f189c36f4fc1929e1a0c4a647b19f821ec27f6c2a9068e06e41334feb834e3f2c2ee839c9fd305fc16287871fcf21043db4fe58c7a17b27f1c5ef0bd93f861a382a907393f7e2fd860108cd3f7631a85ec9fb7162c38f4fd98346069c49b4fd785fa04b27eac02d00190b6616c81f903993ede1cf8fb69fa714ec7e54fd185a604b27b4c4211ed2088a7e7c2e707393f360d3853f02a93f2e0d381548ecf1d9c42487e89f7b0cf47de476990761da27e4c3a30c7e10e227cc4f909ee171a7e3c63d1f853f1642f87ba9f870cac11b43d787420f5a7e0c82b0f111c96399859f0e493efe39987249f7b1cd42bd837d02fe1f1c7ddc8550f093ee61be882910561f227dbc4e709913ed642a8824909720ec4254fb3873e0fdc1eb4fb18bfe17b27d7c7a51033211c40c4fad9ed2108a54bc2dd039d293639e8a4d152d3eae1cc83870c7e0a223d4c399071e008400d82708e8f1d1c3d44fa984e608927d3c27504491eb60338f7e8e971d2c3d64fa58f5a0ebc7d1c74b0fad3e86006801304cd3e7e2128f9d9ed208927cdc8490ecd3e6600e800c8fd720ec3f54f978c1233527cac74b0f313e063a0873d1f013e4e11e8f91836e3e3e7bd87a49f1b133c1d94f858e821cf47c24f8b825600327c4c61d19a93e1e0408bcc9f0b094c3324f8387ee18a27c0c4550cc53dfe00d800c9efb139434c4f7b908e1e427bcc8470ebd3dde39f873d09d21a627bac04302253dce03380e49ee31abc5574f6f8d5a2d02527c73f0e7a0b5434d4a4d8e821cf45278a4c9edb108c7b5cf5d075d3da63d58f6790161fba7b2c0671ec700ac0064f61887a3d7e21183b31ebb1f9c7adc8470f9d2aa639f873b0a221ad2527c7410e7a19243258aa8949b293c3228a4c9eb3003c2f58f5780ce3d56011800c9ea708f461f4f5180ce00327a7c43d07651f6e42487da8f531ea41114f4d90761ea27a5c5170d693d263068cf09e8f0bac35b4f4589460a7431086749e870e641ca81d70421) (ReplayFast.packedGroup 6 0x17842ee85d7072a0edc565846708e201b403d86a3075a33943238a530142029c0548903137641dc17a82f7144e25d400680451f951a8e2eb85e104561cec39e8add0e822b640a68ac9076e2b2c238807b08ce01b439f8adb0c3a223c1cc839519a2191c52980a1014e02a448189bb20ee0bd417b82f3144e25d455981b90432011400643b78c8a0ea464141d58e7e1cf42fe8698829b1cec3a08ad90e7a2b740a68acb0c8a08ac671414d829a00c4115873b111e17842ee85d707360e641ca838f070e075451383b7076a402c233847100da005c006802b02263fac481803312e90ede39d874115b20754513814d00621cf456e85dd072a0edc3238a5320ca240c0199078876f1cf439d8add0e7e2b6c56986810e822b640ea8a270c3e08ac6688ce5075b17c41d641d5829a00c4115873f0e7a17842ee8399072a2b5c64d8ce503aa184420c8219076a0edc16e86a283ab2b5c1158c9b19ca17842eb8cd10c4a0eb41da81d508e10eb639f873d0d3107561158ad703d210ec0a6803107c217842ee85d7099a0ed48058c8308ce0eb403687cf0fa21d0c3a2879b0eb2075439d888f15a3005c00641d5829a0f84115873b005600b41e8803b17f6313c56880bd03a9326e0a6803104561cec39f8adb0e7a2b7444785e10bba175c1cd8399072a1a043418ad315660ed4805812908ce11c400b806d001a00ac0168113204a02aa56bc14d006208ac39d873f15b61d0456c873d15ba223c2f085dd0bae0e54323904f14a641944818c9b08ce11c420c841100da01ec05380a90c2226ec56b90450d062acc7ea902495af1cec39f8adb111e148c56b83d30019411639e873b15ba0cf42bd81a10e7e2b6c3989044a0ef1cf439d8add067a15ec0d0873f15b61cc434085272089326e39d873d15ba413c39f8adb0e620e9c1da8ad30d02149c2b98c9b0c221b3c41e874d0ffa136264dc73d0e762b741da8ad30e7e2b6c34083b70e822b640a680310c8e294c1cc8395043206e43518cec829b08ac39d873f15b61d0456c873d15ba17842ee8399072a0534308861f144e326c5d384190432191c322860114a62b2c0dc83b515661a8c3418bac99371cec3a08ad90e7e2b6c0a6861f144e1cf456e873120ee0164024805700a225d4481819f094a326c565864520f601ec83ec0fb0eea1d4c4168672a0f71cec3a08ad90e7a2b74322822b111e0e641c78bcd0102294c81e826c99371cec3a08ad90e7e2b6c0a6861f144e015c481805912ea014402490770456223c2f085d7193611b4828c0770019326e39d874115b212940cf888f00f603ec3b7874d0f0a05f44dd89f1812600320bec73d0e76414456e414d84561cec3a08ad90e7a2b742f085d7029a191c3228a531596413c64d89f108e201ec05080a9120626ec0d0829f0af60cf4361876f0e9a1e140be504f8e761cfc56d85dd072a0bdc82790799f9625d2833c0950019326e39d873f15b62b4c39e8add0d02326c5d28bad0be21a6264dc73b0e7e2b6c56985270e7a2b7434087310d9e210c3a8879f107e1d3c3b8874115b205343228acb0c8e294c11585e10bae0e641c790770d8611c413883b7081606ac66c81f50d4606e451346c380f6028448181a10d850536115873b0e7e2b6c3a08ad90e7a2b743988ba719a21004205907720f2209c3a7883f209e053456986810a4e1b3a0a6c73b0e7e2b6c1158ba7209e3344200840b0e822b6483b9079104e1d3c3ce8c9b029a14b44ba8059144e183c0f947d987623d6c3ec504f85ea0bdc513805912e905361158ba719a21004205873b0e822b6483b9079104e1d3c41f877d16e61cfc56d873d15ba1cc436786cd0d06413c559814d20cd41e6115873b0e822b6439885e10bae173c33b849f093a12945658ad1120611c407e8494a0ef0a7414f8a2700ae240a83ac5dd072a3f2a827c6a504561cec2ee85cf19a2100464d851d0a062b5a4f8c22b0e761d0456c873d15ba0ed45658645174e102c66846c3894a03ea115c73b0e7e2b6c39e8add045627c42f785f70d6e2dc466d8cd90d8a1a0434186c315a62acc0948123137625d42bd833d209e41c60a790710ef5413e39d873d15ba1cfc56d89f10bde08ac2fb8cd90d022b4c3418ab30bf2177409189750bf617841cc83950062413a839c29f0ced41c63a6878502f541be14f84a50ced41b619b8710a0d70cf42bd86cf0e2220f4834c85510a5419e0918974a0cb17841cd8399014204527fcc4d71ff220f2831d05d076541863a18791036d417e1d5905d8fae416e7ca81b6a0b31e5c7d1c80b0fa91e6661b8c8103621e647d183b2a0af1a0c67649f18e76223c4f885ec84571cec3a08ad90e7e2b6c30e8ac90c3e289c30889f1111e17842ee8399072a0e1c15e82b9045617e42fd8419042200c402b804900a201640f38903001a25d40d0829f094a08bc17b852d029e1df43a7877101f202dc146422b8e821cf41cc83950cca198c0dc821900920144006822b012a3fb282ac7b71082215a829c04900a20032828c57b20870cf40be504199ba32a42a48cbc98e718dc2f387410e7e1cf42f0862b0c5206e4806866c93e3179c321873b0e7e2b6c39e8add0e6227c40d5801d18e62acc0e78683066e0bcc32b82c515961edc2bb874f10ae1c42639c2d313e1293e2f38a4e93e31cec39f8adb0e7a2b7463989f11566)) (q (ReplayFast.packedGroup 6 0x2b66016821695af1d1439d87411656071439e8b3114d2191c67285ff05ba00740e747458e761cfc597874116562b2430e8afd0c3e28d4569890f038a1cf459886830d022ae458e81b9037e29a43a2812913912b4e2f0839b0732015c08a4ac98e762b241698ab8959717d43a0873f03fa18aa564c73f0e7a0afc56485f50d361cfc39d8b2f0e7a415c5984ac9871e07141cc873b0e822cac39e8b3119a2191c534826d206e33643838cdd151318f4319c73d0e76409a0e2c7410e7a0e641c786690c6607142fb8adf206e099a0e2cac9057e18cc39e87410cd208e439d873f165e2cc459585e10bba175c1cc838f15121a0458e81c504ce2b7c2f785f909e62b2c360861d15fa103c5548c8d20be310a565cc3720c632020e2c73b0e7e2cbc39e8b310d022c7456486330e8219a459581b9038a28d4331861f18e63352544cac90c661cf43a086690e761cfc5978b2b151206e40e28a350c3e18ac66c4ac98e7a1cec39f8b2f16622ae44dd9056956700a40064a898e7a1d04334823907320e3c1338c4115be17bc2fc8cd91916187430f8a53875e289e82c81b293771cfc39e89758bee1a6a319c07b0e7a1d0433486330062223c321873b16561cc44ba89c9013a243c0d0829f094a41f2447c73f0e762cbc39e8b310d061a0455c8b1d0252048c4e48983033a15ec19e817f0a5a0bdc0a787cf8f0a21543bd46338e7e1cec597873d16621d0459586330d062ae43e7888f0c3e28d2319c73d0e8219a4131873f0e762cbc5958399072a26ec10c8a350c3e33642fb869b00d218ca4ddc73d0e8219a412b807b0c861cec59587310bc2173c1cc83870c2217bc331863712ea272404e890f03420a7c2528677105a1d4c3ba80f7016e0a342498a99017a2c5a4bac73b0e7a2cc4398819d0af6411a319c73d0e8219a4321873f0e762cbc5988b2b0e620bd414e861f0c6602744e4857b067a41ac38885c110b219dc481c751105118ce39f873b165e1d04595861f053a0bd431986430e62243c05684a50cee209c3a7883f0d9e149c0948b1c911f1cf43a0866900f618cc321873b112a1cfc5978b3116561cc42f0839b07321a0458e8129024627244c1819d0af60cf40bf852d05ee1e143a6877b104a053c3e78a35053a00cc33b890f093a02340898b1701a200323e7c73b0e7a2cc439f8b2f0d022c741ca87410cd204a431988950bc20e6c1cc902500d20034056866d8052044a319c73d0e8219a400b86328cd319b42f386688c670074321873f0e762cbc39e8b310e822cac2f085dd07320e3c1338adf0bde17dc2fc863315721a0c66c861d0c3e2bf451a8051083118ce39f873b165e1cf4598874116561cc42f085dd023e04ac008812513062c7420c89c90a5a0bdc340863315f91e661cc838f04e201ac134474582ea08e4323807d016a2f32361c7410e7e18ac02c86288d472e6c5c983e7174918ce30e906a876f098c332422b8fbe2104413417d87320e54108821700263d520a6c7410e7e1cf439d873115ba2b6456d814d1592128c295861d0e8a25d40cf82f70c66294c14c86470cee209c3a7877d029e05f403d873b0e8a25d40a68ac90bc20e6c1cc8031006a0454481417d8e761d0456c814d1592128c39f8adb0c3a1cf456e863314a6191c39882990cee20943a687850d4608ac672868315661d144ba819f076e04a40be89ba8c671cec3a28975076e1d0456c873f15b60534564861d04561cf456e888f0bc20e6c1cc8395071e1e643418ab30d862b2c3228cd10c6609a4138812b025201ac3e7800d015a00c401c8113144e00a481246338e821cfc0e281b90c651f3e115873b0e822b6439e8add0c8a2e9c39f8adb029a2b2430e8cd10e8a25d417b852b09461cc41cc83870f9e19dc14b829d053e2a245138903040e03f414747cf833e209c3a7877d029d1b0e39d874512ea067c3a08ad90f9e2b4c03d80a9014226ec481829f0d861dbc3a6878502f92b4e3e7873b0e7e2b6c39e8add0f321a0c559874512ea0bdc3a08ad9029a2b2430e852b094608ac2f085d707320e3c2388271074e06ac0dc83f1144e1f9414e81f50eab1d543d147998e761cfc56d874512ea0bdc351874115b20534564861d0a56128c115873d15ba1cc42f085d719ca1b3c322884315961d443f087cf07e21e641d384708f9f1cec3a28975029a2b24018803520ca240a3a2c3b70e761d0456c873f15b60534564861d0a5608ac39e8add0e620e641c78ad30f9e048c08e8ab313760cdc17986cf0e8a20f4138874d0356405a3e7c3b70e761cfc56d873d0f9e2b72569c6a3076e1cec3a08ad90e7e2b6c115873d15ba294c3238ce50f9f1a0c0918ab28f3708340e546a38d4617c439f8741029a18a23ccc07b0e761d0456c873f15b60534564861d0a56128c39882f70d9e20fc3a78745033e1dc44dd809d12060a7c07d474580f61cec3a08ad90e7e2b6c0a68ac90c3a14ac39e8add0e6241ac82286451206028456546a38cfe0edc266873b0e822b6439f8adb029a2b2430e852b04561cf456e85e10bae3344323864514a62b2c351847100f6028405489031376411417a82f3144e2acc0dc87988d4713c41dbc73b0e822b6439f8adb029a2b2430e873d15ba223c5698681076e007c1e18ff30bfa33621dbc73d0e762b7439f8adb15a61a043a08ad9029a2b2430e822b111e) (ReplayFast.packedGroup 6 0x1cec5718cd116d22c3c60bc62314852e9e2ff81cc912b0e841cc8395071e225410c82dd003a17fc0e7800d025a024403a826c912b17842ee84190e7e1cf439d89c915c619145b68b13131e292430e889496e70e843a0873d0bc2173c1cc838f0cd217dc4dd866315be18dc16e826707b6005c7a8849295c717842ee84190e7e1cec6688c83174e0fb47fb8b10949f0cdc39d85e10bba0e641ca81d515c62dcc60b8cdd08323fa47d88a4f005a085c4e4864519a2320c5d38c4f03de0fb45194a4f95c63ec47f48cdd03aa2dcc60b833707320e545279017204f0b7410c4fb18bee2c72527c00903aa2dcc66e8ae31fd2305c19b8399072a26ec80b8219149e3ec280bc5e10bba106439d89c9140e19145348cd11fef187c5194fe98e7e1cf408e811b0d3925fe2f085dd08321d0439f873b13162634534897e9f6b00dc5d24cdd875a2b8a60bc73d0e7617842ee839b07320e5460b802b02263f2c48e898f075a326e39e873b0e7e2db43a08b6b0bc2177420c8b130c3a00d45d24c178e7a1cec39f8b6d0e822dac2f085dd08220eb45348b1296e700940138b2f8e7e1cf439d85dd0b9e0e541c382d705721a7417684e91e952cae39f873d0e762db43568b58963b1cfc39e869b02521a6258bc64915052bf639e873b0e822dac2f0839b07320e3c08a8271123a2a0c040864917992b8e0008ae305ae04d2571c0010e7e1cec2ee85cf072a0e1c27482d7025a2a6483a80270a2e1ad455cc2ed05711f1e3a0873b0f8d2a661cc8395071e0e1c0128fea94d318743518c81146b0fa464c4a078e821cfc2ee85e1082218c439d8b11131a291c01c86a293931d0439f86310e762da44c58a43161e188c44ac03917491f1e322864b14fd0eb62f8873f0e7a0eb4094869a8f5f1d0439f85e10bba104431441d589e20752385c32905790cde188818115720cdc0e2873b0e822cac39e8b310e16191c5348799112a0034188807b0f5e1cfc59787310bc20e6c1cc89c9015a06742bd833d02fe1e14336874d146a18c43e3829d0086044c06780cd1532281c1ac82f506f92b6e19482ba8cdb17841cd8399072a0104336820e9307102c1e0490f8766223e82c81b48e170c443858ab90e76225481447c98e821cfc103862a8e17223c3e480290e151f260e28ba7066e30e439d8399072a2bf2385c7af0c221d0439d8b2b0bc20e641cd8113121e0a7c39884a50cee20a43a888130f92209c3a7883f038a2fec5b9873f165e1cf459885cf072a0e3c1c38c171fd6065c4c18a070a5a0bdc0c8818f0d9e171c385837c911f0c4403d87af038a1cfc39e8031111e33942f887bb85ae1a6a188cab90f5e184419b81c50e76225439e8b310e822cac39885cf07360e641c7838704e229a414c8647067631ac5b9821b15b6243c2528677104620b403a800d0eae1d4c3dd8775162e00c401180f9182e065c1948a0715c6063c1884b1795720cdc0e287410e762cac39e8b31071e0e641388a690c8e31ac56d890f00ea22540068bcd18720e545d380ef17f600a457ec20f189e07ac51a4adb866e07143a0873b16561cf4598838f073209c4534864718d62ae444a85e1073604540888ad780e23d5255cc337038a1cec39e8b310e822cac1cc838f1572005c1388a690c8e00445d34ab9802e00c41ca8399066e1cec55c8a35041e000c00081c50e7a2cc43a08b2b0bc20e6c1c78271022a29a4487864718d62f3403e80ef13922fec141823102b2038255cc031066e071439d873d16621d0459585e107360e641c7801704e20454534890f0c8e30e45e681ad00fa2ae409289c88f5f0cdc0e287af0f321cec44a838f073209c400b800d04d2173c1cd838703020ca4056816b019a065a564c03317491ebe19b81c50e76225439f8b2f0e7a2cc43a08b2b07320e54534864719a2187430f8afd146a2b6c10c805700a2406c81e8c6a8e8b0a2414680291ea10cde169873f0e762cbc3a08b2b066e28d430f874500321cf45988ab9039a1a0c2ff85f519b10cde3a2807b03561cec39f8b2f0e7a2cc43a08b2b0e622b2457e852b094618743d78a6903722ae4341833705e61b3c56b883c8f5f0a64323833b048e19dc7da87ae95931d1403d81ab0e761cf4598874116562c5c0188057121e068414f84a501f61dbc3a687af15922ae40dc8a690c8e0cec1234ac98e762c5c02c89830e7e2cbc39e8b310d062b2258bc74500321cec39f8b2f0e7a2cc458b86830d022ae458e81b9025232362f0839b073202d4059806702252c5e3a2801900f606ac39f873b165e1cf459885e107360e6458b890f0226019c64689c9016615ec19e81b915720bcc0ce8fe8991b1d1400c81c50e761cf4598874116560274534864719ca2a5e2ff8a96962f1d1400c80ed162e06e480d4b178e7606843a2807b03561cfc597873d16622ae419b82f3058a1edc3a787870302412c4e44ac98e7e1cec59782f30e7a2cc419b8745003206ac296806915922b5e3a6901695931cfc39d8b2f05e62254398883d0d9e184456d800c8e8b06ac39f873b165e1d045958ac90c3a187c57e8a3515a6243c3a281a115ae06ec0dc81bd15721cfc39d8b2f05e61cf459883370e822cac30f8a350c3a2bf444a82c50f6a1d343bd8b17006201644c18c738a5a053a58bc6110bc2177420c83c509e233b256dc5e10bba0e641ca80491fed))) (q (q (ReplayFast.packedGroup 6 0x187460b44f98e821cec7fb8b0e88eb0e641ca900486ab187c56440f58002036434080cb012213343a0873f0e7617842ee85d707360e641ca838f070e02dc011802908223fac097813301ea11a408a863706aa40944e4863114d22424519861f174a00cc4bf43558bba178420887410e7a1cec1cc83950666199410b85f70bf627245d68c55188229a40f58a3281eb0e641c3838f072a3fac2ee85e108221cec03d80a9013e0ccc4bf8217139229a448484a501e90cce3a0873f02fb17bc31440f58342149c34087410e760bdc0be80f501ee00d414f8b0e82fb06842b9873f0e6217742e7876f0ee21dcc3a6874f0ea21ff4429877d1026135c388814f029612ec19d80350a2e13e206cc0cb012215cc266873f0e760ccc23a898d0a521d0c000812f0266060436180070e7e1cec44e87310bc2175c1cd839908d218dc0be8a07022210e45a0891b02b605845098af70b4202ec1aa85c7032603644064a078bc240820bec0070e7e1cec44e87410e7a0e540118029140e05f481285ef0cc91b0e39d873f0e822da42f0839b0732127425286c31682246c22e80d102211d0e0488a5b00221d0c39d873f113a17842eb905108d1296e39d873f131a17842ee839b073210445888743022a246c01a86a313e317bc3d747438e7e1cec44e8091002e27c4387c4cd025d11d639f873b113a032c04885e10bae11d438786871586047c3a1800d00ee11a404a808f1ff927463a887728e870e641ca838f070e3fac39d873f0ebe284c00385e10b9e008c3a18b41091e109c0b6475f8bba173c1cd8395070e3f2c01181968e871cec39f874116d200fc0118047008a246c5888a470c6202ec3108bf68e1f1cfc39d8091019611d44e8833d066615cc398871110b61d4c3c5817a8a4317dc34c44758e7e1cec44e85e10bae04647f4811b15861a1c23a800d0126135603b846888eb328c64585e10bba11d4023841088eb1d0439f873b16220fa41f38bad19b2011431843338e7e1cec0ce819f13a226347f4811b16ee1a1c56140cb8122133439f873b0bc20e6c1cc839f003e17e423183c308ea032c0cf81a1131a246c02a811481971cfc39d8475003e0e7c26685f90786024422a85730bc217742e78395019616e4290852916ae263428b8fcb008e0154264800d12361c3c0af816900de284c4e88af7091e0d5419e817b16821e0c05d87570f1e064a06cc85f0f1d032e39f873b08ea1d045b4809108aa007c1d3839f0ae61cc42f085cf0666135406c80cb0b8d0366048839f003e115423a84cd0bf20f0c39f873b0bc2173c06c8b630e1e284c2d0848d16811c3e2ee839502ca056c006812f008e3f2a06cc73f0e7617842e785930b2e2d04509848f01be036400640cb893a12943618b411236123c065800c89ab15cc39f873b0e6217742eb85cf101e1d343fe885309aa1c3c25d86e10ad62d8c25e851716ad0cce39f873b0ae61cc42ee85cf067a0ccc4e88af702c2056480f8b631426165c36185c714b6203c5ab874d0ffa135425d85168d871cec39f874116d217842e7849d094a2d0448d80d1091d11d626685f90122118c22a83a7087615cc39f873d0e621a0429384d90ffa1ffc3a6874f101e215c3888375067a0cec34c8731194632d45eb847508421f9c3a1875f011111d623a84770b8d02462668091073e2b8a048cb0b0e7a1d0433481af066e1cec2f085dd0b9e0e641ca838f012217a42fd85ef081e1b0c3408ca3191633641d4861f1466084410c802500222c5c133800d00da019c65a8c03091e11e45814b178e7a1d04334825717ae10fc65a87cf80f20032361c5e10bba103c39f873b0f9e2c4430a8c80812306bc39e87410cd20cdc266873f0e76198c56f85eb19da1a043438ac301221f3c64340918e821cfc2f085dd0c5618a47f68411001e1b0c024812f01220032585c1af0e821cfc39d8b690d0233b2571c5f91431289636686a50a39286600f83c49377007c80e47cf8e7e1cec2f085dd074e0ea42078b10866b0a6419d871110a61d34412867283ab053c3e7817e835f06bc2f487ba835f0cd40ea81af0022293c19b903705ae0ae43dd89bb19ba0bac2f8879919ce1814668433583aa06bc0088a4f0cfe0cdc39f873d0e761cc41cc8395206e0b5c3dd89bb19ba17c43cc821119a2313c61c81ed148e29245128a190aee0cd417987110f8f415416141af866e1d0439f873d0e7617842ee85d70b9e0e641ca81af0822225458b8a35161e2c443e385f71376198c31a863705ba08647bb8a330ad6187c8208b0a8f8f17742f084110f8e225439f873d07320e54571821905ba17fc34d4a358d460fb451a4b17835e22542ee85e108220cdc3a0873f0e760e641ca8b9318f232041f58b0f16221f1c30f8c831466409c4dd48958be21eba3e3c7410e7a1cec5898645161d06be39f873d112a17c434d8337149e22542f887410e7e18ac31483e116e60e840d78c830f320b74822801719b91e663a0873d0e761f1c58b8b6a835f0e640f485f1149e0cdc39f873d0e7617841cd869b0d322c7415f82dd099a04ac0068799191a04548228c39179a06bc0418081119941161cc838f04e21f1c57e47bb8e7e1cf43dd5017802e3ec6036800c96e70b5c4dd41af835e41641d84895949e0cdc2f085dd08322dcc83a889499bb1e640064ae38bc2177420c87410e7e) (ReplayFast.packedGroup 6 0x15dc5aa8141029619b43bd867f0e9a0d6426a45778e761d042e783870736065c508873f16d20a6c4c582f70a5a1cc42ee87430a2e147425d86a50aee19fc27486cb1ff22d2a3a4c753100115de2e7873b0e820a6c4c583870736065c50887430d8e117400385e10aee40843a44599829e05f43bd86830b311d2639e873b0e822dac44d8399070e2cfc21c8fc90c760a3455580bf18062fec3838c088e871d0439d85e107360e641ea802707a62cfc0898b0f123200d405d8b7e8d8f1cec3a085cf070e0e6c0cb8a11000e0a6c4c5889b0e7e0e641ca8a4f0cda05045aa86c7086610d42bb85e7004e00b41e989c90c52085a363c5e10d47173c1ea84948cdb1cec39f874116d20a6c4c582f70a5a067c03d873d16d6307c0a586810d061dec5a5859995821d3409487852086273a2bbc5cf0bba159428b45238e761d042e783870736065c50885e10bba165c2d0859d16be2cfc5aa83d50a2e159424745218e7a1cec3a08b6b0e7e2da434086831696048c560429b87320e541c783871fd6003c03d87410e761cf45b5889b0e7e2da4034800d008a011c3af803f0046290c31884f91422246417a8b71182a2fdc14d818f1f7a13560c089ce88ef3f2c4c5444b8bc2175c26a43598e6217842eb878510a6410c388807b0c8611c2123cca3183e1d0439d85dd0b9e332428b81c589fa2d520bec2f70d9603660a78845102a1e02067c7410e7e17842ee80d9082205f42ee85e101b210445b980910e821cfc39d839b0732032c4498b0f16222c240e28b7119b21a0c55a8129024604ac4e2897f05ee091c519829d06aa242408a811300f6019c7de800d019a033c4fe83591521091e06c80cb0bba1784208873b0e7e2c445b981c519b21a0c55a87410e7a0e641ca821908ea17ec1238664838b175c06c8b730bba1cec2f0841101961cfc58888930e821cf41cc839509f2086410b801d0bf6071412386630cca419423a826312122ad4234868317ae03bc60180731565091e39d80910bba178406c841116121cfc5888b730c6e091c82b8ab4848f06ac39d8741161e1cf42f085d7025206e44e2866914be06742bd833d08d20a6403d82470f62410a0e2c73f0e762c445d6868305a62ad206cc7410e7e1cec2f085dd07360e641ca839f003e17e406c84170782118c08a81c516d22c4448d8335148e085c2258bab0e7e1cec1f58035178626340778a9920562fb2225c39507321cfc39d874116d217842ee841716220e6c08a891b066a291c10b8ba5179603bc5fb802920550cd63108fb4838b17e400f839f0bc2177406c8417078211542e7848d16e603642f085dd082e17e400f839f07860e641cd83c108c604540e284550e821cec66a8335161e24240d0829f0e761d04587849d0e6233b46508cb10ce61a0c363847710522ad43a88129102627142bd85c6866b1d0439d861d12320cd4223c3eb17550cd63a0873b19462e6c34180351582048c4c541c58e821cec5818b3f122618745d28cd9006a1a0c4c28123157503662fc87410e7e18a42fc80910e821cfc39e873b0bc217742eb85cf01b22d3480584e7066e198c31a8637091a15ac5a08b63083a32c206cc61101221d0439d87310bc217741cd8399072a036419a81c508c6402c08a8b4b168a2454252829f0cee209c3a7883f0896148417b84468a431cc42ee85cf1449112e39d85dd072a14b4223cfcb130d0cd630885f9074e0e7c5b987410e7e1cf42f085d70b9e0e6c1cc843b0cd226ec3318adf09ce18d431b848d0c5615ac24c84470e9a20945ba8335022a3fb482b87410e761cc447e907315810cd62bb873b0e6217742e7807b08961fd43a8878910b203d48218517157a04a44e640d9812218442fc801f074e0e7c3a0873f0e7a17842ee85d70b9e0e6c1cc83352016139c19b86690cc62b7c2bb86350c6e1234315856b0932111c3a6880f104a036408a808d04c619b400640d98a461d0439d873101b216642e381a106f619dc48c40d99676244c0d080d8888f12642bb873b0e621fcc42980f50a42112c223807b083a3fb455d44998e821cec24f8499167d14863a0873b16be2afc24f8fed00f6112a19ac4f5073e1d0439e873b0e6217842eb85cf07360e645a58ae308aa118c08a89150342129414f8677104a20a43a687510f0a204c06c8b47098e15ac31a86fb02c2272c2bd833d02f503d6341906c81b315bc81140cb946a1a8c63c83eb1901024639f873d099a024406580d90d0203d419a85210bba178420887410e760e641ca8bad1916328c1f48b0f0e861d2451989f104311d263a0873f03d2187c3188cd88e871cec449801d0bf61d24006433581ea036434080cb012210ec266873b0bc217740088743081e14a466c8c8b194613e41f38893001a0cd462085fb0e930b4c2f085d7026a073c05484d4866b1cec3a08b0f03d200442b984cd0e620ebc3ea87490f2e06d40d982bf066a04cc252805312111d0e39f873d0bde1a642f78ca30f92183c62a40f581b21a0406584cd0e821cfc07a87430bde012631480490c551d0e2f085dd081e1d0c27c8b7319b11d0e012800107320e5402282110d870b4c09940f581ea036434080cb099a1cec2f085dd0b9e0e6c1cc8395070e104408983330a522eb466c8c0319160fb427c8909042e0764810819713f114a639f873d0a4113e63a0873b09f2)) (q (ReplayFast.packedGroup 6 0x11d40dc8fed0c4a04ae56f827081e71cec39f874116d20e641c3838f072a07147f5898b05ee14b42f0839b0536045448c812b0e7a2dac19e857b01e61a045a5900d161e00d424c40f381e6178414d812b0bae11a400f846d0c861cec39f874116d20e641c3838f072a07147f5898b05ee14b41cd8115123205d439e8b6b0e622eb48358bd7006a00cc308807d161e290c53f900d08ea04da079c5e1053604ac2eb846908da17e4321873b0e7e1d045b48399070e0e3c1ca87f5038a3fac4c582f70a5a0e6c08a89190e7a2dac19e857b033a1cc42ee85cf0cfe1dbc38888530e9a203c41e86cb0d4a14645aa84ff0a022f245d080f30b8d071639e873b0e822dac19e857b0e7e2da401882c316960c444c5852d03891486011902a89330674838431182561cf439d874116d60cf42bd819d05361cfc5b487310bc2175c1cc838f0a42048c560817b0f0e1e2c3a787530f6e216c41287110356190c138883e85871cec39f874116d2149c39e8b6b0d0204ac19e857b033a0a6c39885e10bae05ec3c3878b0e9e1d4c3ff885b09b21c441d38469066e06bc2228bd6838b067417b907082571cec39f874116d207145a585270e7a2dac340812b00ee0cf42bd819d02ea226c398801102f600340978785008a011c3a68a4309f220f417a86ce838b04ac3a0873b05862d7c2b280770fea1cf45b5833d0af6067414d87310bc217742eb81c509e619fc0d7817b08e21e2c321875310b61c420e2c7410e76226c2ee85cf07360e1c00a800d0046009c0cb851714222d540a0898b0a4213c4123412b8e821cec0e2812b1695071639d873f0e822da41cc8387071e0e547f5898b05ee14b42f0839b0536045448c873d16d60cf42bd819d0e621774340880d02f61d343c3877b107a1d3c0a786cf0ffe00d430884d9161e0e9c20c412b8e761d041cc8387071e0e543fa8feb131617841cd829b022a24641618b5f0aca01dc44d85dd0b9e04ac00681c5062200cc52185770a2e12645aa814114210c4639d87410bc20e641cd829b022a24642ee8b7d09aa01fc8058310838b1cec3a08399070e0e3c1ca8feb131617841cd829b022a24642ee85cf161e272401a85771742145c0e28b9a82571cec3a08399070e0e3c1ca87f51fd6262c2f0839b0536045448c82c316be15940958b0f006a045c5d0412b8e7e1cf42f085dd0bae0ee420c84f3025617c434d42c380ee1cf439d874116d60cf40ba889b0e7e2da439885dd0b9e0e6c1cc8395071e0e1c2a187570b72164c2cb8591167e28445aa819701be121c28e86a502e200343ea80111fd6262c29182f70c221b3435b883d056a1d3456087b50d060b0a3abc54300ee05d43ab817091fb099c33247578a8601dc0ba816d0652106c3fa873d0e761d045b5833d0af6067414d889b0bc2175c1cc838f02f61e0c3c587570ea6201c42d854b097623f41368a7f0932003400e801f08e2227224cc5cf070e0e6c0cb87410e7e1cec2ee875f005600a44c585170d6a1262484c01f001923f603b873d0e761d045b5833d0af6226c39f8b690e6217742eb86430c6e1c4421b867f0d0211542798b4a819f190c067489d871e0e6413387410e7a0cdc334879918d5224e30083c290b3190c2f085d707320e3c03a807704da20fe2368799066d20a6039800c904b1a0c17982c48feb1fd43a687850e761d0439e8b6b067a15ec409c19d02f5203639d87410bc20e641cd829b022a246442987fd0f0a1cf45b5833d0af6067439f8b690e62175c34085270e22190c82184d900fe0e9c23883108feb1cec3a0819d0e7e2da43bd87f5131614b417b814a8feb1cec3a087f51582148416b8c1e90032d54356814c8feb1cf439d874116d61cfc5b48683057e0a6c2f085d7183e1a740d784f116e611c214dc73b0e82005c14d889b20511f5639f873b1e8d1e7e3bf882b0f3d07560cf81d48f631cf439d874116d615ec2b989cf02522d2a3b7c73f0e7a3df23a1c5f30c511b1e05e8c008cdb0e641c381d983b20a3a2bbc00700021d0439d873f0b9e0e6c1cc8395070e00ac0168197042e083c50885f50e8618a45aa900102822cfc05d8bda89ab001c00087410e76173c1cd8387200200ac59f8b7f032e02ec508429b8e761d0439e8b6b05360cf426a429b8e761d0439e8b6b053615ec26a43ad833e053c07d877d10821dc21acc73d0e761d045b5873f16d204a456086831316177401580230052402c2918b0f075a00d45d6429b8e761cfc3a08b690536262c17b852d0e620d6401580230052148c30885770d9a1b3c352867f093219b22bbc73b0e820a6c4c5819f00f61cf45b58577107916665a581291581148e2f085dd07320e5410b8417139112663a0873b0bba173c1ca83870a3a0bb45aa814302990d6639d873f0e822da414d898b0a5a067c03d87310bc217742eb85cf07360e1c0cb8a110a460d64363814116aa1d0c24785170a3a2cfc35285990ede130c2738b5f08ce0cdc20e8499195a2fc452e87990176273c04e89188edf000414d8751830204ba2ccc73b0e7e1d045b4829b13160bdc296819f00f61cf45b587310c86033c04880310b322d2a363c73b0e7e1d045b4829b13160bdc296819f00f61cf45b5814b0ef615de3a68785208613521acc73b0e82173c1c3839b032e284439f8b690536262c17b852d033e1cf45b586c708ae) (ReplayFast.packedGroup 6 0x17842e783870a4e2c4c30e81d90062009c0cb8a150b2e2fdc60a80d9131e00fc48e80bb092a2d0a06cc19b0e7a1cec39f8b6d0a56024430e87310bba173c17b814116b2147435280d90d99165e39e873b0b9e0e1c0ec8025004e17841cc8523123a14a624a828f0aed076639e873b0a4e2c4c1cd85e10bba173c1cc8395070e044c48e81d9005a05540cb898f142a00d45bf80b9051e2ac20ecc0910e7a1cec39f8b6d0a4e2c4c30e85e10b9e07645fb8c990a521646654848f08f22d0a0ecc73b0e7a17841cc839b0226247429387410e7e173c1c38631092a07642bb45298e761cf42f083990736044c48e80910e7e2db42938b130c3a000444f8bf7174a0cd406580ef0c020f0422b8bca8a4f149c29445778e7a1cec5a186c7156114a639e873b168614a448e839b0b9e0e1c0cb8a15017630022a5c82d102a1dd2294c39b0bc20e647ba45278bc2173c1e884948a471d0439f839b0bc20e640898043008218c207bc29f094a03da280c73f0e761ad226cc08f00190d5648e8355149111de261816c848f003c81441af85ea0bdc5248059131d05de39e873b113e17842eb81af02ee11dc3dd85e70bfa17dc123901708cd11de0bb873d0e760e6c2f08399072a000454b84d9005a00ac013820f0226247423b85f10535136639e873b0bc217743dd85fd0be2103c58980cb004a2cba23dcadd038b1ae40a1417782ee07143dd4371802200320bbc1af0e7a1cec44f8017012a05dc00641798be217b20bbc1af02ee117439d873d0142247405489d3002e01ec44f8399071e0dc420d8091094a068439e873b0e7e2db42ee85cf0ebe285423d8b43084e2d942b8859702f21e0c3c6885f0f9a201c40b854b204612ec5ac83d50a2d11ee04884a5053e068405d85a101ee1db442f87f708f50dc6096812f05ba1a5c13481938c7e17b20bbc0910e761cf40d780a1123a129414f80a913a6025400b807b113e0e6c2e7838709b22b44280819306e22d0c0bb819714290dc62f085cf0925064e1cd85dd072a008c0158155112a13c40974177834202ec2d080f70eda1dcc42f882b0f1e1e240c9837102ed140639e873b0e7e2db4048839b0bc2173c1cc8395070e11dc19a802500460844247819714922d0c50a861f01762fda26cc73f0e7a17842eb826305ba119c278869c89ab20544168674893302ec50a433581221cf439d85e10bba0e641ca8219082e292419a8b1288ef1cf439d873f16da02441cd85dd07320e540168027042205545248355131d112e11e8c3685871d0439e82c3066d0d661d0801507f20f020a1c73d0e762cac0a18b58862320543c5429b8e821cfc315414382863082123c5e10bae04dc2f685fd08e107161cc838f0bfe17dc138417d8f32338a09bc7410e7a17dc33241198e821cf42fb86390cc903ce30f82f51f7219da067c0910e7e1cec57b861f145902463a0873b0bc20e6c1cc889b053603cc4e780cf002204647f481af0122009c006806f089604441fc805c81230a6c2eb873b0e8204640d780cf00221cf45b5889b0bc204dc006885900ee112c23684f101222d2a09bc73b0e7e1d045b480f3139e126408c8fe91316067c06780310e6214b40be86a50bba173c1ca8387004a0bb428e88008233033c24c829b07361cec3a085e10b9e0e641c38119000e008c01280270222300c12381971232284405d80b9167e2aac143848f065215940b9411985361cec3a080f3139e033c00884990e7a2dac44d800d203e21640af8af319ca2d7c3738cf90c6a1bfa067c4990536033c09b8bd6819f046414d873b0e8203cc4e785d70e7a2dac44d873f0bc23fa40e283110d3a13c4238844b019e0d6400643118e761d0407989cf0536175c0e28fe90232226c2f0812906220d64828852908d90d6639d8741131617841cc839b0536045448c85771486272401984d486231d0439d829b0bae03cc4e7812916961ec40e2873f16d23fa44c582f70a5a046424c873d16d6226c39885e10bba033c23883a70bfa13641e187fd082e1d34308883d0d9d071639f873d024a049c34e413782321cec3a085e107320e6c14d8115123212642eb80f3139e226c2ee8bad01de300c0379075131600d458781370002007c2348471082218dc243843902b6038a09bc73b0e8217841cc839b0536045448c8499175a03cc4e7806f20ea262c0198a430232226c1ca800d00520d64361820e82331cec3a085e107320e6c14d8115123212642ee8395035e2eb408c8a43006611da08cc29b07361cec3a081af09322f5c2f08399022a24645d680ef1806071439e8b6b026e2c3c08c80cf0621126639d874101e6273c39e8b6b0e7e2da434086830b31046639d87410bc20e641cd829b022a246407989cf11362eb401a80ef1316300c08c847580de3d8a09bc73b0e8217841cc839b0536045448c81c5071e06bc39e8b6b11361cfc5b485dd026e2b043418bad17ae03bc601806f0622033c015800d003e007420c82670c4a2b7a188c29b071e1cec3a0806f035e2f5c19b889b073233941388445003a06f4645800d078a139c0158246838b0cdc14d87410e7a1cec53f86690f323e1a079c29b0e7a1cec3a08b6b0e7e2da42f0839b07320e541c78387038a04547f58919131603cc19b807f16fa00d40198b0f148606bc5eb8683158204dc161c6690f322f3209bc399071e)))) (q (q (q (ReplayFast.packedGroup 6 0x2e405d8ab116860f3c5ac85010282050c5c18add00660bb40eb8a488533091406c80510e7a1cec39f8b6d01220e6c2e78399072a0e1c14c861f1492086402b8059123a263c0cb8a15017202ec5588b431e860f3c23d4299848a1cf439d839b0bba0e5414c898f05de055214cc73d0e761cfc5b6852d05310bbe12280d900a21cf439d8741073617842eb85cf07320e3c1c383f90022015448e8197142a02ec5a1900100d201d403b885904ce11a43348cd085330bbc018859105310bbe06c873d0e761cfc5b68091073617841cc8395022608641aa42998e7a1cec39f8b6d05ee2dc40488731174a053c29484d50f01091602883c70e7a1cec39f8b6d01222c4c251861d0a560bd41f787e110561dfc1208b71048a263c17b814e848b1cec39e8245158a024439f8b6d1626187417a824116e2128c2958051078e0fbc3ef884110221cc41cd85cf070e048c08d8197182a2d3c4e98a15032215d42e3424585ea024439e873b0e7e2db4589861d04822e9406c801116e205dc66c8c37094614ac02883c707de1f8c40a87cb03b2227c398839b0bc2173c1cc838705e60b040068197182a01a450a818f02220df414f891c84831cfc3a080510c5217bc2f981d90e7a1cec44f83db07ba18c40488b1309462db429583c70c3a0fbc3f0882b0efe1f8c40a882d0f9621140bb839b0bba173c1ca8387032e28540cd83770a2209045d68155175e263c362814e84831cf439d85cf070e0e6c0cb8a15033603640ec873f16da227c0488731072a0044103800d19ba0bb45418add05320bbc1ab867706fa1e64122833904822cc44e9809317750dde06c81d90e7a1cec39f8b6d113e024439885e10bba173c28c84990d4a004436683770cee003466e8799166210ac24942f58e7a1cec589839b0bc217741cc83950062044c48e803502aa263a0a5cc0317ee1b0460240d981b21cec39e85e107320e6c17a8113123a068400e8051078e076444f85dd0b9e0e541c38155032e263c50a803500662c4c524814b079e2d0c2bb80bb17b604fc56e81d705a60a1c006822f0575052e39e873b0e7e2db429682f702ee0e541c38b590282167460f814b0ef2217c40285050d4a1b045958c1515ba2b2c17640d985ea1cf439d873f16da0e6c2ee839502aa263c29682f701b112665c98177175a1cf439d85dd0bae2e841d6c4f3099e2d3a06cc0910e761cf42f0839907360bd4089891d094a0a7c00e81d9029203641d643358c72149a17ac1ab0e7a1cec39f8b6d012200c419a85290932015c02a8a49131e187c17a84d9033e14b43cf814e89330cd42c88529006200740ec873d0e761cfc5b680910e6224740d084990c3e292402c898f05ee14b40a783ad0f022054416808d0ce5149e2fd8f84811b01ec39e873b113e023226cc2f503e9126602883350802335219ac03100a20f1c39e873b0e7e2db404887311626128c30e852b07de1f8c40a882d066a247414f8674866b0e6c2f0839902221cf439d801d03b2227c81441d5803240a2028c399070e1cec39e85e107360144089891d0b9e12542bb828d03aa076444f903c83ab075439d873d0bc20e641cd80510226247400f801d0bc21cf439d85d7066a1ebc2f7847115fa2cc20eac1d9035f1cf439d889f02fb01a456840fb88ae01b4056408b8a5a129414f81a10c3a00d407d83f10eee1f343f240518e7a1cec39f8b6d012200c4045861d0c3e2c4c524852900b2015c4c7891d05ee14b425283ad0e761cf4048873f16da022c30e8b130c3e292402b891d00a207ec0be40d980f60244252873d0e761cfc5b6898f0a5a0bdc0cf889f0e62053c3c08815105a19cc046c85900190146048873b0e7a1cfc5b6808b0c3a2c4c30f8a4900ae24742528059131e14b417b819f00a217842ee8611081e14a401881d9113e173c0a7877d10821dc407c808d001a04bc828848f02ae12645a1408d80f61cf439d889f07320e3c1da8b3101022a0c81e826681171cf439d873f16da03640d780d90a52164439d873d011624740d08031011a205426c882f0f9a1e8c3c0873f16da0754524805918e6263a26cc0910e6219d20eac1f303a205f2046c73b0e7a022c48e80d90a4e14a4018873f16da1e840be81d1040e292417a81f28117036401881d90e7a1cec39f8b6d073617841cc804f0222015c02a8a49131e0bd439d873d09b22cc439f8b6d0a5a01ec44f800d011602344e98a830af2075226cc73d0e76227c26c459180621cf439d873f16da02441cd85e1073217042de84a5093e2474598811100ae0154050809f00f629244c78a8313a60bd40eac33903a9149e2f085dd01b2103c00a85268a53024439e873b053a0a7c5248057123905f62f085cf07320e1c29440d98e7a1cec58980310736173c1c38197142a16444c7817d01b230520bec73b0e7a16440ec889f0022017400685e107320e6c088873d0e76023c0468b31066605f22c8c73d0e76173c1c3839b032e28540cd80911626128c01881d9113e1d0439f87310022149c3188207041a014c48e829f001a164407c8775102a20b42cb864320dd165e5f081d90e7a1cec44f800d19ba2a0c5fd8243047a2ed40358be48b231cf439d85e10b9e0e641c380bb01722d0c558848f00f20a1a293c73d0e76173c0ec889f0bc22fdc64c800d00ee16420ecc73d0e761cfc5b680910736) (ReplayFast.packedGroup 6 0x13fc65244fd89f613f22decacd0d562cd227fcc9509fe303a27dc4fb0a0630422d0c7410e7e1cf42d044fd999613f461044f98e7e1cec04884f90b7a188458846ad822e32f233ac7410e7e19d234bc61f0c422a3a34acaa7143e188c5464675953e287430f8a9c8ce71b943718f9e8b8328dc51c861d145d16f639f873b09f2291a20ac73f0e7610542de86ab0d522a122dec73b0e7e10540a686ad154116e65a886e516a516865b38a410c462c322cec6e90dce01422cbc395070e165a2ccc43b0845165e17682bc8b23178420d85d708da152c530457797a608fc671454b97a61104671452994aa1b9453b452797b2110467545059f5a088a26cc8f9121602fc46c406596462c7c3238a6280c70194000806289ab1ce414e86210ced1266155811088f7169c3974415950e3dc454f4413874a05cc26585af032d05560228154878712e41598112875b104c2ed841486a30d4438e4377894e40221abc4af0afe17921aac7390ce90bd60d38196858712dc08842998d2a161c38d4241844e403a0ecc2ab04d907161ce82c704cd06be00a85f3130505ee2fc83c082ef17e41e2414f8a6216ac25485e482570044095414b833a0cc40bd412b8bb217241b0819702c63d5207cc38d0bb20e6c37a871c81b3036447d82971231036614f82951555023600e901280b30e9427484c880af01b4219405180a20164011805700e21cf439d889f06e1016639d873d0bc20e641cd8059022a24740d0873f16da17741ca8155131e0bdc296808d10821df406c8b13006a053a06cc73b0e7a0e6c1ca85dd02aa263c04688410efa17841cc8059022a247439f8b6d0a5a0bdc0d080d9149200cc0a740d98e761cf42f083990736016408a891d01b20e542ee8155131e326c20880510056015c038889f0c4a3e6401585e107320e6c08a80710bae0e541c7820f05060394243832908d204ac118408d8e761cf42f083990736016408a891d01b2326c3088091094a0a7c0d08051016e1cc42ee85d70ee2209c07c80f720de00d401986431626292423884111662071401590450376023202cc05100ae01c439e873b113e005c006801700ae0364028873d0e761d0439f85e10bba0e641ca802b0052104458980cb0c62083c2fa82512099015e06c80510e821cfc39e873b0bc217741cc839500ae008c015802908222c4c0658631041e17d43144057835e052c00885d70bc2036402b846900a201cc0a580230e7a1cec44f800c80af01440a580230e7a1cec44f8399071e015c1368a83113a004c815405781221cec39e8b31093e052c39f8b6d0e820e641c786430cd2099c2fd86630c6e016448e817700ae08347c48b1282ef036439e873b0e7e2db40488741149218ac30f81d880b3052c0188051016e1cf439d873f16da024439881a1053e03e43ba8773102a20ac416877f20de187430f8b13149201644c782f718e5052e06c873d0e761cfc5b680910e820e6c2f085dd07320e3c08a891d02962cc40e2826d04ce05dc2fd84190cc62c4c31b861d03b332a4640843f1795071639d873d16622a0c04082c282ef184439d873d02962cc42f083990736045448e81a101b2014405b80910e821cc432185ef20de198c4168637102a1dd407b8c87087e32c20a5c5e107320e6c08a80d900a21cf439d889f0e8217742eb838f070e11a423880730c6e052c015848701ca0a241ed84190bde2b2c47e414b8c86024439d873d0bc20e641cd8115123a129414f81a101b2014405b873f16da1cc42ee841116261874837882d102a1dd46438ca107d203e206cc051003e01bc39e873b113e00341cd839500a2177401181550052036409385f30e821cfc2e78399070e052c176862b0a02083c28b82d309ce04ca0a5c73b0e7a0e6c1ca80510bba008c0aa898f01b2049c39f8add038a1cfc39d85dd0b9e1adc28e40d98e7a1cec39f8b6d113e02442f085dd01b2052c0bb861d0c3e2c4c5249053082d05de0a580d90e7a1cec44f801f001a014439e873b073617842ee8399072a008c0148ba5082e085c0aa8b13149200e44c7414b80de01420a1c3bf078617e423640d980a21cf439d889f005640ac00a802101b1047e141823681b3014439e873b0e7e2db444f809107320e541c782191492187c61b801f001a1eb40388bcb04ce319c11d8a8280a31cf439d873f16da02441cc839500a203640a1811f024e2fdc30e861f162629241fc8218824f1d0439f812187ee1d0a08fc14300a205dc39e873b0e7e2db41cd85e107320bd4554814b023e247408980310802090208fc14301b22dbc04887310c22047c09082990b2e01ec32180f70a9641ba090c4cd01b2050c5f08be90e7a1cec00880170242049c5bf8bb5131e274c01a803300fa289c1d8411f82ee050c60180d905ea014439e873b0e7e2db444f839b0b9e0e641ca8387169e1a1456284c7032e2f6c50a81d90022047c5bf898f006a00cc09f8b1314922b741e7820f03ae15da0ecc73d0e76227c0ec902905310bd60a18be902ee300c39e873b0bba175c1d68bf485331cf439d814303b2227c5da808d17f6003406c87410e7a17842eb8399071e01d403b824584ce11a4334414380a20e6c2ee8395048a0a64200815502850bbe00b806b0019050e39e873b131e1cec39e85e107320e6c028824505321004089891d0b9e0e541c38197142a)) (q (ReplayFast.packedGroup 6 0x1a46a849ef82da06940c485e48ed71dac3d54847945a24444f78846947328641aa4847847a182c50a802d07ee0f6c239884693df28b448886a50c16285421d85f3097600b41fb8a37077a27bc1ed4a37805a274a51ac3e1075528ce1d78087145f1d943eb4a2d8c1a281a512c30d0e0a1bf2510c74b0441287e1f983da943b0fdc1ed4a1990463f141894a15822e380a509c1eb0365284608b8db69413045c6ef4a07822e37924fdc0150fc127e625383c08f331e6413d49f18c163a024f7c5ab113d27b621d84410782006c6ba49d387ee0f724e7c5f300361f841e0852f0b0a17924e6c62d0c520c244e5c5330db527261cf85f30bd92716154820e937708f447e498f9e9a08824c6c2750441262e08b8dfc930f07ec0e3432786ca0e7218dc31b05750c7e18f8326930b12cc0894327864e0e724c1c43d1f190b6e16d81ce92ff0c34111483d907a41a4386494586ce065a48ec441123703bc0434919822e376248ac2d71021244e0f481b292231814483c1171c2124061d788ff8fa61f5c7a688319f2a20c247ec223036e2006186880091f301a47bf489f8a5e146244ec1e703ca09cc0f4889291370f8444ac47307b5224e110885f9f1e06ca42cc7970f5620c242ac83f0849214e21e884d9ed61082424c23d087a211e41f8420908b1f4c420c7fd0ca120fe3f387f11ef620ee3a5883183660884415c1e9104b09cc0f1482180d2006c1cf800c90371c14337864c902f10ec220843d1ad6180401083c4902b08fc220865090230cb415d480f80d206040b8480d87f2009c02e480b88821082404c6051009201e17c82ec900b045c6f04801857e0aea3e6cf7b05760afc0db429d8302005c09a40f3853a03ca0e2c3470389050e1cf81428edb01bc5454739a022251239bc0770ed90556183815481eb1cdc07a473586023f82313c73f0c4d1b3e39b86ce8d9b1cdc366417f833a05fa390c7330e411c8e39987228d971cdc36546718e7219c233bc7390ced1c3639a870c8e231cd438847c18f9a1f023c6c7cd0f191f8e40a88088f8720543f147658f861d923aec7c30eb91d8e40587628ff320ac3fc47df90821f7a3f9c8550fe51ffe42f88068ffb20ec40d476190761d823acc8490eb11fde42388308b8f20442e347cb901e171a1bec7cb06f91eb61cf87ac8d8f18ec36344d58946135217ac5af05e90dde2d2837688f71cec23d42998e7a0a621a8c73d06a112660d48498858706a416140fb803603ea2b8c021112505ee1cf817a80af0e8c02b4241868209020bbc39f02ed03de0d080f6829715c40a547f5803240fa3f2c39f14311f861cf8ff28f8b1cf47ed42d9803a0b6208ac1a90229043e0d4810e822706a408943c1873e0f02088c1a9022110d61d18434832f068c0cb467d8e8219f233dc7410cf50efe1cf83be878b0e7c1e244c7874a131a262c3a509891ede39c8f44877b0e7c1de43dd87420f721ecc3a107b10f6e1d083da89930e942644431874610c221cc3a3087110ce1d18432886f0e8c21b47b58c6e3e0238fc73d0e3d1b7e39f86de8e5f1cec39746dd8e7e1b7236dc73f0db51cb639d872c8e571cec39547298e761ca2393c73b0e4d1c7639e871c8e371cf438d47198e7a1c6238bc73d0e2d1e2e035878a878706a41e141af873e06ba3d9c0791f911ec627d8c5e8f3b21043ce449786fa0c4c7e287c4892300ac1ef4291892e1734248428b85160e0c14844fb89f632823d7c43d075d13ee27d87d50f47183c629478f8f921eba2cbc51d0b9e178424a8cf118021a5c2de44fb89f6165c1d2839b0bba173c1c38329057614740cb84c7025201d40b545978d5e165c014828303c6081c03884fb074a1d0439f85dd0b9e003428e878f098e179c31483b90f5d1e7e15a812c8f33208c3c8c85f0f6516e639e873b0df113ee54485cf0e7e1cec2ee8f4b09f618fc2dc44fb8ef61abc3cc8acb0b9e17843c8849507360e641c7838709f60e8c03c8435065208d43cf82710152065c0b5479f8e821cfc2f085dd0bde115431487c9082113ee2eb85cf0ad6177428a8cf109f630023ccc791070e0e6414785b900f21aaa3c8c5970f1f0ca408f45b98bae173c2b585dd0a2a33d427e83290b71047e038811e8d5f1e043be87d518a5132e1d284ca8b7b1abc39f873b0b791e2e31c825704691e1e3028cd48f0b0a0c01481e68f0333543bfc60519e11df63078ca08d8f1cf439d86c68ef71cfc39d85dd0b9e3d2a3bcc4cf07611dae405876a8eef3d4c637477593da02ec47f4773941202e448846af8e7e1cec3578f6f02991abe35486af159d1dc61cd85e10732044c00781108edf27bc05d89008b831d042e0876f0c46187c57f476f8e821cfc59e862116011db62b284388ebf20844264757804e00323a9c025001916f62de8b388e9f1aa467844ff8e7e13fa2e0c7410e7e1702363c5690df11a5e3638ca089ff13fc34b8a210c3a286a3a6cc5304ea31ba3a1c23d04451ae647f80b913d913ee2e785e1016e125467a8ca1196213ec23c86b889f713ec65046ff93f62a3c05c89068d8f11e465846c58e7e1cec0488b630c3e28f2361c7410e7a02445ae86e515d51ae639e873b166e2ce43718b328b731cf439d85b90b3a2ba43718ae68b2f0ca42cb46ab865208da34ac8470f2206ca2dcc73d0e7616e457244ff8e821cfc34a44fd89fa) (ReplayFast.packedGroup 6 0x646d38441047e00847758cd319aa296c56189f1044209cc56243258aa23bac21e8cd319aa02d432186a514b62b0c1928ac504e627c4112432599a633541868aab139e0aec15e8325058e2ac45678adf07392aae18685e70bfe0af415d832515822aac55e85c90e5d15460878cd319aa2b3456e87ab1ece2b0c273855095bf0a840e54add816a18046698cd50442089411c830d0396073c18082bd1562296a566c27315992b3e55881e2959b334c66a80b514b62b160f181e703f22ac60fb89cf1f9d2a7e26684c4951710f454f489f874a40a2424c3a52055043e05a810f10921814796889f151528de1a382a10739227e2fa81fd1562331466186430836086c3058f03113e28dc7734ab1847208fc0e580191b41227e40481fd03ca0d942fa8021113e072c150828c95571c0c37d8581157928de21e89f1044128965e48bc707392126087860d0c1602d4488801d109228841d08a2503fa39d421e89f1044208fc0be8d74944b21242fa829b0396073411c8221064e10f44f84327868e321473a880903ca0a8419348498c860084424860b144317d464f8ca11d0207f440481cb039a07941508347064f0be419349fb8a86108a4f6c4cf0d19273e166831a93070ab433d490d8472088a47fc4790841227e2fa83a1004228744e983f70906122c2b883c1139e1614236489589560f6a424c5f50742106c0108a1d13a60fdc2d585710782161441fc4a708da1eb4249480983fa078a379c2d50571043e13980b50c16181408786f303c607f44838f008de7043c54641d582ea0222087c60504e602d408781d5016a18341d08dbf00de3e621d5c0191ea1043e3028273016a043c0eac1e303fa241c796410f84e620fc30680b510123a2c1d0810f099a0754379842108e602f41ed801d07c2003473a83ab00d21f4c6ba8761102d1bce08784cd0fce3d6c7a78e7483ab10f473a410f816e0e84321841b0de60754210842308e602f41ed840107f6212400c810e909302dc20d800d00d2043e087846b097e24320eac3a103a91bce2fa87e71eb61bca40bc23f010d1bce1d085ed1cea1bcc4c18e9a8de70b5415d86f30d4107560ea8816907f02d4302883f03c607f44888f2c908f08fc48d483f816a0e843528809143a274c1fb85ab113e15c2404c6050c1a202474341b194421fc205ac9ed036202d4016860b1c8120c62668f4e8ab7102c4fd4551899215442a183f3112a109205ac1b1108e27b4352860b0c0a39047258c3f187a156c71c843d1532133461e8c3f07661f4c3f5842108e60f6c1fd80b48ab717cc51b83f70a0e0f6c2ad84df09ca2b34255862d0c52081436d455b8aa2129c1de40b589c6137456640b1816a000c05845518992131c28385508363211c4f68849047a1a9430581b1000200b42ad8ee3087a159c26484cb099a14bc1d9851d0fa616b47a687fd04462894328455b89ce132426387e10ab6101c28e41b18c1608f435281b110623b8c21e883f0846150c26484cd11fe0eca418c60b09ce328464f883f0be62ac455541b1847a06c456284cd107e2b3c11e843d076627c441887d6959f0e946428c8709c6137456683fb07b611cc210844102fa3622566c5510bca14342654ac986ca0a32562c23d107e131c26485070a86108c212843d08e6321464383db07f615420d8c23d0be628dc1fb850707b611cc0d8843b09ce0ef2424c9ed109200b4561484990922b0e30588558c0a3c1a424c9ed047a211c30288551dd610f442448558c0a334c66a84e710a92b0638086fb06d211ea42ac4c70992141c2a1855107e60f6c2398854957f1c0c37c83450e3d2af61a5871e95770bfc36d4aa1954202b2559c5430991138627084c8908f27b44238e47047a2acc773843d0c163c0c016884993e22124110847304e60f6c0f18ab587c207a45294ab3847a1a9430586051e063cb40168a3707ee17cc1ed84730b5620fc210843b0a3214bc1de47478e8e1e52558c4c9098e14c4201855093db18344f64aab89920ef42a1859895430d341344a9f8846150c26484cd07652a762f983f7078127b64f68e2a9533159c2644a9789c613224f6c84713da1814370823d087a2a5c3cb87951f463d9c7a687fd075e0ecc21084230442193c24d85930ada0a5c3ffc35510461ffc2a64a97847a10f40db81b313761eac3d28fa31ece20641d783b30846194432785250ada1a1c3db8a8f89ae1d2441649f18f56226e7d18f67075e226c21049ed8c1a27b454789f10002183452d8e7507ee139c3f04a8f908e2a2a546c60d13e127b630689ec94bb13d452e4a7f86121b6a4f6c9ed13e115462a8855b0bc929de29884c693db29fc11e884714b62a2c2838a770d4a17cc1fb83db08e606c430689ec836317cc21087e71ef62064328864f0e0a19bc316862903d20c240d886db057e13943504a8b8c1a3a2a544c01b07812a1e380871f06fe1cba542c60d0c0a39c2541c4df099129fe52d89d314ef183473a4a6989ce131a531c4e5098d29762a184ca94b718343028e9094ab12fc1d94a4f81fe02aa524c4b10cf5291e3b1808894870cb44074a41895619ea423c847123128f62998518908f182c4238a14945b045c6fd49018402078a423ca2d108e08f40168a3d107e108423983db07c224044c54a3d887a11045168847147a045c00b8d50947b00b41d08117001a))) (q (q (ReplayFast.packedGroup 6 0x18ce04c82730c663e94110463394a630aa2dcc73f0e8217bc31583350a8e2b2c0f4873d0cd208e4637809904e608843d28f7b036630fa19ac4c10e821cf42f085d70c7204642f786650cc608be12b846882333354067c4c101321cfc39d86110efe1b0c27d8639066a2aa431985b902321adc7a180cf16050466361863909821dfc27d8aa901321d0439f873d0e7617842ee85d7044e08bc33481190cca17e435b846909e60ad427d83a107320e541c78387002e04cc00680271fd51ed630f8b048c6713ec55485d70b9e18cc2b546c583ae1ada361c77f0faa151a0d8c1b10841033e36180ce8a8f151c04c40cf819e167436246c38e821cfc39e86c30b3a1b8c5788af50c3e28aa361c73d0d861ed430f8a3b0dca28a23dac73f0e7a2d843728aec876f1d0439e85fb076d1e3e26087410e7a17842eb846915d609123b8c5f90e821cf41cc838f0cd22aac0bd801b04cd1bbe31c85ec8d2b18143038ca48b33026413987410e7a088411282390b3a1664334468589f631ba2a3c399070e0a222a2c3a30e6d14ae82e83ae89832b8c2f78781093f1f5419dcf9718a50c3e1cc8387005600b414740998d2a02645848cf081331a9404c85ef0f01026604c86370d2a04de1d085ec81e7133c26040a3804e0f7204dc02706e1026634a83a10e821cf42f085d70b9e026431c83350bda17bc2fc809b08d219a411c8bd31962321c61f8cd5087e028c0d987971f460ebc1f083ed1756009c0088afe813718e412b806b0465026604c8b010d2a0e8439e873b196231bc67a8c870c6a1bec37c830d0a862b3c051809b0472036642f822281371d0439f873d0cd2199409b843b0bde33b42118cd50fce3dec7ad81b507660ebc34286870c2a2d9a04cc695074217842e78099092600ac0be809a814707a4573878e81371a542f085cf0132124c01584731602321c6378cb107421d0439e85d717a611a4122843f0cd208e47b4830d00de070c006409996021a542f085dd013200b40f183db01361ed4122409b81321a541d0802d02f9026604c874d18021a54015809a813332c46378b01190e1a54321877100a202642398b090fde10ec05185430b3a15241128cc50f5613247d184cd01b23d2462940d9805a28d41ed40a38c861a54584877100a21fbc21d873b19621b842eb85cf072a0e1c55284230ad61fb43af86ef061a0af415d80a305d9026639d87710e7e2abc0288091196231bc5ba86e116021a5432187410e7a1cc42f085d70b9e0e641ca8a9b092600ac06c8aa5084a15ac3f888490e960264110822511f608e419d830d061e129433487f501e611a451182bb001e2c3c10740d98d2a17842e7873b0ee22a6c249802b0e7e2abc0488cb118de2dd458086430e821cc42a1859d0a8e15242a28225198a1eac26588491ece0f3c04c84211522036424f852b20911dc66378cb10d2a190c5848b130ee233c439f873d16212c4e678873f0e7a1b8c588c6a715591dc637287ef044a10ec7d641c383860aea04cc5e1073202641228013022902663a0873d01310a6e1d085e107320444089877100d21d5a04dc695074201bc00685e107320f6c072809b009e045204dc3a107320e54034800d164a006400785ef041e0a6a04cc099013619a2051cb010d2a00b40f18b110e821cf444f8b13014602943344b1396021a5401681e3162201a42e7838702d62c3c0cb4b118e821cf42f085d708d23fb43344b0f8d2a00b40f18b01074221240df817d04892c364818788961718d467a4b018d2a2c04584caa9205d2c0e667811718452c0634a81270f012bfe1ed8ad709252b4e03a8fc29567109c2b547b583f62b2c20c47a3805a083a3c7cab319a91a5665087a30f6a1cfc3a086af0bde18ac31485e10b9e123434a8697180200a43c78ad301cb01bc072478f8f6a1a5434b8c010d5e17bc57f878e8d2b1abc5658c3f0bde1e3c3da8cb10e7e1d0431581e909f60e641c7869504ce2bfc410873f0e7617742e7859783b61adc2cb469589f631bc3a0873d0cd210ec231842117a61f9c11d869495ff00a43d64afd8c0e328257bc90310c12bce0fd8ade95d717ec3314ae98df233d2122c7410e7a17842eb8399071e09123dac7b50d5d2b9e0f681f103d2314c56f8baa95cb18dc036845d08692b8e31b83a30bd92b7e01281e28f6b1ed431b84fb0e821cfc39e85e10bba0e641c785ef0c521994331862b0822117410682668f6b17e43da4add8f463282567cc3f159b17ec2f64ac5975633540f78c5295872b0c5d281ed17152b0e0f581f118992af631b8434956717bc14d4ab185fe1b72555c021078128861a6826c907f179c1ff83dd0a6618a2418c2a70cf51ffe01681e68fc714dc29783d68ae30f84316456f81d6038c15281148aa33054609839c864f3d9c210410f816a00740874325899a2aca087c571016a0c94087860d04361f8c30884bb0dc20c9c2a8856f0ace13243e988308fc717d40fe880903ca1f8c0e54571816a0c940878643083615c43ff456f8ffa1fac7a6823f088210842b784228fff182c3068a208adf164c11086510c9e15bc14b849d0ffd1f8e1b282a110920a32193c5f5190e39d40fe81cb064e07322b8c5f5074a28744e983f70b5615c41e084df107d1efe16982ba864b1814192454d862615343f187be939f09d473a4551913e35d2192c0b5064a) (ReplayFast.packedGroup 6 0x8f453381bd14c9185e21086159ece1e5a116c119037617d405282270bce17842e784fb0a2a0f6c24980710c2a08cc14185f5044e14542f080a50bae02642f984670be207a439e85dd19da30fc6438c53087a08b43068f490f4618cc55481bd099e13cc58d4615837617d411384fb0a2a0f6c23981190be617c40f485e70e7a1cec11c8ced187e321c0d9843d0f2e1e547b387fd083e19442a1870715d108b62f080a50bae02642f984670bd21d0439e878f16523e2c3b942119ef606d20dec6830d02243a0ddc09919c606ec2fe8c87037617fc2f080a50bae02642fe8467087a1cfc39e81bd0d3a0afc11381e90e821cfc66a8c3f036a1e5c7d183af0c2a185c59341bd844e0e641ca81bb0bfe08440f484cd037a08b461f8c6f047a289c7a741bd872a089c1cc8219042200942f48099071e05f413841bb99aa089c3c381c10bc202942eb8fdf037a180404c8ced19c6321c21e878f0f4618740dd47a38e7e1cf4596864714c91e3e3a0873f0e7a2ca45938683156d1e1e1138399072a08442a3c7d50f0108b611380a50bce17842e784fb045a124c2a3807104651dfe01681e48ee71d0439f8b270d022c6224fc069030202ca113c2270ee6127c6784773844e1e1a0ddc1bb14b1089e2f98c870e821cfc31883e10bea30fc0528cb10132338c21e83af0fa63d343b88227161213ec6508c6f0c1e08f462988250441089e2f987410e7e18c43b885e1014a175c04c84671962338c643843d066e17c467685f50bce1cf439d8399071e33c47a486a718a62cb459381e30e0e191c67a8a650df6089c13447718e7e1cec3b8802d07a6314c35a8f488ee317842ee8ca10822183c0128c528a2b0e641ca80270f45029681680a489fb1cf42ee85cf0a2a13f4539444b8132112c668476b99ce08f462140a5814a331237ec7fd0c9d1a8e048864500a110ae0f4827315bd104e0118848814b179c05280770aca10da052c6fd0bd202642f085d7084e10ac26483bb08e2029420980df02f9104e2f085d701320eec238839b830205b2052c5e10bae026437e842709920eec23884cb085617a41cd85cf070e065c209816d014a1a8c80f4745844a1dac062473780f208d237ec5e70bd21cda362c079046d1b0e036845708691a56324864715c119ce2f085d70132119c21d87410e7e31bc60081b108421d343f38f7b103219cc66a85f3159618ac4898c3e8ce717842eb809908ce10ec2e784930c9e2bf4600873f0bc2173c1cc83870b720fe40898613032e1dca319ccf1155233120ddc7410e7a2be43238afa821f06ec39e873b0982043c3bd8694837706ec67a410f8376043c67a45c1805a0f722ccc2510032072a087d02f07423f9408c861707c2184439f85e10b9e0e641ca83870c6631bc658810f0056009c0168a93032e124c6008217158a16644ec80bf0b8118ce5548cf08b73184411685c08b431d3460045998c221d0439f873d155a2a9c27f86450c8e08b423981b08a8f17842e78283092513e600f83c08983159c19686fc888f004c223432789861462116c399072a0f6c0138ad883770f843708615012206ec371822d0c2e0c9a1dbc02b07b50cce04c85e10bae401c1de801b08d90c9e04c87410e7e17842eb85cf16b62c9c2b5846d08ce006c2739006845b04640dd87070c2a024437283e101321d0439f843b0c96185c5778a7b045a1ea41e0422d8e7e1d0444b809907320e3c2f6822d04d240dc19341bb8e7a1d0430a8899037617b2193ccb5087a322a0ddc6150c220f842d0832709f61cf43a08899013217842eb85cf07320e541db8217043200b41ed849300e2003400c81bb08da2f4c08a8332876f13ec39e8741113202642f085d70b9e0e641c7802707b6124c56b8f59009a004c138846d17a60cce48b8a7d01022ca2193c73d0e82185444c85ed0dc2026432041198132338a06dc5491989033e27890068197009c1d080112079026626080cb023232a406780990e821cfc39d86050c2e185430d8609196e28fc3628c468197032c2a387d502321e02065c0cb0742036c2fc86ee81b7032c06d81190bc20ccc26085cf09260264141833a848b004402f40db8132032c18783330bc213042e7849301b60e840068327002e0912193c0cb066611cc08c80130fea06ec1db84f918ce0c9c64044f981960ccc23980cf07c2026413984f90b3219cc62d83ed171d16661f0873f0e7a1684310861d14890ede58583b70f1d0cce06783e101320c3c1ed40cb8232033c04c8399070e13ec19985e70bd217e4065878f001e1d12199cca1019e0f2c199444783f6072a199c09904e61d0439e8685066619943318239087606c2199c33301320e641c384fb051a00a408c80cf07c20e3c2f584470cae1dc40658f5900de3e82223c6850666046406784c1013209cc3a0873d0bc2175c334843b036216e42348599047630fc01081cb03f6111c66a45b981320e641c384fb051a046406784631eb2032a2ccc1190c0e2f2a199c4fb0a8d046606783e10665033e39f873b0e82033c2fc81190c5602641cc812709f60e1c14481d70d6e33c43058ca0866b3d9c21140cf819e0cd466a4327898232a404c82730472098c1108bcb0f5610fc19343358b7210ec19a8c870e7e1d042f7862b0a8e2b2c0f484c10e7a18cc11c86650c6a0ebc3e98f4d0fd633d4658859918dd)) (q (ReplayFast.packedGroup 6 0x1d0439f8b270f460e641c7809905ee05fc13680190bc2173c1998b150382124a199c11901b60ccc1ad808b0e821cfc593810f00ca0f1c2e783870b3e127439188610ff211f405b80bf032e280a199c11901161d0439f8b2703760bdc0bf87a307320e3c04c826d00320e1c54a828d0383019c0e042f780ca33d20ddc5e10bae026417b8467011606ec188c10f0742012447c42f780ca0e3c1cc80990232022c3a0873f164e1e8c134817f19e906ee08c80990e821cfc2f085d707320e3c23682710375022e0458b09021d022e04586a719e1064605287ba831f159c0b6417f821e0e84093c0a51fc903de05d80b9036102a607e805c814318f41978234812701240be408b8b9e0e1c049808b032e02642f085d70232036c236846700921eb2049c5e10bae026408c80db08ce11b400d807b012201443238065021e0e8402480a50e760e641ca838f070e3fac1fc8333023a048c049833d0af605fc188885b0e1a1a0c8338a508127419c4d8408b813217842eb811901b611b403d809100a2191c032873b0e62024c0458951126a259c0cd833d0af605fc050878906223eec45d89d110b60a7c25280f70e1a063c0c8837d0d921f2a045c093013217842eb811901b611b4233809100a2191c032873b02720e9c03d89e31352028419e857b11c605fc045831113fa216c1da870d0d02283204fc17f01ee27443c440938bc2175c04c811901b6119c1d3846d00f602440288647021e0124052873f0e7a1cec04980a9013e278c4b388f50282022c53a8a5f079e0ed434c8a6f01c629c405d868118050466032809919d60464660873d0e76130208cc0992065036e351833680cb17842eb8099021e036c0938467014a1d0439f862907c218ac0f486e11962173c08c82f7081e105421e8c3f0c66294c25d8549047215ac032441581b6043c0938c86881f036c0878127190e1cfc06d810f023217842eb8099024e119c658873d087a0cdc20786a71659103e2f085d70132043c06d812708ce32c408c843d066e1cfc3a080a50c5618a417b83e103d230fc52986470d4e2c9a17bc1190bc2175c04c810f01b6049c23380a50e821cfc31483e10c5607a4200861119622b2c81b87410e7e1cf46768c871756314c383843d0f5e2ca459687d10eb200f401d860d05ee14b4252829f0d9a0d541e9c90310850c3e01081ca81b7043c06d8aa90f010b7e15f8ada81b7036c00b822d01b5070608783a10092003206dc5d70dc2173c2b5809901b6338c66a80990bc2175c2368cb10e821cfc5e984410381036e06d8cb0845b043c1d08049205107065908613163d0536007889e821f1df42f085cf091a1abc629810f0d2e026467180a50e821cfc31483e10f922b2c342862b03d201245d58c3f180208f40d9889d0f26075c3ac803b01da0392087c0a50e821cfc5658685196213ec1c78399013209a431581e90e7a338c61f823d14d629b40d986450c2d01260248685021e00b4629410f814a1d0439f810f0c5618a40e0802b07a20f4c291866d0a0233c41ca838703a2140417685cf032e16f420a8c1b18020b7c0a686b88383012430787b0821f012408784fb15fa319a087c5e10732009c0158113021e0f441e98609038105360a6873f0e9e1dba0e0c395070e074428082ed0b9e065c39f8399071e2fdc2a88cdb0b7a0b7c0a687750d521dba087c399072a0e3c1c387811552043c3568550821f07443c0850107aa029408785b907320e5401382170056173c1c38197061e13fc5628c01017e275a024c049045a009c10d81c1071e0e6404c8269000202941ca840f042e0b4c0e6440f845a02943a0873f0c52049c3b8422d95ba070610d838f073202640248269005a2b2c3574049809200b457e81c1159633520e0c0a5009200b457e840f03821d0439f873b0bba173c22585970c55012620781c104360e641ca8387050e012427a854b0a020bb41168591082908b604c876a8093152c20781c1014a1d0439f851515fa08b4024844a8a2b086c1cc8387050e009c28a822d0b2213fc1e986748b23086c2d0454b881e0e640e08001000e029404c85e10bae0e540e5854b004e044c10b812708ce02bc2bb454b814a00040e58afd0a96083466a454b805e103e0e08001014a00a4015802315fa4134116c0a50e821cfc1cc83950896083c31541c1838200ac0148adc844f1d2c11141c1814a000411381cb0436001c65880990bc2175c1cc8395038200b454980270226085c0938467015e30043a6854b1495089e10d80a50e821cfc113822d03822f840168a93004e14546148b870c5609d461b81ef142d08b605287410e7e0e641ca80290056008c57e820f0c5630da113c0a50e821cfc1cc8395044e00a4015802315fa083c3158c4d0c1e3262113c21b014a1d0439f85e10bba173c1cc8395070e07040168a93004e14547e58197022618ac561895313aa239450b80b902722f6a0e0c21b0bc2173c2478afd0002001c65880991802338c66a86970a46164433980ae837b18f456941bb8f462c9a032c7410e7a0192052c5dd0bc2029411386250376180420c81fb070e07041ca8ab90bba178405282270c4a06ec3008b09081d06ee05282270c4a1e1a052c0a51962089c0f480a5013217842eb81bb0be617c42fa8467023208b41c78399013209a439f873d19da30fc6438c6f087a) (q (ReplayFast.packedGroup 6 0x266a042c19d034202123d7c28303c5168631f85a08f5b0c1434986de8f5314ec27947a388aa10da3c7c3dd09520f7a3c4c7d907991e1e21b84a708711e0616682ba8efb00541df40a387f2028a3bdc3290f7d1dde26681348eeb0ca427e47738aca132a3b8c2bb05f20af23b7c457086518ce31c85fb0c6514a61ae81cf0a522e9a1cec3f5200d076e25381db09960e74264476b801e3d5a3b3c3370b4a10da3b2c3f70be618b23a7c24303651d360d481a3072e0e1407380e300520a223a0c5e30bb227242f685ef08e105064ac814113ad1cfe2b28c908e7b06a40d1802b090e038a39dc1eb14a51a6e368869a8e6f31741f48b8c8e6b08e40db4731899a04c2395c1a502d91c9605c8bb28e1b0fb41f38b9681af12b406b46cd86020be40f246cb8032098c0e740e985a60232073c0e7000e03a2364c31901151b1e200802707b509be15c833f057909ae135838b04dd147e21f8a32894b0e441c482f9039a071c2fd826c853f0a7c25283548a37147c2e5851a8d7316d40cb46af8a6e14bc1ee42618b921754249425b84c2096c045425f84b2097c045429986960a62356c63715991a9e039848708691a8e2f2867d0972017a34bc5a509291a560fd8013004a17d440481cd088e1a160f2836505f2012233ac601039919ce38c871f0b92160439787028cdb160438e45bd86d21cb20dfc001037e078a2ccc4af1fea11c2119c233000e078a128c1fd0bea0c1417f85bd0399089e1288233046a089c2cc40d7854a035c08846498c7e0d941ae86c48c8b18fc2d087b307b60f7c0a7c5a3029d189621f83ae8b33006412885990c4a19140e74633800e000411a82330396073c319833f0c91191619f86448c930d7c322c2a3011518ce0e783010395189e3b2881e8417004c10581cc8c4b094400c85990602073a30ec4cb099214bc28e4613805a0f6a2f2c4b50cf9178600981fb0bad17762c280908baf072c1a381cc8b9f07f40e585bd800207922dcc02d07bd168603c843488df129c249446b88de1754235459f8026261a2cec5330dbd165e2d8872c8b230fa41d745778ac6132a1a0c237068208ca0a7c531029d15462bf84688a97114c1fa80908a8f01e431f802d0d8a078c296c23306ba14a617d84fa8a4f08dc27d82328a470d9c2d781968a2b0d9c2d981968a031d9c06244ff86c2065a27ec63f0e6d13ee1548341011513060fe862e889706a40d380250026112a23ec1a3034a0ca40b5444b83f6016a20ac1a903461052217c01d034a069c7e8441585060382207c01f025d0e7629783998b5602421cac563086d0e3e3588aba870f14cc36e43278a5e0c9a1bec34706b70d0415d43578612189a179c2f30d061b2a19dc5ad06d21acc395433788aa2af2199c34f0cc21c7218fc31f00fe020c476431f935602044614311802e04b217bc5410dbd0a6e2fa81c8849b158c264422d88c62a22113c06b04660d7c11a421f8b1213220edc57f0b0a13220e2c0b3015a0aac08941c189c606ee09a812f06063f2a0dcc6351fc501260248a36832301244f7417f80920c7a0a7c04906ad049e024814e81b701240e240a58092400a04cc0490e69024e0249014812301242f2408b80920e72028c24d0465012602486c700920e8c05281930132338c67a80490746029439f873d0bda31bc04880510e0e33b434d9037057e022c61f80578e8e06da028c091009202941d185ed18de02641cc838f00ae09a40458093087610a40284093809201dc67a80930866150c3768227109d024e39e8a670126005c5e98445003e321a049c73d14ce012403b83a3014a0034049901b17a6111464383c507824004273877b09f9024e2f085cf01a20a6c24a40578122012405283a30bda31bc04c8399071e024c06d826d00da0064093805702fe2b2c2a3417f814a1d0439f8c530676183c31490011941049e0528049074617b463780910126036c11c843b0ca2089c40f40db8092029404c80db087610a402885770032413208cc3b3021f3e8c41b405180a21d0439f873d150229f43288a6d103e12743a5821f0d4e184c1ad8297021e1c9206dd03719da029404c873d01b62f4c2bb8a67044611143d28c870fee00841e281cf099a0afc34640db80920e8c05285e1073201b400c80af00ae072c00680d10082044a049c049014a0e8c2f6809118de33d404c8543085e10b4376884f0e96024c0b080db044615dc00c80b281b724346374093814a1d0439f873d15e22bd415d869514ae184c0dc862b19a9024602480a5074617b46378cf501320e641c7830d0576024404982d304d1024e1868049014a0e8c2f682bd00ee33d42ce80990e7a024c0458577043a00640e5800d03b63eac551842d1499024e02882bb009202941d185ed19ea1cf4294842d0aca331416982bf187e064467680930d1a416c41c4093814a133426787e5190d02462ce804901321cec1cc838f0e0e1b94676809101b640dc049410f95ee0d52049c2690c8e10b453c408b809218fc3bb4065911e0ec2024cc1b021e0e84024873d0e7e022c032812707320e3c04c811902fe1d045b38649150209b413480190459019608783a100921cfc045874102fe0464322812707320e3c04c864b14f6024c136404982fe019408783a1009232c404c817d0a4d05fe2f085d7013205fc233831108d905fe0dd81190116) (ReplayFast.packedGroup 6 0x1a6a591c60f16452ba62f88b249537181c574484f8c0e2a6a24ec49d109d1d9e31b87668153008c054480d802a2032578c07715e12a8e03b8aa2963f01d458f4b2f801e03f4011805e965b06040b547cf87461f3a595c3a11ec92c762fb8136959318247654415880218ba0e4c4b5130506fe0e481bf0395047e0148415023d28f651e85f113c617bc51ec6c71226100410385ab147a18ba511c6c7040e2b7c11384871591089e1038a2280d701ac113409b8742026a342c02d1639047e038811e800b001400486848d4f01cc243802b0d4d2c763638401040e004458e4491890e12421dbc487076d191601586448e271c4c7f84af18c762bc2551c63b154519c67e28314894714bc35d422b89460fbc1158670964f12c45934b298c5e2c9e158867a964b1b4434c4b238c1a3c5a590c6370cf52c7e31c8255063a08d258ec1e301ae017a58dc5ad0e4d2c4e31b8b12963309d46e64b178c0a387258ac1fd03952c4e23f8485012211642aa843695632ac434f4b118c0a3cb2587c5ad0e592c36732860d1dad2a563068f388daf0ffc36b86288d4f0f6c35383de8b2f165c35a45e1857e2a52225c44b0bc12c2e21d843291db1b4434f46a78d96121c47686a696131c143504b058da21ad2581c63d046d17862f08af303f6111c0f281cd05420d94366808a8d0b20240fe81cd0d0a072a580c6cd00911cbe1b1872e95ff18ec2f64afd8b9a119a232c46108c92bee6d185f71b3d2be611e822090b3226c42c4ae195c217dc2f78ecc95ef2bdc6e785f11ba52bde2fb85ef1ba1200e21e889a8f1b1e34401448b891617dc2f78f0889173c142f88f108907122c241809095eb226c3cb4af18ad210da224c57908912bbe74186091e412bb637e83b293c7278c4894aeb86ca0a1a322c4870d961912574c6091d01165e35d83690b2d2b9e17f86de8f0b1e142fe85f30bf23cf2571c5cb032d2b6656c85fb0bee17bc7264ad395a617dc2f78e1295bb2b8c2fb85ef1d252b6656e8ad895a72b4c7074ae39d1e17c474b4ae19d9217c47694add8bea17fc79e4ad99ca617c47244aaf955e17dc2f78f2e955f2abc7954ad38be23862567cacf0bde17c47934acf9e3e17dc7914acb9c6617c471b4ac581122b0e3b1879695832b042fd86011b0d2b066af85f91ac92af611f8222945f28bc0444ab98bfa17dc6c34ab78bee17bc6d44ab58486416a557c5f11e692ab62228243011106f62f3858b065e06f42b487d9069e1c023e2c34d0469093e2ff85fb0bce15a42c5832f086e093c3e24aab8bfe17dc6b24aa98a8610da553c755105d2a963038f2c954715a421c4a9b8c1e3a4254ac70514992a4e11e88588f0b1e1477885ef1dd91e162f885f71dd114b638389ec823f179c14187850c6614b408f4a9183c6079c17d82189513183c73a4a819c7217e47284a7d80ba2ad402d4a7b8f2e06da37ec6fd0fa51f163e2870094f30a940454a7585d61aea339c673158129ce2e485d30a2d1196232809093c700b4363820715be07941c789e28ea3005c3a84a718c1a3752537c5e706420af41b28236930b02ac4c280b2868f0d1c1344a6d860a1b7a1e1c669078602ba535c30314cf14d47e54a6587da07c40324a5f834a06a40554a5785d640e2528c2eb03c11bb638386ec949b06dc522c6510ffa1e5251fc565099128ee21d890e946f0d940244a35802e11940c6c18d01650f2e1e584209467176c28e48f586ba022a228c45111e928ae242850d07bd28a61ae835f0ffd289e28386af098d0e6621c87870731288e01281e4829b00940a64a178e3619a21b5c36b032d28360d381a50259278e1e789e3079e29043184a038a0e0ffc2e049fd854a0a324f7c36d0e59278e15386308e2f160438b426584ca097404549d98c1637524ebc5e902f9274635d86b70a6a16b428b49b1871e18c24cdc2eb057116f62de86ba930f0fa41d8497f8afa161421b441f887a107a1cac3b11eba10920edc563072a076c21c49598a72131a48bc57d0121244e013840107b924364bf82ba91f73e8c7a748f98a923d823a1c23d1f221d0a47ac45b012123b60a7843891cb1f8c279489d9f963f3429a83d68f5f04b47e981348893068422446c986ba1b223d1c365032d064603481908a5317fc294454b87e6152a252c2fb09491d9e22a87668a8f151c3ff40a9801e02a2319c0290f5d085631b87a2819f17f400f80ce842708541c8821284a7094c319449f802e127a3b7c06d0edd0c9e2d18326872b18ec1ca45cf8bea173a20ac0710829225e11f8220898317d426046ab80ea1aaa0aac1a702a9216e31f88968f5b17ec42d46f786c61bda39ec5390f591b2e039873c8d7317ec365436f86de1ae234ac44b0d2911f603a847c86af14f41ab42f786160bda1c7c533071d08b62fc822c8b1701d405043338b160cca362c63f0d890d462c7835083270e8c0c94899895a044244bc079086d223e2c3871c90c31b3415c485f8b021c6a42dc01904c6072a427c29706a91fce151836503ae0a1a37bc6f70943169c3964449894201fc3e587f30891212628884ca908717442f18492907b17c43688628904b17c4368862a8ff32c3440947f7834606940b747f5907a1b3a3f7c6071c951f6615082708fab0c6415d47d1883212d425786688f9308ec0d947bb8c1e182478347b1833a06840cd88bd00aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4163a9828681eb06b45ee82751849034e10e893a8043059403a86a102ca0dec1b9819f033a068401080f5037a21ac450820b016e034c081810515ae2494027804d124e248413c879110461edc33d893084171a840de80f500420d9c0b281970b9216a42da8171065e0c7438e893319e506f6105802106ce05940cc815911c6034c1528237037a027411a85eb0ea60a3a0dec36711c60a9406981bd022108de010820b033205941b3815911c6034c152800f022217343d1420b82ca1a84010820b046e067c0d0886501ea003400a800f02b622cc0cf81a1114e162c0ac8351115613f445c846b0dce22b43258ce8846f067c0d0802306de162c0ac815b117622ac45986e919e5082e01083670d4205940cf819903420d3412a800f049608dc045802305fe22dc0ad820b1165095607a802106ce1a840b2819902b6004411b8023033e068445983670332065c1b7820b02b217242e685b3117622dc45588af0f661ba417f846d134a22b431e841d197108de02d82fb071d082e1ba83730b76067c0d0852306de22c40ac88bb11561ba4354831504521c8207ac02106ce1a840b281990c7203d43c58237046a0a8412a808b05f6082c008805b004a008c14742298f82218a105c0d3093206f62e681968043008407ac32902c900860b286a111aa06840cd819f1146067448f8199127e238c1e980f500420d444a781bd04521cb449c85cd0b4e20c44a4894b0dce191c67441bd8d42066c0cf80f5033a247c010835102ca23540d088a3033208d45a5834d04e20bfc17c82fb00262534105833b126e2e9c2fa861919ad008607a81650d4223540d0819b033e228c0ce891f033218f411a8b4b04720d3404e827105fe0be417d8013041624dc5d380211606067c0cd894d0dc2170c2df837906ea06844a7833b0fea2f5464486230a3e06f465940f587a60684350819b033e228c0cc8165033a247c46a88e3054a24fc2e185bf06f20dd432186390f1608d45a582ff05f20bec4a6893701ea1b843de894f06761fd430886230c3e25044a5804f00861a8a07ac19b033e24f44a681a11146035c0ce891f0b8616fc199894f01ea215c7fd82f30d4a1ca2199c34d0b1e0ccc38d801102e6168409985a716790f4e0d086a10336067c451819902ca067448f88d5127e17142e1837b06f225444d386430c7208d45a5834d05fe0be417d894d127a24dc33886e50b1e196c38d894b0cfe187c33b83d30d9d1b960cd819f05fe0be44a7833b0dca25d467b4671833e066c321893f0b7e0dd41b986e10f7a253c07a867110a11ef60cf819b0c8617141bd837506e6196c4a5861f0cee1ef418a49a7833e066c3508951033205940ce891f0342228c46a88e3127e269c11a8b4b069a09c417f82f905f6004c5d38a210df62c0e2c7871e9443067c0ce819b123e0d444a7833b16b1269e0d0819b033e228c152819d123e18f411483511272253c3728ce90c96191c4a1894b096619ea471c2370462179c31c82ab069a09c404582f9041523560cf819d0336247c1b2835d06d208dc581893f12a218e41a8894f0dca33ca350c165033a06640d0819b134e28841b2835d06d201d411b8b030bce17ac31c8b4f117a2354471811b023a0d4446988db11c21a843438b598dca33da5a7c01116b128860b2807514412d2e11b8235054a0d340454a2182ca06644d38011033a06840cd8a21001a00fc45e8329146f046c15d4a2183320bf42f589a4934f0d9c4d381970b5201d419482bb023605c24d3c36705fa269c00885eb15ad269e03889a586521aac15d80490469266625c8b4e82cb0594605499785aa2d2a1c7c34d01160aa41c7468385522882340c2ab055e071a1c7c2ab00b505960b2811718c5059600883a502ca0aec3ea8811146e016426584c9152e31c41c7871b0d02058c7aa85228d0306740cd833b023a265c4d3868313490cee0cf819b1f8224f20b2c3a5033e066c16782d7056a31c45ad855d0ace217c63a8165067604a408d84c7128e253c1c7868112990cee0cf819d0336247c4cc89a702461b94263833b13510596008836702ca0034011819696b70ad426584c9025205bc0b8806f0a452d6601f800c96af067c0ce81a10336247c02588bc94cf130c0b08131126b0bf45334933833e067449789330dc624d252fc2fd1f9528de008819d0342066c0b4816102ce0034096803f117906360368a5f012211440c648f585f223d2050c2f9014228dc7e34b5585c60b2415c4b4184b6090233ac63f00f20c8414082368043008433a497f92fe2d020dfc27d037d240e17586bc900f0af440382ba8f7b240c3de47c580ea1f140b5451b8a36146429883da84e30aac04e827096a705ac124c367057906fe0fb81be846709c431c8236837f092411985e7037d2d46194807504612d3e15981108467092413e8232969b000416a82b9169714a415d4b47898e00042fe8b38968b0d94153808a968702b425680d103892d062978398967f15f429785a301212ce659c9006967b13a42b54b3b887e108a59cc3c5029e132259bc5a70995177680383c10a5e177244ac3fb112a18a259ac16b0b5205c2599c4570781083610680e89663037c0b94b258bfe17d47664b1383022612127c077162506f612781bc95ff0e8c57f444b804a112a127c079049d076e31d81da800b17d4002469b8be2) (ReplayFast.packedGroup 6 0x134020819d0342027446440d381a6219c46488c3119a232c023800d02c6230437488c10576048c2a684bd118d034e01f80550222126443b82a5135600344d9821d02c626f202dc05b0a2a0114020819d0342066c45e87b100a6042c084899101a61844310867d1345034e0ce8041033601140d088bd00a6042401f87b100b6003c010821b0062034c0e88aeb132a09d45fe40d3833a066c4c888750b8a170c1bd837903e61e843e183ef078e3ec4148405b80b606740cd8041008a0684069803f01ea066c0ce887502f903d6291887b02f9034e45e85231191016e0228041033a068427a804d00b6011c01f88c3013b2314030c3c91939016e02d8041033a066c43a824680b713d4026804505fa01040ce819903420d9c0cb836f0b52203c0be888110ce21f443c8055021221dc045817f07920d1465386e310fd013601383de808b067c020819d0336247c02283670042148c496804d032e17342d9805b00d206844508109125621ac10d8061020a2492030c04d033e06740d088a110d600343a980270086249c1e48beb04ea311202dc19d033e0684450811109320abc4918bcf047608fc61d8cdf0bf6072a026c19d033e0684450821b0b8a170c1bd83790062004c007804d009e266449089271262188402d892304aa0bcc26a823b105e2ec43aa81f303a209d4145892480b726644988621055609ac44c8643125613541e4882d0f860fba022c19d033e01040d088a10336247c063802310d60dc2020c0d3030201041b380210b86067c0cc803100c20be41a4808b02b60ad402d82af055611ac08182b30a46055c00880450086065c1b785b302520b4c04e8255023608744bb895712f225ec07a897c8237170c0cf895512d225ac4b6897101eb18841e4822a813b16fc1ba83730b76067c4b2895d12c625844b384bd0dd2153202dc01101a601041a4815b033e0684459802104360ad41b3819905f2022c1ba83730b760274151805b004a008c145409d915603d41c7802306de22ec374872304520c4a030c09d008101160228061054a0a8c02d406180c2003207ac8a9114e087445540d38082046c04ec15905750186437821d10e10116439800c8083008410d819f033206840cd8045114601840078187013a03f4084893901a60094575893b043a24fc47a80410336067c49e8939126e071c07a40d3833e01140cd806100d2003c436800c80c306840cd819f008a228c4368021043601840d58013094a034c49c834d03b20aac321809302ca067c0cd804500c2004c010821b094a068445180d312720aac0cc834d01160da44a88093127e11ac49d886d00823fb40fd835112921ba4408903518ae09d460340d380c2004c0d0819b033e0114451886d0042086c0a18041203e24fc08e80d2828708e403080130042086c25281a10336067c02288a30332071c1a4846b1276087415a893e80c301841a487d4823b01040ae87f280c30084022819b033e086c08e81431272004412a81a1114621b40cc820b012623d480f82fb127a010c49b81ad00c22502105c021008a066c0cf821b023a050c49c801104aa0684451886d033224fc10e893b08d60be417d893d126e06b40b2c0611282010c161815d86a240d2030c19b033e24dc0d088a300620f8417980611296008c4cc4143869a099a08ec1a10336067c02288a300420aac15282af056624e449d89371296095410e893f002206840cd819f008a228c4368031203e010c4a082b505e606b449e40458042086c0088181030a060c08d811d008a00fc0a1827902ca0aec0ae82708287014c08d80110416071c2fd81d8808b050c08e811b0022170c2df837906ea06840cd88d311b62384343823703560b143dc874909ae01145d38117183901160cd81a110d2004402242378236066c0d088d30286238408e88db0d0e21a40c08011046e0116022901f146d0c561548266846f00842df837906ea06840cd88cf062a234412a81ad046e1c4218ac021043616fc1bc837504d6190c3e387108287046c00881a10336050c4348315008e0f4a18ac1a10336050c18a88d1023a236c434811b030606140c080110042086c2e285c30062235c19983a9008a0f4e80f82ba87532e9c0e6865d0e3d0cce133826b055a0aa4321866111be233c26a88d90c4220b41d487c307e10c560d0819b0286046c4698869002208e451b901f008a233c0e381ad18750bce1bd83790c42135455381f48287047408d8183030a060400882fd0042086c0cc819b00a601541e981c702ca11ac179815d02860c52179c03f00220084138c333001a0e8c1cf841c8287066c0ae807702860bcc20e827088d70d9453c41438efa12cc0a1416580aa014c01f811d030a060410d85c50b86066c018816500ee01bc4cc89d513b6277c4f0862108d60fc43e1882d0f6d11ae1d383a913ba1076259846887a700440ec82ab0cba082c13342798556099a138c271075209e21a8c15f00190cee1ae82ec82cb066c008811b02ca0cec1a682ab013a014c0ec82670bf6073219dc1a1033621a400643338472066c025805300aa071c1df82f306660cec1d4888700190cee444800c86672214006431593e608744f242f3977e08ec616427993ee08744f4427193ce08744fa4255847a08fc5db423790ae3f9c162420b80a6046c0e641bd8c02072a0b2c8830019)) (q (ReplayFast.packedGroup 6 0x1e9c7cd815b08e60ea43a280c3018204e4077811706c201dc1a68b9f04760e3c143895a82b701ec10d838d072e0e140ad84990c6e0a341368bf9047e1114525449980ee10d20adc21b072e0e141468498807709cc0ab832f0076056a24cc07b018202fa0adc07b1832045c06080bf02b511b61b08c9087e3306408b836118910ea60ab8c19022e056e1b08bf28183086c0ad403b88e6055c19781410ba2178c24a827304360e5c5ff827518a21ffc01681e305d607a4677803b1752288c3028cd28077177c2e880ef018200ec1f085c106c21462060cc19035206940d3875b0ed23d340608223081e04e4179c0831141055e197807b043605042ef81a903460e342f1839700e61b2c1d4827301c2008c2088ba9193e0fa40ab82f287530ea43658c19022e1cfc11b43a9844a1e947bd87ab1f4630640d281a7022e0d841a6823b036e0afc5068131002213344c38b9e86f7306408b8361178d0cbe10d81a9034a07cc0588bd082830504034832f06f610bc5dc437b861a1fdc0fd814100d2000c03a836106e6150c0cf832f075207cc1f8843f06f611ae2178bde86f7068c0d280f7881e0dec2078c19034a069c09c80f7083b01f4494440f983206a40d181a711b204e445643f1885e30c21d4c42f185d0cbe18687f70a8607ec0a0800300d201d41b08373033e07cc15d8397070a0ea45e08be718f608ec19782bf07d741843f343a980d20afc1d48bd0879317bc31743a986c2150c11d81b70f2e3d9c59d8bef00ea174403485e30eda082a0cfc1a5034e31645de8c61087e108c3f38f5b033d082e1c68397035608ec13381b7017e1e54139898e82830c3410540958bc6177c2088c190c2207b404a8141146107ee3fb85d1034606942ec81fb0ad5051660c81a3034e05144f5813912e5051660c81a3034e051409d8942871f00443a94387899a3d7a197c28d065d0dee4ce807d13b90de62f786ee86c3068c0d2836086e7068c0d2837286eb159411b437380de05aa1b0c56500ee05b21a8c01f141905060d181a702810cae19582bc834306845c0434d885e30ca19ac1eb036908de0d181a5046d07be11d8f68833307bc0cc8c4a806b286c473803512a907be0f581ef18690cce077823b11d102fe0d481a3034a02fc26c8333149601f44da4333817202f44ff432f8a86108c2128473017d0c7e21d833485e706a40d2831f1386241403e8a58858b17d458a42c383e602c213cc1a5034e139c207417b88aa05ea138c3f70fc107ee03b816a817f06a40d181fb04e209e404188d1017e23a213cc1a90346069445f80bf117909c60d181a5010202ec03f899283f7098c03f81fa84c706a40d288f10106231212bc56b02d908de037816c812b08dc04a8c7684ab07f40f042498876141211bc09518fe0fac5c8422f865a159c3fb422b993e11e46574229807200dc454420b834606940b541fb834606944db80b9133d07ce21781f283eb17442ec832d0ad507ce0f98397071a099c0d481a503ea01a405641f5872e0e3400b826683e70e5c1c6826704d200242318c8483b317440d181a50bb205b40b5832f0ad506b615f890e801311f400441a1822e2e7a0cfc70f076506762f185d9045e119a0cdc1a30e5506660f881ef184d061e08b8bc682bb045c5f940098012056a08ec3a30239056e1cb838d02af10bc13340a78bbe17440d185e3032100262178008812b1c345d183e9192d0026004838d072e09a422e8cae80130e9c11c843b0bc6176420d846708d2098c12b86570cbe029c04a815d187a055c2f6800902b6106c2e885e3072e0e14246874d051a078c0f481b314a61e5c3ca87371ece3d3421182230a860c343fb417f9986059608b8c1882bb17642f183a7083611a404a80a708ce095c131843b083617440d481a30bc60e5c1c2828902ba0384073802b0919057611c8c3d02ba31b45ff8ba918a2284c0b1cf8f1319057611c815b004e008c64f8c6d17fe11e40d8827518a1056e0d481a714f9055e1d08fd4828713ac2778090823b008c414411b858e0ae208ac5ab0a31041621f8f5e81eb0d8412440d78996132429785ab0a390356069899b0e7a0b542ce84c681a71b741c38958818f079415181e6813b1c6433684e10e39023618182b880c314d429d84c680b71adc48180558a6629b2026c1fd0119012e1578114808b17d43cd404186961c6a010c011009a011401081a10082067402588670a41012e011819d0096015406a80c7001a0e841d2887710f2016c1e4887b0b5e14d428b405b981a045c6474053804601bc1b8404d808200845ab8023033a066c43a902a804301140208021033a06840cd803100b6013445e87b100a626644c889a30c4201844cf889901ae0aac4ca8993013a1e7441387b6813b0dec1bc81f303ea09d411d8bb080c318840d0819b033a22f410d85c50b860dec1bc806113520da404e849d13fa265204ec36905fa20b441787c30eaa0fbc0f983c903a2268435982ec80c318842e2837b06f20dcc2dd8355104620bc42e87551f7e18340f9404d80b6011402080210b7e0dd41b985bb033a06841b38523032e0dbc2e685a90022034c0228367032e004429185b3009a173402d80410042067404e803f0222126415280f500c221e44db89ad001a08740b189be81eb21ec4d789b9001a08740b189c0813b0d9c0cb85230b66) (ReplayFast.packedGroup 6 0xb5c65f8a4d0e0e331a03ec07f183100e623e800900fa00e413c815c80ff020c0c34039801209e40c7803900fa177c2e881a90346069404083610a2e027c05380f91402268403f88dc814f06a40d181a5034e056a04fc1a9034e027c0cd88b1034a069c496807f1301027e09c8c18810317442f181f3091e08ac04040399832045c004803904f22f1a01cc09f00fa0f1c01c8543031a07cc05f85d10bc602ec2498080813f01f40b2808317e501f60d181a500de05b403e837303ea020e13c80088103069407b8263010201fc4d6407d86ea05fa01cc0390012306403e811704f2324203ecc19027a13d405385b908e6020c03b807503e601bc03481a9034606940d3819b123e2524451893902d201f449f8bb3177a027c10e8500814f020c03a81f3001213d400389d300de01a400181a7035220341c981a5072e0e141438217037a029c09f80f9827a3062041cc19027a17442f1808308fa03e424980fa827f2484452895312aa3f6403e872481f707cc0d380090352203427a8397070a16e414380fb098e06647d9813f00020ee41ec413f80120e4c0d481a3034a0e5c0d38217037a029c49088a512a61ce40c840fb834606940b581f502d903e60d181a502d6069423e8083034e30640d18397070a0a3409f80f9028e247a07cc6f70012306407c864308aa051c1b08009034a06a407d841b18320e4c0d1838d072e0e140d388a312a2250c399859b00fe112427b8a2481f30e5c00481a5035203ec0d1838d034e03e41368157033624e403e8bd08337051c60c41578bc60e5c33d81a9034e22d445388b90c8e338209fc009034a06a407d81a3071a0e5c0d3821511662524497896f04da02e40c88964810711f404140c18c020c3a041c1a9034600ac00484f513a6178c1cb867d01c202dc60c81470105027e2128bc48107068c0d3894b0352068c0d388a3034a247c0048397070a07cc14489390b8201f419c809f0aea15e44a383b5128500e660c80390106045c236408388fa00e403b8361001206940d480fb034e2034365815d0182068404180ef001230640d481a3034a0e341cb81a7206207ec0b28c65069a007c096842f04760ad413388eb027e2342060c009034a06a407d837a81070d84365815d01de306408b8361034a069c0d488a1001203ec63280c1114e08fc0418cbf08aa22b201cc19b02ae00e20cdc039034606940cd806f2061066e01c822f03360594648419b801206a40d3880d03e6002460c81a9034606940d3801f1ffa05946328bf3178e2e7c077834d0476229c09c88d08073002413c80388333002400d819c832301f45d94039834e00240d485d10bbe00e428b880d0bb215ac0d185e308fa08dc0c881f302ba05945e38c65173e0d34077823b11e505760ae8c18807317442ec856b034e262460c81a3141e04fc56a87f7056a00e20a2c5f908aa0cdc00183c08283005408e40a783322e8c5c281ed1711025622a86370cc500ee11d824318d100e61a880098012050405383a300721d042ec85e3007211c40a081a3034a01dc0b6842706c240c40fd80a7074630642ef85d107260e5c0d3842f0bda17dc279812f0262000400882b5083208640f283db022e0fc428b8cbb012a30ca004c141007200ec00485df0ba2178c0a2418d80ee066a053c1410072178c2ec8637085a029c2384045802601120a2c017031905062ec85e3007211a401d8017034a06a40048ffc807700ec0a28bc1002e00e40a08145178206760d481a51ff905162ec85e3007201ec01d8468828306740f940398072051460c822f0281051601c8af1028a00e40ab81f3045e06a40d280b1031f061c60c4157834606940ab41458072068c0d2814502af01d40c781d8828b30640f980bf028a04e40cf414583e600e421f84451956051411785df034606942ec81a709e604bc0019030817f055c05f419f834a069c49481a9034e257c03e88ac82af06a40d181a502ae267403e88d882af06a40d181a50106020445e41458bee1c4a01cc145007211f40d481a505862ef20a2c039041611f46308157087e06940d382f30a86108c3f38f5b033e0dcc0a282b50e620eca0cfc039041611f46308157087e01ec5f1819f0022103c0778b8c85e7068c0d281a70fee05b4001879f0289082e01c8c1908fa0d8408b8c6482b7250c451807f123d055e01c847d18b100e60d481a5043600e40ab82c31781055e01c821b03e630640d481a7085e30bc11d80bf0272055c4534141822e31f205fc1a9034606944ee899300fe234205dcc19035206940d380bb081e04e417988a68077306408b836118f900e60a0832f007600e4657821b03e610fc0ad820b084203dc3f880bf0e963ea2105c1a9034611cc105823701ce150c1398f9d1675082e11d846a82b730640d181a712be04e44ee40f7835206944858a6100fa271a05fc1a90346210c1b9806f01c200040a282b5141900e601d821b03e60cbc0a085d10bc602dc01c8273092602fa061c23b0e8e1f2201cc21b03e601ec0d481a5034e089406187ab0f4a11cc7d18f7b01ee10bc618823b04161f2415f8a0d026200442668b9d076203bc01c88a681ef068c0d2843f01ed030e60c81a5034e08943a287a702723e6c0618157010210720abc1a5034e248c03f895e80770cbc03d821b028230641cb8385034e0e8c0ab803b044a))) (q (q (ReplayFast.packedGroup 6 0x16fe25584928b77090c11d8ed08a17142c04845b98b5a1cba024c35f009116d615490048b67174c2ed84688b3b15fc2d180908b372ba440d883c8b1f14441eb458b8932157404845818fe21d2c3f38f7b137515e64cd84d985d6136218ec07506521aac18e82348307060c18c816a849f093c26344138022104a165c2cb05a2022a27cc00f165504c616b82bb04da04c402c43d98bf2115419b876702850826242847f012214e41ec41438fca13e42548142838f022c0a78209038d15be21f80828acf202c22080ef0fce3de440b454d86520e62133c53904cd152e01681e28a8f06047fe43958aca01dc219848508fe132426583870a5e1624048428787ee17cc31486d70da614e414340bf890a11fc00f8143072a02fc1e2435987ee0d62295cf791eb602241d981750eed14a6121891c8a4f172c2e98ab28a43002c59a45158e664062282c5330a390d9e1b3808a83db07ac0f68d248a031bd433644fd8b9a176c28b44fb889a024223ec47d0f7d13de15c84d984a60af226ac191033d12f603b85590b9a17242a284330c6e11c203ec47f00f912de35d86b706c62c3a129c0c703ce1b3412944a38be6067a18dc2cf06350c460c08310893b11141218845076504c6261816102610ac61c889cb0bce08ac158862e8933132c264848f8a1a137c0484483803e180423ec2d301b7036c15c447b93360bac15e86f700b50d662f983dd07b6069c2f98358822b0f7408a83da88db12c40cd446b87d20f3421284f50a862a7c1d844658aca0cba228c33908690d0e2c484f2856f0b5c15c42598892046c16982bb05721ebc1ae80db0686024c2fd82b7037e071c0f18259201d078610081e085ef0bdc4e8444985a6266a217c1810f5d0db60338a4e856f0bb40fb808a85473a940ebc1171bd5070e0e1836d0236075c3968b0f0e52172c1758a750b9e1bcc36f41d7865a0db408d81c305760b3416a808b054609fc15e82eb08f61ca4217836f0396000c0b941c386da046c150808b069e04f40a782410092070c15b82eb03ae11ec39485d70bce1c0208dc2e1023510be2f385fb0ce5017e103805e884f000420ec5110101014631c8050881f16942538090881714f436d43598b56066a0f9c5f3002a244c2ad83590d8e14bc2c285ab034e02420d7c3f70be614441ee83d7000209c40f984ca800b17d400285ec822301b40ae40db86ba073c0e682fb01b50326300844a811f14e4251405f95be00941cf840b002a06bc02f84b30ea60324047811083bf09fc0ef4407888a08fc328439985760e6415e43f193a628741fb85ab07290f6626484c70a9e142404843cb8b5e1dca185c5fd0d3e0e7c00f80cf02660aec09a830b008e407a1dcc4450b210ea611d822087330be436284fd0c9201221cbc43f10990e5600f83c1200e129c0a143938c1638521c6c4cb098e150c2668f60870f05b427f8170870b01a400b8181101e2cac27f816c86f7005c0c0829d029a093a1bac6091e150dce2638543070d0d867d18f6707960eba1a8c445048614aa19cc001067106462b2819109950d3608080ac867f154c54b40818102132a0c8c5e70aca01dc0c8433983022d0a197c4cb03230644264431d85761dc4024430f80ea028681c80a115b5044e15882fb0115010e25b804302250c26003800101650bce2ed85330b821252161c37f07160a32088c2a502210a2621884330bce000c1e242878be609c47c1876500020c244e589d2842f08fc0db87970f2a3d9c7a687fd042e108a13cc35d01b5002600486f284db13a42634267880e1f82132c6d30121098e18585411f95011e0238fcc84bf1614257809084b7143c2654253867e0d7c045424f94d604ba11bc3370bf2085404f817a845f136c048422b8bce273210bc23f102a1b9c111418d89ca0632025c4ad0095082e1fd8090840714dc53b419f803e139c0cf41fb8ace40e45ad881083eb16e43c785a5012107ce2d2857d09b60594048809f13f107961f484790729076e11d81b683b316a42d784ca837b0c743e241a983fe080c04541a7894e100c1e041a5874a06e207cc01d01f1067e0cf84c683470af415c8a29067e022a004c009132d06860048b4c833f002459c419d80122c020cdc0090bb9050e0048142833300245a24191801225fa0c7c009073106360048b4681430024050418780122cfa0bfc00916810016004800482ef002423241698012093a035c00900d50596004848282bb00240ed415b801211420abc00904c9053e004825e827f0024364413d8012096a093c00904a503ee004814e81f3002429440f78012149a06dc00909f502fe004854a817700242a3404980120122053c009024d029600480da813f0024052409980120262048c0090121022e004808a8107133c7af408180120f7c2d2878f098e289c48b405d801201f450e8fb3000e017203ec3f3089a10d400383da80bb2cfc21c403b801211542fc8177077a000c1fb83f507e61d9c10a80910b02198c33582ad0bc900e603781950add00260d281a9001200e400d8069015611f40f94039801209e460c8117007601bc03a8007000601f401c843b001206a40d281a7069a31945f9812d025e08ec15f83b500ba2e7c0db807f9586246a01dc07d007210ec0048c19034606940d3811702da05ac1949031010607d41a68ccd003e04b422a803b057e) (ReplayFast.packedGroup 6 0x46c57982d30f7e05fc2cf41f5805a07d20a4c5e90bce2b346b38061848a36b42fc80610686052413c86091ad5091603083430292091430482791ade212420e84270a22009c2638cfb099a299415f8b55057605843d7424584f21824278422f804e0ff41ed84ad048907be6d685f71b6505266da8605068504ce2ac854f045e131a030c06108ee07bc0a485ef026511de303860500c2125c6c88d971b1a17dc2fc82eb1b2a360c27b82b9099e009415f8a6519fd018603084771b2e36c42f786071b5511de3058d9280c3018423b8d910bf2360a23bc06108ee361c2f986071b4911de2f785f90c0e3612030c49700c2023e012857880cb130c37b890280c3125c4cd847b02520bac04782bd061a15e40148007057e19dc03082ff00ca17bc02d8a6d06de11dc35d40659b2234046be83e9076201943e981e91e9a3ea4528447b892e15e40148677098e11ec27a8d911a02352c1f4878908f206446cc467780c20e9c24b81ab099a132423d860305d615e411382bd00020584127447b892e17bc264806108f5125e24b8d7489e3045c6a644978c1e364a1e9cd8d022e354a010c02116f10d0e6d685ef1b4d04ce08b8d54823f04cc09686af068501862fb8d570bee018427484f080c319fc0308677023e0afc2fb80d309e101862fb80611b22009c2f4849700220b5c1e98134892f13a42fb84f11aad034e26485f70be20aec24b80d280c319fc33d8afb078e018233dc5f70293045c6ab411f8bee19fc6ab85f7023e19ec1f6814909e3045c6cf4149955613c43c9875903e200f40a481308cf72ae46d785f91b1519de68085f71a0919867a7843d1089197625084ca86170b5c185465b80060cb44088569024a05c20ffc1ff03bd195e16787d482bb01dc0ae46199ae218346d544d1857a2d6c15d448b8bd2179c2158da5159a358a215c5f50bde35920f7cd9d0bde367a0d8c4d107ca0ec208fc11f15ee07bc245865d159e11e40d886190f0a10ac56e8ad3022e2abc0c0814d002e093c32d84cd07d2079452e8788885707bc307848a83df06c430c811f15ee2b640f7843b0856009c016865b15ba0bfc5708275093e08e430bca131f1e08820f7c65715b2185c56e842b004e196c0f58ad30002001c0f782390362186408f8785022e2abc0c085ff049e0e4426681ad0f5d185e016842b8362275c30c41ef8cba2b3c56c878503de2b74016885883df1974567811f15ee1e1456c898d0f561e9444d8f7b004e284c32d41b1823e2bdc32e8acf0f0a2b6421f81b105fe2b8411d81ef0916009c32d891b0ec619da0f7cad905fe2b8411d865d159e1e1421f811f15ee11e40f78421061a1f343f341b18cae10ac56e811f15ee09d40d8442b8cba2b3c3c2843f023e2bdc56c842b0cc2122c23c82ff15c2185c3e4466195b21e1432e8acf085619b432b442b83d2078c1398657036319745678785087e047c57b8ad904760ea40d887ab08f2226c245411f95b2198456e811f00522b8421587970f5619ec30c87c90cfb20ac1d4467b8cc22b7401485e90ce110ae32e8acf0cc22b7401487850bd210ac21f86190ce3019c568442b9f4610ac32d865d159e198456e80290f0a226c1d783e9091510ae3308add023e2b8456c85e90ed6186433887970f561f2421583a88cc317a4330865b0ed6186433886570cef1eac3cb8ad90ce708ec47e46718cba2b3c2f4876b0c321e1421f8fa31ece0ecc26684230a8629542648aae8cc3195c307848b00562b640f5865d159e1e14336861916562b643c2865d159e07ac330866d887e2bd43e44661802e186232fc00f049119760c88aaf022e2b4a32dc65b0be217dc69f465b9a8617bc6a3465785fe2b8230ccab71b5e17c46d245ff802e2c4a17fc5e700ea29bc18e42538052094a069c4c705721a7417f86b101a501862ff85f70be20b5c02c826d0c3204c415c82bb0b46018424b851d0d621a72325c7d71515192629984b30b39191e01f8a5e86030bec18082b88c5f179c10286d50d760bc431785178a62145a321c445048601fc3a7408d85fa023231ec069165909261d18fb0815702ac05682390491187e30f8e3d0bde38fa30fc5fb0bea3c1230cc4e709d2180a2f2c32116aa022a0d1cf7301ce00040ac80ac818f00b406388610345178e24480908bbf0fd428383dc845317bc2f889e2806b18bc5938628806700d411488f7006625a22eecdc3139e3a9a127c24f026917662a7809089431b4458286bb06d2128213cc02d0af107d62be86af03e9036e06d82ba81d300742fa82d30f7e03a415c8279039d13c60f881b480ab1a4402a42f38a7a0bca19cc069067100e62e6803880b70bac02d430b89e20c2a0fac02d03e90d7e1918b5281ab046c06a417f86be05fa2dacb251595151e18085b48a4f149c20743f1802e151a0efc02903bd032600a80c885bb17cc1f841a78be6069a07cc2dd01f100ee31b803a812b17e404a45ad80362cca225c3170f01004e009844a8a0317c4476427985f609e224bc3450a01103e2bf840e84bf14dc12f434b8da217c434c834b11d90bc635d85ad0d6d014613e805084d709ac1548aa085830e7c4844293847a1e5c3d581b3036e088c11082f105260b041a984968baf13f40c345d18d7a1adc53984fd0b5e14cc04845c58c7e1b0a10cc2431425084e10c821305f61ffa2e1cb290c51)) (q (ReplayFast.packedGroup 6 0xafc19a87970526045c0a9802b10063b42149c3dd1d6100862ce860f0bca1acc03786e1102240e407e82d70d82107c01585e300422dec6808d0510060a4a20fcb951a6a2e6420f8d328d832044164831b00de0f7467f8181002e1aee1af86b582ae0db404546b39a3e0f742f188111a4e33f415f82d7087a090c69584cf20c516760b981171a1915866918d371a6200ac1ee88111a760afc11e880314f5155e1d08f62897f01bc2b0819502d902a630780a883ab045c6a740fd84760cb421f81d4815316742f2806f013612fc1e98011102201bc5218181015203f42ab856106be3ff4056809101321aca25fc06f01360cb425f8edf1d5610fc35a44bf902201bc04d82bf145a10fc25f840c8d6b08ec0eac6a10ce6150c3b181d502e112fe11d86a1097e418a359c4af165d1abe2b48f1c8d53045c6f746a39dea045c6ff46738f561e5c339452b8a561e92192c417064a1a8659d87e70fe23dec3a5867285bb00ac16e4403845a118c20181c48d3f128c781469b8c1e3b8a346c561128917962f281fb0cf7182479686618c12241a2f2c5e503f637342f28a108cbf15dc76345e58c1e07ec2f28811057e07ec187865f1d8e09d431d8f328cbf204415f830f0aee09d431d81171c2d196e01382468c773e4c57c45e587ba16c650a8f028b3b05cc78e858782e615a608b8e0a843317e40cf41a58496022a0c3c63b074605e40d2818680ff090c03f821882e715a40b94577822e37ca2b4c569154601cc1d1865b065a2cc4815440d822e37b20b9c0770ad22a8c31d832d02e616c43814173a0720cb44a2817282a70c3c6f6405d803e17cc02e8270815310340a980a88ac718343048f3e80bb02fc02e44fb85fa0bb2124c01704910dd6306837486e301cc1ec402380460dc2126c0270cbd061e12685770ac618ec424850d09f6161c38081870df114f67b38424882f08ec21f8316878b0bac1e2802509ed0f16175857905720af4247800700020c1439e83210292294407b85e7200e0f14257853d082d0786317826f057a0c840a481e10bc914ce36d8abb060a0ae220ac51d0a661a620b2c02904fe2402069c2d709d2034a083c50d0a0e0244016816504fe041c0724207840e1052111c43f047627c4111880104b1144e04883fb03cd043e7a7810f0d19123e25b82bc8367090c52281b2883f133c47d8292877b08f413a83bd15f10fd621e841f099a19848318705057e1a6a1decf8f1425028e1fc84e70146009c2898a270a1a167433d428793920fdc2f986530cf20fd424783bc82431d94090828714fd1a761cf85f91fb91a4621f889a8b73212c41a4517887a23fa204c00f081113f61d2837887bb17bc31a813685e310f411e8581062e0c9421141e7805616e41ee419b8d6e1aec17889ef03ce13f428b819a8bc7005c59545d985960aea241c4830f7d0d1628083450d35173e2fa85ec88fb007423e425584aa01242e740a180e202822dcc16507b5169e2f8813688130e843ab440588121012032c4cb00ca131a2d0c08b04020bb22c1c5a70d7913c66ac8d930a0636d21bbc3770a0e149a0b2c50702c9137e1fe8090869f1ad457386bc80fb0fcc23f807d09be13c21a2c345111d051625584b5028902ce00d80b2812b17e431b8095042a0d3c33344f18bce0f02240c4810bc50d3e1a7885e87f3007c2738a69077e0fe400f83f509ce14341df83f3079e126404885830465137e00083da872b01dc2b283950865027e2d0809f10b5123e26f858a87eb136c1fa83bf0002289a104c2090b2d099e4e984530002099a227c7071df9066e000819a88633c6478787071e290a26283850d089e123c21885e70511123e283847f091e13c2144c50d0a0e113c14483f30b72287a144c50d0a0e113c2478497051110c603e8497086116b62d68d9f047639122d6c23f0bb23582053c0a70b591a1e6e680ef1a790e5624383948b7300041e0450b87e6401c1de80010a15144e1f980270efa142e2538a1e89f72afc2dc8a8688b3144c285445387ee17cc2e140fb878a03ec8034405880a0242227c45309f505a603b818f0c6e01dc0b48434831f18dc22c844f0b3a063a340c5ef0cf227320c3c5110b7105ee31b803b08aa01f40c382150862000c1e7817a8cf72a0c04846778f1a204a325c7f10c950dce28883731091186626381f5099517de424851103ea131a2f0c1171be108ce09a8233025d11de22284768ab311142ac45d9848608f46bd45598dfa0eba278c497099113663838406892f15642ec448b84be132223dca2f075d11de7d288968857045c6fa423386062272118c36506ba0e0c1bf8233046107de0fb81f90115109e11d8f95107500de11d843f006e0ea220fc5010bc22ba21d6c43d0ca10c5e1d990630fa60afc7a6890c84fb0b5c15d40378f561e943b18fa31ef6021c1d78037036509660db90630f2e13347b389fb0991091600384d8848310f47b5841e83df186430286091aed07766ba860d1b6905660ac8d770c1635b20acc60f0c1a365a0a4c27d062e022a049c24105750186030848b029235943048d7302fe0524030848b0c1235cc049802d1aca035600e8258812701842158ac1074e05246b2848b0c1235cc6c88d5703de0f9c08b8d9f02fe0eb406a811b0892007412c82d30f7e36c401482b90f5e1b046a581dd02b2024c34086fe82ff) (ReplayFast.packedGroup 6 0x88c01b80271a910dd63068ef303a20bc41ba8b0c864f18347a042338a1a005c44f83850302009c1ea832704650d26274829c84cf183472b404384ba010a130c60d0c12393a0d3c6091c2106260c4812104ce3ecc25581a681631c1c1d640a386ee02c42fb80d303f6028a117c7ad0d720b340fb42138552078a051c34906ee02c420d83890083186401684f70a461434092821301460ff4309849308de09842558040842700b430c84f70a460494173850d0a0e084c309858b045d084e249846f04c212ac10941bf837e112c045434987a20ddc016834901ab05fc06a43d186ee106c01680b10c3213dc29181250b12141c1b2c36509310dde0fd80b106ee0f3e2888849078315742638b5504da137436f85bd069d034e274826d0a0e034a1bbc37d06ed0e262fd847c81a7034c15b82d715610df63028e9c86ef02c4748437586520dd440380f50c790dd603a877b04630ca43858231100d0d961fc8fb7081e287a1a4c019113d02c607480b08687006400440b18c2207ec05841a380ce068a0c4c28903110bee17d85a0813f027c1e0431d843616b2133c5db04cd025622a809485cb0b94317431580d217fa10bc441042d0c061bb840e82930a040a442f38b960bca168c60f06e90b2e26185d680fb113403e42c38a0e107a146c075058106260d781890242143411541898be606340c4422b845600042df8a1c84570fdc2f9846d1539069e090845314820e4436d410f8e0e043a0c2c3fb07fe1312058c0b1030a069c748421f8e160c741b286aa834f00b427b86190a463b2c092c3a5065201d456d903d024a05aa0c2c0b1030a069c28884cb083a001c263855d1cca08161948adb0e1604a44a2816a834f02c40c282050996157410f8945034d0816102821f8e163992102c523034f39941948075100e05ac0c08230830b00b427b82e705c218642868a030bee106c0c28613034e124c25585a7040a18c432b85a0830b18642868a0307f610040c241a78c26124c25582d1045502c60588e91016238ac058821f08e60b0c26580811226150c1e884250b020004265855d0436106c1d2849308de12ac0d3828d0be205e432e86290c5a190436c8301041d0a362658553098e133410d865706721c6c14685ef0cd20c54316428d851a39ca161c0b1043e0f3c288850d0836086c249846f09560b2c09082c285970e942f881790c5218b432086d906020d0c15e82b906460b2a1a1c13f04f90c061c182a905da19a434782b8858702c410f841b0a1a124c25583cf07aa144428383a50a661a0444a863103d20c04161820f048e39d4178866d1ae50b0e1d28383100e0c3406c817d047a08ec1a1428d882e35ca10fc20b0a22141c10d841b043e0fdc50e89c9093206343408640843f082c28685070d8e106c10d83a5043e17c40bc84e10c82024433c83fb0c52098c098420b898e132c1eb85370aba154c105421f8d8e141c2868511051a0f6c003821f01221a0416182b9057e0d241788e948693086c2ee863b1ce50b0e003821f01220004299821b128a297c1a482ed06fe0e0c191820f04d218c431e84b914920b0a1a4c21b07220e2417d82690c6212e4524901b05870b0c1788dbd1a3623bc6b942c38516345c2ee8032851b1434283850a8427084c161828d0542285a109c54b04260e2c1548a16845f162420c85d50692152c10982a9071608ba1a4c4190baa0b0c14682a1045f1c6c3e840b1845e392c272802d09ee0b9c17086190a1a141c2fb841b08e60f3c24984ad09560b4434089e3094e02c2168c2e705c20b42058c5330d0218c42d087d506fa0d240588db91ace344c2b38e5089cb00b430c850d0a0e14f2117c6190a0e139433e822f0932129c1fc422f8436106c30c8507005a13dc173850d04c2124c23784ab0082179413e8319035208ba2f2ca5f02610106173802d0b12179415d80410cd2067404c854a8cfb139401684f70c32141c10d841b07b60ff452f858b0262151a2c5c6190a0e00b450f84998b16154c24c454785ce00b42c484190baa12bc25a85e5057601043e8819d0a8e152a1fec6190a1a141c1fe833f012117961708319027e1c6c33482a90542078a2c4c6030c8204da272c02d0c32143428384e50a7b0f6c363850b87f60612272c02d09ee0b9c17086190a46143428385f708360f3c24984ab09ca2aec168c5f10c5a168416887d489cb11cc255863103d2168418c87d5057e0d240da816f0f2e150c29e421182fa356a0c2c0910aa6061400184e4840b1b6c55d82050efd070621182bf04221f9a0c2c185038113960c28386898b02442a984c50b120e1a270c55309c1087e2a9821f070d06264e98a1d09ca1434285849281fb10fc33689f10cf9028603485c90312154c1c340218c1e18240fd85e501421a8401081731e023c6c762802b00de178c1608d9d01fa3b92350c1170c12008470841ad887606b22cec43f0b0f19cc3508fa314a9144e30686091e49008618781fb0041107e286851280431794010841f05ba183c34f45618c7a03341f8441f8042179416e83358c1e2852149c1171a1d054e3078efa8153183c75840218042262c7734021815217940b980210c1e158478e8811057e0cd43cb8f0300560f744018f32804300842c3860f0bca054c037881101fa0afc19a8797022e380c01583dd0bc6200c6d641539022)))) (q (q (q (ReplayFast.packedGroup 6 0xa0c3858adb16a20b9c04c863282773e8c1dc41398d561f643ba4095866e1d9c04a8145092900f631f807906fe0e2c1478340804b04cc0fd80251c6a073c6dc813301f638e41e38d1307d204e46ec81a91c860a4423c81b10eba1d2c0c2899b05d60af4247830d044a09cc52882d703d20d5c01e813b158d06c63ee87f10fae11aa0d4c0fb026638d472c81cf1b7204e43528e391a260fa461d818505d606a415e8e55061a1fbc0c38e510e0e049441b88351f463d3442583b10b2206c411286ed0dd6134c22182770b2a14520e7c139031a06120d4c99b05d6123c3498a3e831b00a42bc418b8aca1324265852f0a3a16ac25e41898b960e1a0c3c3a30c6e3f8a012c185004a15e409cc60b1cad03ee09981391c8603ec0c2c60f1c5503ee7db854303f639641d383c7030a36e423c84250fda1d7c3058e570af20bac000818d057a395418686f70dda240c54082cb01f506160378029058105a6165851d0b5e05b20a3c5fd033d050e2448142824b0ae4092848e827f1b4425b413989aa04ce48c8e46824b0afc35f868a81df10842398fb28007000c0038358818f03bc321824303d2193c28f866f0ae102ee0638913044e1ac405d410780663682071c06f00660f7c07181950a3503d673a86091dd503563048f2c818f00cc51e408196223ce201bca071d1500ce019802b083a00cc015803700de0b0201bc169006600ac01b80710742008c7cc80c6806f00dc019802b0742020201bc1390066178c01b8133067e0e542cc81e6806f041c289810704c200dc06a81070066178c09c80f5024a08ec21f841704b2133415f84c709920ae453382ba824b07440f740f58c123b3a06acef3006f00cc01583a1006e02061d580d4806f00cc0408147006d0206019802b010100de0c28033005600dc063c0c701e900de019807109f200dc11840f58652201c07a8124818f00cc01582830c662a441548b50806f00cc0638633006e0b9c09f81a8830b18340838169806600ac0408147867e0b0a09fc06f0aa60c640c58170820f00cc0158107090e28ac2b2839509160f6a083c1fb024e00cc01584f70c32141c09c8147006600ac27b82e705c218642708107027e17620a3c547067e079a09cc413006504ce31b8033090e1512025c04b01c1049e1be8e90806f00cc0158036817708a41034037806e0202035c6370d4d00de28685070066137c0f34033806e04cc05d803700f218fc0198565072a06442a2878700d612141c3858d08e202440938a26817700dc3b98037032201dc1ca85650066141c286816902b60e1c2c6809108fe12bc1ed84c9000204a40624037806603a40fd803703a200cc0a38138806f02ec01b8e83006e17dc79440bb806e083a019c033026602ec01b8e42817700cc09980bb004200cc01b81891e52183405dc033026600dc05d81fb03123a1401685df06c904ce03e82890266132a05dc03704663a0a019c033030a02ec2b288491cad02ee3068185017638aa0c2c033030e061209bc6370bde04da0c3c1870aca0e5403b8191040a132426585070a1a05a41c3825f006a04a426885330db20cec15c4187830e144442484c70a9e08242c787e3039d063e23f83fb0c250616019854d006606142b288490ac506161118185017600cc2b2839500ee1324265884908761334283818f1cce3a6411e8316844702ec52d420b96362cdc39341dd8aca01dc1974185817600cc0c281dd1cee182477741dd8aca21220c2ca85017708140194041805a13dc1708399029202ea019c0371c8600dc6e58223006e3ca4288841d1092131c00381dd006e088c794841d004e34e4424855d000e14440fd80411d063af4145827515de082c0c28597092611bc2568b550672098c6cd8033138a0cca111c041006e183474140418c32143401684f7128a0b9c17085070af20e84111802d0af207ec092804084671864286802d09ee0b9c17085070af200dc1d0820f0447195c0be833f05f6022c34280910a960a9c49a83fb026226c2107c6051e41064e0c88192840b06441ca85650c3204dc264850d0852097c30941cf87f6125a0d7c40b0c55034e06982bc81ab04e401680d481a7148c0b7404181a601042c441898a22298c0d7841d1092131c003855d09b613141a783f30b1e1cb42cb83810dbd028e300819e806f07ec01b80a3028f03a41e740a38146074401b813988fa0b4c3df801d0bce0ae41ae82ed011a087c18884a4818b073434181ce806f07ec01b851110920f040628037035e370c01b884902720622062c037109214441e080371092031409cc5110941031601b81af018a37f428884c7099a21242a1841d06e6041421d802704160ce46ac40c5806e10740138511098e06bc26e8b551f9621242a180a303a20624102828b0bba0314239820a818b10943f48f9b018a051c09c896c840b00dc28884c71092107400381dd8aba08120c4c0370a22131c20d84dd16aa0e84424857d099a150c20e8027000e028c0e88373020a10ec21e820b0aba131432b84a906720814255871b00c218b42f6820f055219a43204037806e29c40514037806e028c0e8827d056e04c419184fa806f028c2b180a3031200dc133418982420a1c0c4403781460e841ba83270bde1bbc3068ed7014609d420d81d107423bcc01b81dd02fa08cc01384cb041615742378338806f) (ReplayFast.packedGroup 6 0x15e4175848f05e20c941228001057a0c147878d9300760c8c0ab86f702c23ff41848649120501de00d805f00aa000c352820b00a200cc20d82911d620bc478783251b2602840a6806900ee0ae415e826f0646005c0c082d70592093c38d815709ba0f0c0bb81690aba07642db4077829a0b8403b80b5828a203a03bc2b5002e10ba02ac0510036000c019821f15b618e415f8f0f046606146c9405180be000c01980551dc6014478b4055800600cc3528ee3006612ec34f820e8037000c0198efb016a006c0018033032615940ee8077099218dc266803b1d66035c7898433047a015201dc03b099102d600d800300663bec35283a7006602062b280770316132c264852f030205a202fc1fb0005015621d831680a3266c175848f09ce128c0cf8055098d00ee4cd825b02520e1a00dc00300663bec01984d51dc5000e0288dcd00be020401d80510036000c78e84791e720bac4cd808f091e0af413783050646022c5528d3d04020fa4528884d072e0a8421d828880bf0204028805e816304241f840818c1600ea02fca571e7100ee0288f03005a0e8405a805f00a2000c01d80fd010100ee02880031d8e00b4194803b1e660e84401881d04fa3cec79b80b105de090c6d040b580a2006c78e405f8036014478e830f00be3c0c001802d01fa0e84028808182fa368202fcec700a32844001805100be045c05d82eb011e295c303848f1a1e387c70886d10a920a3c70d4051822e01442bc802d1c05014602881171c0e000c0288081016a045c1d0802d01fa084205dc051012d0206028801b022e02046ff40518c16014202fc01b0ad1014602881171c06000c02f802d01fa0e840be8d58816b014405a81171bda00b42bc8df6816b014408b80b51c0e0bac38540b5805a15e470e4081805a15e4706405180a2244405d8a1480bf006c7054051822e24446f98e030076000c016801b1c160e8470b8d0f05de0bfc0638d5880830af402882b8803701046e680410036182c02f8f3905d6266c15e82bf061a1d0c79981871549017e30581731e72017c763401b8082000c0b9801b1e0600b42bc8f38803702d43528f031e7600b400d8f37049236842138081103e04dc26c8f32803700b400d8f33047a2a4c0408763017634f4124825f1b4102d61658f028083010405a81ef05d6078205ac173016a017c2bb40b583de01060208579005a2852020ca11142a00b400181170746010405a801b1c2e2a4c3b182c30176343c0be82411ab102d670d84cf005a0e8c03b817d1ab2109c3fd87d70ef20ecc1f0843b088a170470b84f50c6e2aa40794041822e01046f9401b8c6e2c72001c00300363b9a02fc2eb00f219d431f848f05720af4182814901ee294200dc98b0007000c08a801b011e017c04ac60b0c0e3cc2028c2bf061a1d0a00dc1150006014404a8dcd016a063c2fc83c7052205ec175819b1d8e3c744cd82bd04de0c14191808b133611e45528201003629446d08049054a1a1c11d88f0816b0e7c05a81b9154902d652b80b51d8d025608a8003033a0e7c31b8173078e181c796817901290676001811500a2063e0bd82eb13360af415f830d1d8e1d0c7994051822a000c1e3805102f5045608a8003011e017c0d74115831e000c08a822305d606744e482b9057a09bc15f857714ae19041e3830d13920b9408b83230036022c1008a5104e608943d28f7b050d088e175857703c306740c382b9057a0afc18681170e86385a0cec1170c0e38420c7c003078e0454028c2eb00a207844e4411583de000a028c2eb06560f12027c5a9032d000e2d8802d0af2000c111804f1dce000c111804f131500ee31c802d065201d458f86ab046a0144140819d01160b8481d40038446000c773898b0007063c01685f3000628741fb82790076045417985c2844709e4111808085970104763422384f2088a161cb171c210a9e2068eaa816b3c7479c80b51e65088e1118906846f01dc11b428f899e0792141c0770505025603b8094813b1b4434c834b01390a2624f8da0850f06dc11d8d58850718dc232427788f20fa442942678a860e1a063c43f0a52189c063426180da11420c8c16d07960e1a053c56503221dcc54180a70edd097e222891a84b301dc04d401b803601a40c08402848311144234233956a192a118c23b047a355a115c3a502f108a63058ec0844f182c7a041e783ce3bea111c117162d082608b8208842b08f432842138c163bca107c8551e2d08163058ed683cf182c79440398132073c10281e7041e391c763803900523c7407e8da0841f079c014806f05823b9a0f3c029039e081404c803903ce24642bb81171ab203f47054205840a3c0c014857902f508263038392840f182c70e4205805215e40f78a1483eb045c6ac41ef8c16025a0f3c02900de0b044c541cf80de00a400b818106be13dc32b82e1011609fc109836c8363045c70f41af8c16181c79f417b8c163ce2071c1af0c59025e08b8e1c809f00b41fb89c913a6287408a85ab045620fa01cc02d0af201bc1d0902b0922121c30980e30a62013c28c855f032a00e404b816c807705ec10a81f500750616194870b15b62d6c0a2c63d0aba251207dc185039e36e40a2847901f638e409983a5004a01d410f870b15b62d6c1c786390a86344c72883e9048106a617f819e828b00942a68e428133)) (q (ReplayFast.packedGroup 6 0xd47734051806634f201dc60f142a00ec0bd860f029a014407e8b2302be058a028c05100b203f2028c0fd0042017413a87bb1b26061c787843100a101766c9818b1b9100ee0a9860f142a0534307817b007601740a880fc80bb0534307817b0c12063c6c686730ec63e8c7b3805c807700ec3518067007603f408b807b00be381203dc0211c11017e26781170a9223e4041843b1c022c8c0348b550302017c24f4067807618241e986730ec63e8c7b386a300bb08ec0428625167610fc1d9842101122954292856d0936164c64987cb0b8e3eec3ef814b07de07ac06c40418476224a01dc1d1074a0644591805d074a008410d807903a200ec77f8ef9047a010417482e300d22b440c086570116019c6e2802f131a05843d2843b1032113c10a4067802e0e943b580ff032634ba02ec06915a2019c058802e80770bc41d2821b00f20744034812f15a22d540c086570116017405a802f00761eac0b08543063d017600b807b074a02dc3b580ff00ba064e12787af015a07ac26681ac8323054c0c7c3251b25017602e8d32816b371c7d3830d016a0af2087c24f09ba13341c68169021e2d5415f87ae831708ec03983a70aca0cfc0c584cb09921424266848116160c5a0bdc079003505be33b84d682c701b40c08565032104c60c080170cae0d7c09882c91fae0ae2098c0170f5e022c15f873506d9016615b8059026209b4008893482c302c40c08017093e02b4084816280b309f416b84e900b2058409a415185ae0d22058c0b1059205441884067802e019c0c0835f029102c632b818106be022c0ab80b082c709a41a3835a82bf2d541d2867100e6159409786570302132c407825b011605b428480ff01ba037c0ad81a2829b00d434d414996aa195c0c086b4828b15242b7414386521c2c3b8836680eb0ca403a817082730e8c35640d381a604ce0b681d909fd04be174812786460af2082cd4500d6341a03cc77b05a6041423e85f50066182401a860f1dc206ac30f87bf061a007403c80a3011a363a090c03302a5045623c8ee2820b041407480d4820b03a4330408d85a60ae415d835d003a060432b8311011a071c3d740ef8876020a067c30d0f7d02fe2a481048147111411f852b1579027e01987ba80ff05c40b7806f06dd01f61d0847480f3183c30480e91d59018621e843f00c101c6010801a806b00d4010811480ab007c275839c807b019c22f834c806b00d4051803509ce007c1cf8055007a1dac0c0824e807b00d40cf85f9007a01c42f984e7099200cc00f8079049e058415d82bf0c12183c099812700fa3c146c782171d59015601a819f0be600cc0e8807905a2139c263850900a901e600d8071006a139c263819f0be617e426485a30a8600f4019801f0aa610141df843b0c12183c03e8f051d5a1604211407189aa00d202ac4e70066007c01781bb0582057c264403d835200d62418055003e00d43e7807907b200f405f82ff00fd00f601a805500f20f6400f81d1007a01c422b82ff013d02fe31f86ab00e203740de407f88ae050c2e240718c7e04e201ac30b0d5e02fc01a8055019603f201ac055003602fc79d801f006a01c42ab80fc806b074401a802f051900d600f839f1b9a34f479b86091e5a17cc54e827107ee10ec26684ef0c1a3ce43778f33006a01fc38386bf1b421a2422f883708b23d9c07740bf80aa02fc0658334817f02fc00f805500e2155c19a40bf80aa006c0d88293003e07ac330854903a20e7c81e8329005e2a7421d81c105750156241805480fb18243078ef680ab19ec02a801f00fa0dc411b407d8cbe183c03e80bf03e63c0a05fc055003602fc78182dd019e07ac69e40cf9b9a033c6d040bf845a0fdc781407d80fa07cc50a407d80aa006c03e80bf1429033e11d81630f9102fe00f81b105262a7421d81eb022e356470587c90c2a051203ec22d07ee285202ac0550c1e0cd4781405d9b8e1dac6c8405580ba015406a405d8cc201562f983f7019e04bc03e80bf00ba01547d9812105622c82097c5f3025d05162a48422826718243078e3c825f0e7c7ff41278c12183c78641158906006a07ec60f1e05015600f827109de01f405f805480870e7c02140f780662392079c2131dc5035e019861c818f046c0df40bb8066035a050c1af041d023e2b18126810300e471340018356000201cc0390005006e00d813280ef005c03481810622026c17e87ae808705f41168463030201a40568043093d019681c832d14861a3431e405f86be055a02ac4591f65014644b8faf080d00ee12d8386803700cc07d8e408007000c00d80010066390200dc00101f5000e09980018006000401d89d9003500ee001803b00360004103403b8006000401d801b000600cc02a805f00a213d428184c7099613342a18f29064a13c40f2814d1a9101463058f2908f20c946da814d1a920fa43c484cd00a1017e001801b0c163bcc25181ae80ab000c0198055074e020202ac01b0006159426484e7042500ee00180550003266c2bc82eb011e091400082bd00be29ac01d8161098604ba02fc2eb00ca0af202ac01b0006015402f80771dae0e9417f86ef15b60afc794822704ee08cc6a4814d1b6901de76b82ff033e084a02fc0550006077431f8ed680ab182c00d405186f6131a00dc05500ee017c028801b000600cc78b8eb11336) (ReplayFast.packedGroup 6 0x5c3a884e309ce07ec01984cd0262008c16b8e9b057e106c0468467021a12bc7fe82390552018c0218e2d1c46043c7144043a0c639cc73c803d8e0e2932018c751059e0b2420d808d030201a400b8133007a00c4009816b048e01940a1832302c202c4045804302120ed47fe82a900c500f609982cf059202340c080690b0a127c0b4835f02ae09a2018c751059e0b2420d818100d2005c018803d0d76010a01ec2cf059206040348017104213ac01e8091097e06540a1816d0646169404580ff06da0a84073404385ae0b3c164818100d213cc1af85db0116119c0b440318ea20b5c00b810109e620840218030816702cc0b482688063023400d80230262106c09982bf00ca050c18680311cbe1d0c744403180621d0c03e41018262008c3a8818100d2005c2ed84eb038a10ec02f87510b9613340c0806904ce3d7a011c41b011a06040348015006a008c09981010cae0d7c0b182bf05920b5c04581690876066c3a884cd0b0a13cc2ed85390a6e119c058815707e20abc159801b0c6207b4487419b8836008c32b806903020d7c0b182c90116005c091819b06da003403881bb0ba6172c2b583868337048c01a865700d206041af82c9011605a412e8185207206742e485d30afe066a0cec069030200d41af84670b9a176c2b5819b82da062e00b817d032d06160918181002e0ad4407863d0afe16a423389450bb605f60b581ba82d30604034801702d1058e034818106be195c00b82b906220bf4045816302d302b4155849e82c701a40c08035026605240b68811053a15f42b585cd062214ec15c82fd08ce02c47e5414985720c4417e829d0a760aec04680691f96004c0b5812b02c202c457e8944828706040348017101e18f42d4856b0ba615f42bf8751015a00fc0dd413383020c3c19480750c7a16a42b5857d0afe0a7424f82cf0496050a080c023006a00541514023806a0054019815f0046183c750402382be023403480230ea20a7426384c9057e29ac2a18161005f003400d843b04720fac2114023811a060403484cd004604040178133101d00be046806902be005c44f80330262150c7af843b02c200ba080c4dd067e057c0198015030201a400b8149099615740488101015a11840b14149802e01a426e818106be057c019801502d205240b1c60f1d5d057e034818106be0e940be818b030904c604681cf0005034e26e818100d200cc2b281630996057c0b44023899a006c21e83a5030201a47a787d71f2a008c7af838d0a86034a011c069004604c2015c4e7099a01a40198e5d1cb600ac6df81631d063d3c7ae8516832700cc06a40f780d210241c28017030217242e5848501ee06ea0c8c52d0e0e210441a418f84a6000a006c06907e200fc006418b8cae2b6c19482c9034a1582015c0170056060412784cd011a00cc72e8d151c42261c82c813082ff15740ca9034820b04147e540f1847e2bb41d987d30ec23d3440b891b04422af4078829f06a61e620b5c0130ed500360078013001905060a08b490c422c1a0a0c6230f69013e0b8804f02d5002e005839a822b0a2c1d083a3052236fc1cf8e6d0bba04544454013874a004c0a08e8b074a004c503415d8c1e3aa20a0c0150bd6087c1d283a10c1e0a9a097ce5d0c16399a009c5e9002600e202dc2cd05aa04bc02d81410579053e2ed86db098104f608d82b90b3e05fc173814e81270b540fe880905360d0c04940d9803a17ec16c813d01b2072a0a8c181053a0c4429d84f30b9215541c3414d830e17c413e82d715fe0d12097c1fd025d052e4e589590db505060e1836303ee2942097c11b0af20bac4cd8a5103420af40e1825500b5041e6ef81171cf5017e02f8e6e81b317ec06c410586060c1c0e6407180f201c2077c43b023103660fb813d05b5035603e8e5e816b057474f40998132000a057c0391c4101ce08b8072812f045c6844085822e379a03ec1171bb501ee03c8e2f00423ad2039c1731bd1017e08b8ddc80bb10dc34b843480a72a6c028c84f1cf9010613580ae80773a24018c1171bc500ae1d28022804f2a3474e40158c1a05ec00a80270056025c0f580310042014408b8db7034e387c5aa8275077a010470b8d59030e005c0c080691c160d7c3d7854902ae0b5c24f80ef1c3500ae013817b00760e8402e802b022e196c687402b8056045c68782591c1500ae2ce81f4804f00540bd803b00660e846e680d5152a2c640138d3d03d60ef40208f331b4217bc03485ed0c2e08e424f831507e200d451a8653055e18ac41282630da613cc3a84027807600cc0bd80d50742009c0f98ee7048e3684339869104b23c7200ac17b00760e84015801500be121c039806b15a200ac1ed83e10066014c03d81171ab2385c118806680f701e46d08f33063a019e222873a80bf005401d802b02f60e8402e867103d600ac02f81171c1619b46ac405f80663c743368da080bb00ec029c05d00a3045c01a8dfc802b00ec01580b70c1205ec00a848700e60f6c1f0805100be178c029405f8742008a029c1051a0608f4222847703a6294a028c487005601440a086c71dd501466968a1d1a8100560bd803b002a178c1d0805300be00ac69c80511a05017e1d08053022e00d46854015807600ac0bd83a10ce200ac0198015020e3c74028c6910ce5005601980511dce005403e405d8066))) (q (q (ReplayFast.packedGroup 6 0x8e42f68d710cd6199c1d0852107921c5433c826502b1001e0fd832d0f7e00e400589151d360c3c0b98e8310220afc31a80470072388c72d8d6b03b608ec01f87970f2a150c3b18f671e9a02240438421075205d40768473017a09cc0b88dbb000e0392018c1fb065a1efc01c89150016204415f830f02e618d421d804307ba013c7418e9b008e388c72d8d6b03b608ec01f87970a861d8c381808902ea00c2023c039061e05cc7418811057e0cb401f85430e061c04018870502ea011c04080491add013e37080150c1e01ea021c30f008600545644043902240e417c891502e6002c2d986df065a1efc21d81fb00720afc18786351d063a6c01f85430e061c0401887050e2a19640ba812908d212bc021804f0102011c711404f8092396c0ed823b158901260238e5f0476291c3394047899e04644f64043807235c46b78d6b1aba133c0a0890e807f00e421187e71ef600fc02181db1ade020c6b54043807202040418e22807f397c0418e5a807719ac33284b10aa100c6196807e805f0944315402b9d060054754402785a6041409640179646009a009c7bb00a50036019809f00a5002e098800b001a00cc0af80131d0600540ae4013801a159406984c8801b0604006832900ea04cc31e85a90d8a092406e836a801b002c098808d030201a4006801300560afc16482cf05ae005c741801506be02c47188ea31d6e3afc0458d21099e05a40f58a3a802f01a40068181002e18dc572845d049202b413080d1095a093402e402b801a06040348017062200ac31b845d049202b401f8260805704c400581631d05004e01a83d91d0500360068657002500360058131011a0604034800d1d06005432b835f1c623aec7518eb70042058c76182bf05920b5c0458ebf02d214b426780ee801b003400a865e801b05cc0188131011a0604034800d0c7a060c0b6830d0646157c015801b0086054474d82bf0592022c0b4843b005e00ec11e8e5f1cd2396c37685b90a59010e124818100d2005c16b829d00ca13b40ad80ac805701a40c0816d0aaa05cc00b811d00860c443d7802b05fa0ada021c63d064601a40c0816d0306005c164808b02d20db407f85270092039a015c29d0f520c42006c249030201a400b800d053a0c4429d802b02a213cc066845b015900ae1248181002e09f4032816700563ff2006c24905920b3c16b800d0ea2010c1f8849f019a116c27985cb128a011c093808a808f092402183f1019a00343a882d7093e116c02b84f2808700343a884cd02620b5c74d82cf057e05cc046823904d205a421d80430035003616b808d059e0b2412483a3030201a400b8047001a09a4015838302d20aa41568167085a013c08e82630c62180c2f6400d830201a400b83f1001a03344c28fcb00af0e0c5714031830201a42a1880f02da0c64191801300620fc424f80570492116c066806505920b5c045810900ee1d440c48fca80ef150c4078069030205b427985cb09fd019614e8311057214ec323405780620fc424f84b30a86203c18c8013064601a40c0816d08ce17242e98585031500c62a1880f0632004c034818102da290c0058131011a08e41348169087600c4741801502923aec7618ea31d6e0afc16b81911d7d00c62a1880f06320234134839100560054018829d062214ec7e5824d015100c62a1880f0632004c046802b002a09a40b4843b04720afc16b801b036e1e5c7d1860f1d8e03dc52a8ea0805709244078319011a09a415682a907220c8c034818102da290c09880170056178c08e80df032a1ebc21c872d05ae0ad42f385d101c6014a015c80f06320234134816908760e4411c801306460c34034818102da290c098801b00560afc16b8e9b005f015c72f8e691cc6064472d402b826201a4188815105720bd41b7807705da2c140294013801604c4046818100d200d474184570165002e00580130622060403482b90cae0d7c17e808a8017004c14e83110a76008c20d8131030201a400b83910016227c0af84e705760ae40a4830d0c8e05b43d78543016202ac0158e628017106c0998013053a05a42c2843b07220e0c2668811004604c40c08069002e00bc1608ad10292002c2a1856b0b9a119c0ab836d1ebe0452017c01305760c3415c841b026605a41c8829d062214ec0118131030201a400b86471ffa055402382ad01aa02ac2a1816d004604c420d813300260ae403b829d02920eec31680528027060403482c9059e0d7c0458169070600bc018841b030201a400b80130b9614fc2a0808f032e178c1b682a9055a18c4032408f8b96174c818825680cb008c0988052802700c40918181002e05f409882c905ae00c4091802f0836019440782b5011e01a40c0816d101e005c0dd8387002604ac0588afc811f060403480171042011c0dd87e101360bdc0474065883600bc099803102460b5c0118131030201a400b854300ca16a431e830d056a02444108101013600fc2ad80ab05ee04ba080c0310246060400b81ba8123106c018802f00ca17342bf8123030201a400b8467016206ea032c57f012215ac0bb845f030a40e2017c03102460b3c16482bf011a0604034801709920d7c2a1808b049e00bc0b44031859e0b240c080690ea200c426e835f011605a4032817703b215740b64065859e0b24034818100620d7c04581690876) (ReplayFast.packedGroup 6 0x2c1698811000a013403e4005803a002403e8449000a18142f040059dba36040a28eda80073b1c000c00700060af415c802903f6001c2518001004600143208019000e0e942e7860f003203ec000800500463a0c74a8e6505e239d2002c0190c1e000c00080331d2a001474d80b50dc21c1c00b81250032000c15e80b50dc201d40008e95000a3a6c01980170d7a13d400386b70da601940118e65061a0ae441988350fb63d344258abd0dda35d42a180a700da056c2648e750866048c23983cd07c20fa468e816b001e125408580e90049001600182bd000e00cc0a38005022204fc00b40038056000a012c04100c5000e012800300160012015c60f003100962518006800b00640008e951cea00146ba4003800e016c0014019804a001c0158018804b006402d80070032000e1708025000605941738657011500960038001006617d434a81fd0092038c0a5802f0982030425a802480570af415c8029831e0b1c12a40258406104200cc02300663ac401980151d010036169813c800f0034019805b014100160038015047e001422280010c0e006426684d30992131c0128897157a0c341a982bd00521d843b187d3103a0ebc203864f07c61c1c3848297147100a61a9823f0cfe205c04482950662204c3c187911f8a09ec18980b7017202f437087070a461c5c50583011409009611f84450f561e943b18819102e0224203864f053e1c243fc40198c0e001c11f8005088a0ecc57687d30ec23d343fe88170112225c55e8407053e0cf41a987071431001e305860f0055001601180051daa13a400280190992150c7b680250c0e001a012c44500320ebc00287d30fd6009426485431eda1ff401485f104860d4432882bf161100a630880230b6a132400080231532159404e822880330014222802307d20f9c00c870500623b3469580290ca208e412180451c6d00c600c870507ce0fa41f08005088a008c26480310ca208e412185b50096106c02c8d251c6601e42238e6080b30004011822b0de21902025c4450e0a00c4326866f098e1324003859b000e168c01985050c5100c6264854300020e9440e8f671676001c2f88031013a1bc40bc40318046081200cc3e7000a008c00c881d1ece00a426485431676001c5748204805320747b380258992008c2a1856516763afa00cc00500463b541f380231d9613241f084c70b46111401985f10b361052003c0230aca3ae2002c445097608fc003800508f602241f283e307ce1d8c3d5881d112e101c3278573052e2a3c1aa4005800e111425d8005080e207440f8fa30e960ebc55e83e506620062002c33d047e11140148817000a00942ac4029867a11143b087d3075e00961f280198aea05ba002c33d0aea0012003c23f088a0ecc57687d30ec21ff440b8089080e0cf42bd80058c0e1fe414f400180b2002c00c8389000a016c003801505063a0c0008023004a0c9410c8e748033001402d804a800b0864002803301e500160008033074a00c40d780170bde00a408d8019000900a600180290ce100c6000860b000e0e940d78db50bde17b431b8031064a11f407d404b800e00546ba4007800e012c015c02300563992025c60b000100160fe8005058a1954071402b80b63b5a003c60f0003000400a803300463ac2000c02b0002001c03f822e800f0e940158029000219c4001400180560e24014800105c213da000c0010836195c1c48003005201bc03f805b0116020c00382bb010e0384081804b0052078a043c1d902ce035a003c3890052078c1c480030052023402d82b502fe01fc01180331fda044c15780e5091a001c0198087094e131c14c8668811b01bc02d82bd03fe077c157804b01ca059c05d407f86463fba02dc57905d6266c02d8028800300cc1418001071238ea000c001031a00c601981e68057008c01984bb1cba0e24018821900fe002c6b68325050600aa043c5cd1465012e02580ea810709fc142808a80ff008c0198ea1002a39aa03bc17b00b9008e02e81d10066004c02e803509fa01dc02e80790036183c019869b1e1e008c56d8d93057e08ca03bc54d0242017203ac6f706c62c3c265406985ce13da032c25b0a1e160a02ec06500ba031c1738321057900fe01f811e80cb026402e402f805e17d40fe80e30392053c4c1402f8bea00bc12881c9098101860058d4c80bb281c74581a900b900f6121803c80bb1534741803300ba39ac25d800b1ada1dec10f8adb006218e415f82331cfd017602e8a89074a00341bc8e9501d2002c715854d1d0635d416f823280bb00cc2518012805f07e401740578e0e1272029c00b1add013e06780a2807f00fc7e540498342024a023c0331dcd010e13e82b701f2016401c403f9f9a14d42e0403b80762a24735403b8066017a018c08100663892014c0290005001e34e830f065a1efc00380150042013c30483dd1c65001e0fd832d0f7e00e40038a891cd60f7407a4007800e07ec19687bf0072245474d81731d0600c418d800b102240e417c82bf061e18d421f80611ad235bc6ae84cf00761c144f68839007e3e5409481b7047217b4333889103320874446403b8c6a1c0437d803b0cc60da415680a4807f07ec19687bf0072245474d800b02e63a0c003843f1ade3574030803110220afc31a883710723e8c7ca8779036a06dc1f081e90c36)) (q (ReplayFast.packedGroup 5 0x12004c025003e3a0c0098017001210fc2c3801a803f002400d8025000a007c12c8d1c803f005c3398fa30ec608ec0028013022e007c22280230ef23a6c13e830d018607c40104023802e001411d86730ec63e8c00f84450026045c1f680219bc604dc6f0401f875e246c1f083b71b7d004e0008e8a801300040048053002600260048e8305a6007400b87bf02723a5418680a28013007416980090bf6036a004c2d31022000400e80091d360b4c00b8e9f028a013c74440178056003c00880151d4d0046002800f0022011c007898a8023002c0008011000a01dc00b80cb1a79005e000805d0c1a3ce46d086091e5a07ac00b8f1d0c8a373432181871e65005e000805d00423cec1d0843f06f23ccc12181b307ea1c1c79b40118a9a045c705805d00ee008408b8e1f1ab20ca42a4827d0ade386a002c0010046003c02f8001004e007c007801100463a0402e8e83000a10fc0148017010100a600f801100463a0c21f800f004e3a0402e8005022e0d843398dd6804f008c740860701d2014200fc001003e008e0008011001e183c013802300e23b8c07e81531e2a051478c4023801e0044307801500460b5c56d40278c1e002c6c940239d42001c754401786c219ca008c017004e004450480228023008c0138607002203a44024011804e181c01188050002004401380290056181c011805d030e053474d84cf005e02bc6888e29088a03c2017c097000201744c38fa30ce60352015c00f007500a601180270025008e000802700ba00440078e5f1cde34640118e7b030e03a4744808100a604ec3394027800203f401480150c1e01e42a68ac900f638bc0c3814d1d5e3b5438384cf093a009a014c0150c1e003c2a68ea0802300040088015005215347634029802200542a68576804f15340058d788023000402e80d500220096000801f80a6004e08b80608023004400d820d0025004600f860700a2000400f860b0022003c0128e6f1d1a061c0a686731d123a6c3b18fa3088a2ab40b983b302ea3a7c2668135057e00f2012c01f001e00940c3814d00e6045c74d8ddd1bc6133c02b40258c16021200fc001020d003e000800f006a00dc00080c90071003e00080250072003c169804c801f003c0508001004a112401c400f8002009400f803500ba002c01c8601005a0154000803900d20b4c0078026804b009401a8a06804b000401a8e8a8047000474386071cf500661048094801f03640624007800e001400189151db20b5c00581d1161a2b246bf8501099a02fa003c0050006002c0eb842b03aa133c03c80bf022e37e43508e34800b000c0eb80030002001401c807c800b) (q (ReplayFast.packedGroup 2 0xb4c0268018800b000c0028001001a00e2002c00f000600040168039003a046c02182d3007d000e00480150022000c0058d7e8007005c0028011001201e40018e351592096469481eb000e370432181871da1001e03c8e35076e01ac1f08ed10b76019a001c0170022003c00180070d51002600880090326) (ReplayFast.packedGroup 0 0x6000400285b08007000400180390892)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32090 : (runProg 6 (evenMask 217) (s32090,get4 s32090 0) p32090).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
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
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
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
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [15] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [15] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6281 := (m.poolC false [10, 57] [15] 0 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6661 := (m.poolC false [51, 57] [15] 0 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [15] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 60] [15] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h9 h50 h51 h55 h74 h75 h77 h89 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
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
  have u10 := (R u74 Z459 74)
  have u13 := (R u77 Z618 77)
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
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s32090 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3713,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1022,Z5279,Z1022,Z1022⟩,⟨Z1854,(R (R Z6156 u55 55) u119 119),Z1854,Z1854⟩,⟨(R u113 Z2558 113),(R Z7365 u75 75),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z263,Z4188,Z263,Z263⟩,⟨Z1185,Z5506,Z1185,Z1185⟩,⟨Z2007,Z6548,Z2007,Z2007⟩,⟨Z2958,(R (R Z7601 u55 55) u119 119),Z2958,Z2958⟩⟩,⟨⟨Z383,Z4846,Z383,Z383⟩,⟨(R u96 Z1450 96),Z5765,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2208,Z6726,Z2208,Z2208⟩,⟨(R Z3156 u121 121),Z7776,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R u77 (R u74 Z702 74) 77),Z5023,(R u77 (R u74 Z702 74) 77),(R u77 (R u74 Z702 74) 77)⟩,⟨(R u96 Z1644 96),(R Z5966 u75 75),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2377 112),Z6980,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3823,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5337,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z6288 u75 75),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2647,Z7489,Z2647,Z2647⟩⟩,⟨⟨Z289,Z4733,Z289,Z289⟩,⟨(R u96 Z1229 96),Z5576,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2045 48),(R (R Z6588 u55 55) u119 119),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2997 u121 121),Z7643,(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨(R u74 Z500 74),Z4905,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u89 Z1503 89),Z5808,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u48 Z2243 48),Z6821,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3234,(R (R Z7804 u55 55) u119 119),Z3234,Z3234⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5067,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6004,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2410 48),(R (R Z7018 u55 55) u119 119),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3514⟩⟩,⟨⟨⟨Z173,Z3861,Z173,Z173⟩,⟨Z1113,Z5413,Z1113,Z1113⟩,⟨Z1934,Z6392,Z1934,Z1934⟩,⟨(R Z2731 u119 119),(R (R Z7535 u55 55) u119 119),(R Z2731 u119 119),(R Z2731 u119 119)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4757,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1325,Z5649,Z1325,Z1325⟩,⟨(R (R Z2104 u33 33) u57 57),Z6636,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z3054,Z7665,Z3054,Z3054⟩⟩,⟨⟨Z519,Z4927,Z519,Z519⟩,⟨(R u96 Z1547 96),Z5836,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2287 112),(R (R Z6870 u55 55) u119 119),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7844 u55 55) u119 119),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z924,Z5142,Z924,Z924⟩,⟨Z1761,Z6062,Z1761,Z1761⟩,⟨(R u48 Z2465 48),(R (R Z7114 u55 55) u119 119),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3596⟩⟩,⟨⟨⟨Z191,Z3884,Z191,Z191⟩,⟨Z1139,Z5473,Z1139,Z1139⟩,⟨Z1966,Z6462,Z1966,Z1966⟩,⟨Z2780,Z7572,Z2780,Z2780⟩⟩,⟨⟨Z347,Z4782,Z347,Z347⟩,⟨(R u89 Z1388 89),Z5723,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2168,(R (R Z6674 u55 55) u119 119),Z2168,Z2168⟩,⟨Z3105,Z7735,Z3105,Z3105⟩⟩,⟨⟨(R u77 Z654 77),Z4959,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u96 Z1601 96),Z5866,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u77 Z2337 77),Z6952,(R u77 Z2337 77),(R u77 Z2337 77)⟩,Z3375⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5218,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1818,Z6116,Z1818,Z1818⟩,⟨(R u112 Z2484 112),(R Z7326 u75 75),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3739,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1027,Z5289,Z1027,Z1027⟩,⟨Z1859,Z6168,Z1859,Z1859⟩,⟨(R u51 (R u49 Z2579 49) 51),(R Z7369 u75 75),(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z4228,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R Z1196 u119 119),Z5531,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨Z2018,Z6557,Z2018,Z2018⟩,⟨(R (R Z2967 u50 50) u57 57),Z7613,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z391,Z4867,Z391,Z391⟩,⟨(R u96 Z1457 96),Z5773,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2218,(R Z6766 u75 75),Z2218,Z2218⟩,⟨Z3176,Z7784,Z3176,Z3176⟩⟩,⟨⟨(R u77 Z706 77),Z5042,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u96 Z1648 96),Z5978,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2387 112),(R (R Z6997 u55 55) u119 119),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3829,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1072,Z5368,Z1072,Z1072⟩,⟨Z1900,Z6352,Z1900,Z1900⟩,⟨(R Z2675 u115 115),Z7496,(R Z2675 u115 115),(R Z2675 u115 115)⟩⟩,⟨⟨Z293,Z4737,Z293,Z293⟩,⟨(R u96 Z1238 96),Z5582,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2061 112),Z6608,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3005,Z7652,Z3005,Z3005⟩⟩,⟨⟨(R u74 Z504 74),Z4912,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u89 (R u77 Z1509 77) 89),Z5812,(R u89 (R u77 Z1509 77) 89),(R u89 (R u77 Z1509 77) 89)⟩,⟨(R u48 Z2255 48),(R (R Z6825 u55 55) u119 119),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3259 u119 119),(R (R Z7813 u55 55) u119 119),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5072,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1723,(R (R Z6014 u55 55) u119 119),Z1723,Z1723⟩,⟨(R u112 Z2431 112),Z7024,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3521⟩⟩,⟨⟨⟨Z177,Z3868,Z177,Z177⟩,⟨Z1122,Z5417,Z1122,Z1122⟩,⟨Z1948,Z6422,Z1948,Z1948⟩,⟨Z2750,Z7552,Z2750,Z2750⟩⟩,⟨⟨Z329,Z4762,Z329,Z329⟩,⟨(R u89 (R u74 Z1336 74) 89),Z5671,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨(R (R Z2134 u73 73) u121 121),Z6644,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z3068,Z7673,Z3068,Z3068⟩⟩,⟨⟨Z565,Z4932,Z565,Z565⟩,⟨(R u96 Z1557 96),Z5847,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2312,(R (R Z6879 u55 55) u119 119),Z2312,Z2312⟩,Z3326⟩,⟨⟨(R Z931 u81 81),Z5164,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1770,Z6076,Z1770,Z1770⟩,⟨(R u112 Z2472 112),(R (R Z7141 u55 55) u119 119),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3617⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z3984,(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,⟨Z1143,Z5480,Z1143,Z1143⟩,⟨Z1972,Z6474,Z1972,Z1972⟩,⟨Z2784,Z7577,Z2784,Z2784⟩⟩,⟨⟨Z351,Z4799,Z351,Z351⟩,⟨(R u89 Z1399 89),Z5742,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u74 Z2172 74),Z6685,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3121,Z7754,Z3121,Z3121⟩⟩,⟨⟨(R u77 Z664 77),Z4969,(R u77 Z664 77),(R u77 Z664 77)⟩,⟨(R u96 Z1605 96),Z5870,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u77 Z2341 77),Z6959,(R u77 Z2341 77),(R u77 Z2341 77)⟩,Z3385⟩,⟨⟨Z989,Z5228,Z989,Z989⟩,⟨Z1822,Z6132,Z1822,Z1822⟩,⟨(R u113 Z2509 113),(R Z7331 u75 75),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3760,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1037,Z5309,Z1037,Z1037⟩,⟨Z1866,(R Z6268 u75 75),Z1866,Z1866⟩,⟨Z2628,(R (R (R Z7384 u55 55) u75 75) u119 119),Z2628,Z2628⟩⟩,⟨⟨Z281,Z4528,Z281,Z281⟩,⟨(R Z1200 u119 119),Z5550,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨(R Z2026 u119 119),Z6574,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z2987,(R (R Z7619 u55 55) u119 119),Z2987,Z2987⟩⟩,⟨⟨Z403,Z4880,Z403,Z403⟩,⟨(R (R Z1487 u13 13) u25 25),Z5787,(R (R Z1487 u13 13) u25 25),(R (R Z1487 u13 13) u25 25)⟩,⟨Z2229,Z6793,Z2229,Z2229⟩,⟨Z3184,Z7788,Z3184,Z3184⟩⟩,⟨⟨Z742,Z5057,Z742,Z742⟩,⟨(R u96 Z1652 96),Z5990,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2402 48),Z7004,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3488⟩⟩,⟨⟨⟨Z141,Z3842,Z141,Z141⟩,⟨(R Z1089 u81 81),Z5376,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1918,Z6370,Z1918,Z1918⟩,⟨(R Z2679 u115 115),Z7504,(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨Z297,Z4745,Z297,Z297⟩,⟨(R u96 Z1245 96),Z5586,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2070 112),(R (R Z6616 u55 55) u119 119),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3035,(R (R Z7656 u55 55) u119 119),Z3035,Z3035⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4917,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1522 32),Z5816,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2273 112),Z6849,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3264,Z7821,Z3264,Z3264⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5101,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6029,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2435 112),Z7029,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3531⟩⟩,⟨⟨⟨Z183,Z3873,Z183,Z183⟩,⟨Z1127,Z5442,Z1127,Z1127⟩,⟨Z1954,(R (R Z6434 u55 55) u119 119),Z1954,Z1954⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z7557 u55 55) u119 119),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z333,Z4769,Z333,Z333⟩,⟨(R u89 Z1340 89),Z5686,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2150,Z6656,Z2150,Z2150⟩,⟨Z3080,(R (R Z7678 u55 55) u119 119),Z3080,Z3080⟩⟩,⟨⟨(R u74 Z605 74),Z4936,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1561 96),Z5855,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2327,(R Z6922 u75 75),Z2327,Z2327⟩,Z3335⟩,⟨⟨Z936,Z5191,Z936,Z936⟩,⟨Z1798,(R (R Z6086 u55 55) u119 119),Z1798,Z1798⟩,⟨(R u112 Z2476 112),Z7160,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4068,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1147,Z5493,Z1147,Z1147⟩,⟨Z1976,Z6481,Z1976,Z1976⟩,⟨(R Z2861 u55 55),Z7591,(R Z2861 u55 55),(R Z2861 u55 55)⟩⟩,⟨⟨Z365,Z4805,Z365,Z365⟩,⟨(R u32 Z1424 32),Z5748,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u74 Z2182 74),(R (R Z6696 u55 55) u119 119),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3139,Z7760,Z3139,Z3139⟩⟩,⟨⟨(R u77 (R Z669 u73 73) 77),Z4975,(R u77 (R Z669 u73 73) 77),(R u77 (R Z669 u73 73) 77)⟩,⟨(R u32 Z1627 32),Z5930,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2352 48),Z6965,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3394⟩,⟨⟨Z1005,Z5257,Z1005,Z1005⟩,⟨Z1844,Z6140,Z1844,Z1844⟩,⟨(R u113 Z2550 113),(R Z7337 u75 75),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3810,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1041,Z5326,Z1041,Z1041⟩,⟨Z1870,(R (R (R Z6278 u55 55) u75 75) u119 119),Z1870,Z1870⟩,⟨(R u51 Z2637 51),(R Z7389 u75 75),(R u51 Z2637 51),(R u51 Z2637 51)⟩⟩,⟨⟨Z285,Z4716,Z285,Z285⟩,⟨(R u32 Z1216 32),Z5558,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2032 48),Z6580,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2993 u121 121),Z7625,(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨(R u74 Z496 74),Z4900,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u89 (R u77 Z1498 77) 89),Z5798,(R u89 (R u77 Z1498 77) 89),(R u89 (R u77 Z1498 77) 89)⟩,⟨(R Z2238 u75 75),Z6811,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3206,(R (R Z7793 u55 55) u119 119),Z3206,Z3206⟩⟩,⟨⟨Z777,Z5062,Z777,Z777⟩,⟨(R u96 Z1656 96),Z5995,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2406 48),Z7011,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3496⟩⟩,⟨⟨⟨Z161,Z3849,Z161,Z161⟩,⟨Z1095,Z5394,Z1095,Z1095⟩,⟨Z1923,Z6384,Z1923,Z1923⟩,⟨(R u113 Z2714 113),(R (R Z7527 u55 55) u119 119),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z308,Z4749,Z308,Z308⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5624,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2076 112),Z6625,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3048 u121 121),Z7661,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R u9 Z513 9),Z4922,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨(R u32 Z1533 32),Z5827,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2280 112),(R (R Z6859 u55 55) u119 119),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7828 u55 55) u119 119),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z920,Z5109,Z920,Z920⟩,⟨Z1753,Z6046,Z1753,Z1753⟩,⟨(R u48 Z2457 48),(R (R Z7091 u55 55) u119 119),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3569⟩⟩,⟨⟨⟨Z187,Z3877,Z187,Z187⟩,⟨Z1133,Z5464,Z1133,Z1133⟩,⟨Z1958,Z6454,Z1958,Z1958⟩,⟨Z2774,(R (R Z7563 u55 55) u119 119),Z2774,Z2774⟩⟩,⟨⟨Z341,Z4775,Z341,Z341⟩,⟨(R u74 Z1347 74),Z5704,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2162 u10 10),Z6664,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3093,(R (R Z7684 u55 55) u119 119),Z3093,Z3093⟩⟩,⟨⟨(R u77 Z647 77),Z4942,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u32 Z1580 32),Z5862,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2332,(R (R (R Z6928 u55 55) u75 75) u119 119),Z2332,Z2332⟩,Z3352⟩,⟨⟨Z968,Z5205,Z968,Z968⟩,⟨Z1813,Z6100,Z1813,Z1813⟩,⟨(R u112 Z2480 112),(R (R (R Z7316 u55 55) u75 75) u119 119),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4160,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1172 u55 55),Z5502,(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨Z1990,Z6536,Z1990,Z1990⟩,⟨Z2878,Z7596,Z2878,Z2878⟩⟩,⟨⟨Z378,Z4817,Z378,Z378⟩,⟨(R u96 Z1440 96),Z5757,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2202,Z6708,Z2202,Z2202⟩,⟨(R Z3152 u121 121),Z7771,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R (R Z693 u10 10) u13 13),Z5004,(R (R Z693 u10 10) u13 13),(R (R Z693 u10 10) u13 13)⟩,⟨(R u32 Z1637 32),Z5953,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2363 48),Z6973,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3432⟩,⟨⟨Z1017,Z5269,Z1017,Z1017⟩,⟨Z1848,Z6150,Z1848,Z1848⟩,⟨(R u113 Z2554 113),(R Z7342 u75 75),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3715,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,Z5282,Z1023,Z1023⟩,⟨Z1856,Z6160,Z1856,Z1856⟩,⟨Z2574,(R (R (R Z7366 u55 55) u75 75) u119 119),Z2574,Z2574⟩⟩,⟨⟨Z267,Z4196,Z267,Z267⟩,⟨Z1186,Z5508,Z1186,Z1186⟩,⟨Z2010,Z6552,Z2010,Z2010⟩,⟨Z2959,(R (R Z7608 u55 55) u119 119),Z2959,Z2959⟩⟩,⟨⟨Z385,Z4848,Z385,Z385⟩,⟨(R u96 Z1451 96),Z5767,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2209,(R (R Z6727 u55 55) u119 119),Z2209,Z2209⟩,⟨(R Z3157 u121 121),(R (R Z7778 u55 55) u119 119),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R u77 (R u74 Z703 74) 77),Z5028,(R u77 (R u74 Z703 74) 77),(R u77 (R u74 Z703 74) 77)⟩,⟨(R u96 Z1645 96),(R Z5968 u75 75),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2378 112),Z6992,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3826,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5339,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6292 u75 75),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2648,Z7491,Z2648,Z2648⟩⟩,⟨⟨Z290,Z4734,Z290,Z290⟩,⟨(R u96 Z1232 96),Z5579,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2047 48),Z6592,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2998,Z7644,Z2998,Z2998⟩⟩,⟨⟨(R u74 Z501 74),Z4906,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u89 (R u77 Z1504 77) 89),Z5809,(R u89 (R u77 Z1504 77) 89),(R u89 (R u77 Z1504 77) 89)⟩,⟨(R u48 Z2248 48),Z6822,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3235 u55 55),Z7805,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5069,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6006,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2428 112),Z7019,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3515⟩⟩,⟨⟨⟨Z174,Z3862,Z174,Z174⟩,⟨Z1114,Z5414,Z1114,Z1114⟩,⟨Z1936,Z6396,Z1936,Z1936⟩,⟨Z2734,(R (R Z7542 u55 55) u119 119),Z2734,Z2734⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4758,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R (R Z1330 u10 10) u25 25),Z5651,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨Z2110,(R (R Z6638 u55 55) u119 119),Z2110,Z2110⟩,⟨Z3055,Z7666,Z3055,Z3055⟩⟩,⟨⟨Z522,Z4928,Z522,Z522⟩,⟨(R u96 Z1548 96),Z5837,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2295,Z6871,Z2295,Z2295⟩,Z3318⟩,⟨⟨Z926,Z5148,Z926,Z926⟩,⟨Z1762,Z6068,Z1762,Z1762⟩,⟨(R u48 Z2467 48),(R (R Z7133 u55 55) u119 119),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3613⟩⟩,⟨⟨⟨Z192,Z3886,Z192,Z192⟩,⟨Z1140,Z5476,Z1140,Z1140⟩,⟨Z1969,Z6465,Z1969,Z1969⟩,⟨Z2781,Z7573,Z2781,Z2781⟩⟩,⟨⟨Z348,Z4783,Z348,Z348⟩,⟨(R u89 Z1390 89),Z5724,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u74 Z2169 74),(R (R Z6676 u55 55) u119 119),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3108,(R (R Z7737 u55 55) u119 119),Z3108,Z3108⟩⟩,⟨⟨(R u77 Z658 77),Z4960,(R u77 Z658 77),(R u77 Z658 77)⟩,⟨(R u96 Z1602 96),Z5867,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2338,Z6953,Z2338,Z2338⟩,Z3378⟩,⟨⟨(R (R Z985 u81 81) u115 115),Z5221,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨Z1819,Z6122,Z1819,Z1819⟩,⟨(R u112 Z2485 112),(R Z7327 u75 75),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3756,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1029,Z5290,Z1029,Z1029⟩,⟨Z1860,(R Z6245 u75 75),Z1860,Z1860⟩,⟨(R u51 (R u49 Z2589 49) 51),(R (R (R Z7373 u55 55) u75 75) u119 119),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨Z275,Z4392,Z275,Z275⟩,⟨(R Z1197 u119 119),Z5543,(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨Z2021,Z6560,Z2021,Z2021⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7614 u55 55) u119 119),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z392,Z4868,Z392,Z392⟩,⟨(R u96 Z1458 96),Z5782,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2223,(R Z6769 u75 75),Z2223,Z2223⟩,⟨Z3177,Z7785,Z3177,Z3177⟩⟩,⟨⟨(R u77 Z707 77),Z5053,(R u77 Z707 77),(R u77 Z707 77)⟩,⟨(R u96 Z1649 96),Z5980,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2388 112),Z6998,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3830,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1076,Z5371,Z1076,Z1076⟩,⟨Z1901,Z6356,Z1901,Z1901⟩,⟨(R Z2676 u115 115),(R (R Z7497 u55 55) u119 119),(R Z2676 u115 115),(R Z2676 u115 115)⟩⟩,⟨⟨Z294,Z4740,Z294,Z294⟩,⟨(R u96 Z1241 96),Z5583,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2064 112),Z6610,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3006,Z7653,Z3006,Z3006⟩⟩,⟨⟨(R u74 Z505 74),Z4913,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u89 Z1510 89),Z5813,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u48 Z2259 48),Z6826,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3260,Z7818,Z3260,Z3260⟩⟩,⟨⟨Z883,Z5092,Z883,Z883⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z6016 u55 55) u119 119),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2432 112),Z7025,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3524⟩⟩,⟨⟨⟨Z178,Z3869,Z178,Z178⟩,⟨Z1124,Z5422,Z1124,Z1124⟩,⟨Z1950,Z6426,Z1950,Z1950⟩,⟨Z2754,(R (R Z7553 u55 55) u119 119),Z2754,Z2754⟩⟩,⟨⟨Z330,Z4763,Z330,Z330⟩,⟨(R u89 Z1337 89),Z5679,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R (R Z2135 u73 73) u121 121),Z6648,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z3075,(R (R Z7674 u55 55) u119 119),Z3075,Z3075⟩⟩,⟨⟨(R Z588 u10 10),Z4933,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1558 96),Z5849,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2317 u13 13),Z6896,(R Z2317 u13 13),(R Z2317 u13 13)⟩,Z3328⟩,⟨⟨(R Z932 u81 81),Z5177,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u51 Z1771 51),Z6080,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u112 Z2473 112),(R (R Z7148 u55 55) u119 119),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4052,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1144,Z5484,Z1144,Z1144⟩,⟨Z1973,Z6476,Z1973,Z1973⟩,⟨Z2785,Z7588,Z2785,Z2785⟩⟩,⟨⟨Z352,Z4801,Z352,Z352⟩,⟨(R u89 Z1401 89),Z5743,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u74 Z2177 74),Z6688,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R Z7755 u55 55) u119 119),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R u77 (R Z665 u73 73) 77),Z4971,(R u77 (R Z665 u73 73) 77),(R u77 (R Z665 u73 73) 77)⟩,⟨(R u96 Z1606 96),Z5871,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2342,Z6961,Z2342,Z2342⟩,Z3388⟩,⟨⟨Z992,Z5249,Z992,Z992⟩,⟨Z1828,Z6133,Z1828,Z1828⟩,⟨(R u113 Z2516 113),(R Z7333 u75 75),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3761,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1038,Z5311,Z1038,Z1038⟩,⟨Z1867,(R Z6270 u75 75),Z1867,Z1867⟩,⟨(R u51 Z2633 51),(R Z7385 u75 75),(R u51 Z2633 51),(R u51 Z2633 51)⟩⟩,⟨⟨Z282,Z4588,Z282,Z282⟩,⟨(R u32 Z1206 32),Z5554,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2027 u119 119),Z6575,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2988,Z7620,Z2988,Z2988⟩⟩,⟨⟨Z404,Z4882,Z404,Z404⟩,⟨(R (R Z1489 u13 13) u25 25),Z5788,(R (R Z1489 u13 13) u25 25),(R (R Z1489 u13 13) u25 25)⟩,⟨Z2232,(R (R Z6802 u55 55) u119 119),Z2232,Z2232⟩,⟨Z3189,Z7789,Z3189,Z3189⟩⟩,⟨⟨(R Z748 u13 13),Z5058,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u96 Z1653 96),Z5992,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2403 48),(R (R Z7005 u55 55) u119 119),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3489⟩⟩,⟨⟨⟨Z158,Z3843,Z158,Z158⟩,⟨(R Z1091 u81 81),Z5381,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1919,Z6374,Z1919,Z1919⟩,⟨Z2680,Z7506,Z2680,Z2680⟩⟩,⟨⟨Z298,Z4746,Z298,Z298⟩,⟨(R u96 Z1247 96),Z5597,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2071 112),Z6617,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3044,Z7658,Z3044,Z3044⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4919,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u32 Z1523 32),Z5823,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2274 112),Z6851,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7823 u55 55) u119 119),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5105,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6030,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2436 112),(R (R Z7031 u55 55) u119 119),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3536⟩⟩,⟨⟨⟨Z184,Z3874,Z184,Z184⟩,⟨Z1128,Z5453,Z1128,Z1128⟩,⟨Z1955,(R (R Z6436 u55 55) u119 119),Z1955,Z1955⟩,⟨Z2763,Z7558,Z2763,Z2763⟩⟩,⟨⟨Z334,Z4771,Z334,Z334⟩,⟨(R u89 (R u74 Z1341 74) 89),Z5692,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨Z2153,(R (R Z6658 u55 55) u119 119),Z2153,Z2153⟩,⟨Z3086,Z7679,Z3086,Z3086⟩⟩,⟨⟨(R u74 Z606 74),Z4937,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1574 32),Z5856,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u77 Z2328 77),(R Z6923 u75 75),(R u77 Z2328 77),(R u77 Z2328 77)⟩,Z3337⟩,⟨⟨(R u51 Z943 51),Z5192,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨Z1800,(R (R Z6088 u55 55) u119 119),Z1800,Z1800⟩,⟨(R u112 Z2477 112),Z7164,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4080,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1148,Z5497,Z1148,Z1148⟩,⟨Z1977,Z6484,Z1977,Z1977⟩,⟨(R Z2864 u55 55),Z7592,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z366,Z4808,Z366,Z366⟩,⟨(R u32 Z1426 32),Z5749,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2183,(R (R Z6697 u55 55) u119 119),Z2183,Z2183⟩,⟨Z3140,(R (R Z7764 u55 55) u119 119),Z3140,Z3140⟩⟩,⟨⟨(R u77 (R Z670 u73 73) 77),Z4993,(R u77 (R Z670 u73 73) 77),(R u77 (R Z670 u73 73) 77)⟩,⟨(R u32 Z1630 32),Z5934,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2360 48),Z6966,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3395⟩,⟨⟨Z1014,Z5258,Z1014,Z1014⟩,⟨Z1845,Z6142,Z1845,Z1845⟩,⟨(R u113 Z2551 113),(R (R (R Z7339 u55 55) u75 75) u119 119),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3813,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1042,Z5330,Z1042,Z1042⟩,⟨Z1871,(R (R (R Z6280 u55 55) u75 75) u119 119),Z1871,Z1871⟩,⟨(R u51 Z2638 51),(R (R (R Z7392 u55 55) u75 75) u119 119),(R u51 Z2638 51),(R u51 Z2638 51)⟩⟩,⟨⟨Z286,Z4720,Z286,Z286⟩,⟨(R u32 Z1218 32),Z5565,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2035 48),Z6584,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2994 u121 121),(R (R Z7627 u55 55) u119 119),(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨(R u74 Z497 74),Z4902,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u89 Z1499 89),Z5800,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R Z2239 u75 75),Z6813,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3207,Z7797,Z3207,Z3207⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5063,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1657 96),Z5996,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2407 48),(R (R Z7012 u55 55) u119 119),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3498⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3854,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1101,Z5410,Z1101,Z1101⟩,⟨Z1924,(R (R Z6385 u55 55) u119 119),Z1924,Z1924⟩,⟨(R u113 Z2724 113),Z7531,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z309,Z4750,Z309,Z309⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5631,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2083,Z6630,Z2083,Z2083⟩,⟨(R (R Z3049 u115 115) u121 121),Z7662,(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨(R u9 Z515 9),Z4923,(R u9 Z515 9),(R u9 Z515 9)⟩,⟨(R u32 Z1534 32),Z5831,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2281 112),Z6864,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7829 u55 55) u119 119),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z921,Z5137,Z921,Z921⟩,⟨Z1755,Z6048,Z1755,Z1755⟩,⟨(R u48 Z2460 48),Z7097,(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3589⟩⟩,⟨⟨⟨Z188,Z3878,Z188,Z188⟩,⟨Z1134,Z5467,Z1134,Z1134⟩,⟨Z1959,Z6456,Z1959,Z1959⟩,⟨Z2775,Z7568,Z2775,Z2775⟩⟩,⟨⟨Z342,Z4777,Z342,Z342⟩,⟨(R u74 Z1350 74),Z5706,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2164,Z6668,Z2164,Z2164⟩,⟨Z3101,Z7685,Z3101,Z3101⟩⟩,⟨⟨(R u77 Z648 77),Z4952,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u32 Z1581 32),Z5863,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2333,(R Z6930 u75 75),Z2333,Z2333⟩,Z3353⟩,⟨⟨Z970,Z5212,Z970,Z970⟩,⟨(R Z1814 u115 115),(R Z6108 u75 75),(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u112 Z2481 112),(R Z7320 u75 75),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3644⟩⟩,⟨⟨⟨Z247,Z4168,Z247,Z247⟩,⟨(R Z1173 u55 55),Z5503,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R Z2001 u55 55),Z6538,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R Z2890 u119 119),Z7598,(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨Z379,Z4825,Z379,Z379⟩,⟨(R u96 Z1444 96),Z5759,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2203,Z6718,Z2203,Z2203⟩,⟨(R Z3153 u121 121),(R (R Z7772 u55 55) u119 119),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z5006,(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,⟨(R u32 Z1639 32),Z5955,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2364 48),Z6975,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3433⟩,⟨⟨Z1018,Z5274,Z1018,Z1018⟩,⟨Z1850,Z6152,Z1850,Z1850⟩,⟨(R u113 Z2555 113),(R Z7353 u75 75),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3716,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1024,Z5283,Z1024,Z1024⟩,⟨Z1857,Z6164,Z1857,Z1857⟩,⟨(R u51 (R u49 Z2577 49) 51),(R Z7367 u75 75),(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩⟩,⟨⟨(R (R Z268 u2 2) u5 5),Z4216,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨Z1191,Z5526,Z1191,Z1191⟩,⟨Z2014,(R (R Z6554 u55 55) u119 119),Z2014,Z2014⟩,⟨Z2962,Z7610,Z2962,Z2962⟩⟩,⟨⟨Z386,Z4859,Z386,Z386⟩,⟨(R u96 Z1452 96),Z5770,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2214,Z6728,Z2214,Z2214⟩,⟨Z3158,Z7782,Z3158,Z3158⟩⟩,⟨⟨(R u77 (R u74 Z704 74) 77),Z5035,(R u77 (R u74 Z704 74) 77),(R u77 (R u74 Z704 74) 77)⟩,⟨(R u96 Z1646 96),Z5974,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2385 112),Z6995,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3827,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5351,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6349,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2670,Z7492,Z2670,Z2670⟩⟩,⟨⟨Z291,Z4735,Z291,Z291⟩,⟨(R u96 Z1235 96),Z5580,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2050 48),Z6596,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2999,Z7645,Z2999,Z2999⟩⟩,⟨⟨(R u74 Z502 74),Z4907,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u89 Z1505 89),Z5810,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u48 Z2253 48),Z6823,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3236 u55 55),Z7806,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5070,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6008,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2429 112),Z7022,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3517⟩⟩,⟨⟨⟨Z175,Z3863,Z175,Z175⟩,⟨Z1115,Z5415,Z1115,Z1115⟩,⟨Z1943,Z6413,Z1943,Z1943⟩,⟨Z2748,Z7547,Z2748,Z2748⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4760,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R Z1333 u10 10),Z5652,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R Z2130 u121 121),(R (R Z6640 u55 55) u119 119),(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z3056,Z7667,Z3056,Z3056⟩⟩,⟨⟨(R u9 Z524 9),Z4929,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨(R u96 Z1549 96),Z5842,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2303,(R (R Z6874 u55 55) u119 119),Z2303,Z2303⟩,Z3320⟩,⟨⟨Z927,Z5156,Z927,Z927⟩,⟨Z1763,Z6070,Z1763,Z1763⟩,⟨(R u48 Z2469 48),Z7137,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3614⟩⟩,⟨⟨⟨Z193,Z3976,Z193,Z193⟩,⟨Z1141,Z5478,Z1141,Z1141⟩,⟨Z1970,Z6466,Z1970,Z1970⟩,⟨Z2782,(R (R Z7574 u55 55) u119 119),Z2782,Z2782⟩⟩,⟨⟨Z349,Z4784,Z349,Z349⟩,⟨Z1395,Z5738,Z1395,Z1395⟩,⟨Z2170,Z6680,Z2170,Z2170⟩,⟨Z3109,Z7748,Z3109,Z3109⟩⟩,⟨⟨(R u77 Z659 77),Z4961,(R u77 Z659 77),(R u77 Z659 77)⟩,⟨(R u96 Z1603 96),Z5868,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u77 Z2339 77),Z6954,(R u77 Z2339 77),(R u77 Z2339 77)⟩,Z3380⟩,⟨⟨(R (R Z986 u81 81) u115 115),Z5225,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨Z1820,Z6124,Z1820,Z1820⟩,⟨(R u112 Z2487 112),(R (R (R Z7328 u55 55) u75 75) u119 119),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3660⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3758,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z1031,Z5297,Z1031,Z1031⟩,⟨Z1864,(R Z6257 u75 75),Z1864,Z1864⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z7375 u75 75),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨Z276,Z4396,Z276,Z276⟩,⟨(R Z1198 u119 119),Z5547,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨(R Z2024 u119 119),Z6564,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7616,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z395,Z4869,Z395,Z395⟩,⟨Z1466,Z5784,Z1466,Z1466⟩,⟨Z2226,(R Z6771 u75 75),Z2226,Z2226⟩,⟨Z3181,Z7786,Z3181,Z3181⟩⟩,⟨⟨(R u74 Z715 74),Z5055,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1650 96),Z5982,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2389 112),Z7002,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3831,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1077,Z5372,Z1077,Z1077⟩,⟨Z1905,Z6361,Z1905,Z1905⟩,⟨(R Z2677 u115 115),Z7500,(R Z2677 u115 115),(R Z2677 u115 115)⟩⟩,⟨⟨Z295,Z4742,Z295,Z295⟩,⟨(R u96 Z1242 96),Z5584,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2065 112),Z6612,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3009,Z7654,Z3009,Z3009⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4915,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u89 (R u77 Z1511 77) 89),Z5814,(R u89 (R u77 Z1511 77) 89),(R u89 (R u77 Z1511 77) 89)⟩,⟨(R u48 Z2261 48),(R (R Z6844 u55 55) u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3261 u119 119),(R (R Z7819 u55 55) u119 119),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z894,Z5094,Z894,Z894⟩,⟨(R (R Z1734 u2 2) u33 33),Z6020,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2433 112),(R (R Z7027 u55 55) u119 119),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3525⟩⟩,⟨⟨⟨Z179,Z3870,Z179,Z179⟩,⟨Z1125,Z5427,Z1125,Z1125⟩,⟨Z1951,Z6428,Z1951,Z1951⟩,⟨(R (R Z2755 u50 50) u53 53),Z7554,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z331,Z4767,Z331,Z331⟩,⟨(R u89 Z1338 89),Z5681,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2136,Z6650,Z2136,Z2136⟩,⟨Z3077,Z7675,Z3077,Z3077⟩⟩,⟨⟨Z590,Z4934,Z590,Z590⟩,⟨(R u96 Z1559 96),Z5851,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R Z2318 u13 13),(R Z6919 u75 75),(R Z2318 u13 13),(R Z2318 u13 13)⟩,Z3331⟩,⟨⟨(R Z933 u81 81),Z5182,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R Z1787 u3 3) u33 33),Z6084,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2474 112),(R (R Z7154 u55 55) u119 119),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4056,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1145,Z5486,Z1145,Z1145⟩,⟨Z1974,(R (R Z6478 u55 55) u119 119),Z1974,Z1974⟩,⟨Z2786,Z7589,Z2786,Z2786⟩⟩,⟨⟨Z353,Z4803,Z353,Z353⟩,⟨(R Z1411 u75 75),Z5744,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u74 Z2178 74),(R (R Z6692 u55 55) u119 119),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R (R Z3130 u53 53) u57 57),Z7756,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u77 (R Z666 u73 73) 77),Z4973,(R u77 (R Z666 u73 73) 77),(R u77 (R Z666 u73 73) 77)⟩,⟨(R u96 Z1607 96),Z5872,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2349 48),Z6962,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3392⟩,⟨⟨Z993,Z5252,Z993,Z993⟩,⟨Z1834,Z6136,Z1834,Z1834⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),(R Z7334 u75 75),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3763,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1039,Z5312,Z1039,Z1039⟩,⟨Z1868,(R Z6272 u75 75),Z1868,Z1868⟩,⟨(R u51 Z2634 51),(R Z7386 u75 75),(R u51 Z2634 51),(R u51 Z2634 51)⟩⟩,⟨⟨Z283,Z4620,Z283,Z283⟩,⟨(R u32 Z1209 32),Z5556,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2028 u119 119),Z6576,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2991,(R (R Z7623 u55 55) u119 119),Z2991,Z2991⟩⟩,⟨⟨Z405,Z4888,Z405,Z405⟩,⟨(R Z1490 u13 13),Z5793,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨Z2236,Z6806,Z2236,Z2236⟩,⟨Z3192,(R (R Z7791 u55 55) u119 119),Z3192,Z3192⟩⟩,⟨⟨(R u77 Z765 77),Z5059,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u96 Z1654 96),Z5993,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2404 48),Z7006,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3491⟩⟩,⟨⟨⟨Z159,Z3845,Z159,Z159⟩,⟨(R Z1093 u81 81),Z5389,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1920,Z6378,Z1920,Z1920⟩,⟨(R u113 Z2712 113),(R (R Z7508 u55 55) u119 119),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z299,Z4747,Z299,Z299⟩,⟨(R u89 Z1281 89),Z5616,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2073 112),Z6620,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z3046 u115 115) u121 121),Z7659,(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4920,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u32 Z1530 32),Z5825,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2275 112),Z6853,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7824,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5106,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1749,Z6032,Z1749,Z1749⟩,⟨(R u112 Z2437 112),(R (R Z7032 u55 55) u119 119),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3564⟩⟩,⟨⟨⟨Z185,Z3875,Z185,Z185⟩,⟨Z1130,Z5459,Z1130,Z1130⟩,⟨Z1956,Z6440,Z1956,Z1956⟩,⟨Z2764,(R (R Z7561 u55 55) u119 119),Z2764,Z2764⟩⟩,⟨⟨Z335,Z4773,Z335,Z335⟩,⟨(R u89 Z1342 89),Z5693,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R Z2158 u10 10),(R (R Z6660 u55 55) u119 119),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3087,(R (R Z7682 u55 55) u119 119),Z3087,Z3087⟩⟩,⟨⟨(R Z616 u75 75),Z4938,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1575 32),Z5859,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u77 Z2330 77),(R Z6926 u75 75),(R u77 Z2330 77),(R u77 Z2330 77)⟩,Z3339⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5193,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1809,Z6089,Z1809,Z1809⟩,⟨(R u112 Z2478 112),(R (R Z7168 u55 55) u119 119),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3639⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z4124,(R u77 (R u65 Z237 65) 77),(R u77 (R u65 Z237 65) 77)⟩,⟨Z1160,Z5498,Z1160,Z1160⟩,⟨Z1978,Z6489,Z1978,Z1978⟩,⟨(R Z2865 u55 55),(R (R Z7593 u55 55) u119 119),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z375,Z4812,Z375,Z375⟩,⟨(R u32 Z1431 32),Z5750,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2189,(R (R Z6700 u55 55) u119 119),Z2189,Z2189⟩,⟨Z3141,Z7769,Z3141,Z3141⟩⟩,⟨⟨Z671,Z5001,Z671,Z671⟩,⟨(R u32 Z1634 32),(R (R Z5938 u55 55) u119 119),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2361 48),(R (R Z6967 u55 55) u119 119),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3397⟩,⟨⟨Z1015,Z5259,Z1015,Z1015⟩,⟨Z1846,Z6144,Z1846,Z1846⟩,⟨(R u113 Z2552 113),(R Z7340 u75 75),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3816,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1044,Z5334,Z1044,Z1044⟩,⟨Z1873,(R Z6281 u75 75),Z1873,Z1873⟩,⟨Z2645,(R (R (R Z7393 u55 55) u75 75) u119 119),Z2645,Z2645⟩⟩,⟨⟨Z287,Z4728,Z287,Z287⟩,⟨(R u32 Z1219 32),Z5573,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2038 48),(R (R Z6585 u55 55) u119 119),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2995 u121 121),(R (R Z7628 u55 55) u119 119),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R u74 Z498 74),Z4903,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u77 Z1500 77),Z5801,(R u77 Z1500 77),(R u77 Z1500 77)⟩,⟨(R Z2240 u75 75),(R (R Z6814 u55 55) u119 119),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3208,(R (R Z7799 u55 55) u119 119),Z3208,Z3208⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5064,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1658 96),Z5998,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2408 48),Z7016,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3510⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3859,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1102,Z5411,Z1102,Z1102⟩,⟨Z1930,(R (R Z6386 u55 55) u119 119),Z1930,Z1930⟩,⟨(R u113 Z2725 113),Z7533,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z310,Z4751,Z310,Z310⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5642,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2084,Z6632,Z2084,Z2084⟩,⟨(R (R Z3051 u115 115) u121 121),(R (R Z7663 u55 55) u119 119),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨(R u9 Z516 9),Z4924,(R u9 Z516 9),(R u9 Z516 9)⟩,⟨(R u32 Z1535 32),Z5832,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2285 112),(R (R Z6865 u55 55) u119 119),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7834,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z922,Z5138,Z922,Z922⟩,⟨Z1759,Z6054,Z1759,Z1759⟩,⟨(R u48 Z2462 48),Z7102,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3594⟩⟩,⟨⟨⟨Z189,Z3880,Z189,Z189⟩,⟨Z1137,Z5470,Z1137,Z1137⟩,⟨Z1960,Z6458,Z1960,Z1960⟩,⟨Z2778,Z7569,Z2778,Z2778⟩⟩,⟨⟨Z343,Z4778,Z343,Z343⟩,⟨(R u74 Z1353 74),Z5707,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u74 Z2166 74),Z6672,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3103,Z7687,Z3103,Z3103⟩⟩,⟨⟨(R u77 Z652 77),Z4955,(R u77 Z652 77),(R u77 Z652 77)⟩,⟨(R u96 Z1599 96),Z5864,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u77 Z2334 77),Z6946,(R u77 Z2334 77),(R u77 Z2334 77)⟩,Z3359⟩,⟨⟨Z979,Z5213,Z979,Z979⟩,⟨(R Z1815 u115 115),Z6113,(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R u112 Z2482 112),(R Z7322 u75 75),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3651⟩⟩,⟨⟨⟨Z261,Z4172,Z261,Z261⟩,⟨Z1175,Z5504,Z1175,Z1175⟩,⟨(R Z2002 u55 55),Z6542,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R Z2891 u119 119),Z7599,(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨Z380,Z4837,Z380,Z380⟩,⟨(R u96 Z1445 96),Z5760,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2204,Z6719,Z2204,Z2204⟩,⟨(R Z3154 u121 121),Z7773,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R Z695 u13 13),Z5008,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u32 Z1642 32),Z5956,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2375 112),Z6977,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3434⟩,⟨⟨Z1019,Z5276,Z1019,Z1019⟩,⟨Z1851,(R (R Z6153 u55 55) u119 119),Z1851,Z1851⟩,⟨(R u113 Z2556 113),(R (R (R Z7358 u55 55) u75 75) u119 119),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3733,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1025,Z5284,Z1025,Z1025⟩,⟨Z1858,Z6165,Z1858,Z1858⟩,⟨(R u51 (R u49 Z2578 49) 51),(R Z7368 u75 75),(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z4220,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1195,Z5529,Z1195,Z1195⟩,⟨Z2016,(R (R Z6556 u55 55) u119 119),Z2016,Z2016⟩,⟨Z2965,Z7612,Z2965,Z2965⟩⟩,⟨⟨Z389,Z4865,Z389,Z389⟩,⟨(R u96 Z1456 96),Z5771,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2217,(R (R Z6744 u55 55) u119 119),Z2217,Z2217⟩,⟨Z3163,(R (R Z7783 u55 55) u119 119),Z3163,Z3163⟩⟩,⟨⟨(R u77 Z705 77),Z5041,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R u96 Z1647 96),Z5976,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2386 112),Z6996,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3828,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1070,Z5362,Z1070,Z1070⟩,⟨Z1899,Z6350,Z1899,Z1899⟩,⟨Z2674,Z7494,Z2674,Z2674⟩⟩,⟨⟨Z292,Z4736,Z292,Z292⟩,⟨(R u96 Z1236 96),Z5581,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2058 112),Z6597,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u51 Z3004 51),(R (R Z7648 u55 55) u119 119),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R u74 Z503 74),Z4911,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u77 Z1508 77),Z5811,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u48 Z2254 48),Z6824,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3258 u119 119),Z7809,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5071,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1712,Z6012,Z1712,Z1712⟩,⟨(R u112 Z2430 112),(R (R Z7023 u55 55) u119 119),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3519⟩⟩,⟨⟨⟨Z176,Z3866,Z176,Z176⟩,⟨Z1121,Z5416,Z1121,Z1121⟩,⟨Z1945,Z6420,Z1945,Z1945⟩,⟨Z2749,(R (R Z7548 u55 55) u119 119),Z2749,Z2749⟩⟩,⟨⟨Z328,Z4761,Z328,Z328⟩,⟨(R u89 Z1335 89),Z5664,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6642,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z3066,(R (R Z7669 u55 55) u119 119),Z3066,Z3066⟩⟩,⟨⟨(R u9 Z525 9),Z4930,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨(R u96 Z1556 96),Z5846,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2309,Z6875,Z2309,Z2309⟩,Z3322⟩,⟨⟨(R Z930 u81 81),Z5157,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1765,Z6074,Z1765,Z1765⟩,⟨(R u48 Z2471 48),Z7140,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3980,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1142,Z5479,Z1142,Z1142⟩,⟨Z1971,Z6472,Z1971,Z1971⟩,⟨Z2783,Z7576,Z2783,Z2783⟩⟩,⟨⟨Z350,Z4785,Z350,Z350⟩,⟨(R u89 Z1397 89),Z5741,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u74 Z2171 74),Z6684,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3115,(R (R Z7750 u55 55) u119 119),Z3115,Z3115⟩⟩,⟨⟨(R u77 Z660 77),Z4965,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u96 Z1604 96),Z5869,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u77 Z2340 77),(R (R Z6955 u55 55) u119 119),(R u77 Z2340 77),(R u77 Z2340 77)⟩,Z3384⟩,⟨⟨(R (R Z988 u81 81) u115 115),Z5226,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨Z1821,Z6130,Z1821,Z1821⟩,⟨(R u113 Z2507 113),(R Z7330 u75 75),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3759,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1036,Z5298,Z1036,Z1036⟩,⟨Z1865,(R Z6260 u75 75),Z1865,Z1865⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z7383 u75 75),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨Z277,Z4512,Z277,Z277⟩,⟨(R Z1199 u119 119),Z5548,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2025,Z6573,Z2025,Z2025⟩,⟨Z2985,Z7618,Z2985,Z2985⟩⟩,⟨⟨Z401,Z4875,Z401,Z401⟩,⟨Z1481,Z5785,Z1481,Z1481⟩,⟨Z2227,(R (R (R Z6775 u55 55) u75 75) u119 119),Z2227,Z2227⟩,⟨Z3182,(R (R Z7787 u55 55) u119 119),Z3182,Z3182⟩⟩,⟨⟨Z741,Z5056,Z741,Z741⟩,⟨(R u96 Z1651 96),Z5984,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2390 112),Z7003,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3460⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3832,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z1082,Z5374,Z1082,Z1082⟩,⟨Z1917,Z6362,Z1917,Z1917⟩,⟨(R Z2678 u115 115),Z7503,(R Z2678 u115 115),(R Z2678 u115 115)⟩⟩,⟨⟨Z296,Z4743,Z296,Z296⟩,⟨(R u96 Z1244 96),Z5585,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2067 112),(R (R Z6614 u55 55) u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3018,Z7655,Z3018,Z3018⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4916,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u77 Z1512 77),Z5815,(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨(R u112 Z2269 112),Z6848,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3262 u119 119),Z7820,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5096,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6024,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2434 112),Z7028,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3528⟩⟩,⟨⟨⟨Z180,Z3872,Z180,Z180⟩,⟨Z1126,Z5429,Z1126,Z1126⟩,⟨Z1953,Z6432,Z1953,Z1953⟩,⟨(R (R Z2757 u50 50) u53 53),Z7555,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z332,Z4768,Z332,Z332⟩,⟨(R u89 (R u74 Z1339 74) 89),Z5684,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨Z2144,Z6652,Z2144,Z2144⟩,⟨Z3078,Z7676,Z3078,Z3078⟩⟩,⟨⟨(R Z591 u10 10),Z4935,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1560 96),Z5852,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2326,(R Z6920 u75 75),Z2326,Z2326⟩,Z3333⟩,⟨⟨(R Z934 u81 81),Z5189,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1796,(R (R Z6085 u55 55) u119 119),Z1796,Z1796⟩,⟨(R u112 Z2475 112),Z7158,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3632⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z4064,(R u77 (R u65 Z231 65) 77),(R u77 (R u65 Z231 65) 77)⟩,⟨Z1146,Z5487,Z1146,Z1146⟩,⟨Z1975,(R (R Z6480 u55 55) u119 119),Z1975,Z1975⟩,⟨Z2840,Z7590,Z2840,Z2840⟩⟩,⟨⟨Z354,Z4804,Z354,Z354⟩,⟨(R u32 Z1420 32),Z5747,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u74 Z2180 74),(R (R Z6694 u55 55) u119 119),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R (R Z3131 u53 53) u57 57),Z7757,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z4974,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨(R u96 Z1608 96),Z5882,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2351 48),Z6964,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3393⟩,⟨⟨Z999,Z5255,Z999,Z999⟩,⟨Z1843,Z6138,Z1843,Z1843⟩,⟨(R u113 Z2549 113),(R Z7335 u75 75),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3764,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1040,Z5313,Z1040,Z1040⟩,⟨Z1869,(R Z6276 u75 75),Z1869,Z1869⟩,⟨(R u51 Z2636 51),(R (R (R Z7388 u55 55) u75 75) u119 119),(R u51 Z2636 51),(R u51 Z2636 51)⟩⟩,⟨⟨Z284,Z4712,Z284,Z284⟩,⟨(R u32 Z1210 32),Z5557,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2029 u119 119),Z6578,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z2992,Z7624,Z2992,Z2992⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z4899,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u89 Z1497 89),Z5795,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R Z2237 u75 75),Z6808,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3205,(R (R Z7792 u55 55) u119 119),Z3205,Z3205⟩⟩,⟨⟨(R Z775 u75 75),Z5060,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1655 96),Z5994,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2405 48),Z7007,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3495⟩⟩,⟨⟨⟨Z160,Z3848,Z160,Z160⟩,⟨(R Z1094 u81 81),Z5393,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1922,Z6380,Z1922,Z1922⟩,⟨(R u113 Z2713 113),Z7509,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z300,Z4748,Z300,Z300⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5621,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u112 Z2074 112),Z6624,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3047 u115 115) u121 121),Z7660,(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨(R u74 Z511 74),Z4921,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u32 Z1532 32),Z5826,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2279 112),Z6856,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7827 u55 55) u119 119),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5107,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1750,Z6045,Z1750,Z1750⟩,⟨Z2453,(R (R (R Z7064 u55 55) u75 75) u119 119),Z2453,Z2453⟩,Z3566⟩⟩,⟨⟨⟨Z186,Z3876,Z186,Z186⟩,⟨Z1131,Z5462,Z1131,Z1131⟩,⟨Z1957,Z6445,Z1957,Z1957⟩,⟨Z2770,(R (R Z7562 u55 55) u119 119),Z2770,Z2770⟩⟩,⟨⟨Z336,Z4774,Z336,Z336⟩,⟨(R u89 (R u74 Z1343 74) 89),Z5697,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨(R Z2159 u10 10),Z6661,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3092,(R (R Z7683 u55 55) u119 119),Z3092,Z3092⟩⟩,⟨⟨(R u77 Z646 77),Z4941,(R u77 Z646 77),(R u77 Z646 77)⟩,⟨(R u32 Z1578 32),Z5861,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u77 Z2331 77),(R Z6927 u75 75),(R u77 Z2331 77),(R u77 Z2331 77)⟩,Z3341⟩,⟨⟨Z967,Z5198,Z967,Z967⟩,⟨(R Z1812 u115 115),Z6092,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2479 112),(R Z7307 u75 75),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3641⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z4152,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,⟨Z1162,Z5501,Z1162,Z1162⟩,⟨Z1988,Z6534,Z1988,Z1988⟩,⟨Z2866,Z7595,Z2866,Z2866⟩⟩,⟨⟨Z377,Z4816,Z377,Z377⟩,⟨(R u32 Z1432 32),Z5751,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2193,Z6705,Z2193,Z2193⟩,⟨Z3147,Z7770,Z3147,Z3147⟩⟩,⟨⟨(R (R Z692 u10 10) u13 13),Z5002,(R (R Z692 u10 10) u13 13),(R (R Z692 u10 10) u13 13)⟩,⟨(R u32 Z1636 32),Z5942,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2362 48),Z6969,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3399⟩,⟨⟨Z1016,Z5261,Z1016,Z1016⟩,⟨Z1847,Z6148,Z1847,Z1847⟩,⟨(R u113 Z2553 113),(R Z7341 u75 75),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3817,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R (R Z1064 u17 17) u53 53),Z5336,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6284 u75 75),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2646,(R (R (R Z7394 u55 55) u75 75) u119 119),Z2646,Z2646⟩⟩,⟨⟨Z288,Z4732,Z288,Z288⟩,⟨(R u32 Z1221 32),Z5574,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2044 48),(R (R Z6586 u55 55) u119 119),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2996 u121 121),(R (R Z7629 u55 55) u119 119),(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨(R u74 Z499 74),Z4904,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u77 Z1502 77),Z5807,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R Z2241 u75 75),Z6820,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3210,Z7803,Z3210,Z3210⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5065,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6002,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2409 48),Z7017,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3512⟩⟩,⟨⟨⟨Z172,Z3860,Z172,Z172⟩,⟨Z1105,Z5412,Z1105,Z1105⟩,⟨Z1931,(R (R Z6388 u55 55) u119 119),Z1931,Z1931⟩,⟨(R u113 Z2726 113),Z7534,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z320,Z4754,Z320,Z320⟩,⟨Z1307,Z5646,Z1307,Z1307⟩,⟨(R u9 Z2090 9),Z6634,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨Z3052,Z7664,Z3052,Z3052⟩⟩,⟨⟨Z518,Z4926,Z518,Z518⟩,⟨(R u96 Z1546 96),Z5834,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2286 112),Z6869,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7838 u55 55) u119 119),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z923,Z5140,Z923,Z923⟩,⟨Z1760,Z6061,Z1760,Z1760⟩,⟨(R u48 Z2464 48),(R (R Z7103 u55 55) u119 119),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3595⟩⟩,⟨⟨⟨Z190,Z3881,Z190,Z190⟩,⟨Z1138,Z5472,Z1138,Z1138⟩,⟨Z1963,Z6460,Z1963,Z1963⟩,⟨Z2779,Z7571,Z2779,Z2779⟩⟩,⟨⟨Z344,Z4780,Z344,Z344⟩,⟨Z1380,Z5720,Z1380,Z1380⟩,⟨Z2167,(R (R Z6673 u55 55) u119 119),Z2167,Z2167⟩,⟨Z3104,Z7734,Z3104,Z3104⟩⟩,⟨⟨(R u77 Z653 77),Z4957,(R u77 Z653 77),(R u77 Z653 77)⟩,⟨(R u96 Z1600 96),Z5865,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u77 Z2336 77),Z6949,(R u77 Z2336 77),(R u77 Z2336 77)⟩,Z3372⟩,⟨⟨(R Z983 u81 81),Z5215,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R Z1817 u115 115),Z6114,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u112 Z2483 112),(R Z7323 u75 75),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3654⟩⟩,⟨⟨⟨Z262,Z4184,Z262,Z262⟩,⟨Z1180,Z5505,Z1180,Z1180⟩,⟨Z2004,Z6546,Z2004,Z2004⟩,⟨Z2946,Z7600,Z2946,Z2946⟩⟩,⟨⟨Z382,Z4843,Z382,Z382⟩,⟨(R u96 Z1446 96),Z5764,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2205,Z6722,Z2205,Z2205⟩,⟨Z3155,Z7775,Z3155,Z3155⟩⟩,⟨⟨(R Z697 u10 10),Z5020,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1643 96),Z5960,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2376 112),(R (R Z6978 u55 55) u119 119),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3436⟩,⟨⟨Z1021,Z5277,Z1021,Z1021⟩,⟨Z1852,(R (R Z6154 u55 55) u119 119),Z1852,Z1852⟩,⟨(R u113 Z2557 113),(R Z7362 u75 75),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3710⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32090 ok32090)
