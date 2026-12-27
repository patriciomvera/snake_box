import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s33785 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3457357) (lf 7305658335394219212826) (lf 2113540)) (node (lf 819750800968704134) (lf 9297969746852769595420) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 127008023060679) (lf 141296371154952) (lf 127008023060679) (lf 127008023060679)) (node (lf 15503777959) (lf 7748398197666958622728) (lf 15503777959) (lf 15503777959))) (node (node (lf 1155085) (lf 5756068777307456864272) (lf 8781541983078813581350) (lf 1155085)) (node (lf 1433647) (lf 7527109338470707314718) (lf 1433647) (lf 1433647)) (node (lf 131405532717199) (lf 10804707348) (lf 131405532717199) (lf 131405532717199)) (node (lf 1974481) (lf 9224119711366920847372) (lf 1974481) (lf 1974481))) (node (node (lf 7674638256168252850316) (lf 8043618164838932889616) (lf 1098993765719113810) (lf 7674638256168252850316)) (node (lf 1482805) (lf 9371765740242601426990) (lf 1482805) (lf 1482805)) (node (lf 65426781003799) (lf 1071946878649925665) (lf 65426781003799) (lf 65426781003799)) (node (lf 68727732084797) (lf 9224119712466432475150) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 51131384569883) (lf 9371765728147973521432) (lf 51131384569883) (lf 51131384569883)) (node (lf 12685107381) (lf 8043735281518988918842) (lf 12685107381) (lf 12685107381)) (node (lf 6241820701) (lf 1157562559160598638) (lf 6241820701) (lf 6241820701)) (node (lf 3277077) (lf 108859570569236) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074084997) (lf 3375457) (lf 111061010137114) (lf 11074084997)) (node (lf 101716168335497) (lf 8855337961075482624028) (lf 101716168335497) (lf 101716168335497)) (node (lf 14564270279) (lf 141296371941384) (lf 14564270279) (lf 14564270279)) (node (lf 1958123) (lf 1071931486024613896) (lf 1958123) (lf 1958123))) (node (node (lf 95118293049477) (lf 6346382602065745772560) (lf 9224471006431507546150) (lf 95118293049477)) (node (lf 105015105904807) (lf 9371900839435329765406) (lf 105015105904807) (lf 105015105904807)) (node (lf 7583965257) (lf 141304022384660) (lf 7583965257) (lf 7583965257)) (node (lf 7852433461) (lf 111060070613004) (lf 7852433461) (lf 7852433461))) (node (node (lf 30238650343447) (lf 8855391997673941401616) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819292327) (lf 8043744282121173909550) (lf 12819292327) (lf 12819292327)) (node (lf 5973385241) (lf 1098969579348983846) (lf 5973385241) (lf 5973385241)) (node (lf 115457138711704186097745982) (lf 1126010967047487502) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 52228882915343) (lf 9150548914451132366872) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341871) (lf 9298113886230101524552) (lf 8523341871) (lf 8523341871)) (node (lf 6376087583) (lf 7748263089678137262088) (lf 6376087583) (lf 6376087583)) (node (lf 3490077) (lf 111061009383446) (lf 3490077) (lf 3490077)))) (node (node (node (lf 40133852274697) (lf 3482023) (lf 909820594223398948) (lf 40133852274697)) (node (lf 129205167038635) (lf 8855419025868775440412) (lf 129205167038635) (lf 129205167038635)) (node (lf 182525104881741) (lf 141300801306636) (lf 182525104881741) (lf 182525104881741)) (node (lf 16980222125) (lf 765688905285664780) (lf 16980222125) (lf 16980222125))) (node (node (lf 1216014783430656015) (lf 7526983229984559317008) (lf 9224317886243199926314) (lf 1216014783430656015)) (node (lf 3288719401) (lf 9371765736944066543656) (lf 3288719401) (lf 3288719401)) (node (lf 1522266157846528083) (lf 141303216979990) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 69826975031351) (lf 1071934784021889038) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 972878685320454280) (lf 7379400274593406222360) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16711622837) (lf 9298113875234985246772) (lf 16711622837) (lf 16711622837)) (node (lf 67626341195859) (lf 1157562554597195818) (lf 67626341195859) (lf 67626341195859)) (node (lf 2105585) (lf 134148203397140) (lf 2105585) (lf 2105585))) (node (node (lf 270365) (lf 7600770212876601507868) (lf 270365) (lf 270365)) (node (lf 1564857) (lf 9298239990318203011150) (lf 1564857) (lf 1564857)) (node (lf 778333) (lf 891787497707831304) (lf 778333) (lf 778333)) (node (lf 3195179) (lf 1125991174495322134) (lf 3195179) (lf 3195179)))) (node (node (node (lf 7379382255801213173892) (lf 3219847) (lf 1126010968523882532) (lf 7379382255801213173892)) (node (lf 97318390292621) (lf 7379481342685233922078) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 747686058359308302) (lf 1695823) (lf 1695823)) (node (lf 132507192058031) (lf 7748326142271943819276) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7600770206283894702214) (lf 9371720687753653223440) (lf 1098987168649347142) (lf 7600770206283894702214)) (node (lf 11879653521) (lf 8855220876281263800364) (lf 11879653521) (lf 11879653521)) (node (lf 64327135158293) (lf 111061480194074) (lf 64327135158293) (lf 64327135158293)) (node (lf 69827243499579) (lf 9002704740385986658318) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 102815008776331) (lf 6641584554839210524696) (lf 102815008776331) (lf 102815008776331)) (node (lf 12819325083) (lf 8855392018564662329398) (lf 12819325083) (lf 12819325083)) (node (lf 138003407855819) (lf 141303217733742) (lf 138003407855819) (lf 138003407855819)) (node (lf 3547567) (lf 765703198936973332) (lf 3547567) (lf 3547567))) (node (node (lf 98967590600869) (lf 9297915703657241051164) (lf 98967590600869) (lf 98967590600869)) (node (lf 13758963845) (lf 9298276025712291807322) (lf 13758963845) (lf 13758963845)) (node (lf 1777873) (lf 7305649318299359805448) (lf 1777873) (lf 1777873)) (node (lf 3473729) (lf 137452510461974) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1138823) (lf 3195219) (lf 9224119719063502241818) (lf 1138823)) (node (lf 1035927981531652230) (lf 9297978754052024352796) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1035945575865450695) (lf 891801246032773128) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16711999689) (lf 7748524298456525225992) (lf 16711999689) (lf 16711999689))) (node (node (lf 42334217805837) (lf 6641512492847125954576) (lf 945866983562952742) (lf 42334217805837)) (node (lf 25841409253391) (lf 9150422816960100646942) (lf 25841409253391) (lf 25841409253391)) (node (lf 8191291231262545068174) (lf 90170758299668) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2007283) (lf 8781415867995595816972) (lf 2007283) (lf 2007283))) (node (node (lf 14161240211) (lf 8043681215233716191248) (lf 14161240211) (lf 14161240211)) (node (lf 12416622757) (lf 9297996778346138517550) (lf 12416622757) (lf 12416622757)) (node (lf 122609976631495) (lf 1125990074983677985) (lf 122609976631495) (lf 122609976631495)) (node (lf 114852675792889672658288700) (lf 9002776797980024717326) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127663781805736280076) (lf 7822320290746845429784) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685058221) (lf 8855419042361449857082) (lf 12685058221) (lf 12685058221)) (node (lf 14832853197) (lf 1157562559563251828) (lf 14832853197) (lf 14832853197)) (node (lf 3326231) (lf 134153975529492) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1351813) (lf 3490145) (lf 9003083049351756234778) (lf 1351813)) (node (lf 101716168319113) (lf 8043699236229295472668) (lf 101716168319113) (lf 101716168319113)) (node (lf 1646729) (lf 88520081440780) (lf 1646729) (lf 1646729)) (node (lf 16846282987) (lf 6051171644292049518604) (lf 16846282987) (lf 16846282987))) (node (node (lf 7526974222789667537028) (lf 7379400270195359711248) (lf 8781541985277836836906) (lf 7526974222789667537028)) (node (lf 131404458746027) (lf 9150566932148176764958) (lf 131404458746027) (lf 131404458746027)) (node (lf 14027448521) (lf 141298250317846) (lf 14027448521) (lf 14027448521)) (node (lf 139104933028053) (lf 945832895481266188) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1252030385236410391) (lf 9298122862643030704144) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 8120639543) (lf 9371909855430677545006) (lf 8120639543) (lf 8120639543)) (node (lf 14564384981) (lf 891806195512819754) (lf 14564384981) (lf 14564384981)) (node (lf 1153061709118554302) (lf 9224317870850037137422) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 86441664369572614550798350) (lf 9371927857734559154200) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819325087) (lf 9371873843126332932172) (lf 12819325087) (lf 12819325087)) (node (lf 6375989279) (lf 6051171642093026263048) (lf 6375989279) (lf 6375989279)) (node (lf 3473695) (lf 111061680554006) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9740205143287027277828) (lf 3252619) (lf 765702104525652004) (lf 9740205143287027277828)) (node (lf 1053944579064430763) (lf 9298239962830412316700) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 14027432139) (lf 1157559254048997388) (lf 14027432139) (lf 14027432139)) (node (lf 138554170245292) (lf 1071933684510261260) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 96216999387271) (lf 8855148803294062952464) (lf 945866985710436422) (lf 96216999387271)) (node (lf 3288702993) (lf 8855337967672552390696) (lf 3288702993) (lf 3288702993)) (node (lf 120410953392339) (lf 17247944726) (lf 120410953392339) (lf 120410953392339)) (node (lf 2039929) (lf 747675606019391502) (lf 2039929) (lf 2039929))) (node (node (lf 50029859676187) (lf 8043483061248158040088) (lf 50029859676187) (lf 50029859676187)) (node (lf 1531963) (lf 9372026952319524274228) (lf 1531963) (lf 1531963)) (node (lf 12765696389844770185242) (lf 1157540566243360838) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 3227907) (lf 891797393312530452) (lf 3227907) (lf 3227907))) (node (node (lf 1319069) (lf 8855148809891132719132) (lf 1319069) (lf 1319069)) (node (lf 1548473) (lf 9371909876321398472788) (lf 1548473) (lf 1548473)) (node (lf 1056849) (lf 1098953083653881864) (lf 1056849) (lf 1056849)) (node (lf 3326251) (lf 1098971775351734294) (lf 3326251) (lf 3326251)))) (node (node (node (lf 7379454317793767399556) (lf 3375485) (lf 1071946879187402788) (lf 7379454317793767399556)) (node (lf 11611234469) (lf 8855220868584682405918) (lf 11611234469) (lf 11611234469)) (node (lf 61029271330887) (lf 1157533965415399438) (lf 61029271330887) (lf 61029271330887)) (node (lf 131407143362735) (lf 6272631652368769122316) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 7600842271574514024582) (lf 7895990169053459496976) (lf 1098993771356258386) (lf 7600842271574514024582)) (node (lf 16308953269) (lf 7600977387255553949740) (lf 16308953269) (lf 16308953269)) (node (lf 12544308438262711230484) (lf 1071945232335880218) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 139105067229371) (lf 909817294212071438) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 6862900449933387776138) (lf 7527046284777389129752) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 16845856939) (lf 8855401025763917086774) (lf 16845856939) (lf 16845856939)) (node (lf 9224371956933029675210) (lf 17248632950) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326217) (lf 1098969576328445972) (lf 3326217) (lf 3326217))) (node (node (lf 1368103) (lf 7600833263271384809500) (lf 1368103) (lf 1368103)) (node (lf 13691846788) (lf 9372081028500401651824) (lf 13691846788) (lf 13691846788)) (node (lf 1712289) (lf 738665113598590984) (lf 1712289) (lf 1712289)) (node (lf 3211591) (lf 1099009158747635734) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1089541) (lf 3342675) (lf 765696606967513114) (lf 1089541)) (node (lf 26940786663433) (lf 8043618171436002656284) (lf 26940786663433) (lf 26940786663433)) (node (lf 1035945575865442438) (lf 111059802267656) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16712081577) (lf 1071967771116290056) (lf 16712081577) (lf 16712081577))) (node (node (lf 9887797121271134789636) (lf 7822104113566684741648) (lf 1126010968658100262) (lf 9887797121271134789636)) (node (lf 61027123585063) (lf 8043699237328807100446) (lf 61027123585063) (lf 61027123585063)) (node (lf 8781650092016033906830) (lf 13557309460) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007157) (lf 7748524300655548481548) (lf 2007157) (lf 2007157))) (node (node (lf 46731190542357) (lf 7896125277042280857616) (lf 46731190542357) (lf 46731190542357)) (node (lf 16443154597) (lf 7822347324439237607470) (lf 16443154597) (lf 16443154597)) (node (lf 118761685926086) (lf 891803996489564198) (lf 118761685926086) (lf 118761685926086)) (node (lf 16980599005) (lf 8781541969884674048014) (lf 16980599005) (lf 16980599005))) (node (node (lf 990895282853224602) (lf 9371864807339775852568) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 16980091053) (lf 9298239979323086733370) (lf 16980091053) (lf 16980091053)) (node (lf 16980353237) (lf 630578715964833800) (lf 16980353237) (lf 16980353237)) (node (lf 3490073) (lf 1098993765584617492) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208351879) (lf 3244399) (lf 7305658340891777351716) (lf 11208351879)) (node (lf 6789194545579406164104) (lf 7896161312436369653788) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 120410282221707) (lf 1157509776025010188) (lf 120410282221707) (lf 120410282221707)) (node (lf 16846250155) (lf 909805199449767948) (lf 16846250155) (lf 16846250155))) (node (node (lf 7527046286980976582788) (lf 8043483056850111528976) (lf 945866983831388202) (lf 7527046286980976582788)) (node (lf 131403384938639) (lf 9372026940224896368670) (lf 131403384938639) (lf 131403384938639)) (node (lf 16174948557) (lf 141298653020182) (lf 16174948557) (lf 16174948557)) (node (lf 1135043461982863572) (lf 9224443970540092112908) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1253401) (lf 9298239956233342550032) (lf 1253401) (lf 1253401)) (node (lf 8120639529) (lf 9372026949020989390894) (lf 8120639529) (lf 8120639529)) (node (lf 14564368585) (lf 945849391041364010) (lf 14564368585) (lf 14564368585)) (node (lf 2105473) (lf 1098956382323769358) (lf 2105473) (lf 2105473))) (node (node (lf 122608365592731) (lf 9372080980121890029592) (lf 122608365592731) (lf 122608365592731)) (node (lf 17114325175) (lf 9372062994310682837068) (lf 17114325175) (lf 17114325175)) (node (lf 17114587355) (lf 909805199181332488) (lf 17114587355) (lf 17114587355)) (node (lf 3326245) (lf 90167872618518) (lf 3326245) (lf 3326245)))) (node (node (node (lf 110510650499207) (lf 3375481) (lf 8781541981979301953572) (lf 110510650499207)) (node (lf 1417261) (lf 6715371534432717832222) (lf 1417261) (lf 1417261)) (node (lf 13758980237) (lf 1157562552583929868) (lf 13758980237) (lf 13758980237)) (node (lf 69826572574767) (lf 891789696731103244) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 113811198713999) (lf 7379454313390888255504) (lf 1126010970805583942) (lf 113811198713999)) (node (lf 7583703057) (lf 9298086847040151207976) (lf 7583703057) (lf 7583703057)) (node (lf 1089990970954121427) (lf 738678859909857306) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 16712114393) (lf 1071934784021905422) (lf 16712114393) (lf 16712114393))) (node (node (lf 1270064574955225115) (lf 6198817661073102192664) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 67623924883483) (lf 9371846809433940754486) (lf 67623924883483) (lf 67623924883483)) (node (lf 138003542139083) (lf 1157559257941311558) (lf 138003542139083) (lf 138003542139083)) (node (lf 3293443) (lf 747687700647411732) (lf 3293443) (lf 3293443))) (node (node (lf 3020234789) (lf 6346436651858344083484) (lf 3020234789) (lf 3020234789)) (node (lf 1515697) (lf 9298140915524447191126) (lf 1515697) (lf 1515697)) (node (lf 1827033) (lf 738665108095549448) (lf 1827033) (lf 1827033)) (node (lf 3457327) (lf 945864778902454294) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13624254603) (lf 3473789) (lf 7305676356389798494246) (lf 13624254603)) (node (lf 97318390243469) (lf 6862999530218191224862) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405666967755) (lf 1157540562485264398) (lf 131405666967755) (lf 131405666967755)) (node (lf 9372026984762365821102) (lf 8781388846397831544844) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 44531361882121) (lf 9371729694952907980816) (lf 130855440662638) (lf 44531361882121)) (node (lf 12550856851) (lf 8855419034664868462636) (lf 12550856851) (lf 12550856851)) (node (lf 16443416787) (lf 88521021767706) (lf 16443416787) (lf 16443416787)) (node (lf 138005018534075) (lf 9224110705267177717774) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 8043618171440365453450) (lf 9371720692151699734552) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4094124077) (lf 9372026953419035902006) (lf 4094124077) (lf 4094124077)) (node (lf 9224362949183415074970) (lf 1098993765584617505) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244303) (lf 111062083256340) (lf 3244303) (lf 3244303))) (node (node (lf 161631833489447) (lf 7600842270470639566876) (lf 161631833489447) (lf 161631833489447)) (node (lf 47834058006599) (lf 134151224172660) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990891) (lf 909818393321062408) (lf 1990891) (lf 1990891)) (node (lf 3342663) (lf 6272631660065350516762) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1409392645) (lf 3359067) (lf 891797396534116378) (lf 1409392645)) (node (lf 101716168335525) (lf 9371783744745506291740) (lf 101716168335525) (lf 101716168335525)) (node (lf 14027399367) (lf 1071945231127920648) (lf 14027399367) (lf 14027399367)) (node (lf 136355549855912) (lf 8781596009781667708936) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 95117487743109) (lf 9297843639466133225488) (lf 9224317884044176670758) (lf 95117487743109)) (node (lf 97318524510351) (lf 9298086841542593069086) (lf 97318524510351) (lf 97318524510351)) (node (lf 7583965263) (lf 141303619682324) (lf 7583965263) (lf 7583965263)) (node (lf 8121131093) (lf 9224263826554996965388) (lf 8121131093) (lf 8121131093))) (node (node (lf 10182836931263069331460) (lf 9298086833846011674640) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 65424633159703) (lf 9298086850338686091310) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401673) (lf 945847192018108454) (lf 5973401673) (lf 5973401673)) (node (lf 2089087) (lf 945866981952339982) (lf 2089087) (lf 2089087))) (node (node (lf 17044242358287) (lf 9150539907251877609496) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228309039) (lf 9372080998813587701818) (lf 4228309039) (lf 4228309039)) (node (lf 16980353181) (lf 6124949611188743929864) (lf 16980353181) (lf 16980353181)) (node (lf 3277083) (lf 1126030756914511892) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1122313) (lf 3375473) (lf 9002758795676143108132) (lf 1122313)) (node (lf 163831125213227) (lf 9298113862040845713436) (lf 163831125213227) (lf 163831125213227)) (node (lf 1053955576194228362) (lf 765700456734605324) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 16980467917) (lf 639588120819515404) (lf 16980467917) (lf 16980467917))) (node (node (lf 43433863553039) (lf 6420178585559972954128) (lf 1126010968926535722) (lf 43433863553039)) (node (lf 8781505959783715651726) (lf 7822203205952626606120) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16174948497) (lf 17248632854) (lf 16174948497) (lf 16174948497)) (node (lf 1135043461982617780) (lf 747675606019375118) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 84628054252200188107194376) (lf 5829873772398985314328) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12416639129) (lf 8043618184630142189620) (lf 12416639129) (lf 12416639129)) (node (lf 14564270233) (lf 1098971778372239402) (lf 14564270233) (lf 14564270233)) (node (lf 1056881) (lf 93461307113492) (lf 1056881) (lf 1056881))) (node (node (lf 8191210140627843104910) (lf 6641539521041959993372) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 516145) (lf 8855401038958056620110) (lf 516145) (lf 516145)) (node (lf 14967038111) (lf 74768267247624) (lf 14967038111) (lf 14967038111)) (node (lf 3309863) (lf 111061814788118) (lf 3309863) (lf 3309863)))) (node (node (node (lf 92918464454789) (lf 3473785) (lf 945866983428735012) (lf 92918464454789)) (node (lf 90671650296583557193433100) (lf 6862963501421172195358) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14027432077) (lf 141296773808142) (lf 14027432077) (lf 14027432077)) (node (lf 1648386740367253550) (lf 6051225687487578062860) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 113810124955783) (lf 9371702673355143708688) (lf 9224317901636362715206) (lf 113810124955783)) (node (lf 16174686383) (lf 9298239969427482083368) (lf 16174686383) (lf 16174686383)) (node (lf 1089990970954113170) (lf 765700457674129434) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 2056315) (lf 7305604285601620901902) (lf 2056315) (lf 2056315))) (node (node (lf 102814874558611) (lf 7600770210677578252312) (lf 102814874558611) (lf 102814874558611)) (node (lf 16845873339) (lf 9150512902146787754038) (lf 16845873339) (lf 16845873339)) (node (lf 122610245066907) (lf 1157562556476244038) (lf 122610245066907) (lf 122610245066907)) (node (lf 3416479) (lf 945846087204503572) (lf 3416479) (lf 3416479))) (node (node (lf 10773132750418941878276) (lf 7600815248872875294748) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 2105521) (lf 9372062999808240975958) (lf 2105521) (lf 2105521)) (node (lf 1810649) (lf 7305604282303086018568) (lf 1810649) (lf 1810649)) (node (lf 3473723) (lf 115462277578774) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11476885643) (lf 3383707) (lf 9002776811174164250662) (lf 11476885643)) (node (lf 12684992677) (lf 7822239229252087496734) (lf 12684992677) (lf 12684992677)) (node (lf 131405532717255) (lf 1157559254183215118) (lf 131405532717255) (lf 131405532717255)) (node (lf 13577380161132323012656) (lf 7305658327697637818380) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 82209907429036952849072136) (lf 7822239221555506102288) (lf 137452510462070) (lf 82209907429036952849072136)) (node (lf 133053390700724) (lf 7600878309163263246382) (lf 133053390700724) (lf 133053390700724)) (node (lf 1761367) (lf 891802896977936420) (lf 1761367) (lf 1761367)) (node (lf 9372081034554964132026) (lf 7748380186566983991310) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 33537051025429) (lf 9150395792063801491480) (lf 33537051025429) (lf 33537051025429)) (node (lf 8389107765) (lf 8043699252721969889338) (lf 8389107765) (lf 8389107765)) (node (lf 8389369947) (lf 141301337997394) (lf 8389369947) (lf 8389369947)) (node (lf 3490065) (lf 111063962533908) (lf 3490065) (lf 3490065))) (node (node (lf 100616656707719) (lf 9371729701549977747484) (lf 100616656707719) (lf 100616656707719)) (node (lf 179226167328839) (lf 1157503178686709768) (lf 179226167328839) (lf 179226167328839)) (node (lf 1892551) (lf 747672312853348360) (lf 1892551) (lf 1892551)) (node (lf 3457353) (lf 8781388854094412939290) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 1106053) (lf 3490125) (lf 909818394529021978) (lf 1106053)) (node (lf 1035927981531660455) (lf 7822239228152575868956) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 118210990497927) (lf 747686057956655112) (lf 118210990497927) (lf 118210990497927)) (node (lf 16712081639) (lf 765686711362863112) (lf 16712081639) (lf 16712081639))) (node (node (lf 24740957921293) (lf 5829855753602429288464) (lf 9002902911963730853926) (lf 24740957921293)) (node (lf 26941189316623) (lf 7822257243650597011486) (lf 26941189316623) (lf 26941189316623)) (node (lf 122609439662223) (lf 17247158292) (lf 122609439662223) (lf 122609439662223)) (node (lf 1974449) (lf 7305676342096147333132) (lf 1974449) (lf 1974449))) (node (node (lf 7674638256168252850312) (lf 9297996761853464100880) (lf 9224471030620763357266) (lf 7674638256168252850312)) (node (lf 64324987297813) (lf 7600896323561772761134) (lf 64324987297813) (lf 64324987297813)) (node (lf 65427317907479) (lf 1071946879925600292) (lf 65427317907479) (lf 65427317907479)) (node (lf 68727329235005) (lf 7305676343195658960910) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 33537050976269) (lf 8043618169236979400728) (lf 33537050976269) (lf 33537050976269)) (node (lf 12685107373) (lf 8043744288718243676218) (lf 12685107373) (lf 12685107373)) (node (lf 8389369933) (lf 134151224082548) (lf 8389369933) (lf 8389369933)) (node (lf 3211543) (lf 1126008766681628692) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1122437) (lf 3408225) (lf 1126010967852793882) (lf 1122437)) (node (lf 12416524455) (lf 9298059818845317169180) (lf 12416524455) (lf 12416524455)) (node (lf 13490512009) (lf 1125988426656464904) (lf 13490512009) (lf 13490512009)) (node (lf 2056427) (lf 9224470989938833129480) (lf 2056427) (lf 2056427))) (node (node (lf 112710479093893) (lf 6420169578360718196752) (lf 1125991174495977510) (lf 112710479093893)) (node (lf 96218744414351) (lf 8043744273325080887326) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436416017) (lf 88521021014038) (lf 5436416017) (lf 5436416017)) (node (lf 136905641320661) (lf 1126010966913269772) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 47830836387863) (lf 9298113855443775946768) (lf 47830836387863) (lf 47830836387863)) (node (lf 104465954168998) (lf 8855401021365870575662) (lf 104465954168998) (lf 104465954168998)) (node (lf 8120901705) (lf 1157559255793827878) (lf 8120901705) (lf 8120901705)) (node (lf 115457138711701987074490430) (lf 8781596013080202592270) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 52231030431771) (lf 9298122867041077215256) (lf 52231030431771) (lf 52231030431771)) (node (lf 8523341855) (lf 9298239987019668127816) (lf 8523341855) (lf 8523341855)) (node (lf 6376054863) (lf 8781280757807751200776) (lf 6376054863) (lf 6376054863)) (node (lf 3359007) (lf 747687700647411734) (lf 3359007) (lf 3359007)))) (node (node (node (lf 40134926016521) (lf 3506545) (lf 7748398213060121411620) (lf 40134926016521)) (node (lf 102816082649227) (lf 9150566931048665137180) (lf 102816082649227) (lf 102816082649227)) (node (lf 1495245659191222284) (lf 945844441829752844) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 138554573144268) (lf 891789696731086860) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 1216014783430770703) (lf 7822131135164449013776) (lf 1071950177722286122) (lf 1216014783430770703)) (node (lf 3288719377) (lf 8043618178033072422952) (lf 3288719377) (lf 3288719377)) (node (lf 185823237144659) (lf 134151224066070) (lf 185823237144659) (lf 185823237144659)) (node (lf 1684415537923154006) (lf 78073244581902) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 972878685320454280) (lf 7526974227183351070744) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12416524441) (lf 9371900851529957670964) (lf 12416524441) (lf 12416524441)) (node (lf 67626341195803) (lf 111063963279430) (lf 67626341195803) (lf 67626341195803)) (node (lf 3162371) (lf 7919026196) (lf 3162371) (lf 3162371))) (node (node (lf 270361) (lf 7822131141761518780444) (lf 270361) (lf 270361)) (node (lf 1564849) (lf 9372026966613175435342) (lf 1564849) (lf 1564849)) (node (lf 778321) (lf 111059801374728) (lf 778321) (lf 778321)) (node (lf 3244331) (lf 891806189405683734) (lf 3244331) (lf 3244331)))) (node (node (node (lf 7379454313395251101828) (lf 3244411) (lf 8781596025174830497828) (lf 7379454313395251101828)) (node (lf 11879686315) (lf 7600842271570151194654) (lf 11879686315) (lf 11879686315)) (node (lf 61028331806791) (lf 1157516373229092878) (lf 61028331806791) (lf 61028331806791)) (node (lf 132507191861423) (lf 8781343810401557757964) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 7600842263877932630150) (lf 7527055287578597376016) (lf 9224471024023693590598) (lf 7600842263877932630150)) (node (lf 16174686353) (lf 9371729710346070769708) (lf 16174686353) (lf 16174686353)) (node (lf 12544308438262711230546) (lf 141300801421338) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1702429936701104218) (lf 6125057700878335901710) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 120407194820747) (lf 6715371531134182948888) (lf 120407194820747) (lf 120407194820747)) (node (lf 16845889723) (lf 9298113876334496874550) (lf 16845889723) (lf 16845889723)) (node (lf 120410684874907) (lf 134153975898228) (lf 120410684874907) (lf 120410684874907)) (node (lf 3383707) (lf 891803990382395412) (lf 3383707) (lf 3383707))) (node (node (lf 94569275629700) (lf 9371702679952213475356) (lf 94569275629700) (lf 94569275629700)) (node (lf 14295834757) (lf 9372063002007264231514) (lf 14295834757) (lf 14295834757)) (node (lf 2105561) (lf 909817293809418248) (lf 2105561) (lf 2105561)) (node (lf 3506497) (lf 1071972167417741334) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204359) (lf 3227987) (lf 7305676349792728727578) (lf 1204359)) (node (lf 1384489) (lf 9371765730346996776988) (lf 1384489) (lf 1384489)) (node (lf 963883583378350214) (lf 1157533965012746248) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 16711999657) (lf 8781541966586139164680) (lf 16711999657) (lf 16711999657))) (node (node (lf 9887652997286160605188) (lf 7379382255796850196496) (lf 1071967773129556006) (lf 9887652997286160605188)) (node (lf 61026049810471) (lf 9297996769550045495326) (lf 61026049810471) (lf 61026049810471)) (node (lf 8781587041621250719886) (lf 91270269943828) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16846315731) (lf 9002776796880513089548) (lf 16846315731) (lf 16846315731))) (node (node (lf 1728659) (lf 9298059812248247402512) (lf 1728659) (lf 1728659)) (node (lf 16443187381) (lf 9371783754641110941742) (lf 16443187381) (lf 16443187381)) (node (lf 999917878962176198) (lf 1125990075454144548) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 14020102025499227422780) (lf 765690009897746446) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 85837127663781805736230924) (lf 8855337958876459368472) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12685058205) (lf 9150566947541339553850) (lf 12685058205) (lf 12685058205)) (node (lf 16980353243) (lf 137449758998646) (lf 16980353243) (lf 16980353243)) (node (lf 3408153) (lf 13556957204) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9597689991) (lf 3514795) (lf 1071941381629263898) (lf 9597689991)) (node (lf 12416524453) (lf 9371864809538799108124) (lf 12416524453) (lf 12416524453)) (node (lf 120410416455883) (lf 141296639574028) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943819) (lf 6124958620587021942796) (lf 16040943819) (lf 16040943819))) (node (node (lf 7527046280383705464964) (lf 7600761199080276983824) (lf 9002902914162754109482) (lf 7527046280383705464964)) (node (lf 131403384971407) (lf 9298140884738121613342) (lf 131403384971407) (lf 131403384971407)) (node (lf 16174948559) (lf 91270269943830) (lf 16174948559) (lf 16174948559)) (node (lf 139104933028021) (lf 9224317869750525509644) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1252047977422454807) (lf 9371909838938003128336) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 3825639449) (lf 8855419035764380090414) (lf 3825639449) (lf 3825639449)) (node (lf 14564384969) (lf 1157533967294447658) (lf 14564384969) (lf 14564384969)) (node (lf 1153061709118423230) (lf 9003083042754686468110) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 86441664369572614550765582) (lf 9298239960631389061144) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 17114325179) (lf 8855419052257054507084) (lf 17114325179) (lf 17114325179)) (node (lf 8523603999) (lf 6124958618387998687240) (lf 8523603999) (lf 8523603999)) (node (lf 3490079) (lf 945846087204503574) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9740205152083120300036) (lf 3277175) (lf 9224137738959569895460) (lf 9740205152083120300036)) (node (lf 1053937981860438154) (lf 9372026939125384740892) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14027432139) (lf 88520082243596) (lf 14027432139) (lf 14027432139)) (node (lf 138554572898476) (lf 76973732954124) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 113809185431687) (lf 9150296708473952649232) (lf 1071967775277039686) (lf 113809185431687)) (node (lf 7583703085) (lf 9298059825442386935848) (lf 7583703085) (lf 7583703085)) (node (lf 118211795902611) (lf 137449758998550) (lf 118211795902611) (lf 118211795902611)) (node (lf 113643749955258445950812216) (lf 765690004797308942) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 50031738724379) (lf 8855139800492854706200) (lf 50031738724379) (lf 50031738724379)) (node (lf 67624059232299) (lf 9372080995515052818484) (lf 67624059232299) (lf 67624059232299)) (node (lf 121510733439179) (lf 1071965573770756166) (lf 121510733439179) (lf 121510733439179)) (node (lf 3252619) (lf 111061009383444) (lf 3252619) (lf 3252619))) (node (node (lf 1319065) (lf 9150296715071022415900) (lf 1319065) (lf 1319065)) (node (lf 1548465) (lf 9298239993616737894484) (lf 1548465) (lf 1548465)) (node (lf 663585) (lf 74774709698568) (lf 663585) (lf 663585)) (node (lf 3391789) (lf 93466407550998) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9597722763) (lf 3391869) (lf 9224443983734231646244) (lf 9597722763)) (node (lf 103915460059277) (lf 9150368773764572102686) (lf 103915460059277) (lf 103915460059277)) (node (lf 61028197523471) (lf 111061480095758) (lf 61028197523471) (lf 61028197523471)) (node (lf 9372026984762366017742) (lf 7305649320498383061004) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1187857) (lf 8855220860888101011472) (lf 115462277873746) (lf 1187857)) (node (lf 12550840467) (lf 8855364991469339918380) (lf 12550840467) (lf 12550840467)) (node (lf 14564368595) (lf 1157555956453589018) (lf 14564368595) (lf 14564368595)) (node (lf 139105067032763) (lf 7748371179367729233934) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 8043492070650799079562) (lf 7822194189957278826520) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16845856923) (lf 9150548930943806783542) (lf 16845856923) (lf 16845856923)) (node (lf 8191345281055680184474) (lf 137452510781562) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3178765) (lf 91267384262676) (lf 3178765) (lf 3178765))) (node (node (lf 30239724216359) (lf 7895981168451274506268) (lf 30239724216359) (lf 30239724216359)) (node (lf 14228717700) (lf 9372081032898448162936) (lf 14228717700) (lf 14228717700)) (node (lf 9445732885817342951584) (lf 9224110701968642834440) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3227975) (lf 134148338384918) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 872488965) (lf 3391829) (lf 909835986715328538) (lf 872488965)) (node (lf 31338833174537) (lf 8855274910680699322396) (lf 31338833174537) (lf 31338833174537)) (node (lf 1646665) (lf 141300801273864) (lf 1646665) (lf 1646665)) (node (lf 16174882985) (lf 1098989368880562184) (lf 16174882985) (lf 16174882985))) (node (node (lf 95117487743115) (lf 7895891089861657165840) (lf 8781596026274342125606) (lf 95117487743115)) (node (lf 61026049777679) (lf 7822347315643144585246) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712209) (lf 115459526115348) (lf 1712209) (lf 1712209)) (node (lf 8389599349) (lf 8781541968785162420236) (lf 8389599349) (lf 8389599349))) (node (node (lf 46732801155093) (lf 9371864802941729341456) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702859460773) (lf 7896134300734210031662) (lf 134702859460773) (lf 134702859460773)) (node (lf 122060287959238) (lf 1157533967026012198) (lf 122060287959238) (lf 122060287959238)) (node (lf 16980549853) (lf 9002902898769591320590) (lf 16980549853) (lf 16980549853))) (node (node (lf 8117414157133615939724) (lf 7896134288639582126104) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16980091037) (lf 9372026955618059157562) (lf 16980091037) (lf 16980091037)) (node (lf 14832803997) (lf 630578716099051528) (lf 14832803997) (lf 14832803997)) (node (lf 3522841) (lf 115456640434196) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13355835527) (lf 3285391) (lf 909818395200110628) (lf 13355835527)) (node (lf 1400875) (lf 8043735265026314502172) (lf 1400875) (lf 1400875)) (node (lf 129207314800843) (lf 738678858970333196) (lf 129207314800843) (lf 129207314800843)) (node (lf 15772246187) (lf 7748272099076415275020) (lf 15772246187) (lf 15772246187))) (node (node (lf 1171471) (lf 8855139796094808195088) (lf 1071967773397991466) (lf 1171471)) (node (lf 7010555477762724118670) (lf 9372062969021915398174) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027432081) (lf 108862456250390) (lf 14027432081) (lf 14027432081)) (node (lf 1135043461982863540) (lf 1098955282812141580) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 13745439023113) (lf 9372026932528314974224) (lf 13745439023113) (lf 13745439023113)) (node (lf 8120639513) (lf 9372062977818008420398) (lf 8120639513) (lf 8120639513)) (node (lf 16711885013) (lf 1157540564364312618) (lf 16711885013) (lf 16711885013)) (node (lf 1056895) (lf 9224470993237368012814) (lf 1056895) (lf 1056895))) (node (node (lf 855771900802187406) (lf 6198817663272125448220) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 12819226783) (lf 9372081008709192351820) (lf 12819226783) (lf 12819226783)) (node (lf 14967070879) (lf 7748272096877392019464) (lf 14967070879) (lf 14967070879)) (node (lf 3211559) (lf 1125990074983677974) (lf 3211559) (lf 3211559)))) (node (node (node (lf 92919001325703) (lf 3408249) (lf 9002902910864219226148) (lf 92919001325703)) (node (lf 33538124898341) (lf 7895963155152276619294) (lf 33538124898341) (lf 33538124898341)) (node (lf 14832738507) (lf 88520215658510) (lf 14832738507) (lf 14832738507)) (node (lf 62129856700463) (lf 111060069826572) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 96217938911371) (lf 7600815242275805528080) (lf 8781596043866528170054) (lf 96217938911371)) (node (lf 11879702701) (lf 9298113868637915480104) (lf 11879702701) (lf 11879702701)) (node (lf 981902380739747986) (lf 738675009941438490) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 16712114361) (lf 1098956382188781582) (lf 16712114361) (lf 16712114361))) (node (node (lf 1270064576834273307) (lf 6346391613663047041048) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 11585104751533025091610) (lf 9371864823832450269238) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 121510733373595) (lf 108862456643654) (lf 121510733373595) (lf 121510733373595)) (node (lf 3318163) (lf 765702099425329172) (lf 3318163) (lf 3318163))) (node (node (lf 3557105701) (lf 6641584557038233780252) (lf 3557105701) (lf 3557105701)) (node (lf 1515681) (lf 9371927891819419615318) (lf 1515681) (lf 1515681)) (node (lf 1827025) (lf 111059801391112) (lf 1827025) (lf 1827025)) (node (lf 3391797) (lf 1071965570347876374) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10403045515) (lf 3506557) (lf 909820594357616678) (lf 10403045515)) (node (lf 11879686309) (lf 7822230222052832739358) (lf 11879686309) (lf 11879686309)) (node (lf 114912858300559) (lf 1071945231530573838) (lf 114912858300559) (lf 114912858300559)) (node (lf 9372026984762097385646) (lf 738667312621846540) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 82208726765350394861289480) (lf 7822230214356251344912) (lf 1126030762283319406) (lf 82208726765350394861289480)) (node (lf 16308986039) (lf 9372026947921477763116) (lf 16308986039) (lf 16308986039)) (node (lf 16443449557) (lf 141297579900954) (lf 16443449557) (lf 16443449557)) (node (lf 138004481663163) (lf 6272640660667535507470) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 8043618172539877081226) (lf 7600842268271616311320) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4094124061) (lf 9372062982216054931510) (lf 4094124061) (lf 4094124061)) (node (lf 9224371956382669815962) (lf 1098993768604794962) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293455) (lf 1098971775351734292) (lf 3293455) (lf 3293455))) (node (node (lf 161631833538599) (lf 7822203199355556839452) (lf 161631833538599) (lf 161631833538599)) (node (lf 1468220762757857351) (lf 725156514947497992) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16242262246) (lf 7748380183268449107976) (lf 16242262246) (lf 16242262246)) (node (lf 3375433) (lf 7305649328194964455450) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 2483134469) (lf 3391835) (lf 945866982757646362) (lf 2483134469)) (node (lf 92919941079177) (lf 7600959364060951412764) (lf 92919941079177) (lf 92919941079177)) (node (lf 14564270279) (lf 1157555955245629448) (lf 14564270279) (lf 14564270279)) (node (lf 131956832010408) (lf 9002956938666584981512) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 112709673787525) (lf 9371630615761105649680) (lf 9003083055948826001446) (lf 112709673787525)) (node (lf 131403519221931) (lf 9371873817837565493278) (lf 131403519221931) (lf 131403519221931)) (node (lf 5436465169) (lf 10805493780) (lf 5436465169) (lf 5436465169)) (node (lf 8121131061) (lf 945866981818122252) (lf 8121131061) (lf 8121131061))) (node (node (lf 10182981046451145187332) (lf 9371873810140984098832) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 11437260579666835849238) (lf 9371873826633658515502) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 5973401625) (lf 1157540564095877158) (lf 5973401625) (lf 5973401625)) (node (lf 69827243729007) (lf 1071967771518943246) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 34636696870935) (lf 9298113859841822457880) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228309023) (lf 8855365006862502707272) (lf 4228309023) (lf 4228309023)) (node (lf 1826911) (lf 6272523563778688778248) (lf 1826911) (lf 1826911)) (node (lf 3293467) (lf 1126034055449444372) (lf 3293467) (lf 3293467)))) (node (node (node (lf 22541129293829) (lf 3408241) (lf 747687706016137252) (lf 22541129293829)) (node (lf 163831125229611) (lf 9371900838335818137628) (lf 163831125229611) (lf 163831125229611)) (node (lf 1053962173263995018) (lf 891801246301208588) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 16980517069) (lf 76967290503180) (lf 16980517069) (lf 16980517069))) (node (node (lf 43433863667727) (lf 6641539514444890226704) (lf 8781596028473365381162) (lf 43433863667727)) (node (lf 8781505959783715618958) (lf 9371729708147047514152) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1728595) (lf 115459526115350) (lf 1728595) (lf 1728595)) (node (lf 69827109511255) (lf 765690004797292558) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 101165808427144) (lf 6346382606463792283672) (lf 101165808427144) (lf 101165808427144)) (node (lf 16711622839) (lf 7822320306140008218676) (lf 16711622839) (lf 16711622839)) (node (lf 16711884953) (lf 1157559256062263338) (lf 16711884953) (lf 16711884953)) (node (lf 2105599) (lf 108856348950548) (lf 2105599) (lf 2105599))) (node (node (lf 999903581619609742) (lf 6715326497336932417564) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 466993) (lf 9150548944137946316878) (lf 466993) (lf 466993)) (node (lf 17114587343) (lf 738665108095533064) (lf 17114587343) (lf 17114587343)) (node (lf 3326247) (lf 945847186716147734) (lf 3326247) (lf 3326247)))) (node (node (node (lf 110510650499205) (lf 3506553) (lf 1071967772995338276) (lf 110510650499205)) (node (lf 11068316686594672508940) (lf 7527046288075924013086) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1810637) (lf 725164211931660302) (lf 1810637) (lf 1810637)) (node (lf 1648379043718479918) (lf 6272586616372495335436) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 113811198697607) (lf 7600833256674315042832) (lf 9003083073541012045894) (lf 113811198697607)) (node (lf 11879686313) (lf 9372026945722454507560) (lf 11879686313) (lf 11879686313)) (node (lf 1744981) (lf 1157518573057687578) (lf 1744981) (lf 1744981)) (node (lf 69827377979483) (lf 909811796653850638) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 120407060603027) (lf 7895918115857467949080) (lf 120407060603027) (lf 120407060603027)) (node (lf 103916399583387) (lf 9298086854736732602422) (lf 103916399583387) (lf 103916399583387)) (node (lf 138003676356811) (lf 115462278226002) (lf 138003676356811) (lf 138003676356811)) (node (lf 3449251) (lf 1071946878649925652) (lf 3449251) (lf 3449251))) (node (node (lf 99517413531813) (lf 7822176177757792567324) (lf 99517413531813) (lf 99517413531813)) (node (lf 2105505) (lf 9372081014206750490710) (lf 2105505) (lf 2105505)) (node (lf 1810641) (lf 909811796251197448) (lf 1810641) (lf 1810641)) (node (lf 3350935) (lf 130855440597014) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13624369291) (lf 3473791) (lf 9224137740059081523238) (lf 13624369291)) (node (lf 11611185293) (lf 7896026205547059920926) (lf 11611185293) (lf 11611185293)) (node (lf 113813078204559) (lf 88520216461326) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577380161132323012656) (lf 909818393589497868) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 82209907429036952849055752) (lf 7896026197850478526480) (lf 9003083080138081812562) (lf 82209907429036952849055752)) (node (lf 133053122248850) (lf 7896026214343152943150) (lf 133053122248850) (lf 133053122248850)) (node (lf 48934106587207) (lf 1157533966891794468) (lf 48934106587207) (lf 48934106587207)) (node (lf 9298289549712696230074) (lf 8781397854696597929998) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 51129237069845) (lf 9297969744653746339864) (lf 51129237069845) (lf 51129237069845)) (node (lf 4094009373) (lf 9371864826031473524794) (lf 4094009373) (lf 4094009373)) (node (lf 6241869853) (lf 1099009161767583854) (lf 6241869853) (lf 6241869853)) (node (lf 3522833) (lf 945864778902454292) (lf 3522833) (lf 3522833))) (node (node (lf 127005875314855) (lf 6862999529118679597084) (lf 127005875314855) (lf 127005875314855)) (node (lf 118211393167559) (lf 88519813005320) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892519) (lf 9224119709167897591816) (lf 1892519) (lf 1892519)) (node (lf 3490121) (lf 9002749782979330211866) (lf 3490121) (lf 3490121)))))) (node (node (node (node (node (lf 1138821) (lf 3457359) (lf 9002758790178584969242) (lf 1138821)) (node (lf 1035923583082487942) (lf 7896026204447548293148) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 127008023109831) (lf 1157516372826439688) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175128777) (lf 9224137723566407106568) (lf 16175128777) (lf 16175128777))) (node (node (lf 42333143965709) (lf 6346364587667236257808) (lf 891803993603883046) (lf 42333143965709)) (node (lf 61026184060967) (lf 8043618172535514284062) (lf 61026184060967) (lf 61026184060967)) (node (lf 131405532684431) (lf 88521021014036) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846332147) (lf 909820592612786188) (lf 16846332147) (lf 16846332147))) (node (node (lf 7674638256168252833928) (lf 9371783738148436525072) (lf 1099009158881902702) (lf 7674638256168252833928)) (node (lf 11363716799950966136852) (lf 8043618181331607306286) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 65426780905495) (lf 1157559255659610148) (lf 65426780905495) (lf 65426780905495)) (node (lf 14020102025499227619420) (lf 909820592747003918) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 51129237020685) (lf 9297996766251510611992) (lf 51129237020685) (lf 51129237020685)) (node (lf 12685107357) (lf 9298122885732774887482) (lf 12685107357) (lf 12685107357)) (node (lf 8389369885) (lf 141303619698804) (lf 8389369885) (lf 8389369885)) (node (lf 3277079) (lf 115462277578772) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074117765) (lf 3440993) (lf 8781596019677272358938) (lf 11074117765)) (node (lf 11342766217) (lf 7600977378459460927516) (lf 11342766217) (lf 11342766217)) (node (lf 1712329) (lf 725157614727577612) (lf 1712329) (lf 1712329)) (node (lf 1925323) (lf 639588114242846732) (lf 1925323) (lf 1925323))) (node (node (lf 112711552966797) (lf 6641530507245635469328) (lf 909835987789070378) (lf 112711552966797)) (node (lf 131403384971431) (lf 9371909846634584522782) (lf 131403384971431) (lf 131403384971431)) (node (lf 7583965201) (lf 141297579147286) (lf 7583965201) (lf 7583965201)) (node (lf 136905641320629) (lf 8781596011980690964492) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 47832447000599) (lf 9371900831738748370960) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825655849) (lf 9150548926545760272430) (lf 3825655849) (lf 3825655849)) (node (lf 5973286937) (lf 141298385207334) (lf 5973286937) (lf 5973286937)) (node (lf 140204578693311) (lf 9002956941965119864846) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 34636696838159) (lf 9371909843336049639448) (lf 34636696838159) (lf 34636696838159)) (node (lf 12819325111) (lf 9372026963314640552008) (lf 12819325111) (lf 12819325111)) (node (lf 8523604055) (lf 630578722541502472) (lf 8523604055) (lf 8523604055)) (node (lf 3408159) (lf 765702099425329174) (lf 3408159) (lf 3408159)))) (node (node (node (lf 40134926082057) (lf 3539313) (lf 8781415881189735350308) (lf 40134926082057)) (node (lf 129205167055019) (lf 9298140883638609985564) (lf 129205167055019) (lf 129205167055019)) (node (lf 1495245659191222284) (lf 1157540562351046668) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 138554573144236) (lf 111060069810188) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 87420906365067) (lf 7895918111459421437968) (lf 1098971775486558250) (lf 87420906365067)) (node (lf 7583703087) (lf 7600959370658021179432) (lf 7583703087) (lf 7583703087)) (node (lf 185823505580115) (lf 141303619682326) (lf 185823505580115) (lf 185823505580115)) (node (lf 1684415537923153974) (lf 1125977980355641358) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1269787) (lf 7822122132363240767512) (lf 1269787) (lf 1269787)) (node (lf 16711622825) (lf 8043744285419708792884) (lf 16711622825) (lf 16711622825)) (node (lf 67626072694811) (lf 141300801781830) (lf 67626072694811) (lf 67626072694811)) (node (lf 3195139) (lf 738675003700232212) (lf 3195139) (lf 3195139))) (node (node (lf 270353) (lf 7895918118056491204636) (lf 270353) (lf 270353)) (node (lf 1564833) (lf 9372062995410194464846) (lf 1564833) (lf 1564833)) (node (lf 761937) (lf 945830694041583624) (lf 761937) (lf 761937)) (node (lf 3260715) (lf 111062083256342) (lf 3260715) (lf 3260715)))) (node (node (node (lf 7379454317793297612932) (lf 3309947) (lf 945846089620799524) (lf 7379454317793297612932)) (node (lf 103915460059301) (lf 7822203200455068467230) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535523106831) (lf 765700456868823054) (lf 44535523106831) (lf 44535523106831)) (node (lf 131407411798191) (lf 693631316348059660) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 7600842271574581174410) (lf 7600842263873569800208) (lf 1126008766682021958) (lf 7600842271574581174410)) (node (lf 12550856885) (lf 9371765739143089799212) (lf 12550856885) (lf 12550856885)) (node (lf 102762974726248130400632852) (lf 945844442769276954) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1702429936633724986) (lf 6272631653468280750094) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 120409073901723) (lf 7895963151853741735960) (lf 120409073901723) (lf 120409073901723)) (node (lf 138001528610971) (lf 9371900852629469298742) (lf 138001528610971) (lf 138001528610971)) (node (lf 138003407855771) (lf 141303620386932) (lf 138003407855771) (lf 138003407855771)) (node (lf 3211529) (lf 111061814788116) (lf 3211529) (lf 3211529))) (node (node (lf 98967322140804) (lf 6420241642551826022428) (lf 98967322140804) (lf 98967322140804)) (node (lf 14295867525) (lf 9372081016405773746266) (lf 14295867525) (lf 14295867525)) (node (lf 1777825) (lf 7748371176069194350600) (lf 1777825) (lf 1777825)) (node (lf 3522881) (lf 1098993765584617494) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204363) (lf 3277139) (lf 909820593552310298) (lf 1204363)) (node (lf 31338833174565) (lf 7527109337371195686940) (lf 31338833174565) (lf 31338833174565)) (node (lf 1035941177416278150) (lf 111059801481224) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15503794345) (lf 9224263824355973709832) (lf 15503794345) (lf 15503794345))) (node (node (lf 9887797112474236461060) (lf 7526956208386795044880) (lf 1098989370893828134) (lf 9887797112474236461060)) (node (lf 61026049810447) (lf 9371783745845017919518) (lf 61026049810447) (lf 61026049810447)) (node (lf 8781650092566125297806) (lf 108862456250388) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2056435) (lf 765688910386118668) (lf 2056435) (lf 2056435))) (node (node (lf 15944596496389) (lf 7600977371862391160848) (lf 15944596496389) (lf 15944596496389)) (node (lf 12685058213) (lf 9298059828740921819182) (lf 12685058213) (lf 12685058213)) (node (lf 999917878962176198) (lf 765703206922960934) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 14020102025498824769596) (lf 909835985910022158) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 121506572230797) (lf 9298059816646293913624) (lf 121506572230797) (lf 121506572230797)) (node (lf 16980091061) (lf 9298140900131284402234) (lf 16980091061) (lf 16980091061)) (node (lf 14832853149) (lf 141304022384758) (lf 14832853149) (lf 14832853149)) (node (lf 3424537) (lf 137452510461972) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208302727) (lf 3539297) (lf 1098962979393536026) (lf 11208302727)) (node (lf 11342749833) (lf 7822347314543632957468) (lf 11342749833) (lf 11342749833)) (node (lf 113813212455051) (lf 88520081457164) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040943787) (lf 6272532573176966791180) (lf 16040943787) (lf 16040943787))) (node (node (lf 7527046286980976582794) (lf 7822122127965194256400) (lf 891806192627138602) (lf 7527046286980976582794)) (node (lf 105015105872015) (lf 9371927861033094037534) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027448465) (lf 141298384551958) (lf 14027448465) (lf 14027448465)) (node (lf 136905641074869) (lf 9003083041655174840332) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1252047979033067543) (lf 9298140877041540218896) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8120639541) (lf 9371927869829187059758) (lf 8120639541) (lf 8120639541)) (node (lf 16711885015) (lf 111062084231210) (lf 16711885015) (lf 16711885015)) (node (lf 9445881521099197104318) (lf 1071934784559497230) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 105014032031887) (lf 9372026936926361485336) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819292335) (lf 9371927886321861476428) (lf 12819292335) (lf 12819292335)) (node (lf 14967070935) (lf 6272532570977943535624) (lf 14967070935) (lf 14967070935)) (node (lf 3522847) (lf 1071946878649925654) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9740205152083657170948) (lf 3309943) (lf 909835987386417188) (lf 9740205152083657170948)) (node (lf 1053944578930204810) (lf 9298275991627431346204) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 14832738507) (lf 141296640376844) (lf 14832738507) (lf 14832738507)) (node (lf 1957999) (lf 1125976880844013580) (lf 1957999) (lf 1957999))) (node (node (lf 96217938927759) (lf 9297870661063897497616) (lf 1098989373041311814) (lf 96217938927759)) (node (lf 3288670225) (lf 7896134297435675148328) (lf 3288670225) (lf 3288670225)) (node (lf 133605361361107) (lf 141304022384662) (lf 133605361361107) (lf 133605361361107)) (node (lf 13872528070710259286072) (lf 891790796242731022) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 50031738740763) (lf 9297861658262689251352) (lf 50031738740763) (lf 50031738740763)) (node (lf 67624059232283) (lf 8043618185729653817398) (lf 67624059232283) (lf 67624059232283)) (node (lf 138003542139091) (lf 1157555959406379078) (lf 138003542139091) (lf 138003542139091)) (node (lf 3260675) (lf 945840589646282772) (lf 3260675) (lf 3260675))) (node (node (lf 1319057) (lf 9297870667660967264284) (lf 1319057) (lf 1319057)) (node (lf 1548449) (lf 9372026969911710318676) (lf 1548449) (lf 1548449)) (node (lf 106390194915959185433296928) (lf 1125974681820758024) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3457325) (lf 1125993373518610454) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10403029131) (lf 3416479) (lf 9224471005331995918372) (lf 10403029131)) (node (lf 12684992683) (lf 9297942726354516951070) (lf 12684992683) (lf 12684992683)) (node (lf 12322920488879407095822) (lf 141300801323022) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 9372026984762366017710) (lf 909817294077853708) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 9346855575561) (lf 9150368766067990708240) (lf 1126015369120530514) (lf 9346855575561)) (node (lf 16308986037) (lf 9371873825534146887724) (lf 16308986037) (lf 16308986037)) (node (lf 134704738771155) (lf 1098966830100152346) (lf 134704738771155) (lf 134704738771155)) (node (lf 140204578857179) (lf 8781388847497343172622) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 8043618172539944263826) (lf 7895981166252251250712) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 9224227824150619963546) (lf 9298122883533751631926) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956933029675162) (lf 141304023040122) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244301) (lf 1125991174495322132) (lf 3244301) (lf 3244301))) (node (node (lf 1324087980348211239) (lf 8043555121041219354652) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 14228750468) (lf 88521021857818) (lf 14228750468) (lf 14228750468)) (node (lf 1925351) (lf 6272640657369000624136) (lf 1925351) (lf 1925351)) (node (lf 3260743) (lf 1126034055449444374) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1409359877) (lf 3424597) (lf 7748524308352129875994) (lf 1409359877)) (node (lf 10920724719606218145800) (lf 9150422815860589019164) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 12101460473106039095304) (lf 945844441561317384) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16711753897) (lf 111059802177544) (lf 16711753897) (lf 16711753897))) (node (node (lf 95118293049483) (lf 8043465042451602014224) (lf 9002956955159259398182) (lf 95118293049483)) (node (lf 91277957943850287122169870) (lf 7896134291938117009438) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5436465229) (lf 130852689133588) (lf 5436465229) (lf 5436465229)) (node (lf 68727597867093) (lf 9002902897670079692812) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 46731190509573) (lf 7822347307946563190800) (lf 46731190509573) (lf 46731190509573)) (node (lf 1098981675520925860) (lf 8043708253324154880046) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 122060220809414) (lf 111061815795750) (lf 122060220809414) (lf 122060220809414)) (node (lf 16980549821) (lf 891790799464349710) (lf 16980549821) (lf 16980549821))) (node (node (lf 990895282853224588) (lf 8855364980474223640600) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 4228341791) (lf 9298276008120105762874) (lf 4228341791) (lf 4228341791)) (node (lf 16980353229) (lf 5682227753418909384712) (lf 16980353229) (lf 16980353229)) (node (lf 3195163) (lf 1099009158747635732) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13356032135) (lf 3309935) (lf 7748380198661611896868) (lf 13356032135)) (node (lf 32438747504683) (lf 8855392004271011168284) (lf 32438747504683) (lf 32438747504683)) (node (lf 1053962173398221003) (lf 747686058225090572) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16175161549) (lf 8781289767206029213708) (lf 16175161549) (lf 16175161549))) (node (node (lf 25840603766799) (lf 9297861653864642740240) (lf 1098989371162263594) (lf 25840603766799)) (node (lf 8781505959783715651750) (lf 9372080983420424912926) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16174948553) (lf 141300532297750) (lf 16174948553) (lf 16174948553)) (node (lf 1117027414004367540) (lf 9224470992137856385036) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 84628054252200188107210772) (lf 9372062961325334003728) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12416639157) (lf 9372080992216517935150) (lf 12416639157) (lf 12416639157)) (node (lf 14564368537) (lf 1071950180607967274) (lf 14564368537) (lf 14564368537)) (node (lf 1056893) (lf 90162369576980) (lf 1056893) (lf 1056893))) (node (node (lf 999887088878043278) (lf 6346391615862070296604) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 17114325167) (lf 7896161339924160348238) (lf 17114325167) (lf 17114325167)) (node (lf 14967038159) (lf 8781289765007005958152) (lf 14967038159) (lf 14967038159)) (node (lf 3227943) (lf 765703198936973334) (lf 3227943) (lf 3227943)))) (node (node (node (lf 110511187370119) (lf 3424633) (lf 891802894092255268) (lf 110511187370119)) (node (lf 24741897609229) (lf 8043537107742221467678) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980237) (lf 141296773791758) (lf 13758980237) (lf 13758980237)) (node (lf 69826438094895) (lf 945832893064855564) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 113810124955787) (lf 7895963147455695224848) (lf 9002956972751445442630) (lf 113810124955787)) (node (lf 11879702697) (lf 8855401018067335692328) (lf 11879702697) (lf 11879702697)) (node (lf 1089988771796639890) (lf 747686059164614682) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 136905641107641) (lf 6051225688587089690638) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1270064576834289691) (lf 6420178589958019465240) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12685107371) (lf 7896134305132256542774) (lf 12685107371) (lf 12685107371)) (node (lf 122610245066955) (lf 141300532691014) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326211) (lf 891802890870751252) (lf 3326211) (lf 3326211))) (node (node (lf 2751766533) (lf 6862945485923151052828) (lf 2751766533) (lf 2751766533)) (node (lf 2105529) (lf 9298239994716249522262) (lf 2105529) (lf 2105529)) (node (lf 2105567) (lf 945830694041600008) (lf 2105567) (lf 2105567)) (node (lf 3359031) (lf 1098987168514752534) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11476787339) (lf 3539325) (lf 7748398214159633039398) (lf 11476787339)) (node (lf 11879686285) (lf 8043591150937750011934) (lf 11879686285) (lf 11879686285)) (node (lf 114912858267791) (lf 1157555955648282638) (lf 114912858267791) (lf 114912858267791)) (node (lf 9372022478413690945710) (lf 9224110704167666089996) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 82209907356971112272592904) (lf 8043591143241168617488) (lf 134153975545972) (lf 82209907356971112272592904)) (node (lf 16308953235) (lf 9372080991117006307372) (lf 16308953235) (lf 16308953235)) (node (lf 16443482325) (lf 1125988427864424474) (lf 16443482325) (lf 16443482325)) (node (lf 9372081034555501134042) (lf 7305658328797149446158) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 1286173) (lf 8855220865286147522584) (lf 1286173) (lf 1286173)) (node (lf 8389107771) (lf 9372080996614564446262) (lf 8389107771) (lf 8389107771)) (node (lf 6241869909) (lf 1098993766457311314) (lf 6241869909) (lf 6241869909)) (node (lf 3440913) (lf 93466407550996) (lf 3440913) (lf 3440913))) (node (node (lf 100617059377319) (lf 8855220867485170778140) (lf 100617059377319) (lf 100617059377319)) (node (lf 179225630408775) (lf 1157502079175065608) (lf 179225630408775) (lf 179225630408775)) (node (lf 958501) (lf 8781397851398063046664) (lf 958501) (lf 958501)) (node (lf 3408201) (lf 909817295017377818) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 2483200005) (lf 3473755) (lf 1071967772324249626) (lf 2483200005)) (node (lf 11342766245) (lf 7822320292945868685340) (lf 11342766245) (lf 11342766245)) (node (lf 1646791) (lf 1157559253780561928) (lf 1646791) (lf 1646791)) (node (lf 136354878521512) (lf 945830696458010632) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 95118293082253) (lf 5829873768000938803216) (lf 9224443984833743274022) (lf 95118293082253)) (node (lf 97318524477583) (lf 7896161313535881281566) (lf 97318524477583) (lf 97318524477583)) (node (lf 7583965261) (lf 17247944724) (lf 7583965261) (lf 7583965261)) (node (lf 66528305913909) (lf 1071967771384725516) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10182981059645284720644) (lf 7896161305839299887120) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 93696104730989123407757334) (lf 8855392014166615818286) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973385289) (lf 1071947981584711718) (lf 5973385289) (lf 5973385289)) (node (lf 69827243728991) (lf 1098989369283215374) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 52228882915351) (lf 8043744270026546003992) (lf 52228882915351) (lf 52228882915351)) (node (lf 8523341879) (lf 9298086864632337252424) (lf 8523341879) (lf 8523341879)) (node (lf 6376087631) (lf 7305541231908302716936) (lf 6376087631) (lf 6376087631)) (node (lf 3391773) (lf 738675003700232214) (lf 3391773) (lf 3391773)))) (node (node (node (lf 40133315338245) (lf 3441009) (lf 9224119724561060380708) (lf 40133315338245)) (node (lf 102816082665643) (lf 8043744272225569259548) (lf 102816082665643) (lf 102816082665643)) (node (lf 1053962173398212746) (lf 1157533965281181708) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16980517037) (lf 738667307118788620) (lf 16980517037) (lf 16980517037))) (node (node (lf 1215997190170869775) (lf 6715326490739862650896) (lf 9002956957358282653738) (lf 1215997190170869775)) (node (lf 8781505959233624260750) (lf 7822230227550390878248) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 50033618231379) (lf 141301337702422) (lf 50033618231379) (lf 50033618231379)) (node (lf 69827109511223) (lf 891790796242714638) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 118757994471560) (lf 6715317487938654404632) (lf 118757994471560) (lf 118757994471560)) (node (lf 12416622761) (lf 9371864822732938641460) (lf 12416622761) (lf 12416622761)) (node (lf 1794139) (lf 93469293854762) (lf 1794139) (lf 1794139)) (node (lf 2105597) (lf 13556170772) (lf 2105597) (lf 2105597))) (node (node (lf 1318945) (lf 6862900449926877265948) (lf 1318945) (lf 1318945)) (node (lf 96718788214909369626001440) (lf 9371909873022863589454) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14966972575) (lf 747672307484491784) (lf 14966972575) (lf 14966972575)) (node (lf 3424553) (lf 1098969576328445974) (lf 3424553) (lf 3424553)))) (node (node (node (lf 110512261243017) (lf 3187075) (lf 1098989370759610404) (lf 110512261243017)) (node (lf 11068316686594672459788) (lf 8043555122140730982430) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14832738445) (lf 1157509776159227918) (lf 14832738445) (lf 14832738445)) (node (lf 1648386740299874350) (lf 7305604284502109274124) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 113811198828687) (lf 7822194185559232315408) (lf 1071965570885075014) (lf 113811198828687)) (node (lf 11879686289) (lf 9372080988917983051816) (lf 11879686289) (lf 11879686289)) (node (lf 48933972369429) (lf 891801247240732698) (lf 48933972369429) (lf 48933972369429)) (node (lf 69827377979451) (lf 7748326143371455447054) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 102814874558603) (lf 8043492068447412797464) (lf 102814874558603) (lf 102814874558603)) (node (lf 138001394393243) (lf 9371873831031705026614) (lf 138001394393243) (lf 138001394393243)) (node (lf 122610245001371) (lf 141301338685522) (lf 122610245001371) (lf 122610245001371)) (node (lf 3482023) (lf 90167872618516) (lf 3482023) (lf 3482023))) (node (node (lf 99517145063557) (lf 7895963154052764991516) (lf 99517145063557) (lf 99517145063557)) (node (lf 9445588753034933305504) (lf 9298239996915272777818) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105565) (lf 6125057697579801018376) (lf 2105565) (lf 2105565)) (node (lf 3408193) (lf 134153975529494) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13624500363) (lf 3506559) (lf 909835987520634918) (lf 13624500363)) (node (lf 12684992653) (lf 8855256897381701435422) (lf 12684992653) (lf 12684992653)) (node (lf 131406606491851) (lf 141296774594574) (lf 131406606491851) (lf 131406606491851)) (node (lf 1657395039200477232) (lf 7748380185467472363532) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 79724190736521) (lf 9297978747454954586128) (lf 1071972167954841682) (lf 79724190736521)) (node (lf 133053390684306) (lf 8855256906177794457646) (lf 133053390684306) (lf 133053390684306)) (node (lf 65426781003847) (lf 111061681578020) (lf 65426781003847) (lf 65426781003847)) (node (lf 9372076526007534436538) (lf 9002758783581515202574) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 33537051025421) (lf 7600878297068635340824) (lf 33537051025421) (lf 33537051025421)) (node (lf 8389107757) (lf 8043708259921224646714) (lf 8389107757) (lf 8389107757)) (node (lf 6241820749) (lf 1157559260625666158) (lf 6241820749) (lf 6241820749)) (node (lf 3178773) (lf 1071965570347876372) (lf 3178773) (lf 3178773))) (node (node (lf 100617059360903) (lf 8043591149838238384156) (lf 100617059360903) (lf 100617059360903)) (node (lf 127007486189767) (lf 141296371138568) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040911047) (lf 7305676339897124077576) (lf 16040911047) (lf 16040911047)) (node (lf 3539273) (lf 738675009203240986) (lf 3539273) (lf 3539273)))))) (node (node (node (node (node (lf 1204357) (lf 3162451) (lf 747682208457998362) (lf 1204357)) (node (lf 1035927981128999046) (lf 8855256896282189807644) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 118211393151111) (lf 765700456466169864) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175128745) (lf 909835985507368968) (lf 16175128745) (lf 16175128745))) (node (node (lf 42334217707533) (lf 6420151563962208682000) (lf 9224263840848648126502) (lf 42334217707533)) (node (lf 34637770743847) (lf 8855274911780210950174) (lf 34637770743847) (lf 34637770743847)) (node (lf 8781650092566125297862) (lf 141297579147284) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16443662547) (lf 7748398199865981878284) (lf 16443662547) (lf 16443662547))) (node (node (lf 1269907) (lf 7822320286348798918672) (lf 1126034055449460852) (lf 1269907)) (node (lf 93091568025198314593222676) (lf 8855274920576303972398) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311441748167) (lf 90170758971428) (lf 119311441748167) (lf 119311441748167)) (node (lf 14020102025499227619388) (lf 7748398200965493506062) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 85837127663781805736280084) (lf 9371783742546483036184) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980091067) (lf 9371909862027747311674) (lf 16980091067) (lf 16980091067)) (node (lf 14832853205) (lf 1126034058066739316) (lf 14832853205) (lf 14832853205)) (node (lf 3293463) (lf 130855440597012) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1155205) (lf 3473761) (lf 9002956948562189631514) (lf 1155205)) (node (lf 11879653541) (lf 7896125283639350624284) (lf 11879653541) (lf 11879653541)) (node (lf 1777865) (lf 1157503178955145228) (lf 1777865) (lf 1777865)) (node (lf 1925291) (lf 5682236762817187397644) (lf 1925291) (lf 1925291))) (node (node (lf 6346382602072256233604) (lf 6862891436130552741904) (lf 7748524317148222898218) (lf 6346382602072256233604)) (node (lf 105015105904783) (lf 8855419026968287068190) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027448525) (lf 90170758299670) (lf 14027448525) (lf 14027448525)) (node (lf 134706483601589) (lf 9002956940865608237068) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 47832447049751) (lf 8043744265628499492880) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825655833) (lf 9298122879135705120814) (lf 3825655833) (lf 3825655833)) (node (lf 8120901657) (lf 1157562554328760358) (lf 8120901657) (lf 8120901657)) (node (lf 1153061709118554334) (lf 945833994992893966) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 86441664369572614550798358) (lf 9298140881439586730008) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819325103) (lf 9372081006510169096264) (lf 12819325103) (lf 12819325103)) (node (lf 8523604047) (lf 639585915219591176) (lf 8523604047) (lf 8523604047)) (node (lf 3440927) (lf 891802890870751254) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9740061028098951421956) (lf 3211639) (lf 9002776810074652622884) (lf 9740061028098951421956)) (node (lf 837765199746654346) (lf 9371927859933582409756) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1495245659191222284) (lf 1157555955514064908) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 131957100478636) (lf 945832893064839180) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 96216999387275) (lf 8043492064049366286352) (lf 1125993373519233066) (lf 96216999387275)) (node (lf 3288703017) (lf 7896107275837910876200) (lf 3288703017) (lf 3288703017)) (node (lf 185823505596499) (lf 10805493782) (lf 185823505596499) (lf 185823505596499)) (node (lf 1684415537855774774) (lf 738668406630432782) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 32437673631771) (lf 7895909108658213191704) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622809) (lf 9371909858729212428340) (lf 16711622809) (lf 16711622809)) (node (lf 104576584825608357357961242) (lf 945864784204152902) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3219847) (lf 765696601867108372) (lf 3219847) (lf 3219847))) (node (node (lf 1319071) (lf 8043492070646436053020) (lf 1319071) (lf 1319071)) (node (lf 2105535) (lf 9372081009808703979598) (lf 2105535) (lf 2105535)) (node (lf 729169) (lf 1071931485487005704) (lf 729169) (lf 729169)) (node (lf 3309867) (lf 945849385739436054) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7379454317793767399558) (lf 3342715) (lf 9224317882944665042980) (lf 7379454317793767399558)) (node (lf 95119232770189) (lf 7895990176750040891422) (lf 95119232770189) (lf 95119232770189)) (node (lf 61028331806735) (lf 891801246435426318) (lf 61028331806735) (lf 61028331806735)) (node (lf 140203773452463) (lf 6125057699778824273932) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7600842271574581174406) (lf 7822203192758487072784) (lf 1071972173591986258) (lf 7600842271574581174406)) (node (lf 12282405011) (lf 8043618180232095678508) (lf 12282405011) (lf 12282405011)) (node (lf 12544308438262509879316) (lf 1157540563290570778) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140204713140467) (lf 7305649321597894688782) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 120409073868939) (lf 7379472332187444281368) (lf 120409073868939) (lf 120409073868939)) (node (lf 12550758555) (lf 8043744286519220420662) (lf 12550758555) (lf 12550758555)) (node (lf 138003407790235) (lf 13557309558) (lf 138003407790235) (lf 138003407790235)) (node (lf 3293449) (lf 1071947978161569812) (lf 3293449) (lf 3293449))) (node (node (lf 98967590576260) (lf 6862963500321660567580) (lf 98967590576260) (lf 98967590576260)) (node (lf 14228750536) (lf 9372063014101892137072) (lf 14228750536) (lf 14228750536)) (node (lf 2105553) (lf 8781388844198808289288) (lf 2105553) (lf 2105553)) (node (lf 3547567) (lf 115456640434198) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 80273610948740) (lf 3293523) (lf 7748398207562563272730) (lf 80273610948740)) (node (lf 22542605918217) (lf 7822257242551085383708) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035945575462789254) (lf 111061480046600) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16712081609) (lf 945866981549686792) (lf 16712081609) (lf 16712081609))) (node (node (lf 9887797121270329483268) (lf 7600743184681767469072) (lf 111061815443494) (lf 9887797121270329483268)) (node (lf 34637770711055) (lf 7896125284738862252062) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781650092566125265038) (lf 141300532297748) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1990867) (lf 909835985775804428) (lf 1990867) (lf 1990867))) (node (node (lf 29139004497941) (lf 7822338300747308433424) (lf 29139004497941) (lf 29139004497941)) (node (lf 16443220149) (lf 9371864819434403758126) (lf 16443220149) (lf 16443220149)) (node (lf 122060287959250) (lf 1157518573862993958) (lf 122060287959250) (lf 122060287959250)) (node (lf 16980599029) (lf 7748524301755060109326) (lf 16980599029) (lf 16980599029))) (node (node (lf 846764701413228684) (lf 7896125281440327368728) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12684992669) (lf 9371927876426256826426) (lf 12684992669) (lf 12684992669)) (node (lf 14832804045) (lf 5239505895649074839560) (lf 14832804045) (lf 14832804045)) (node (lf 3473689) (lf 1071972167417741332) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13355786375) (lf 3211631) (lf 6272640672762163413028) (lf 13355786375)) (node (lf 12416524425) (lf 8855364982673246896156) (lf 12416524425) (lf 12416524425)) (node (lf 129207314784459) (lf 725164211797442572) (lf 129207314784459) (lf 129207314784459)) (node (lf 16846250187) (lf 7305550241306580729868) (lf 16846250187) (lf 16846250187))) (node (node (lf 7527046286980775231620) (lf 7895909104260166680592) (lf 9224263843047671382058) (lf 7527046286980775231620)) (node (lf 131404458746023) (lf 9298239963929923944478) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027432137) (lf 93469293232150) (lf 14027432137) (lf 14027432137)) (node (lf 139104664330421) (lf 1071933685047869452) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1252047979033116695) (lf 9371927853336512643088) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 3825541145) (lf 9298239972726016966702) (lf 3825541145) (lf 3825541145)) (node (lf 14564384921) (lf 141300801552426) (lf 14564384921) (lf 14564384921)) (node (lf 1153061708313116862) (lf 9224443971639603740686) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 122606218076303) (lf 9372062965723380514840) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819292319) (lf 9372026965513663807564) (lf 12819292319) (lf 12819292319)) (node (lf 14967070927) (lf 7305550239107557474312) (lf 14967070927) (lf 14967070927)) (node (lf 3309861) (lf 1098968476816801814) (lf 3309861) (lf 3309861)))) (node (node (node (lf 92918464454791) (lf 3342711) (lf 7748524313849688014884) (lf 92918464454791)) (node (lf 1053944579064422538) (lf 9372080982320913285148) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1679563) (lf 1125988426924900364) (lf 1679563) (lf 1679563)) (node (lf 69826572574799) (lf 738667307118805004) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 113810124972175) (lf 9371657637358869921808) (lf 111063962927174) (lf 113810124972175)) (node (lf 7583703081) (lf 8855364989270316662824) (lf 7583703081) (lf 7583703081)) (node (lf 133605361377491) (lf 738675003700289562) (lf 133605361377491) (lf 133605361377491)) (node (lf 13872528070710125068344) (lf 111060204044302) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 1270046982769180699) (lf 9371648634557661675544) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 67624193450027) (lf 9298059833138968330294) (lf 67624193450027) (lf 67624193450027)) (node (lf 121510733439131) (lf 1098987171535028294) (lf 121510733439131) (lf 121510733439131)) (node (lf 3285391) (lf 1071941381091704852) (lf 3285391) (lf 3285391))) (node (node (lf 1351717) (lf 9371657643955939688476) (lf 1351717) (lf 1351717)) (node (lf 2105533) (lf 9372081013107238862932) (lf 2105533) (lf 2105533)) (node (lf 1827037) (lf 693629111150755848) (lf 1827037) (lf 1827037)) (node (lf 3506477) (lf 111063962533910) (lf 3506477) (lf 3506477)))) (node (node (node (lf 11476770955) (lf 3441021) (lf 1125990074984349732) (lf 11476770955)) (node (lf 11611234445) (lf 9371729702649489375262) (lf 11611234445) (lf 11611234445)) (node (lf 114912858300615) (lf 945844441963970574) (lf 114912858300615) (lf 114912858300615)) (node (lf 8855513644349823500462) (lf 7748371178268217606156) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 26939175837705) (lf 9297942718657935556624) (lf 1099009164519047278) (lf 26939175837705)) (node (lf 16308936851) (lf 8043744281021662281772) (lf 16308936851) (lf 16308936851)) (node (lf 14832804051) (lf 1157559254988521498) (lf 14832804051) (lf 14832804051)) (node (lf 140204578660539) (lf 738668412133474318) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 8043618172539944263818) (lf 8043555118842196099096) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4094124085) (lf 9371927874227233570870) (lf 4094124085) (lf 4094124085)) (node (lf 9224371956933029609626) (lf 1157555960211685458) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211535) (lf 891806189405683732) (lf 3211535) (lf 3211535))) (node (node (lf 161631296618535) (lf 9297933718055750565916) (lf 161631296618535) (lf 161631296618535)) (node (lf 1630279) (lf 141303216980001) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 7305658325498614562824) (lf 1990887) (lf 1990887)) (node (lf 3293511) (lf 6125057707475405668378) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 2483101701) (lf 3539285) (lf 8781541976481743814682) (lf 2483101701)) (node (lf 97318121824421) (lf 9297996768450533867548) (lf 97318121824421) (lf 97318121824421)) (node (lf 1477229061658451976) (lf 1157540562082611208) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 136355549855944) (lf 1126010966644834312) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 86321394720901) (lf 8855121781696298680336) (lf 945847189132427302) (lf 86321394720901)) (node (lf 97318524510375) (lf 8855364983772758523934) (lf 97318524510375) (lf 97318524510375)) (node (lf 5436465225) (lf 141303216979988) (lf 5436465225) (lf 5436465225)) (node (lf 68727597867061) (lf 891789699952721932) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 46732801187861) (lf 7896134284241535614992) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499191) (lf 9150512897748741242926) (lf 1499191) (lf 1499191)) (node (lf 5973401685) (lf 141300801519654) (lf 5973401685) (lf 5973401685)) (node (lf 9445872513900345000124) (lf 9224263827654508593166) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1302559) (lf 7896161310237346398232) (lf 1302559) (lf 1302559)) (node (lf 8523341883) (lf 9372062984415078187066) (lf 8523341883) (lf 8523341883)) (node (lf 14832738461) (lf 6051162634893771505672) (lf 14832738461) (lf 14832738461)) (node (lf 3244315) (lf 130849803452436) (lf 3244315) (lf 3244315)))) (node (node (node (lf 891803995215036551) (lf 3342703) (lf 8781397866791225835556) (lf 891803995215036551)) (node (lf 163830319906859) (lf 9150539909450900865052) (lf 163830319906859) (lf 163830319906859)) (node (lf 981897982156300426) (lf 1157516373094875148) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16175161517) (lf 9002650696090946486284) (lf 16175161517) (lf 16175161517))) (node (node (lf 43432789811215) (lf 6346391609265000529936) (lf 111062083878954) (lf 43432789811215)) (node (lf 8781442908838841073806) (lf 7600842277067709333544) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027399313) (lf 13557309462) (lf 14027399313) (lf 14027399313)) (node (lf 1135041812513849524) (lf 738668406630416398) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 84628054252200188107210760) (lf 9372080975723843518480) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12416639145) (lf 9371765743541136310324) (lf 12416639145) (lf 12416639145)) (node (lf 16711885001) (lf 1157555957527330858) (lf 16711885001) (lf 16711885001)) (node (lf 1056889) (lf 91262015422484) (lf 1056889) (lf 1056889))) (node (node (lf 999903581619609754) (lf 6420178592157042720796) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 17114325151) (lf 8855392031758801862734) (lf 17114325151) (lf 17114325151)) (node (lf 17114587351) (lf 9002650693891923230728) (lf 17114587351) (lf 17114587351)) (node (lf 3260711) (lf 891803990382395414) (lf 3260711) (lf 3260711)))) (node (node (node (lf 110512261111943) (lf 3449251) (lf 9224263839749136498724) (lf 110512261111943)) (node (lf 33538124898317) (lf 9371702681051725103134) (lf 33538124898317) (lf 33538124898317)) (node (lf 1712333) (lf 88520215674894) (lf 1712333) (lf 1712333)) (node (lf 1648386740367253582) (lf 76973732970508) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 96217938911367) (lf 9297915697060171284496) (lf 945864781318471750) (lf 96217938911367)) (node (lf 11879702673) (lf 9298122875837170237480) (lf 11879702673) (lf 11879702673)) (node (lf 1089990970819895442) (lf 1157516374034399258) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 1153058410180837560) (lf 6125012664882062114830) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 102815008792731) (lf 6862900447727854010392) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685107355) (lf 8855364996966898057270) (lf 12685107355) (lf 12685107355)) (node (lf 138003676356819) (lf 1126008769299300422) (lf 138003676356819) (lf 138003676356819)) (node (lf 3350935) (lf 111061680554004) (lf 3350935) (lf 3350935))) (node (node (lf 3020201989) (lf 7379454319987958022172) (lf 3020201989) (lf 3020201989)) (node (lf 1450145) (lf 9372026971011221946454) (lf 1450145) (lf 1450145)) (node (lf 1826977) (lf 6051225685288554807304) (lf 1826977) (lf 1826977)) (node (lf 3522871) (lf 1126008766681628694) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13624270987) (lf 3359103) (lf 8781415882289246978086) (lf 13624270987)) (node (lf 103915460010125) (lf 9371756724247253647390) (lf 103915460010125) (lf 103915460010125)) (node (lf 122609439695047) (lf 1098966829294845966) (lf 122609439695047) (lf 122609439695047)) (node (lf 1974385) (lf 6272640659568023879692) (lf 1974385) (lf 1974385))) (node (node (lf 82209907429036952849072140) (lf 9371756716550672252944) (lf 1126034060818202740) (lf 82209907429036952849072140)) (node (lf 16308986003) (lf 9371756733043346669614) (lf 16308986003) (lf 16308986003)) (node (lf 1098999269854716114) (lf 1157562553523453978) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9372081034555501134010) (lf 909818393723715598) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 15944730714125) (lf 7822230218754297856024) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094074909) (lf 8043681238323460374586) (lf 4094074909) (lf 4094074909)) (node (lf 6241869901) (lf 115459526410322) (lf 6241869901) (lf 6241869901)) (node (lf 3457297) (lf 1125993373518610452) (lf 3457297) (lf 3457297))) (node (node (lf 96218610196615) (lf 9297942725255005323292) (lf 96218610196615) (lf 96218610196615)) (node (lf 179226167279687) (lf 725157614459142152) (lf 179226167279687) (lf 179226167279687)) (node (lf 1958119) (lf 9002758780282980319240) (lf 1958119) (lf 1958119)) (node (lf 3424585) (lf 7748371185964799000602) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 9463472261) (lf 3318163) (lf 1098989370088521754) (lf 9463472261)) (node (lf 11879653543) (lf 7896107269240841109532) (lf 11879653543) (lf 11879653543)) (node (lf 13490512009) (lf 88519813808136) (lf 13490512009) (lf 13490512009)) (node (lf 136355549610152) (lf 9003083039456151584776) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 112711552868493) (lf 6198808649475800924176) (lf 1098969576463302694) (lf 112711552868493)) (node (lf 131403519221927) (lf 8855392005370522796062) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436448785) (lf 137449758998548) (lf 5436448785) (lf 5436448785)) (node (lf 68727329169461) (lf 1098989369148997644) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10182981059645553156100) (lf 8043735258429244735504) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 12416639143) (lf 9298113871936450363438) (lf 12416639143) (lf 12416639143)) (node (lf 8120901717) (lf 1157555957258895398) (lf 8120901717) (lf 8120901717)) (node (lf 115457138711704186634616894) (lf 111060204830734) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 34636696870927) (lf 8855401009271242670104) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228243487) (lf 8855392028460266979400) (lf 4228243487) (lf 4228243487)) (node (lf 8523604059) (lf 909804099669688328) (lf 8523604059) (lf 8523604059)) (node (lf 3473693) (lf 891797393312530454) (lf 3473693) (lf 3473693)))) (node (node (node (lf 22541666230281) (lf 3457393) (lf 7305676355290286866468) (lf 22541666230281)) (node (lf 102815948431499) (lf 8855401011470265925660) (lf 102815948431499) (lf 102815948431499)) (node (lf 1679437) (lf 111061480079372) (lf 1679437) (lf 1679437)) (node (lf 16174915757) (lf 747674506507747340) (lf 16174915757) (lf 16174915757))) (node (node (lf 1216014782356914191) (lf 6862900443329807499280) (lf 945849388155682858) (lf 1216014782356914191)) (node (lf 1450033) (lf 7896026211044618059816) (lf 1450033) (lf 1450033)) (node (lf 1522266157846528083) (lf 130852689133590) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 66528440148023) (lf 111060204027918) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 118759605141657) (lf 6862891440528599253016) (lf 118759605141657) (lf 118759605141657)) (node (lf 12416622745) (lf 9150539922645040398388) (lf 12416622745) (lf 12416622745)) (node (lf 67626206978075) (lf 141298653642794) (lf 67626206978075) (lf 67626206978075)) (node (lf 2105593) (lf 115454224023572) (lf 2105593) (lf 2105593))) (node (node (lf 270367) (lf 7526983236581629083676) (lf 270367) (lf 270367)) (node (lf 1564861) (lf 9371927887421373104206) (lf 1564861) (lf 1564861)) (node (lf 17114587295) (lf 765686706262409224) (lf 17114587295) (lf 17114587295)) (node (lf 3522857) (lf 91267384262678) (lf 3522857) (lf 3522857)))) (node (node (node (lf 6198790635083801870468) (lf 3195259) (lf 111061681225764) (lf 6198790635083801870468)) (node (lf 97318390292645) (lf 9371720695450234617886) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679501) (lf 738678859104550926) (lf 1679501) (lf 1679501)) (node (lf 132507192058063) (lf 909811796519632908) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 6420178585566483398790) (lf 7895981161854204739600) (lf 9224444002425929318470) (lf 6420178585566483398790)) (node (lf 16174686381) (lf 7600842279266732589100) (lf 16174686381) (lf 16174686381)) (node (lf 51132995624981) (lf 1157533966220705818) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727731871803) (lf 8781343811501069385742) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 120409073885339) (lf 9297870665461944008728) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325099) (lf 7896161326730020814902) (lf 12819325099) (lf 12819325099)) (node (lf 138003676356763) (lf 130855441014894) (lf 138003676356763) (lf 138003676356763)) (node (lf 3514795) (lf 1125990074983677972) (lf 3514795) (lf 3514795))) (node (node (lf 99517413499013) (lf 8043537106642709839900) (lf 99517413499013) (lf 99517413499013)) (node (lf 14295867593) (lf 9372026973210245202010) (lf 14295867593) (lf 14295867593)) (node (lf 1810593) (lf 6272631650169745866760) (lf 1810593) (lf 1810593)) (node (lf 3440961) (lf 13556957206) (lf 3440961) (lf 3440961)))) (node (node (node (lf 7453250302387237781643) (lf 3539327) (lf 7748524314949199642662) (lf 7453250302387237781643)) (node (lf 6936768500368374268044) (lf 9371765731446508404766) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 122609439694991) (lf 1157562552718147598) (lf 122609439694991) (lf 122609439694991)) (node (lf 1974511) (lf 9002758782482003574796) (lf 1974511) (lf 1974511))) (node (node (lf 7674566190327676371080) (lf 9371765723749927010320) (lf 9224444009022999085138) (lf 7674566190327676371080)) (node (lf 133053390700690) (lf 9150404811357684154414) (lf 133053390700690) (lf 133053390700690)) (node (lf 47834326425623) (lf 141300801503268) (lf 47834326425623) (lf 47834326425623)) (node (lf 2072701) (lf 747675611388231694) (lf 2072701) (lf 2072701))) (node (node (lf 51129237069837) (lf 8855256894083166552088) (lf 51129237069837) (lf 51129237069837)) (node (lf 8389107741) (lf 9371873833230728282170) (lf 8389107741) (lf 8389107741)) (node (lf 8389369941) (lf 141303217045614) (lf 8389369941) (lf 8389369941)) (node (lf 3195157) (lf 1098987168514752532) (lf 3195157) (lf 3195157))) (node (node (lf 127005875364007) (lf 9150395794262824747036) (lf 127005875364007) (lf 127005875364007)) (node (lf 113812943986823) (lf 88519813021704) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040911015) (lf 909820592344350728) (lf 16040911015) (lf 16040911015)) (node (lf 3391821) (lf 9224110711864247484442) (lf 3391821) (lf 3391821)))))))
set_option maxRecDepth 524288 in
private def p33785 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2dc439e8b750e62020413d8ae505960df412e87cb0f9a1d643ae883b10e21c342e2867c8f872cdc2f885ed0e761cfc3a08b710e7a2dd439885dd07b60f3c0ca8a0b0b0a0dfc386886b0eb220ec3e186b1224e0f7c3258b5303b612745608b5d859e19f23e1c73b079e17741ed87c2966f17c439d873f16e61cf45ba85dd07b60f3c59b86b30d2e2d7464c87c3989206543e18a0b020e05dc6774d0582961b7c67b4b5d8c46189c2f887410e7a29fc13d845f0c9529fe1ea83cf078e0c5417d82f9020e0db233cc73b0e822dc424e873d16ea160c040873f16e61cc42ee83db079e3414505809d032223fc08381c505a20bfc0af8157245a2dbc53f89810b42149c2e688270eba1ddc41f80f70cf202cc5ae4d058b061cc41bf870d10e21d7440084468ce71cec39f8b730e7a2dd43a083d9079e09fc322864b0bda17c430b83df0d622d9434a8d048ce319cc2f6867096bb1cec3a08b710bce17541ec83c70c9a0ae42468b010ca62d723e1c73b079e17741ed81951416312464c817719de48bc68280290f86003c03d8d648f87326439d83cf0bba0f6c0ca8a0b245e34140148c491a7600642f385e307b248b44c0811116ca000427b87490d1e1d2c17f87c3069208e4128808303c623fc0278104a45f1cec1e785dd07b606545058c49193205dc67785e3245a26040888b6509ee0d9c34782fea45b178c1ed83d5027d48ae0ca8a0a9a0b34ec624873b07b20f3c682827f04aa2b928bdc68b22f548a6346836b020e0bfa896c6892259489e3a0873d0c42190a912c4c72447000440688330e9948861b58168a43f17f4208521da23a202a8bdc73d0e761bd42b291188f771eec8bd83f6a437042490cc073001d485e3a0873d0c4e190a90ac73b0b7617aa0b0c3a902c206e24f7c2db03b608c24f3c9e706ea0dc44f749e793ce0df450b51f18baa1cec8f8415d878e17540dc415982ba0564007521384f6078a908c1c90321483e0838172a3f747ec2b54955817202dc4aa520d8d0a17ca905c7e907ed05be29884f682db05bc006816ca3eb12a48fa52098a620fb28fbc5d50bae0f728fac5af240e47dc8fa85310bd5481e2c3858907d948162158488a40718b4336520192b202d44b951ff8fba0ef24bec12712f947f614481eea3ef12a48fb85eaa3f7134c26a868b0add47e6227843aa3ef106c24451f588560fb28f9c3ff001d47c6244848f0c5619b28f7c761105947b63ad885484b30ef412c87dd10da1f2a8f5c1c90b2e02940c9481390da204a414c75f10521732401d05509fe41923e7c58304ba111c3e7882b100521de43c88768f0721843c151e990da1f4a8f3c15510161e5e4248796a3cb188c32451e386c60c848f0c68d05fd477e3118646a3bb0b6c1c481db04fd476e0e591c50bc60f728ecc68523af18c42f951d58c0217ca8e9c38905b60f7209dc1cb0275474631185f29a1b343468783dca39f01c422880a8a39b17ec2f951cb8c5246e28b4d1690f05472600a8f56a38f18a42ff9162a38b072c0a051c3874e0db20d9c1c7075206ca8e0d1690f6546fe3cd881f10c946f606191bba36a1faa8b6c4ff22da0fda8dcc5fd0be546de31985f2a36b21243b851b3866a0c8a391c6330879169639985a50e4546be31891aea363042c7ac51af86d2093a8d6c6290be546ae22f80a8a3531dc43a587b503dd469e3998722a34b21b43ce51a38e7219ec8d0c3bd107e21043f0519f9016218e4248862a33b1074204519b80de099c0534eb38d123aca892c289224a08da8ccc7b70f0b20cc3c251978bba175408581070ad946562a29170a323179c1ed83d9013e040288cd1190c521a348c885f2a327207c3f751918bee44623abc7bb098e1d5c408518f851208ea8c6c02b01c1462e00c9189a2b600048c3d1390f2d46160359142a3071d5c3e451818f8e1d4600087530ea145fe3ab87baa2fb1eec1fc917b8eae1fc23b7c8610edd45e63a0873f0c2e1864209820b07ea07bc3f7881f0f7145de2fb8616a2eb45ac1fc51738bee17ca8b8c4fd22df0fe48b6c4c722d71fa48b4c8611011446639e873b0c46446434686f4a2cf13dc5b25165883a103a3d8c7570f6144662ee85d5223215ac3119146a2c71a342f95161804e11441f6515f84fe19128aec7410e7a453e228864290bb1d0439e914e8efb21743be515b82ee054a8acc6550ca22d5a8abc81f101d455611e8644a2a720cc40651518e821cfc39e873b17ce1a5c5f4514f84d219128a6c42b0c85452e20e8616a2930a2c11b51478e821cf42278642a28b0a4c0f95143804e003a88cc6230e7a1cec34586f70ac20da488c514182ee006408f513f8bf2121a89ec5f51ac91dae42e876aa2771d0439e8642a27321243a4513780a2040a88cd1191ac144d607e802b226701ac071512f84a2191288cc5f306920f1c0f483d9056a44bc3a587b50fd634bc2fc8d6905161d0439f873b1a8a44640f7820b0c3e104c1fb86bf22631b045994bc58d7e2f12897c7c3221a34ba896c73f0e7a0c44359512b8066003a894c251046d449e3a0873f0c2d44963e087470f6607ba891c17701214486035802b001d447e43087e8a23b21243e1511b83e61d2c3da51198516445e88681f3222b1f04889c8610f654446660828b1961443e3a0873b054a19b2886c28b0475442e6b7828b1a35442625082cf0cf5) (ReplayFast.packedGroup 6 0x179c1ec83db020624cc2ea849b093e2f0c050845109111f5e3b087d690f30a3468f47d590f21f52624c82b0f213086162867c983b344c695828b1a992ebe03b8bae976316142e64baf8062003a0c5c37f031512563a0873b093a12545e143bb8d2e0eea5d6cd23198a0f541e383231b0a0c6402e4ba98e821cfc39e86b10be219125bdc7410e7a191246cc7410e7e23625b9cb0f10412d963c6885710492d4e3ae877696a3178c2ea83db07aa0f1c8e2802b03752cf63d181a8966f20e4587c8790f452bde2fb866c8cf319e440a4ae590c2211a560c06d02b92aee2f886b0956704144994aa18d7e2f5a53bc73f0e7a1cec5f586bf17b5297e2e686cf23da209252bc3d907aa0f3c1e3802d23b528ae3a0873f0c3d1f4e36787d310da214a505c42907d126463a0873f0bf6089430c493580b2016c30f49138ec21dea3efc3bd0fbe1d6c42a86ce91ef214c36744cb8c5a443a165c7410e7e17ec10e861881430284265873d0e82192c39f82cb03b6190c2f686188143132c050873d0e82192c39d873f17622ecc59e88e10d2e0b2c134922703ca08746be8d3b0e760f641e382b51a460a2c58742cb8e7a1d04165864a91c31d0439f873d0d6617c432147f98f3a21b43c544cb8e7e1cec5d8873d17661fe434b84cb16791fe639e87410c9609bc040873b175e1cc42f385d507b20f1c32192270c4618943fc8a2b013a244c0e282d1094a19f4421875f0ef203dc05982b9091a2c3c05c8ba88ff31cec39e8bb30e6217742ea83cf078e07042c2837f0e1a21cc3af87a1031205141b6856f16f6052c5d647018eba20fa265c73d0e82192c13d83d5079e077e348831481431cf43a0864b0e7e1cec5d88bb30e62178c1ed83d5079e077c0508a2b003e050c2658991167a149c1998a7f0d221a9e012831489971cfc39d8bb1065a1cf45d986970e62178c1ed83d503be0284515814314fe149c4c841df8e7e1cec5d8873d17661cc42f185dd07b60f541e782cb0042077c59e8143032a1a5c19689911456149c53f42cb87b20f3c90b827e8127017409080cd064e1d0439f873d0e761cc42ee83db079e024c34884cb156a2ac45598a7f0d9e273c42a81950eb620f433e82cb05a2297c04e88ce8997024c348805d024203342098125064e1d0439f85e30baa0f6c1e381bb036e01cc26587010d4e44b408382ff06ce05943fc84d90a2600cc00788e118420c6460286010c2d23863a0873f07b20f3c00f827f11b3185c40cc7410e7a17b432247f98e7e1cec39885e30baa143c5ec87f78d9e105c42c870390821fe2380c4130e821cfc39e8a0b0d65132e2098ac08127017409080cd024a17541ed83c701261c0426581ba8e03104c3a0873f0e7a1cec1ea83cf156a2acc55086950226307453b861f045a0c52265c5d507b60f1c0db8107078e17541ed81b700e601741ea83cf09960c54014800f005600c460283191841132e20987410e7e185c067c5ef05f503363a0873b0baa0f6c1e384a10946125c55889331786033c0dd40938bc6177427b83270e821cec2f385d507b60f641e38701019a06ec5528ab109960b2c16782d114be295c46781030202024c00f804f001d03362f185dd09ee1d0439d85e707b60f640668aa51562132c16282d114de233c06480c7001e46140118104819b1d0439f873b082e1fe43ae88590e062f9c16282d11666033449a47038bc6177427b83c70baa0f6c0db810900e61d0439d873107aa0f3c367870317ae45442898b4900660c54014800e8e071cf439d82c505960b3c16887030d2e24dc0668b348e071cec1ea83cf0e06033447b88e113022362381c73b07aa0f3c57b8ae313022aea380c5d507b60f1c381870103751c0e3a0873b0e622ac420b867d0fee215c41e4701816612ec19381c30e821cfc39e873b0e6217541ed83c7036e051420b87f30fee1fe43b1875b0eba20643ba883d10b203e433e893317d22f9c5eb8ae5019e1b3c26487010e062f0c5ef859d0a8d2b96059832703861d0439d87310eea1f7c07c83bd12660e640668b308f7f1d843df4ac18e821cfc39e86b1141717bc30b498183b60c5212ec07b001d017612e873b0e7e2dcc3a0873d0c862b9402e474785a2129433e43bb86f21c3202ec7470e821cf412e86430c8a1cec2ee83db079e2cdc02e8a0b014a065202ec73b0e7e2dcc3a08b710e7a2dd439885e307b60f542c2837f0e1a29fc43583bb06620ccc3ac8ac1130220ec0a1867d00ba12845a84b378e761cfc5b9873d16ea178c2ee86910d2a459a53fc37f0b0a1b3c386885311ff21b443547478e821cf412e86430c8a1cec39f8b7316e22dd439885dd07b60f3c3a38ac106620b3c53f8b370d9e214c42a87590eb621ac41e867d0b8a129438688ff06fe027c9154b378e821cf412e86430e761cfc5b98ae58a3e148c5b283df16a129fe39e873b0e7e2dcc3498b748f87179c1ed83d9013e04123a3c73d0e7e1d1c3a7c68709e21ac23a3c73b0e7e2dcc105873d04ba2dd4347810b0be60bfc1a486930bf6348c6c2917b1b1207c43d987b70e8e1d3c42f884b0dca1b1c29e84f909b11e4e34785f28cf3215c43746738ec21e4a12ec67304ba17c439e86270c4629fc348873b0c4a1d0422f864b0cf22d4a339c6270ce6097639d873f16e61cf45ba869304ba1f0c3e5d12d193109760e7873b0e82)) (q (ReplayFast.packedGroup 6 0x1d044d680db01e60324013800f01ea1cfc39e86b30e821cec2f185d507aa0f1c34383230a1e101a07ac7410e7617541ed83c705ce041c02e81b702422ac2079c73d0e761d045f485dd0baa0f3c1e3806f00d601b40388c6322320db42b78c7f17261b7c5ef40db81ae032439d8741245a26b42ea83db078e02cc0dd8ab10242066402e80db228601bc0368cdb01ea335a06dc7410e7617741ed83cf05ce041c5a48191190e043c52540d781920f641e380db02ae01bc0798285057617f4316829101ae00941338259001d0a4607983d9078e0a1415d80db0e8217f439f84230c2d0a1606480db245a0a1400f80fd08460182142c0db02ae035c313885c84b317cc17781e681e7036c0ab8233195a1cec39f874117ce48b44d683330386020439e8be90e622cc43a58cc105260a441428c5901e6035c0e7826715e60df412c474b8e821cec2fe920282af32b43a0873b196203d462c815716624444242867082af32b465880f518b21cec3a083d9078e0ad424285fd0b8503d63a0873b07b20f1c059828905662cc206dccad0e821cec1ec83c701ea31640ab82b301b632c20abc0c90e761cfc3a08be7245a26b4199852703861cf45f487310bc6177403781570072007c09b800f0f221d7c42d86cf0d221a545e68307821613da0abc06f0e761d042ea83c707b603d40dd8ab118b232d465685e707b2040c0ab893305020aec05b85f722f103d66568cb5060e0a0407a80d70eee009413382ab03c6330410581ef0f6a1d2c418865881eb02cc064873b0e7e1d045f3922d135a0ccc29381c3010200e400f80fd026e24cc02f80610f1a082c209875b03de1dd43dc80f50ea6126c3f783f48eef0f1c1ec82b5050232b465a87410e7617dc8bc84610b871884335430780d632b439d8741166203cc0ab91110bee0b0e310866c81e702cc39d873f0e822f9c91689ad0666149c0e18081007203f409b89330f1a0b0c3ad877501e5055e06480d7004a099c00781e705d6091a06bcc01195a1d0439d83d907aa08c4654820f15b5032639d87410012035c02780310192032c598867102ae32b48888cb90c66092c04f843882af1cec3a080d7245a26b40278033006233ba027c73f0e82179c1ed83d902060144027861e81b70a2459840d78e761d0439f83d9078e24cc18380d7005600bc016805701b62cc48bb82ba81b71cec3a085d5078e0f6c0dd8ab1245a26b405a8cef18b1035e39d8741126648b44d6840301ae2e9402080db02ae0ee63a0873f22ed055e5fc8c0b0e821cec2f385d5091e306c2358bc281b700c46778c0081af0c1c0ab873b0e8224cc39f8be7245a26b4199852703861cf45f487310bba0f6c1ea83cf0fa602cc01880db1786126c55d8b3101ae2ac42d485c307720b2457989ef16921a5c08786cf149621440c88763028a2cf22e1c73b0e8248b44d681c301020f541e380f70eee0e6c2e14abb8e761d0491689ad038602041ea83c7058603dc3bb83990b870c8c02e40db8fa600c405983070e761d0491689ad1266055c39f8be70666149c0e180810e7a2fa439880d901b62ac4598839f05861ddc07b80f30b86127c09980a103560f7c3d18bcd0ec61a5442886ce8eef1cec39f874117ce0ccc29381c30e7a2fa439883d50eea1ddc3ad875d10aa1f8436783bd0d2e0df45a489ef15e51f4e39d8741245a26b449983070806179c3068009000617541ec83d5078e33143e9848923e211440fb82b30156099c11847d3860e1cec3a089330e7e2f9c91689ad0a4e070c040873d17d21cc45e187cb166219c405c82c318ea31a407b84690eee31b43ae8451104e02842c185cc8f971d0439d83d9078e07dc15982bb0c5a19aa201c00b0012000c3a0873b0e7e17541ed83c7006606ec55885f90806185c5eb91f302462f0c05b8c58860f1cec3a0893300160024001922d135a070c0408adb007e0b341838a2b0f961d6c3ba80fb01e6126c0598bc323e633123e5c2cd007e1cec39f874117ce0ccc29381c30f1a1ef409b87cb042a07a467747cb8016002400187410e7617541ed83c723e600cc5e18bf9037602dc55843078e761d044998adb059a48b44d6803f0e7e2f9c199852703860204015802f005a0c1c07d87750eb61e346778136860f1cec3a0873f0bce175424d8bc3091e17dc30c41578e761d04499800b0012000c91689ad02ae0c1c24f849b094602845e18ba523e61f4c56d803f17fa00b43e547d380061d0439d8009001647cc39e8be90e7e2f9c2f385d500ae33141ef860d01b611445e684870d2a19b455d8c9882af1cec3a0922d135a0b0c16682c916622b6c57981f702ae2ff401787cb99de320a183c73b0e8224cc00480030e7e2f9c91689ad0666149c040873d17d20f641ea8d3b0072010401f8ba515b63624118815701561f2c34a83df1799055e01c83d507b21cec3a0803f15b6362411881cf0e7e2f9c19985270e7a2fa4398815713de2d2434b87d3060d36263a0873b0baa0f6c1e3803103ee31540dd8b31016a2ac20abc73d0e761d045f485dd07b60f541e7837f06f20dd45258b49172606444f78157006207dc5588c55016a2cc269dc1c3027203ec3c688570ee933be3a0873b0bc617541ea83c70a260c8c203cbd7024a0172201c7410e76179c1ed83d9080e00bc2018bc302062e944998041016e2fe2662c73b0e82) (ReplayFast.packedGroup 6 0xdf621f85e70baa111c24a9227090d03ce3ce875910a61cec3a0922d135a1cfc5f38527066603ca077c1c101dd09663a0873b0bc617541ed83d5078e05140db8ab10292110c5ef41a781b61cf439d874117d20dfc2c2873f17ce1cc42f185dd0baa0f6c1ea83c70d2a147c0d38145036e2ac40a48bdf0ade15ac36c84bb0e1221bc3ad881509ca044422041a78e761cfc3a08be70e7a2fa41bf85850bc60f6c1ea84410a3e0704199811101df04e43fc818681b7036c07787410e760df45ef856300f6035c0d387410e76178c2ea83db07aa0f1c011800f005600bc0dd850d15622f5c0918440834f159c8cb40db81de1d0439d837d17be159c8cb80da81eb18942f940db8e821cec06d80f51799036e39d873f0e822f9c1ec83c7079e0f548ed89ad0666149c39e8be90e621a5406d81a681eb1cec3a083d9078e0f3c1ea80d723b626b42f383db0192041449980ef06fa2f7c2b1807b0bc6175412c800f0806143407a8bd702462ac212cc73b0e820f641e383cf07aa476c4d685e707b60324082893307c62e940208bf5010a0964050437d8a7a03bc1bcc07b03bf18948fc40f58baa0f1c1ed81bb0e821cec5a880330062077a077c0d701921d0439e873b0baa0f6c1e381b7156203bc5ef81490b4230c491689ad0242017407a810f16920de467b862f05ca1be21bcc73d0e761d045f486df05ca2e4a07ac73b0e7e1d045f383330a4e1cf45f4837f0b0a070406487310bce0f6c1ec81870f3a1d643c588230272173401c80f1156503be39d87410bc60f6c1ea84410e761d04077837d179a044464340ef8e761d041e385d507b606dc55883cf028e2e4c07a874b179a48b44d6811107c21b641b6807d01de0de23a5c73b0e820f6c2f183d508870df4220c13f13590de61bc800e86fb1cec3a083c70baa035c1ed81b71562178c1be40f58e761d041e385d501ae0f6c0db8ab1028e03d45c943e18e7a1cec3a08be906fe161439f8be70e621a5428f870910de0eee3ad881509d103be39d8741078e175406b83db036e2ac40cd83bb179a008c07743bb8e761d041e385d507b606dc55885e307aa04fc4d6837d82462f5c0acc4c90a1d03be39d873f0e822f9c1ed83d50bc604fc4d683330bce0f64064810512661cf45f4837f03821cc40d381590eb230ac5fe87dd01de0ef212cc7410e76008c1f083e5174a2f340ac825881eb1d0439d85e307b60f54178805d027e03d21bcc73b0e820f1c2ea83db036e2ac406b819901920de4613817718a90de63a0873b07b20f541e783c7005600cc01891db03bf33bc4d640f5824226b206bc73d0e761d045f4837f0b0a1cfc5f3873107aa0f3c06b875910d603d41dd870d03be2d220adc02b06f103d606b87590ffe1cf439d874117d216142f385d501ea056c1be80a10c86489c312841f090e125422044078216003a1bec7410e761cf45f4873f17ce0dfc06b875910d61614398870d0d2a2f341ef815a86f301d4007415b81ea08b451541578e821cec075808315e600840ed922d00d103d606b87590f3a1cf439d874117d216140e080c90e7e2f9c2f383db07b2041449983790d2e2d2407a818b01062bcc0ed8a2b0e761d0406b8759034e055c5e640f58e821cec0d38bcd0bce0f641ed80c9020a24cc3ff873d17d2161407a815a86f31d0439d80d70eb221ac39e8be906fe1614398870c82b71cec3a083db07aa178c0a189ad021e2d242f383d9019204144998ba51456056c0ed808315e5096639d87410bce0f641ed80c9020a24cc2f183d502862ff402089ac834f1cec3a0886b0e7a2fa41bf85850e7e2f9c39886950e1905663a0873b0bc60f6c1ea811102b1056e39d87410bce0f641ed80c9020a24cc2f183d517ea01040acc1431359055e39d87410bce0f641ed80c9020a24cc06b87590ffe1cf45f4858501eb0f7c0508085093e110a06bc73d0e761d045f4837f0382032439f8be70bce0f6c1ec878b10a6035c5a4922d135a149c1998137026a00e40888105179a24cc01f804115b62e9407a81cf03b62bcc04182c907be028424f87ce81eb1cc41ea83cf062a1a4436740d78f161cec3a0873f17ce035c91689ac81e71cc436740d7865a0704293810f0269032639e873b0e822fa439f8be7010248b44d681c30a4e0ccc06b8b4901ea055c07a80270e761d040798ab1019248b44d681c30bba0f6c1e78191028a01b40ac8259001e2e4c434815b072a1d8c5ef87a30b42069a12cc73d0e761d045f4873f17ce035c5a4869706f2009c064873100da05640078b9302b62f7c2bc86df0e1103d63a0873b245a26b40798ab102462f5c06b8b49004e03242f185dd0baa0f6c1e7850f0216003c035806d04b2043c643819918a9035e06b83d5079e0b2c18a80d70bf61cec39f874117ce48b44d683330a4e1cf439886910d121b3c35889910c2e214c3ac87ff083a0bbc1ef840705ce03d41be805c880f1cf439d874117d202842c180c901024614662844686fb1cec39f874117ce178c2ea8cc90a1e2a82177c73f0e7a1d3a148c8570f1903ce07980c922860a162ea83db078e041c0db415794961614087818b0ff204d2079c3db00d62b0206dc75911ed035e39d8741245a26b406b80db01e60324013800f0e7a2fa439f8be70bba0f6c1e780f516921a5c0ab8c99021e041c12cc1911495055e91680d70e76))) (q (q (ReplayFast.packedGroup 6 0x1cec1ed85d5078e013c0dd8ab4809f1cf439d804f0102179c1ec83db00a6040c49b873f17d601442f185d507aa050c4d88027092a2e9c28f803f15ba0ffc62a8c8f016a02dc1988b35178e325c244866522b9147e029873b0e7a179c1ec83db020624dc02785e300a21cfc5f5808107aa050c4d88495174e009c3a08bf918162ff405a80b706620ffc59a8bc7183619a430c44958a4e129416881c5008203ec20b84478ef61f9c3fe404f809e009c0c8c3db0bba0f3c0c8806d088d0ffe24e873d0e760f541e78a4f0222043c5e78b4b07be0c540ed80b08773127439e873b07b617741ea83cf032a0c54527810f1695014e214805286631cf439d85e70baa1934235848f178d07f68bb80578bce17541ec83c700ad01565a5869d179d014e39d873d245a26c45d380390e821cfc30f822d00a61cf439d873f17d60ccc24e80510e620f541e783151696015424a40538e761cf491689b10baa0f1c1ed81bb156a014c65440558e7a1cec2ea83c707b606ec55a83031906014e39e873b0bc61754384404f8e7a1cec2ea83c707b607f40dd8ab5037e00b4017803900a21cfc02a8ba709421d0439885e707b2013c30f893700a60b444d883310cf6193402bc48f0576015a198c73d0e761cfc5f583330a46014425087310bc6175441f8843108220ac42c878f0ff61b3409b84150a0a1be20fec73d0e7601545d383db0bce178c2ea83d907aa0f1c081893703fa00d40a081bb13622ad40208bf9016a0ee415d8b3483fb1cec39e85e707b20f6c081893700aa1d0439f85d5078e187c1dc848f00ae07dc15d40578e7a1cec5e38051166a194c3ac40558e821cf439d85e70baa147c49b81fd08c20ffc244874f00aa17dc3ad91f080ab07f43a7864d07fe014439d873d0a3e24dc25282d1038a1cfc5f5873107b6178c2ea83c70072015c02a81bb15ba26c455a83310a4e19ec41f88410f1e1c2409b475b8502147c3a0873f07b20f541e3861903ee08c4159875b0eba1d7c8bc8c0501da30da3afcc0b01da30f23aec0030012099c22880aa8eb731a48bc8c628eb31cf439d8bc70e822cd433880b918e907f639e873b178e1d640fe851f126e1d041ed85e30baa0f541e38141037626c455a80b717f231d401f867115ba18343e5475983fa014424c873b0e7a147c49b82d1038a1cc41ed85d5078e00e40dd8ab5016e19ec07c88430ea720ac3bc451f87b6179c1ec913683fb1cf439d80510bc617541ec83c70c9a194c59a82bb14ae07f401a89b10a3e2dd23a7c5e70baa0ffc24740f785a2129407b474b87be1ae2365c3db0bce0f64082802b0201127624e84290d951c2609186f98a262f6a365c73d0e761b2c91689b08d97127439f873d0e762e9c01c869117d60144398833309291276365841d0d961cf439d873f17d61a441ed83d50bc6050c4d883330e62149c367885510ae20f402887410baa0f1c177850d0d121ac41ef8bb3093a09645ba83230bf618640fa8c2116691b2e39e873f07aa1d0430f86170bde17ec35989ef11b1147e28982588a0713f42858bda892b128429187f6888f041c007418b8b0a062c201870c8887008c20f83e884b31cf439d8a7704b22f6a220c4db0d61061e2c2837f0e1a061c201c87310561e821f0c5f908210df620f806484b3049466440db81b6291c50c814d139d036e06d8a8d02922e3a11ac5f90be5069e0a68cf682af1d843d640f3866203be8d0867c81b7052c0a38aac81af17e420e840c819b18948a340c78e76031c4fc40c986a208e2063c73d0e762cd45968d05161503160a58cf681430d445854093883a0faa028c7410e7617741ed83cf019201440ca8a4a80a3032439d87410bce0f6c1ec83d5079e0f1c06b8051020a476c49989ad012602840428bf5026630aa049c73b0e7e1d045f383d9078e0f3c1ea805123b626b42f383db01920414499873d17d2024c06286950d2e2f345a483df174a28ac0208bf50106260457940c58e761cfc3a08be707b20f1c1e783d500a2476c4d683330a4e1cf45f4873114fd024e2f380c90e761cfc3a08be707b20f1c1e783d501ae01448ed89ad0666149c1ed810512661cf45f4837f0b0a070439885e30baa1a44177870d10d61d6441188530d96143c5eb85010a06311460b80f10b99014639e873b0e822fa439f8be70e6248b44d68527066601443488a7e80a3070439e873b0e822fa42c2837f0072069c5e68259018a062406d80c90bce178c2ee83db07b213dc011810b012602841f4808512660404028800f00e6338a049c73d0e761d045f4858506fe00e40d38bcd04b248b44d6873f17ce149c19980ef0bc6177427b810f16920f541e7810b00460c540e080c50312035c06485e707b60f641ef8ba502ae024c49982e502022e4c015800f00ca01cc03a80c703b6336c598823515e5031639d87410072069c5e6922d135a1cf45f4858506fe096439f8be70a4e0ccc077810f1692035c39885e30bba1e743d087590ebe1fd443980f30d2213dc06280a107be2e94049870b05ca2e4c36f8bdf09922f5c09180cd082d031639e873b0e822fa42c28039034e2f3491689ad0e7e2f9c29385e30bba03cc34884f70216008c3cf875d10021e743ac882301b6070406487310bce17541ed83d9087e0fa420f837d010a24cc913810100a2121c0078bc3092a03142e685a91561) (ReplayFast.packedGroup 6 0x1ecc8cb87f783e61fd618b82fe81ab0f3c1e3836d0bde1cec2f185d50862307406a8d1f19ae1c6c1a887a308562e3c2a28d1b02161fbe28984d881ab10c423083cf078e0db42f783d5051633ac8ca8d6f02160352050c71b01411f761ea83c71b1a1ddc2fc83230fa717bc2f185d505fe1be4085850c8f9f01442f785ed07aa0f1c21e919701a91f2e49a81048f770fe43d6c0010fd221843a247a38bda44ea3cec86124151e3669785fb0bee358468b828b07b20f1c15a8d690bf2178c2ea83d5078e144c19186f88eef36041458d268eeb1c6c32e46f98e7e1cec37c4763977a19445dc46f98df21d8c35e86bb15f51d8e39d873f0df2017435f8b288ec3218441744319afe0a2c692442da2fa07ca121cd8505de35e211fcbd10dba2f4a0b1c5ef02c30f541e380d586460bfa069c6e10dbe013a063c5dd0baa15bc1e783c706da17dc6b68d6107b20f1c2fd82b51ad21c6c06a4069804e0fa2028c5ef0bda1d0439e873b00a21bd421880510ec6090a028c23f0eea01a4028807b1ac2034c1468d6d01661e341ec83db0bce01b408083c705721cec2ea80c71ad21c6c58d88f101aa02dc0b08a6e81ab1cec0278b2d0dbe2c2a063c07b1ada02cc1ec83db0bce01b408087410e7a17742ea81670ad2058c1778d65018e031458c86dd1605031e39f873b009e1a4c59940518bda1d0439e80510c89031632788eb016e29a204acae10c9e2b7a028c0d3016608fc2f687410e7a0144216878c80a31d841e7823f078e0db41ed80d3016605741ec806905721dd439e85dd00a201c40c98095018e069c062877716322c5406a8b02834f1cf46c087790f5903160638741018a193c5954095847e01a406981a70ee901461e7823f078e0db41ec80d3016601a415c87751ac201fc04a80508ec317b43a0873d0bba17542b784318862190a034c0d3016608fc2f687410e7a1d842168068834f0a3414485fb1a3d035636e81a681a7034c3ce807300ee1e8c68b911901a91e8e2f385d50bfe1dee300848681ab1e7403b806b0bba08fc1e7807301a6338c1ed819301aa1cec2ea83c706da15bc6b680db0bee1dec6b0479d81a617b43a0873d18da10b621686428f1b179c2ea87610919034e3ce807700e61e8c0698243a232090a069c0771ac201cc67185dd079e0f6c0358193047e1dd439d85d5078e0db42b78d6d00a2034c3c6405199c635b41a885dd0baa15bc3bd80508f5b2c1436d8b0880a31cec02880c70ca62dfa3d1cce3047e1dd400685ef0e821cec1e783c70bfe19c468b828122320db46b6835104761f043d0c86105fe1ecc18b81f28f3b08fc2f6806918ea31b403d8c5d07b605742ee83cf00e2064c11f85ef0bda1d0439e873b078e190c21886f518fe0db406d871b18f91e462fd82b4818b03143c7c6550ca60142062c741018e193c58389f50dc203123bccceb06a23602121c5fb1a2d08fe39d85ef0bda1cf412186f7047e2062121c5f700fa177403c85d50ade0f6c03a815d079e01bc0c983d90bce040439d848d19c635b46368d610ef2090c3c6c0db0ef71c6c6b447798e821cec3bc877b1a2e0a4c47588e50c9e23c23bdc73b0c0235146b4846b0e36246a3bcc7410e761de405b80b914d2193c53747798eee02d44f8814916291dde3a0873b15362a5c3288a628eeb17b43a0873d0c86113c69747638bde17b439e873b0dee059c37a47618bda179c2ea80690bfa12223afc1990ebb030c3adc00122721dc2034c7410e760f641e386710cd617fc159406780d2000c03347598382044419781388e9f1ce45ae470b85ba0402384c5b10e5d1be657f913116491b3625392048a3f12bc2c485ea893b1ce433d44958d5e164438b4195839206521ffc3dd061209fa1f1c37f0e150ee62df83b70e5d0cc60118a0a860f14ac2da84a90bd509662e68b730355050e0e08735176105060009187029d020619985270b9a2d9409a405580e210da027c04f01661cf439d80510e821cfc39883db0bce178c2ee83d907aa0f3c0a0808100d601cc03a8193149e070412c8105126e0b442528747108620ac3bc80f901ee02145d98055028626c40208111174e0f7c5e742598852187c30b822d0bda457a02ac04f028202040358c2b093a326439e873b0bba01cc1e783db0326293c03a873f17d6179c2f183d907aa04140a18bfd126e26c401f8041010a020c56e8ba717662bd41ef91dd00a9050624e873d0e761cfc5f583db0bce178c2ee83d907aa0f3c01180270052065408283150286293c49b8b4b1362043c64c8bfd0d3a01045e783e3174d0206040800f07aa013c01883c7064605020fec7bb03e1050639d873d07b60f5402785e3005605044d8805316ea09640c8c5e30baa144a040c191093a1cf439d873f17d60f6c2f183d5010232642148143136207f45e7869d16960b9c1428b751906048455a419180161cf439d83db0bc617741ea83cf010210a40a189b103fa2f3c0888a4f032206520fec49d0bc617741834081893a178c2ee830707d5015e151824e809f013c20e805680a710740294057809e014e3a0873f0bf2185a027c73d0e760f6c2f385e30bba0f641ea83cf00a6040c49b804f028606544d88a4f010204441dc8bcf03fa0f7c165922700ad07f639d873d0bce0f641ed8053020624dc3a0873f059607f2040cc2b17fa03b462a404f8e7a)) (q (ReplayFast.packedGroup 6 0x1442f785ed0e821cfc39e873b16262c8c5948b27164a193c68f8d6f03e61ee46b0881f087a203c29e84bf09b61a5442ac6b11af921464288289052634da428c8791a1d211e68984fd1a3520f669984fd1a5520c61fc880da23e1f023fcc5ed0e821cf41ec83cf229e09fa3f4c46b1a891f4e18c8cbd232a32923e5cd13063232d23e1c8fb016a29ea11fc04f01660f641e3823f0f2b17dc15d478d9a4e0c64666423f87aa0f1c191823e8d97353427e8d6e847f17542ee8051235e17b412783670ada178c285804f0df208fc32682931a261f0c693423f8baa177402891af0bda093c1b3856d009e02cc2f385f7091e1c8c6b0404f8bf617e402741639aba151467140a1821215a2027c0a1009e058639d85ef0bda1cf4079c3690ded013e050804f1019034e1fc865b03261faa04ec73d0e7608fc0698b870db62e12027c73b0bc617540b0850b013a041c8cb85f7009e35346ac80f31aa9013e02782810bee0f541e3809d06460a148cb81070bc617540b0850b00a217bc39f873d0f2a1e340b1872308c21b2c6798d790ff2151435982eb047d1b2e36586bf907a0fe20c9c8491061058e6b4809d0bee17540b0878d0f2a465c2f1850b0e76058c11f8d6101a61c6c5c34163809e17b43a0873d22a9013e2fb83d5078e02741918285232e041c00585e30baa058428580510bde17b439f873d0e76179c125824f01d2037c17584870d6610ec3fc809f009e35346ac80f39a92337c65a871b0a8a14045e9404f8bc617742f7873d0e7e1acc27b85d50a161cec3ca81930f1a1c6c0278bad17921a7c5a3409d813a17b43a0873d22aa058a04ec5e30baa058428580510bde17b439f873d0e76177412783670ada17dc04e8d4d1ab235546a48cdf0e3615140278bd317c61afc02e82e50d661a4c6a8409d82c201442f6824f06ce17dc12580f301391f0e39d88511a3d1b2e6b7919519d503ce2f69146813b178c2ea850b00a217bc1ed85e707aa0f1c2438d690f8600ac19181b70f1a0bec37c80e513de1b2c04e80f30f96347c3c787628f9707ac18c8acd0f1e33023e1c0510e821cfc1ed85e707b2003c8c287cb01c51e562f691471ad9064668d919519ad05862f687410e7a06448aa816083270f541e383230bba0f3c1ed81931a3e35fc6758cc10fa6325c623831902ee28120b0c5ef021605820c8c5ef0216064426c884700a217b41ea83c7049e0d9c3e18795064632d46a68d591aaa344c18c871b00b91f0e028800f0f86485a3cac5ef0216064426c85dd0baa01442f6824f06ce15bc1a4824b108e14f426a87410e7e0f541e783c700560c8c17d89ef0c3e104c1ef82ef08720c54230826707ea1fa4430879510be2154433886b10e71c6c372486b99e631348ad8c9c90cf33ac64b915b188d215667b8ca122b63142423c0510bda1d0439d85dd0baa0aac338824f09020d9c2b743e587ca135a3e1c5dd0baa15bc21580510bda092c02885ed0e821cfc21c80e3126a1f0a406cc6918fe1cec2f385d507b20f1c63e8847101a31c427e85f7057631d4247871b0ec61e3c594423f8e7a1cec11f8b82901b31fc42380a100a217bc2f685dd0baa0f641e3810b09b217dc15d824f06ce2032423cc7d014201442f685e70bc617541ec83c70a1617dc15d8c75091e093c38d8349108e10f46364847809e13e42f7873f0e7a14f426486e50d62217c63c8861108e1a4c36148519a36335c38d84fd0a8a2f4a41ec7eb0e362124418865c905f113c21c481988c21eea406d1470add1f763a887b88fa735fc2828cc081e701743a0873f0e7a1cc45b68b5515f62dac5b48a7b140a2afc24c83a1058a06fc1bf80f28f8b1e343ee8d548f1b1f4c3c647638e821cec3b18b12814302843e285fb0e7617bc2f6873d07b20f1c1ea83cf1a1a446437a85671a5d200612a82388f8b17ec3e247fd8d7a2eea3fcc5e30bba13dc1ed83d5027e17542858d551af232746648d8509c213fc54e8b5f0242265a3eecd490a0232d23e9c4fd0a0a32f23e7c001047644743a447c989fe1eea3e2c0a10bf217b439d85ef0e7a1bdc37a853d0bee1f241a4836b223234946898d170ac2346c27e84c7101a20cc3e2823b0f1e45c23e4cd1f0f470dac88c40a18bee02842fd8d371a8234fc38d83d907aa0f3c1e38d0d0646017418c8cb0814317ec050478d9af213fc6644777a3260fe2220c6e5233e131a050c5f9078e0f5419180a08863142c27e8b2881430f641e385f7056a0284083878d0bde1d0439e873b0bc6175417f87770a261f2421886f91aaa33242208d7909fe2ca45918b270c9e1b6c8b744418bde158c26c44318baa178c28985ef0e7e1cf439d8431183a1e3c145871b195a013c3d1850507f22ef45ec87e90856218426c880922161a4c691844109851f262ea85e30a2605143a0873d0e622fbc6a68d1f1afe330437c850506320a1c02e8b6916da1c7436d8b670ac605946b78a7b098e06a440487ab10c220ac3f487b310860fdc88481f08eef178c2ea87771b1a144c37c41a78a0a1eea050c5fb014103563e486e50fb6219a050c3d9078e17dc15a83cf06da1e3439d87dd0bf21f3c06a81a71a3e335c0508d24834f11842f687410e7a1cec3fc87d3062e1ff4585871b229a069a3fec7790e36197488d88308ff317bc39e873b19e60d4411d8b0b16121f0436d8861160a) (q (ReplayFast.packedGroup 6 0x3de0e280f68e8f1ce43a3474d867a27ba398c025233504160e6810481ff073407f4103839a040a080c1cd0201063e0e4818e8377071c0dd41b7838e06da09ec1cb027904fe0e5813e8e5f1cec39746d78e7e1b5a0dac1c7036906e60e381b88e5b1cec396472b8e761caa394c73b0e511c9e39d87268e2f1cf438b44cb80de132a391c38f23d51b2e03e87228a470174695449190ae1ef2245c3bd0b9a47bc3f243db877a1f9c3f242bd8066104215bc0fd01c10a3e149828d20e1058e24885d3091503ce15b83c305790176313852300ba18c4079414388260fda02ec1430bce175402e828f00fa18cc3b8804f07b6179c1ec86ca80bb050c0b18d591a9a355438d8d5507aa0f1c19187cb00b9058e2f185d50a161d34319873102c635b23b8c48f105d1d8e25285cd104e210441f8746851f050c6b0828f1ad91b2e1518031065a015c125820505e21b2c112800f01be0264082474da28e1d32365c3db0baa0f1c365474d8e6235b42ea85e30a16058e0b18d6909fa3572398c1431ac11b2e1b381b68d7b01d4151803101d1015e03a80568d7718c433dc68b0be5148e02787928997189c137824c86530ca463644bf88d645ba232c74d00010cb6151803104110a3e2f185d50a161f140b1c5dd0baa1b642b4873b013a0d9c6b481630e362f4a141c2a3006217cc179820884870044007423f80ea03a211ec0ed0181050e0a185e70e76013c3a0862d0cd6175433682ab091201f423084cb0e7e08fc6318d13048604242b1861708260fd43f588490ee22dec140823d02e6065c06142438e76013c3a0862d0cd619b415584cb047e1b2c2f185d50a16050c07983671a4e02743669216847f013c39d87410c5a19b4335828108c217cc8bc86891aa221742fa8cfa83b7013c8bc41918a8a13120a1c04f0c5a1e4c0a14161903e1dca0aec50507f1050e39d804f0e8218b4335866d055603cc1ed815d0502118426581610bc6175428585dd0ada1f140a18d791b1a332467981990ec505866348c5d18e231fc8ca8c7c81e71cf439d868d01e5050e3e283d5078e0c8c2f185d50a1a05840a181911a4d058666f8cb50f96066453d4143885a1f4c3c640c78a8a131a028ca7b016e23ea027c5fb0bf2013c2fb81430baa179c059848f047e01442f687b30e7a17b43a08645047e042c2f783cf02860f1c2fb816106da0bf406387a303b61fe20b0c23f0bda45ec4078d16828717dc2ea85e7009e02cc24783c707b20aec02885ed07b60f3c125824f06ce05740b08243065210e48c891eb0286217c2358d5482871cfc02780b3078e0f6415d8283018e17b42ea85e7091e0144194843d047e17bc3a0873d0e7618340a180b711e223bc06286bb11d21324349885482871cfc14187410e7a1cec39888b914de29a45368a61136e129416885a7018a148c0a1867b0e02209a141ca6b016e23b2121c161009e02cc2fb83c707b20aec2ea85e7091e08fc25d873f0e7a2c5c58c82830d26090a141c161009e02cc2fb83c707b20aec3bc416187b6013c05980510bda17dc1e383d90576093c1b3815d049617542f3848f0e821cfc39e873b079e058419484bf017202ec3c78439051e0a0c5f78d4d232247ac23288cd113a232446788cb06fe217c35e88bd05ca468c19688ba82c3013c2fb81611a4a0a4c6bf4161878e0f541918051009e02cc2fb83c707b20aec2f6824b0baa179c24781610bba093c1b387ef0ade10e48c883db02ba178c28987950e7e1cec3e187fd17791fbe11f810b0bde178c2ea87ee8f2b1cfc39d8795178a01723cac6bb0d822d62063c5fb0bf21e5411f804f016601442f685e70baa17dc24780c70f67212c3d1c04f01660f641e382b310a20ca46b487798baa179c02780b3091e0f541e38323108d031e02787950bee21442ea85e70166123c11f810b07b20f1c15985ef0e7a1cec1e780c7101e0db417f83170ef22c6c58c8b030f461b746c64779809e214425f81f30f6621843e087791ab211ac6c0477990ce0f3c1e3836d107a1de41a8846b19bd219e695846b1a6d20f642883d9078e02cc15987410e762c1c585864f047634da3d1c73d0e762c6c58c8b030f461b74693842d1ab1031e11f85ed018e45ec68b40c7809e17dc3ca8851018d1e562fd87948e931d240004795809e02cc1ec83c70f2a20f242fc5f71afd212e2b1843c908f2be439f873b16361af458b483d80a217b412783670e7e1d0430f85f90baa17dc2f18513009e02cc11f810b02c217542f3848f00a217bc2f685dd09b213542b783df0871203e11f85ef0bda1cf439d85610de91fa6419884a847f17e411f47a38e7e1cec58d86bb162d1d8e2a28aa2847f17ec11f46f9817202ec46246cb908e349225fcd1308d6347a194c7e91ac108fe02780b30bde17b439e873b0bce178c2ea83d9078e142c11f8d551a4a35e425f82b30bee123c6bf846b0ec613ec19487a30ded0ca639e804f1a7e0a2458c873f162e1cec58d8731079e0f1c6c686dd0db62c0c8c78b1506da057c3e089f110c21ecc8a28693065229fa25fc23f009e02cc02885ed0bce17742ea83d9078e05842fb848f0576093c1b3856d0e4635a211fc5e30baa142c02780b30bda1d0439e83d9078e08fc15985f710a21be418b84bf0d9620f442391450f6621843e0912f046d12fe37c83170baa179c02780b3091e) (ReplayFast.packedGroup 6 0x4844a347c59376048c49e479f936a29740a58a588e9b03f4030474b831203dc5a9879e8e8300a40f1473f86a208ea0fec505063207f239eca53159a02dc46a473b88260fd22f1cb8d028e29122eec079241d175603780aa8a4700d410343d9832e0a0407443d58e3611021e7c02d001d0f1e03d856308750ca646780c285df1b6c54642cb80fa09320fbc09b0209076e03e824e819b00d4207409d84ce00940f1404f8042013a02ec0330819014e0ab85cc809f086c0f1404b80960a0402787410e7e1cf41ec83cf078e014c30b805d08520274322864304a2117c13f82cb056a1cec23080cd0a46302c59e8c3c819b0f641ea83cf078e076c6868c37167a301204ec09d019a014c02e804b07b20f1c31082b505960ca204ec05300ba1d04027873f0c2e10a430c80cd00961cf42f185dd0baa0f641e382ef16fe1d2c3a691dd03ee117c91386430a160ae4311918505d615a43e2809d1ad91cee02787410e76170a470c6210be51d2e39f873d0e9623825bfc7410e7a192c1ef8ba896f7066406140d581aa08ea5b9c29303dd2db6017840e95db189c2f9480d8c4e09bc037824a8f1f042c26c476991fe1e32025c0530095179e1b3824e865344f467f42c38fba07c2025c2c3019a012c6b042858fe20256009874480971cfc3a0804f0c32082c30b84130bce0b0c2ea80cd090e01741ec83cf1a8a34bc5768cff012a09fc142878f051a0a2c6368d17226a00c48998c1301d6005c02583f50ed21fc2142c3cf00ba033457683d9012a09fc1288d2f1a8a1cfc3a0804f0c2e104c2f382c30baa121c5b68d17050a0ca41fa880d046d0a16018806b230a0a140744b6d8e7e1d04027861907b20f540f481db046244d41944095819a2bb467f805d1a5e1d042f382c30baa121c39e864b012a095422f8c40812b1d0439d809495db0174697873f0e82013c30c820b0e7a0b2c1168d1718260a2c0f787b90f6a4474894864b08be3104575c0130ea12b8e10d8b648ca3188c90640958ca2025457146518f1e1d0439d8aeb0ca22bb25b5c62516d301c422a843896cb00b410242c3809e1d0439d82c296bb189421c4b598b0e15ba5aac077001d2d4601483e8969700d41044b498a6214a420447ad8f5a0fd25a3c2fd05f60d2418b9116967b004c57a4b3381d20384598c2d702092cae280882e9653460411c4b2582ee0244591c76d0e912c6e05c80f8962f18a48b9484184a2210240dc81b04710546232879902a12c560db80e8960f0e2416983dc960717f42064aff988a310c1ee4afb99ce33941ee4af5a30208da550c50515412bce19f8ae18a6a04fa56fc7e90f6d2b7618881e4956717ec5594adba3da1b3a0d6c1ad06452b062808319025d2aee27e83f6956708741024ab18a022a8618c882e952f136c2624a7f86220bea53bc4b30e1529ae20984f9081d29a6278855694c3042c17f4a57a30620da515c5f9081921f6214887c816302c400280ac8e131bec37b83b10e11286619d86d69417042c17e49f989ae134400384f90287050c1f549ef850207ca4e7c41d07d126b627883ec932f0d1436b422f845e1b5a381c4170e061e8a4c8c41307d1155e49a84d68a9b15342ab85ea930313c44aac4d5126b001c1f649338d16136248dc223040923ee00a846491ef104c1f348ed89b62332475c5fb053e23a610f8204831b05ac0e4818d0bd5236627084c2919f05843e348cda446130a465c03510f12326011841f07d522f620c840c917710741f348b9851a08da43ec02307d521e62fc916490db005c3a8486b863207ca3d5c7ab0779219e230819701d11f9e3f487e690c30a240f9485f8c36185c1a2885d8a5a1b5a42bc4c310ab104c26d83ea8feb0d243fa485186920be2425c0190ea1212634691ca908f0a2411b4815902a1c82420c20b03c520fe1f483ed0826136c41ec3f7106745ac261482f82660054416c12d0f0a11921b2c0150e890d761ae836507b9166637385f2872716641c9819488bb11741f6482b875e06ea413c0150ea1209627e85011f4d208e14082369043082c032408f81da004c3a4876d011d207e0369142903709440f34815905221f2407c3110ffd201601483ec8fff1a341b587fd820e0bf23fdc02903cd1e763ce81be8ff3107c01780608d871c6436147ef893a1c043d147e78d8e131c38c853d0df90ffe1c483fe818b19540624081838602020c5c1c103151f9639a8a7e8653193419443b98e760ee20c3c1c1030d1f8e4aa92008fc301ec42547598a421d621bec02306f90f8e39a83e28fb70cf48e946cf8e6e1b3a0c4c1c103111c7e399871e8e431ccc39047078e6a1c1a07dc1c501f519f639c867c8273070c09c4135838604d209bc1c3026d1c3639a870c8e0b1cd438247d390561fea3d5c82b0f551d163ed87448f131f6c3c447698fb61da23cdc81f0f351e1e40f87868ecf207c3b347d1908220123e6c8410fa11f2e42087cc8f87215c40a47bd90da206a3d9c86d0ffd1e6641987988f0320cc3c0476d90921db23b2c8610ec9173641685cc8f47209c2e64795904a17323c6c8230b991d5641085cc877b1f8c1de47438fc20ef2000c74300011d163aa8000837f1d1400041a9837e06a207cc1c501f106ae0df81aa8ef312843a746cd8b5e1b32384c73b0e11125639e84948e1707343854773804e473a3b8c02907d5))))) (q (q (q (ReplayFast.packedGroup 6 0x2040cfc1a3034206741de875318922aa2040c37f0b0a129416885270666122c2e6819f0336244c07b817701012a2e0e38a8503920e8c1cd80db169a17942eb83c522622862544c6910d9d28560e381c91512052450a4957838e0724545493f838e07240e5893f0292255a554c0f702ee04d2521ca43028e2aa28aac1470b0a2aaa4aec1c70392072c4ae814712911eae09083270f5606aa8a8c1c703921b8436e85e2959b071c0e486db15172b34545514f88a2009c5b4843b0ce22d041f4514d89fa23628a3ccef0bd5450e58484c4a27b16349084d0f9a1e3cd25d9c58d17650d5e083835705f944ee1aa82fd001a093289cc1c1038a022a89bc535238944d61518204a2670a3432d51318e562eb4397512f8b7206da62ac63318a902960528596a25b0b7408244f589e613d42f551298c5a0aac1275127881e12a4208512187220b4c13f4329865208ea88dc0c70a8a479a88cc43b094e10f288bc6230d0a1c3c37d51118e2e0e1c1868a0aa21f0f2c1e1816506d92db620f8b6ca21716fc395510982121f842b185f109b13636153829907b91176013845c9b131ac41a086b69b0b041c17e833505fd3606228843698630e940f38c3103c92f36253868b16fe1a2c4998bcd09ad35fe27583ea9afb18ac21e4d79803e44826b7c5ed18aa19a40ed4d6d957a16bc21d4d69806603826b2c027235535862fc841d0c35357608392209ab3001c0544d55856a037a6a8c21d040d353628083d49a9307340e383d7078a039407080310569351627e84ff198d35060e681c7231934fe0e681c7055612040724d3b839a071c69bc03308f60382605c107181534ce5ff820f194d34be2d583a3035134ae34482fa9a4f11840704d258672081a691c33d066a081a073c02504f6079a072c0e50012039a68fc35707b9346e0b48d178b1a0652211c423005e1032689c05f00ca12dc3854d0f9d6e06647a24d05918a04844494cff9a2a0c6465b4cfb866a07923cac06500be14ac25b85ea8a2b0b44252849c8a2314542e885108afb127c2be879499ef042c3478cf703660bfa67bc68f02160ebc61081b90b661362034c45100d133ce2f885ed0412081c17d82ff074e0b5419e830f07b933be2988529081d33ae2e785db091909de13c827307b909c6138827707b92ea61c684948ce301dc23d84388cdf104433786710c522ea2673c5fb0c35338e31584810871337e27f84c299b712dc0814cd78b5e123a666c21b004200b42fd8ab303ca013c664c207075a0cd40254cc58fd60fd2660c3b70b7e06e20eec00303ba081265ac24b000a078a631c5fb043a0d0419d8c6303c9099e1338cb4997b00841168cb984d2078a65ac24b049a2e4c04e4cb18a6e14cc3b84cad8c660eb41d281da96bb16ec5ae4ca98b760eac3954ca5860e16d43b885290bd5328601483ed08762d4429885af0b0e12a42f54c878c663154365840d0822147e2d6851e98fb09a4324409d804a099c04e8c7d190e079a64ec0790499323e126824b03c6079c63f8381191d321e1c08c86993318b41254c978c660b2c1258c8f874e321e16a83dc8b2f165c0ca4c838b26065263fc1e7067a078a114c0210452079263ec267004a027419e81e697cf00d45f34c798042086c6364c75806217fc158820898e3163c2f54c6d83c60e240f24c69843a17ec0f18c638006081a62ec03508213166313826507960efc124824d000a01d40f1821d0575315603e843898a3129c2464221805a08841004b4b8c022d2a026c133009930f603a82a3006218b42ff8c3d00ad31362b089328707093c1c1824a96cb08945b24c478dde2ea228fc52b0a3d30de3008035040a30dc12740ad84de132c056838502be4842622c44d083617aa620c07d0c66180401a81db187b081461bc24b074a30c619b82da9857093c16d824a98430ebc2dc81ba983b18b415285ff18423074613c3a90375307631682a50bfe30845ec824f075e3072610c5bd0b7e19d260ec07903710b2e31982ca85b70b6c1c183dc983708742fd861c97fb00c45fe4c17994e2ffc602c1cd039600b46024c13990205dc6514c0580423012605c1c703920d9c0b44c058436017a600c1cd038e2ff615180de97f313fc8b74bf5839a071c0e58993112602dc4ad4bef8d1e13522cac6450c8e0e342ca871697cf18042064bdb8ba6176c53092290ad52f6615285ff049e00241044bd78b7206d25e8c12f07f22f3e3c487f0979b14a45e4c5b50bd52f1e2b0843a978b1a3417e4bc3875216cc0b281b697770c4417c4bb98d1a0bea5d9c38f24212ec603b862f087505662948158975b18a42fb920c975316dc5ae4ba781ce038c2dc83af00e606da5aec3b10e552af62278b5c8a7714ec1a391c485c70b8c08249d38a7604fa4b0c961157a04444e94ba588be01a25c9c06f04960e9c1264b878cfe17dc5c283b50cd52e162fb867f0cdd2dfe2c4858f09ad2c1e05780a905ba040a025c04b160d0636025818c8a9b012c2a6435d80960d7228fc04b0a3d0c1e025830687ff012c1ff4b41809647d23edc04b0fb517ae02585ea87bb012c1ee4b3d84c6092a585c04b049608141048263066e0f72584c53d08c210f2500c28b1615178e2f18aaa92f72d044bd811114012b360a48a1694bb2c2458586db160929662288330937711ec21e412991f61e14094493d938a) (ReplayFast.packedGroup 6 0x72c4c18a11037a0b442528747108621143a9817d158618545bb80410a4a03ec0bf882882fb00fc19780fb02fa0f6a3a5c1cd1202072c4c1867f0c22183c561871d80ce00fc36dcc23183e1c6c60c4081879a177c36d871701021c742f186930e96122e0bd848b17151d2e1e985e50dad178e0bd81c70392178a38ec081079a177c36d871702f617941e981c703921c740a5814d139a1a4c36b89ca8e3b02041e685df0db61c5c0bd85e507a6255c34986d71429020604086251ac5020636d80808dbf1cac06d40819b0e05ec2eb81c703920f14040872d1af6036c38d8d828103361c5f883cd0bbe1c5c0bd85e50bae0f4c0e681c7037a07241e281cb0cfe45cc347872b0dae35cc06d854522a22e245c58a851422260c480808117191b6e2eb83c50c461a3437e872f0b9b17dc8b1459984d20922281d1410efa0002245c1c70392290a0cfc48f086905ee0bd9117038e07240b68503185e33b40e6848b033e02c2245c1c7039205b4281848a833f09ec0cf450b80e210ea281c17b0a061a3431186fb0dfa175c1e2850b0bfe1cba285c6230b31140e36d81c7039205b466a817b222e33b431185f519a2113c281843519b211842e6850a8db7071c0e4816d19c1173612882550c8e334401481e30c262d42285c62316a2104c20e8cdd07ea1fac88e823705020a2c674867f22e60ef437386428a0717d466882690052078c5a886130c8d10c63438a6882f7071c0e4816d19c2071c0e4816d02f633640c4c62700fa47e20bdc17b0312175c1e284038e560ef6310867f15ed067e2fa8cd0831305ec0e381c902da33d42eb83cd0bbe0f1439681890e2e067c0e381c902da33a4678871b077a297436f8b34877b071c0e4816d19d20a3462d83bd19c1067e0e381c902da33b467485e507a633c436b871b17c61a4c5f2417b838e07240b68cf5079a177c0d0817b03121c5c0cf843114020f342ef81a103121c5c0cf81c7039205b467a817b08621b8436e85e507a6100c36b8be0880719341e685df0342062438b819f038e07240b68cf502f610c437081cb0dba269c1a5834f17da06f4199867f17ba0b4425291a1080510c60e381c902da33b411985e507a61b5c21886df0d262f8a218c1c7039205b46788bed0bca175c1e981cd037a0f341eb83c503962f944d88a4f156a2fac2bd85a10a4e10c43478afb19c2142c15c80771a6e140c66e450b8c9a19fc3f78be888630f5c1e28903123e0ad20cfc1c7039205b40d08189079a177c38b819f173233b42f283d30dae10c20cfc1c7039205b467a81a1031233b41e685df0e2e05ec2f283d319e21b5c38d871d0a161b6c0cf45c5890235f2285c1c7039205b46748bed037a072c5c68a17130a2e542bd85270fde19fc5c844318d262e5a0d0c5d7078a1caa0cfcb8d0d262e2a0c4c6890862071c0e4816d19ea24140cf82810311067e0e381c902da067c2fb8ce9051a24dc596419f8bee07340e381c902da316c072819f12262cb20cfcce90bae17a414583bd0ef633520c4c1c7039205b467a823302f61a442188905033e0d2c1a78661034206a405981890b8216ac2d48a4717be2efc3a58669010633a411b8a570cb906a61eb83c5056617fc15c41a1838e07240b68cf50bca175c1e983cd07ae0f140d08aab155a173449b8afb19d217f466e8cf10a1613f455141898cc207240d487a511fe46943d485c5093e12943868bab17ba2904320818901062bc2330c3d7078a19843c847a983521ea438081c7039205b45f681bd07ae0f140e58aa913522f7c16884030f5619345b781ff05692aa60e381c902da33d449b85f719d1100e168849c833f071c5428b8f0b560e8c0cf8b8905a2129420181a90f5224be380867c8807071c54283d7078a02cc05b80b516fa2c1433482b8833f0724508819f15ce18f431f8b8d16f216141bf80850805067e0e48a11038e05b40cf837b010618ec5c6858508071c3420181889227071c0e4816d140124160e381c902da2aa2218c1c7039205b434489050862244c4978aa98be61894670492f838e07240b68cf5125e280667489378e3633c2497c5ed22e5244e48f89128fdf0b4425287ee9227335411983d7078a33a415a8a008863071c0e4816d120a335467a8689046617942eb83d3079a0f5c1e286e112262bec67086250be624b467482b5051617e4678843119b924b631291729227071c0e4816d19ea1b7c37089050d120f342e68913123f18848b9491399aa08cc1eb83c519d20ad41458b34920b071c0e4816d0d12240e67088f58c4a4732478c71b0d8d20ce312849580e2115421d448b88be30ba0cfc251039a07240588c2f010e020c506417b838e07240b68cf5039a0f342ef817b09161c5c34481c7039205b467a81cd04660f5c1e28ce10c4a17cc8b985fb19d233c466a82b505161c6c478417b838e07240b68cf5039a0f340e588b1112a240449786dd125a05ec24a819f123d05ee0e581cd112a072445881c702da05ec47a45cd8216282c24a84d68917122c36f86db1209122e48186e1126d0ef603b81cd038e0a0407280df090200c4674828b19a90bbe11681e2834720cc1fc41a183421b7c36e8aac83430bbc542419f822232120bdc10f190904d601980de81ef067c25282d109160ef40bd817f0ea6312407b81990269067e168819e81030b44293833306fe)) (q (ReplayFast.packedGroup 6 0x113c6b6461198822d2a2f3c01f0e99061e39a81868b33189c2cc45e3806244d22eec68f0f1d16862138d7e8b3f01dc69b458380e236022bec621170915ee61e8c7482b316b40ac45798c422e1a2bbc62f178d15ce03a8c008ae301d45fe45438c5a2f6229fc3670bb9149603c85e686fb00bc1be43e38b0a0f8a1b8c63306e104e61d5813889cb0ebc89740a5871e029225cc0752251127e03b8d3a893b180462e44238bf2108a24ac3b72215033630080cc89173014666444580f2302a216c52d14310b8e25c82e28777042c5f74347868e274a0edc63303b50e5e3478a60872b1a3c505437b8d120c445dd82fb0692001c40d437783c60014126437580c20dce1a1813e86e301f421d436f8cfe1862189c31303c10d3625483e8865713c426a82c9800e0faa12dc46b052610b20d0c3551b1906062b985cf0ae105fe28283f682fb162c38b417b85a60aca0bcc3870dd21c5a0a6c0252425052e329849c828f17b422483e9095210e209cc6ef0b621cb2089d1d10e2d03de088813909d2204c3c540f18b0a1c32040c17b039a071c0de81c903960204348911701e2044c24587370296051c54289831202068429380db0b5603dc1bd8377030205e41bf8ae716722e34357864117022de41dd857c81ef044c0e38147150a07240bd8081222e068406d83a301e2122c0e589830666149c0e689010e6e1a440de80f715ce0b243ef40f78226051c0de817b038e2a140e689010296072c4c180f109161cdc19981c90102445c0d080db0746149c07b8b890b561a4431e863f0bc62de42c2870d093e1da20a3c14b01e2044c24580810d2205ec4ae85270666051c3f285e2828f05ec08981bd01e2122c0a5837312ba0ccc0e681c7028e231c0e48081222e068406d8397029a149439b863b0c7a2a443cf80b1010a0b24627874306a21f2c12d414d8e6e03be16884a501dd052e078811309161cdc04091170d2205ec0e681c7037a07240e58a11116225244e385270666068406d85ab02960dc41ba836f13da29144fe86410d5e28a45198adb0af9052e0a681c70392044c4e3817b0102445c0d080db0b5628441ca80f10916072c4a483330a4e073445887370d2206f40be82c905a2052c4f685250bc618fc3838a2911fe127c2c1878c82fb1cdc0de87de829b071c0e4817b0102445c08981a101b628444e3839501e2122c0e589490666149c39b8691037a0d348a887df029707240e688b1142205ec16482d113da18f429241138102445c0bd85d7038e07241e2811302961b8436f414b82f6044c0a581c7039607240a6893901e2272c19985270e6e073444e8081222e1a442eb81bd078a05f44df849f0aee1b3c42c885b0e0220a43a3859f1392036c33f872c82fb071c0e581c91272272c19985270d221b3c0e481cd038e2274429885911fe1c0418289cd0c761d1c4e4411381e20204348817b039a072449f8a150a4e0ccc08988a702fa05fc50686cf10a6216447f87010e8e284c31d8957060b15e4382417f838e07244de85a1039a229c49f83330a4e1cdc0de849f0aee297a0bec1c70392044c4de85a1039a229c0bd893f01e2285419985270e6e020434881bd0a7e05f4506849f14bd05f60bd853f038e072408989bd0b420734453893f01e22854293873701021a440de817d10a6216c47f8829094a284c31d863f12ae279c386417d82f624fc0788a150666149c5448080822705ec49f80f1142a0ccc2938737039a071c0de81490af622fc089895702fa150c0bf8a810c761d8c543417f893e02143c687b3088905f60e381cd117e020488b869102f6072436788590e021d1c543863b0c7a02c4540879f010e313a089c17b127e03c450a83330a4e020434887e481e3020488b817b038e07240be817f127e044c0a481a101b603c456683051506044464f4305838e1ab4538810f193d03c60e381c902f6445c0bf81130292068406d859f0e66073445f857b127e1a440de86a90d562a0c538852102220cac078411382f605fc49f91170d2207340e381bd0392229c4de81a10b42036c39983050d521aac50789fb0aea1484195811301e3327c2a28c9109ca189424a8817102630a4339878d01e204e2182c1c7039226f41d185a1039a229c49f81cb12ae2b342bc870510d221c443b87010e4219343a38a130c22183c38e89d482ff445c348817b039a071c0e481cb0296053444e89390342036c370859f072e05fc4e683750e0e21a443888770e021c84326874713921844307871d136505fe0e381cb039224e435486ab138626e40898c9e82fb020488b817b0bae07340e381c9078a05f44ae817f0a4a1ce439580db072e1d2c45882d10e8e0c14422883b11fe1b6c1ba836f0c2a29123a5c73902f6257434881cd038e06f40a38373118e0b443a3884510760f6c47f832b14ea1aac2f191550e191b6e34881bd03921c1c1ed8a450656185635589fc860b071c0e4817b222e068406d89c7072a257434881bd069a454435486ab146627f4195811323fe47a4182417f82fa020488b817e8a4b071c0e48a41028e2a9a0bfc1c7039205ec2eb83c50e56036c4ae81cd039619fc308860f00ce05fc36d803f008a24220bfc1c70392277c0a38a5482fb020488b817b038e07240d080db02fa1d2c5c4417d838e2a140e4817b0102445c0d080db0b561ccc54581cd1202) (ReplayFast.packedGroup 6 0x3152666c395178a0602664c10702d20ebe1d782fe99430994186824d0be2079c00382fc83bb085c0ee49b981be26e407147b38d1e1eca43fc68d0e511f5e3eb887e83bb097c65085ed03b932d61b38079048d328612f82971969327e61882fc992f1a1c00584d500063122647c68709ad321631b8c68960f02a425680cb160d04760998015023931c633f8c5d8c8e190c1c885910e2d316e34384f109a91ff629487fc989f161c29485ad0bd5312662483ea8a3f147c2268307087931261f6851f09ad31162da848c98830fac1f4852918e130f622883e8986f0a241469092985f15140aa423da36a08f2611c4231bbd036606c8172981717e414a40a38146165a600c07b00fa3fc207bc58101ed1ba639c86e881df1ce40774a5f805a297a173c5fb05cd1d0e03b8742809b005402647cd8bf21f32133c06f04cd1d8e31787628f9700b43e5418b8e6a062a463c5ff118d09f6316827c8bcf18c42f3414b8932052a30ac6250c291fe601187f893031a1c4c04a0b80f6282a4abc07b12ad2e1e03c8b868af717e45b645738af600c42b94bfd80662d525f8c50124492fbe155857c97db065c0b94beb8a7a05ca5f2c28b1e550a6e14d83dc97c7188c8ea46f58e1e1bd25f0c479243d2f7e10e814c83bb07840ee81e297bb118421a4bdb8a8a48924eac62513a91aa601a82a30ae601d431386a88fdf17ec11287ee97b308b401081e4979b01d412645798cfe15f42bc817b0566165416a81e0852b01dc23d803305290af623d82bc80bb11ec02e49ed806627b24eac07713a92f2638791e4978f19fc30b4bbf8856191a5ddc5f51fa91bb621e86ed0cd52bee3428afa941718bc50549578c5e255a5d5c10720252e6618c8860972f189c3129040972b189c31290a487ab13f41ea4b358c6609bc59a4a578bf6295a5c8c4fd11992e3e2a290d0971b13f40634b8b8f722dca5c4c70f0c851b8e38d86e2970f189c136835b04992e1618881e69703066488d4b7d8b6e1c9a5bcc36510212dbe2a2835116dd2dde34485f296df0a345a64b59851615141a88b4d8e3603525a3c25116512ce629e915a966b11543244b2da446064238ac75110691ae638a86b88cdf19fc3374b0b84a2191a582c7dd228929163878a45222d2bee38786b695ef14044664af1826604b2325c6130c952b9e10e81e295c713e44664adb8bea386a555c62715552b36146823a9587154c21d4ab589f24892555c007001a09a46474aa986a2463a43dc1071db520560cc812f825e11923e6c4210da2185a14ac40d0e8610420aac19902aa11920cec7331029066e2808ac110d60c6406386c7033606640ce81f10e420b0443d87cd052904be3c2812e954f1fa44784a91851a1cfa545c593160d2a2614687ce94bf301452f4a87820e400a0abd1a70356055c43f484185161d443dc87c710811d0e24f847b0e8619c2542c1071e8d2a0e18b837a95030a2c420c237108207ba53ac68d235929c61a88a2885cf002c003821d040e0b9c0f24a698c5e458a530c68d23ad297e63c8ae30436013c10381e505a60eb469183dc94bb11ec2114a57956608740f28cc903c5295618c81f0948f348c02542678c5a099a522c6f514870eac397466f890a0ac43378c74948318bc33d4a29a302443250cc1071f41285e0838f9c942b042c7f14a1382163f62508c281141f0c5c5a5475f851a1d7a506c48308ea17aa1bac37500c5208e12888229417159c21d48478ea2211a500c28d15e927f60838f4482ab1e640aa49fba2ae21324eac49f13a927b623d849f190d279e21e89df087108fe5e1823e93bf10ac5f3851f09392756338847b17ce1d0c24e49d382163e124e6c10b1f55272e27084c4836f0ea40db49c78216041c80d49bd821639524dcc5bd036d26ce1818502871f24048b58cde831f063c1c2838f049919ce33988749353138466f47bf842a1efc4224985820e3fda05fc76f017d260e8de83f492bb11ac149875e865311ac14681990651255e2b3843c817b02f410580eb00c5211e3e3884681a70a3423580d2927f1fc4408878a80bf082c02f493789fe1e721b9c0fd0016001c1b945e786d209321b9c5e706e6018a489c5cf0bb6121a29cc53900bd242627f83f8920b0a2c57a490389fe45d466f43b3876606da480c4ff07ed231e1528208917f13f41fc4539827604fc29c806291630f748fb85e50a19229e2d78b58814f07240e680a690b710e42d7856c8447088c1014859862a0da419a839690a70eb4025481b8bc2144a40bc38524210e1e37583870e2d1ff621e911917911fbe01682068fcb002c10441bb876606ea081c2d702051f7e2838421019909f6152838284eb09f413a83dc8f97089403247b382160bea3d5c35122191ea61a483948f3f0a2c783479186d2132a3c7c5870b1e10ea3c5c3f91612131a3bdc36907291d8e2b08577179a10f23a6c3670ff91d2e1078db08e8f15b404047438a3e10f239bc5d10ad91cb627f88cc8e3b488c262470d8c4e2c2a383c28b168d03de29080f681df071407746e9838a1fba370c3a51a3d0636036818c8dbf01c48a746db8d1e4442337c5fd0cdd1b3e03e8c96815b01bc056409d874e0272357c41918891aae3468bda8d5330dc5a5436f994210e20c5c37f03150d362fb836e8657129c1a642c58d0e0caa0a5c2c5029518f619b8cfa8c2b))) (q (q (ReplayFast.packedGroup 6 0x18de2eb85df109215a21bdc05f02ce180401a83d7078a1a3c1bd820511c20ae21bdc05f043a1c1a0b3ccb70e0e017c0b385e50bae144c2f48489180a18dc6078c91152a04cc41388fb0f8e454c5fa882f18ca31ec6378317229a0dec63b4a9589fe14146bb46379812319c6a98c8d1a8e04cc2808bf482cf1c1c2f2805f0bae144c2ee8c9502ce1a3c1e985e50dae017c383821d0bf6186431b85f283f7303c0998c9083f3175c2f48489039a071c1eb83c5057231cc54a8917016a2c4a0b3c68f0216017c3838add06220aa40fd87b30be607e40b3800e992b1a3c1eb83c50006298c15c8ab294c717fc47049738bf64742062c035018915e610e85fb040505ee1fb8413183503163008d5080bf017c383817b051e03142eb85e90bee29d409a80730c4212242bc428f8d12247a086c36b0aca020202fc17b018a09442eb85e9090e0f5c1e282b50012017c6398d2d021a0a3c144828d1a390a3e0048005039a071c0e5823712e6239453187c1223e0fd41fc84130082048c0308bfe821b0f5c1e282b50392072c6a5828f191a27c44b9810d140131ce6a1846b1abd318609187ba80bf07340e385d70bd2121c1eb83c5056a039402f8c6082cf059c379813480bf31cc02f8c648807175c2ef83c5192a02020bdc403038e07240bd800b1a6a472c0b48ab723bb1a3c48f51cb82f634d420185d70bbe04d42b591ad8c521a2c8b94d358016100c0e381c902d604d433dc68d162d05ee0bd8403039a071c0e480df01c219a43328d350cf605ac8b181348cf7175c2ef91ad026a19ec2b551ad838e07240b48793156d34d60e385d70392177c0858d35010215a46ae856a9a6b05ec0e681c701be100c07086650cd2343617b85f2992b33ec2b54c5f88261eb20bdc0c50bae17a424483c502f615f4201cd2d0bae17a406284871a920f5c1e282b504a2175c2f484871abe07240e58d431a2a31ac2358293108e27c44b9810d192103160628af9026b175c1e685df078a3432062c0c5020e100c09a85fd11c21a3c62f807318d5100e2018d149833175c2ef85fd14ea23842b482f30101100e1e280b302f6031412885d707a630641919229080530660e681cb1a6a325442380150ff230626b4c1cd038e12146b44135839a071c1eb83c5056a31cc039813498bf175c0e381c90bbe05ac2b486f123a12c062eb85df0ad2472a062c5d7079a177c1e28c5f018a01cc580868f0bf217cc3118d0d86da15bc0404b0198be031403983c5079a175c2ef856b01020db457cc68d0c4608d2062c251018a2be45804c5f84a2031457c83d7078a193415a81cd038e037c580cc6518c2017e629828b046e1f0488987c7039a072c4138905226a2fdc008805e95f300bc0198bf718ca31846298015120903162eb85e90c9a02cc24680c50bf218dc2f985e50bae071c0e483cd0bbe0f14347868d0a1e15a420880810012002c0b5836c956f175c2ef856b06d615a2062c3c50bae19343978ab70bd202cc24683d7056a0f4c0e381cb064603144b98a6315f2048465b4ab787a60f341eb83c51a191c1e0e681c9079a0f5c13f91e51ab2009c5d280a900da01ac8f391ad23d6107438340c587a60f1419181cd038e03146b38cff16011c1e31185f30bf606a4302891f22ee1c3c6af8ab70bae17a424491e90e0d2ade8ee8c5e8e0f0f5c1e98231079a0f1418a8707156e343614682931a192ade0e681cb12e6239401f8ab6a3d710a45d251e988d6350a6acc1cd039200346ac51e78bae177c2b791caa3cb0f5c1e6845f04fd47762fa8c76a3b711ac1fc51d78bf62bb28eac4ff2449301e02288908e0f301c60187071831474e1168066a39702042f285d7038e0f342f483c52395473e8c080c8a3970db4083818ca38b175c0e681c70bd200c406f80e10562121a8d9c53d06920202378c5d7038e07242ef856b0ad21bc40b451ad8bca175c0e383cd0bd2177c1e2868d0d1e15a404082f7031a0db25aac02b16a929fe3448a7ea34f163c27b51a584320c24067c0cf03c9468e2da850e83f717bc0fd82fa902f164c40b43af8d1e042c1d483aea343463409f42db8052360416d81e6a33f16c42ee519b8bba35ec29485b50a25465e03b80e8a32b081c16a8208a323188c384518d8a5e14d426a47e587560ed43f282fe819f000c00380cf040d461e1708104978b17ec10445918a5216442f54b8f80da01c42b7435986b22f123ded013171e43222a4c78d0f7a152220ac3f1082945ee33f85f70c3545e6038800ea2ef17b43215175805a45ae011800ea2cf00141f44c9f8d120c4464f516585ba078a8afc5010985457666f885512014556591808aa2a30e2c0ca514f8716320a8a3c019037d44d614581ee90a70cd42f38853235d44be3878623222e1bdc2d885870ad50aa634482fc843f0a7c10f820285370aa414d51299fea4446830854520b1088618f8220a217209427f90549e8f18cc141c28300ad386e8a3848e9b0f18cc03e835f0542093a6c0c02903c935fe84490910a8a400a6bdc68f0216135a3fec78f0ff931f63138c7c9ae701f4319824a9adb16242b74d3b86220782668ccd1030134de00f83ce9a3f3eb4834850520a1077614b81dc99f70e5c8d9839499eb1d843ba4ced9ffa1c6c7fc47378b0e1cdc27b4ce988c22af266cd2070ad93356288850f0a561032668c56d0b12) (ReplayFast.packedGroup 6 0x17c22f80b08d3b0f4c1e686a68d2b07340e48d05014d07b60f68c57026e0c046408019196e1a54306810702f21a5c29e871d19751a5624f85e50bae136c2708cbb0a260eea159c02903c632e402f41ed83da04dc34883d3079a0c5464080190566136c2708cbb0d2a2014651843f05db05dc591808c8567320400c8691026e1a740f680b3060217940e681c70bbe0f5c1e2860d088a1a5465d84f7118602ec3a288e710220acc15c84c50a7a02041768a628d2b042c34a469d826e0c040f6869d09b6322c34885df0bca13dc366802919020064306869f15cd1b363478c81003232ac36686db197e0a4c3ad80c08db717f447046cd9956042c05985d7039a17a41eb83c50c1a11141998caf0566122414488e48d3b322c34e8c8104a207b400c869f194605dc8aa469f838e0724083844500be0ccc03d8cbb02d613844bc469d83da07340e481cb19021a74455888f0222245234ec1ed0d3a0734366869f11ba0224487844f196d1b360f681cd039222b434fcc8109c232ec1dd83fb0ee11a760f680b3039a072434f869d115a32042708cbb1af61b34402469d83da07340e586db110a1a7446e46db8bd202cc2eb848903da07340e381c9011232040bb8ca3020e0ccc03d8cbb02d61384366890e8d3f07b40e681c9039622ac44789150d3b044464041ed826e0c0434885e50bbe07b426d84f70216183434ac333196d183664080190d290cce0e381c9240507b607691fe826f07340e481ed18ae04dc616802700d646aa148c1c703920a4209bc60d0666320400c813709b61a5234bc1090ac605e2199c1ed18ae22c465d8c81079a0f141818ca7072a1ecc306802903ce0ccc1b6805f0a4f15842278bb086670f4c0e681c7078a15c419141ed916232ec64085270606329c1ca87b31b0200a40f3833306920c5c1058251185a1834651814182ee0064425800102821ee43b5808b01da02d460b81ed1955149e09b84db1902149c61680190c1a1a562818ca28c1b22c465d84450bea329c01481e700be0de62b183788a4f322c199c027039207343b981e70e62017a09bc8b1197632041998136885f07340e481cb1112044445243338d2207241ca87b3077635ec2168333085e1a7408b869f149910be0e481cb12f61a544244333879a177c3758716852301cc0b4403b80ea00ea09bcc8103921a5c0e58977038e29cc6a288f3116232ec348868f072a1ecc1dd8d7b188e10b45a18b3f0b560e8c199852703561e9c1488137007e01044b08b3b0c1a17d465388050be610bc65b4697916232ec64086910392177c0e58303194e0e543d983bb1af610b436d8a37021e266434b899a946f28dc34b8a388db71bac36d4d45996e22c465d8c81039a071c0e48773185a35140bb8ca30212480e2b1807b02d535160e581cd190223cc0768bff0ff232cc00c88b11976071c0e489c3016e1eec27c83ba9163320434885e50bbe12ec27084f7116223cc6a291ff90fa2ffa8f6c4130ee1317e2308c5e9a8b07340e480ed185a1dcc65b48f3839a07240e588f3115a043c44848b18bbe1a442f284bb09ee320427081c70392315c8f68bff002a22c4651810700e625e40b548b189760f4c0e681c9079a0f5c1e28cb70ee6127c6168cb3116205dc6a28a30a3db177c34885e5097613dc43e4d51820e4862682c77300bd322e2fa8ca6922317e4530403b807600ac38347578d16474201dc03b006617e42f285d710f21aec287403b8eae35440e681c70ae217942eb81cb0a2647b43dc9203191647fc68281cd038e15c41e983c506461a341b491af23f2020417f82810a7a002c070846112221eec01d81ee9917480c0e681c70ae20f4c1e28323235e47e41408a9503e620bc6455203839a071c2b883d3078a0c8c8ff868d06d247e404082ff197614f40058d2722dd47b68f68756a4031a341b482fea3ff0f4c1e2832323ee47e61b48396a3db47b43a851f79a8a2a5465d51f5994614146784d518eae32cc0e681c70ae234448d782811aa21ee44358d529aa3209c64647578eae0da40408561181d300e2eb81cd038e17a40708d5101bd1d5e8f88445182a18c42eb85df0ad60da45ff849f181213fc0e681c70ae2300c29e824f050247d43ab81f2a3eb2ffc60fc319183d47c61b48080a3df0c5c16151ed8026005c00a81cd039230a43988c88a3d3136c1dd51e78c5a45ca8f2c00307d5472e26d871ca3531f740f74d63889e0cc26a8c2ab090d05e60e381c902f1352e00d8d3584aa2ca268eccdd191a05dc61d4d19802a210239fd1810e7d30660e681c90ee5244668c916f1a21237e45788df011224424f2c1a9016a2792122c2450be52fee60c8bfa992b358c2fa8cfc98e700141f54c65889e0fa260cc01318513016313824a97e746a40604b4b802e083c1614b138a7a05aa580c08113ff14f491249798a7a1c724b9c41d0ee1236e03d8168909327fc08889788e0f07340e5802308520182332c01500322fca1bdc5d7039a071c2f484890cca037a0b3c1cd0392236c04488aa80bf1c1c02f816700620dec42481350052486a1bdc16706f6212602f86378d1a25ca1bdc5d7038e07242ef81350ad2041c0bcc07302d5059e383805f180a09442f285d70bd2177c0b3860106f6143c24e848d0c6e020453a8b011832298c3108b4b0d1205e43318643087e31ac607808f187d)) (q (ReplayFast.packedGroup 6 0x892201c3cd078a100c45b862906da04d40408cfb0866197e01a80d68c53189c45b44038d1e0f4c1e683c5080635ec27883150f662f8c19144038216175c1e983cd0bd2158445b86310c521bcc2018ccd006a0c5406b865f091922de3478234916300cc24648a5889e189432143e5800e0f92332c1c9039a19943b980110163117c05846658cca229400c801b191122963328c33003a30a2332c8a50cca2fea452c1cd039610a48e948a189b60e3a066c5f90bca175c1e983d70dae143c30e857b019a08c2444c13311f61e0408c4857820e05aa3d3c7a70119212612a808e8f4f11843e447a18e8e1d6c0428799811222123adc1cd0392072c3a3893b010e22020a7c08d08ca1e640a740b1839a072405880a900de017a375ca29051606fc1a487a08d3b1bac34e47478392072c4a181cd039625a4041888c8e6302346488c6b02ee053e0cc814f23660542375c1cd038e072437589bf01062302375c1cd038e0724044808711390bbe01082ee8d9b356c0468c2f1ad51a9e2fe8aec8d3f01dc671469d839a071c0e48a5b136a021445b4695839a07244868ae901062892330c1c9039624ec04289688c1b14f45fc44019a8e0ccc66e423d893e30fa0a8c19902a1089604085d7038e07242ef856d0ad2041c46d40a18bae071c0e485df010202840b44141847a1d2209bca950f7503d63a8886481231894324408d81ea0244003808d087e04dc66185d7079a177c1e289ad020e05041b6874682830244003808d087e0fa46ac8c2d0d3e003434a80f5011a10fc09b8cc300be2f2207ac08d087e02446ac8c2d0d3e001c006813719861a24083810b194632ec1f684db0ea2119430687b922a60c040c88ccb23b20da48d782f905020c5c0ff81f31955024665b813719860f4c1e28225012200a418882fb01ea315c5d7832281eb3064112840119760244014813719860c440f3825105f60c5c17e834915ba082c0e780f51902136c616869f038e0724232814122a6328c262807b162502463308c19044a03d426d8c2d011a10fc1e683d7194e02445058a690d4e183418082fd06d232bc13f82550d391a9e046843f1416328c09b8cc31832089407a8c8109b630b434f8bb10a7a4624306834906020aa234ec1cd039222840e389b513ca315a048c2250802023421f85d7079a177c1e28ccb012215b4040837106d9024660c8225080232ec07a84db185a071c0e4807b02d6111429e8caf098a095404846619832089407a8c8109b6100465d8c2d011a10fc0e381c9011205dc651807b141605ac2228ccb0a7a32bc2628091a43a024207ac401185a1a7c046843f039a0f341eb81cb100a0fb41f380050046320434a80f5010a02240bb8ca3088a09fc442811111b903d66538c2d07a607241e683d70cc203d422285fb195e09fc655823104aa34cc4e846958826023421f862f14d210e423083fd0f5a32ca330c08d087e175c2ef856d01ea17b421d4401826e330c046843f0bca175c278898107ce03d42008512847713141fa84db11ed089609b8689198502460e381c9047203241a481691945023665b8625011a32fc34e8c2d196e0894048825104aa32bc227807d193231543318646812308ec651869d185a1a7c000876b012205dc640423b996e01ec11d833382120cca11dc23b18ae1a74616869f196e07340e58cbb0e8a023c5ff87f9196647dc49f4225994e00a41128251026e2e146614225994e331c014823b18ae1a74616869f039a072c1128bff0ff232cc3a280010fe220443b580910cc232ec8fb88571575198609b8cc30d3a30b465b868709e227e42b18c12844b1a740478c2c811b08ec62b8cb70c9a08941468caf00fa02342eb85e9089e0fa455e841d091d0896326823b18ae1a74616869f196e07341eb83c5039608946598749236a113c3fc8bff01da0304471846118aa0ae2112c69f039a072c23587510e8a1d243dc87f1236a0fd4060841301da2ffc033820b03de0894655423b839a071c3308571195e32dc03b803101be0ac465f80e108c20a0434e8c2d0d3e1d143a888370f8e196c11d82370cee0d241288bbf0101198665b80770d3a30b434f8137198607340e38cab0cc232fc24080e51a82038414080030d29198665b849f196601dc34e8c2d0d3e19343308cb700ee07340e383d7078a000c0468d548d3f00646404661839a072c330802b1a82317c0304661995604dc66181cd038e198423080e505021a568d4820b15ba34ca330c13719861eb43dd841309f20b148fb408d996e01f40e681c70022000c0468c570076037c0708d3f19960a042308cbf0e8a20dc34a408d811a008c5ff408d80220234330869d185a03b465b863300fa023c0df82510ede092c14080c108d617dc65f408d8d3a30b40768039002232dc319807d026e330c0468cb3011e06fc128876f04960a04060846b197e0a9465591a9041634ec699408d99021a7461680ed000e000c0088cb70c6601f40e381c90d3e32ec0478001037e09443b5876f0496023414081770182328c230816b082214f455a469f996e04dc6618687236d1a7660c8cb68cc317e4659465f80be175c0e681c70bd2188c3878645241a1984072865f227d1a563ba8cc683db13c4647413787a607340e483cd0d2204dc0f68c2d0d2a1cc418a4695839a07240f68c2d0d2204dc34e869500e2) (q (ReplayFast.packedGroup 6 0x48a40048317105e014c3fc80a7a44a3052029c707181101060298d430082020e222803a8083017c0e581cd0ff200ec0208109011a175c2ef8c6b03f634b40418117187e009c5c780a6822f072c0e687f9181e02340fd866501da224c44281bf02b209543b28cfd23da0122041c03b0bca175c0e681c7039217a40e5818d129222544b78083187d043e0e681c90396251c449896d17ea020c6124053811a07340e580531a861fe40fd40539a8601040198879007601cc0e681c7006603840848179052235a409c80b302b2133c1fd8405021e017c6489185022e014c11e41178ee212ec01d814507a607340e381c9079a072c448889b1116220c44085810a3a045c2178d2f062a1e94348881309c5014e01d8145038e06f40e58135030a020c4a9897112d6259c39985ab1a5e14742518052826b00ec0a281c7037a07240e5894f127225144a0875b0e6616ac697851d09462c3c3aa85f30afe18e44a6410f807601cc0e681c7006603840848179080a133c06f8245052101062eb85df0ad20102066c665244a31ba058c665244a324a020c081007602342f285d7039a071c0e485e90396143c493899d154628f40908b6705e20b94222818d168a017c0878aef010630a201dc665011a17942eb85df019a144c01d80b10ade17740208d530f7a2fc46a34041816233842eb85df007602c42b785e5019a144c04085dd011a2a541a486650d9a050c05880cd0bae177c01d856f0bca144c1e280810bba0d2433286cd011a2a5409a83d3039a071c0e481cb18d615c41918041029f24f45024041816203342eb85df007615bc2f28513078a02042ee83490cca1b34635813500ea300c01581cd038e15c468a83d30646023454a81cb029222dc53d895b118a010460f4143878a00ec2eb85df016215bc04081350bca0334289808d07a607340e381c9039626745518a3d02422d9c19182e50ae22d140878c52816300ec33281cd03920f341e287730162362c6788c4b0e921e5c64d814306da34f404083511671050e0e481cd0ee602c46258cf10286326c0bb80cd029e19943a487970bca175c28983d3038e0f142b883230bba0e5c29e834902a5050e05880cd1aa600ec2eb86650bbe15b46bb86290f4e1b2a058c1c9039a1dcc05886650e9244740a1856b00ee00ec2f285d7019a144c2ef844f03be26042b64143819a00ec0588d5702860f342ef87171a9e1894227864904a203246948c7d0bea33e2058c08d0cca14140584143819a33748fa866501631eec3ce8461082601462279167157900ee02880cd19ba47d4046803b0c5e17942eb85130cca02c467288b708ca1d14209915319be24fc26d8c7280a300ec2f285d7019a144c332808d00a202c40a18d771aa613fc40c80771579050e2f285d7019a144c01d8051016201dc046866503f22a540a141f98bca175c0668513007601440588077011a351c2808d470cca48940d4c53d03bd05ee0118b548163042c6264051807607240e6877300a202c42b5808d0cca14140a1cce90f7502c60e481cd00761dcc0a740518392073401d8773029e00ec0e481cd0ee615ac2f285d7019a144c01d807d011a01440cc81cd0cca071c1eb83c50a0a1eec37c8a67035229d415c4051811a00ec31785e50bae0334289866518ce31ec28281bf08ca1d143dd911f22a611840288c6f0986136c49f8005011a14140a140518c5e31342b0800d087900ee01d8027016100ee67081f907a60f14379803b029e014419191f8829f19946258c7b193605dc0a740518cca07e40468403037e447c1e985e500a213c436b850502f61bcc0fc805109e20f4c1e683150ef51bce0fc8665080611943c081bf07a6179402884f10dae136c02f86f30e62312c4578d828e63447c046850502f63252379c66503f2023420181bf223e1d443dc805109e21a2c46087311b0634e469086f3173231da460c08d187230d46258b990de63092398c40300be07e433284650f0206fc88f87490f2e1a2c02884db115e1bcc39848af8cca326c4d991411a0e0c043fd46f3811a07340e383d7078a057423080e5162e0ad2201c3d30bca01440fc84f10dae136c066808d038e07241e281cb1aa630ec2b58d1d1a9e00ec02f8d2908061bcc1918d1106321f12379c0cd191a4714002866515ce26cc67c4403819a17942eb8513011a0f4c0e681c703920f140e589eb127a22bc0438255140a289c67c832307be306a0fcc05109b603346a1808d152a199423291530986356a028c5e50bae033428984030de623046a1808d0cca2a540df911f00a2359c04681cd038e0fdc0ae841308c20fac002800301c101460468a9518d6199406685e50bae144c1e981cd038e0f140fc8a750bfe1eec191805119fe359a460c40323e122de332808d152a1e72379c68b09a115ae066866519ba34740a78c66880717942eb80cd0a26177c120c3bb0ad503360668029048202041e983c50bf2100c19188cb02b2024a120c0cd0bf21bcc2f985e507a609043fd83110dae10745a886350c2d1bce06680290bca177c344868f09ee024a120c5ed079a0f14120836d14d2017a201c5d70bbe02041cb856b14d20892066c4030de6175c2f2850f039607343fc83d307ae0f1419182310bf2107443c80cd0c3a000c005868901261ab417d46f38bae1794201850f119518a61e683c506da) (ReplayFast.packedGroup 6 0xee01d8a7e81e30dfc07846cf8b4e125c41446cd838216143b483e28d5f001c1f446ad82d205b403d856884b316a412c469d8966020a34bc6970d3a259409389628d3b04840918abe8d2f294c4a8812514a11a5677c8c3720e9148e2de8c50874b0e041d3813883930a94316824f0bfe231c1d281c8885700a401a8601040a148c6c081e3075a10aa2e1c67f0b8519a655e81df02f23192332c4eb028519862f6885e8c9745841f985828c53000c00484390c2305e421d45eb8632141409643ff89e20ffa25fc4fd097d17a6235829317e51796254814280cb10a403245df966e06aa2ebc20f1b7117167db8fbf09fa3eea2dfc52d178d164622f83ec8ae3083c00b91a88ad7095400d8af48aa3154421d45658f8e1e6c0a9433f867e04ea1f0c5af07c11536300849d224e16bc0a14151803205dc0a8451f8b6616e42ee43b78b7e0edc2b9872e852f0d9c17f426184c20a5c12340d58e360d4414580d489eb10941f444e38b6a0fa42538404899f135445384d8899b1a1c278842f885e135224fd17d03dd11161c08138807700ec64f442f80763122215c03b148d0a6e01d829a880b00ec620440380761642200c03b0ff90ffe01d8c9687fb00ec42943f38076313a16dc03b05b50f7601d851e87b300ec70d43d78076295a1e9c03b1555099e01d8266879b00ec4ef43c58076279a1bdc03b14190dbe01d876284eb00ec13a435d807613d219cc03b0dbd068601d81a084e300ec138433380761b8213bc03b04ed0c1e01d879485e300ec6c642b3807630c2148c03b19e5091601d8c2a847b00ec367409d80760272112c03b194907ee01d86ae83f300ec64341cd807618420e5c03b06dd072601d870c809700ec02541c7807615320dec03b06b9063601d8306830b00ec1ff417980762d020b3c03b2429056601d87da828700ec2f5413980760f7209ac449026a04de0028438826b106422483e8821f00ec01980770816313c21e410d889e0024001800b157a47cc1f440cd889e22ea050c47b1579023643591c10985022656083d910d5021e3f787cb06722b82042c0770b89020e04f912c810300a40f18d8116a20fac31f861f0a661ab41a086d680db064c88e846b051a44cc11b86771615017e03b8614808f2ea4325404180e606bc599403b83920734020803b00da3592020c03b008201cc03c807b00be021c332808d039a072c6968c6b0102350c3fc8c0f03f603b444281bf04aa1d9467e804704160aca040c6650076010403987450fe201ec2eb85e907de122403c805f0012001404685e5039a072c6b385130a0a05fc087841300c207ea020c0830076071c0e4804106920222020c041011a020427f866516010206042803b019a0d2404080a10aca356a066c0830076071c0e480899aba02140208087007602840448ab70d1e023433287510f8e1ee41f78d2d0f9e08e412a8cfd0566082c0668a631ace295468a40cd9a5a175c2f484871a92357c1468c6a810b113c0424087807630fc03d80870083010429e8088810f021c621808d09fe00ec61f807b0cca27fc04440858106043409c8085184a033409a833117ed0336633808d18de13fc63581430a7a0332043c13700750216042803b010e04de1998c3e810f02146218c3f027230ec04684ff0cca27fc0a140858272043401d85e50bae07340e381c9079a0f5c09b807b0666050c286853d0082021c13f8abd08c205648fb8a8f138a0214462415996a2104c0e681cb02b247dc44981c90396251c042898e82b3199404681230e8a1fc41f9408780821994046869d02b202dc6308086826f17942eb85e900be122434e8137016e144c0acc08d0d3a059c09181cd0392237a09cc03b0cca071c0e483ef008214f40b683490286056461f81390f9e14f40a18d2c82730fbc020853d0286017c34e80b502ce072c0e687f90271059e0e681cb0e8e1e643ad415987de010429e8143021a31aa0a1c03b00f6022209ac03b011a07340e5833300be314c09987a0821b00ec03981c70392215c09a810d005630fc02f81cd03961e8409cc1fb0119021e3a380870cc104de0e4869502ce021c04289e8821b00ec09a853d008201cc1f785d7039a071c2f480e101be121c334837b0f2614f4020803b00e607340e380e108c204340464135807601cc044853d0d3e0234020803b00e635242308697021b199409b40898076071c0e4885680830104044803b0cca07340e381c90e8a1d24408911d026a041c2228d29021a1dcc03d8c3b02d20d24262823909b6095467c844f100904d60208089007605142008d42821b01046a18089811213e40048878811313e42eb85e90112043443c88b10161045e0018878811313e4044410d8076071c0e488790006002c049816b123e133437840b18bf24672053c3fd07d1022643c803b039213e40e38003001605ac2fc841d081210ac1f44053806621e2020c03b028a010402981170801014e041803b00820ccc0e6808d03961fe405880a700a60222058c03b066607240e687730cca0f4c1e683d7078a489457f408980760ccc24f80cd01da07340e5803b0cca22542b3922500760ccc11283490392072c0e688810cca34c45a388850112113c4464053826602c2020c04100a602c4086803a822f199491240a78cca029a029c08d008200ec33281cd038e07240e58d5d021a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53c16784990cf2210c3e9875907d60c9c002800301c2145c32980b91d811d66485892911fa23bc1f881eb0ca6420228bcb1f164e2c3428b804308291cf637d85b10ded19e624c867c8c17182c32845578d0a247c2ab4167894e1e4c0b386f4829f1a1438786b10da2188c0a782350cf21c9637a86978b5a144a33cc5b70a25053e342870f0d62188c0a786090be5053e8bd83270d0a1c3c57d86230d6245ec17286430c8a21f434e853b0d2e053a2abc6230d0a19e2193c70f0c461a141dc86f717861bd20a7c1c50c3617e4673870f0c46190c32286850d622bec1a086d9064e1bdc37a81210776146c0a780e51d9d053e059814f0e49146e1d3804a829f1a440a74327858a1c3c673861b0bf22bec34286b1068219142ab80e50e4a071431186430d221b641f580a3029e3b3a0e2c70f1149053e093873d0a360c9c0e2814f02220a4c55c47259d92171439e47239b9e364c0bb8db88ce728bc5e087590ce60f8a374c8a91442286c50f8a23143a12942d1878c8a2b26340888ba0829f071428a88d115962b1c5648ac50b0a053a28ac7230dd2128c39a80f10d9a21c4380851515aa168c567472391aa234c47c88d6838b27644eb889f13b627744f085a3092e071439246e995a62b5c5688ad90b02053a222c111123a245449189070b46240a197c8b3022224820afc3e302222f2a0a7c5a30dd1048e4498881111e222c47c88988243057c39140f785a2111205dc32f01ee048c54e812116bd02d607287e31d9e049c0a780b5022202ec44147e381ca04943f188a39db605dc718489d824a22744c9897d12b122764868111176902d6093814f0222270445580b513e1220e4db80b711451f8e0938111029d02ee093814f017602e4088889c8f8b36ac6fa846b1bdd1e3628b87248aff15fc38247258e6a15fc392427586c609d2392c78d11fe1c1233cc5cf0b1229122abc3b50095111619281eb0aad055e37a91170e4a11120a7c14f02ae2a4c05a8b1082af02dc05c8a64829f24540ab88e6824f1f8c44788830176221a092c14f0f8a049c092893889d315fc27486790e09243608881229207125c36648f98b46125c39a86cc8c8b188c38786450d0a180e35886030ca1214e4298559028523de2d685130bb215ba331d1f907fa1dea126c07906ce1494331824c91e70c2c187813891cb18bc2b0843491c7113c9048c648af7002c003857b081d1f06566828d19ea1f022b2c0c906a215923aac9ed00fa1894086813503be185455e80cd0eaa161c1ec48df95e6019a04ec4cb013a203246ec0331605236e015806b01fa26e2463c4b707d107d616a83ad03ea0ad2462c3430275222600a8888918700d43008204918315742c14891845a10a404047f9a26a44548a446f18bf2107430b87cd0a661bc212dc5050632096a3dac46b16e60a4c3da81930cb51f5e20e87f880db11ac002862518ca113c209806d19890ece07083b301c51696006800509990c9e79d88911e850c76360839d064e04942d287d70639169636085a48247048c0928a789177280c51886c11475224627e8f3e807f0b0401f8b1a87430e8460389068743010c01f898882af2494461889111f20e8409081568b4b0e742d241f780b607da38fc3a30e3d028e1c580a2916f041c01d45bf8a5616fa286c5d30bc21432458c18d07d122be3178434914f11240a143df8c5e2da461e916109520f7a37ac6850c461bd244dc46b120522563d9885f072d22362aa86250801170e2fb85c2826b11bc09a488580be01dc1ae84731579217e8ca82091a460e9242bc07706dd214e26c84d7015714242778142815302a45d980aa905317bc35a408d8a020232409c4a9096e03823fec47308711fe620784e389c610323f7c40f234610323edc5bd01ba06ea1f2c4f10d0e0f9c1f283ea8f9712cc1f447bf80520f5a068c4ad01a1130e27e84c28f4f06fc3c1812a8f4b042c01d47a1844e078a3ccc31f2349192e20888bd0c9502fe07680bf037d1de634687788f2f01dc4dd43b7876e33023cac62716791e4e2d784a7028514de29b86d68af716d42024423804615ec43e8443084614a42c785b50656050a281c0190a050f7e317835d07be156c21d40878852008c043887c8ef30da4174c2fd05d20bfa3b9c0290ff6078c180820b023a013426d91ec8ed3066427f911a8ec7158c2288449089a01ec27581430206165e2dc85bd2211040e0b9816b070a165a068c0d102051d6e4198b6b0b5e11540138c6506560fb4298920702851d562fe847903f10ba619a81db059632b402542e585ca0ba4384474780f2189c1348cb9049a092c0f38c7f05aa0e92398c44f0d3d1cae0b58c2702e11c362b084d68cdb004c23244018bba10046bd4663820e0bf46c2804a8bbf1a3403c922907fa1d322d4c2d719b5154631785508aaf1de402187be82af16ac05d865502ad052e0a580bb073e177a1d8c3630dfa0ec417f41ab873616a40d544d3877e0f2c15c44898b5e123222ec3b50e55037e27783e709a620142ed85cf07f611741f68557000a000c01185ef0be21a2c21d89130912037c155866305c7190c890864681bf176c1fd85cf1226122406f82e3020a19b41e1872a81bf037c24a83bc8e0f17d474f44d3926a134a37cc4370de700141f646f18126452c6b08003068a217443c46e18a56050a36fc5b10ad1) (ReplayFast.packedGroup 6 0x161c677827485d700d4300802305af2db420f84e2859f44bc01f42cd80e20f7a05fc013017d043e23d810e8083174c02042c180122c1a15fc62118e1057e2f7815e808f011c3fd42b58c5e46e214bc68d076109ee0848762839309f40e44275806a1532139c36119910986018866e84b317dc2df41f7895e07da120c5ab0e3d087e345870c842b01bc13041c5820e0a5a050c0770141070e2fb8bc6838317ec10f41bd86aa32820dcc02114bd06ae24288dc831716243c941878b160e1a0c1c5fb16c9059e2b98c1c82cb00644d9415f8c561bb2073cba508be09ec0a680e70c26477c023c74100520fb40238b5082af002c003814f8bf21f5a088c00b000e003407480e102221f2c598414b8a1a0fca022d11f008a0fda0a4c2a7049d049e2968142824b18cc5b4412388262e92090c4b701fd0446005800d10262cca022d1130f0604b402281f081e703cc16b8b93057502ee05d806081f716d42db866a81f317d485540f78bea4332078c5f52119018e0318db48177050c297810101fe0b8418340b987960ad205bc20f016b09543fc40a58b8a029484284ff212d0296280850520fd020e2fa90f480cf071c4994063841e3bea021c3b5074e1bda01fc03f0d0a1c3c301403f95f61a1438786b10c46190c3688557123e0b9401f86fb0e7a050c22586aa807f1a143878afb0c461ac41a085f30bf6247c1728609046a190c368855702ce1914305814f07121a4436c851b0106018c0528121016a0ee41d586ef226204e42cd82bf068e019c05c803f024e02dc38080430e9e225a05bc871103a0c144d3818b129a257c4d18575097a05242a3404396a61c0407c874f0086262a01fc0b901ca070c07880bb007e105418288710e021d3c3398bb6807f1f1401f874f029607ac07d403f908620ec3a988ff01f200fc18280b714d902ee197874f107623fc1828759082902e62e585c90b8e02e4091844501e203dc45640b98946129424d8b9a816b048457d86850e1e1ac41a0864500c609d43118643014a1b442ab81670a36020c2f9891f05ca1824305814f0d221b6437a834700ce02e424985c70286111c2af855b01ca02d405d812702463b3c24d889c8177172c07880f7117602ec39140f78b96044437484a1092e19ca078c3a1008a044437440b9a4521b641a0851b014a03c416780f70166055c093827505d6057c2ad80b9024a04cc05d415f8286112c8fd40f181e20b34160832f110d055e2d983a902ca06e2078c14b01e203ee07d89f481e30c940f580f1147e28bc525894b0caa0c72078c0f110de124410a83a10222267c4d589950b4612620a5c97f16c2044450341218d0a1c3c35886230da2247c11a81bd0e4903ee58e811112e903c60af80f1135503de39c81570e9e0704421883b11fe03c420a818b0a2a06ac08885810d9e26c205cc0e501ee070405c81110b02052c20a88a3030e049c39c86790a7620e4421884500721f543a981c502420c940e0831b03d60f6c477818301f507165a78b750a3a1b3a0a5c1c10e6a0dfc1f1886910e221d443b87010e9e052c1ed832516e22d5c57e85a722b21c820a5c12116e20e8c53e412187320e6c1ce8a6e8173062c1f1886910e22c3c380874f017103de090814b144622d452489f701ee28220dec5b71485018e342891f0c46018c0de86f50b6e29120dec0630d0a1c3c35886230da208d434b41ab8a4214744c6418b97422f2c5b1892301ee2c7a0c3caaf174624c45978be9073e02dc28e873304b102e65db8a9f16c202e449041578cfa20e4421883b10ee1d4c47f81870afe055c20a4187915a0e8407c4157949e28241ce85a70c9e1c820a5c7050afe170451a8a2d13e6052c4e1412190d221c458787010e9e28bc50389c9116602e605b81aa80c71a1438786b115f60d0432286230c86155c28d80830be6247c17286090c161a4436c80b902ae124c2e9844b148a0c9c37781210316061c45d857f10e21c0403181bd057e19f45258a070d8228fa031d1fb000e002c031853b024a3cf20c3c70f0c46190c34285570c8a020c48f81570896174c52280b90d22061a0c5c70f0c46190c34286b10da2155c0b386450106247c1938a450be617ec11a86911ed6062c0c3c187028a09020c5d0cf01ca43c478f829308d627c20abc87d0c8a1c3c311864302ae04842ab86850d621b440a1855b038e14f40b38afb0682146c041844701ca02e42f985fb123e0b94304860b029e10fc12886910a761dc41f58517002204946e18f8503162fc40478ec282af1c3c31186430d0a1ac4368855702ce2bec1a086450a36020c0a1844701ca02e41a485f30bf6247c1728609046a182c0a786910db2055c1398263038a0fac43e8011014614ec182851710de04943e18585030e0ca46e183a1041e13a42738f550a3a24da194cf671ec63d841948eb88a2f3cdc2eb8f34860b0c142bf80f1146512660e087350d9a1e3428c8b9e888f1a1448f83b90b661bd2041c4b310fa020a05ccafb0d0a1c3c35883410c8a146c31185f3123e0b9430486430da2155c0b3860b029e02e420acb9d16b62c6448c80f7178102e6342870f0d62188c2f986090c861b442ab81670c16053c24c8ba312622f545e58b2f0a3a125c02182cd0172105422380f889331a143878afb0c461ac42f985fb123e0b9430482350c861b442ab81670c16)) (q (ReplayFast.packedGroup 6 0x1e1c0268a6b15e1018629a853100c1199600987a6824f16b40934653841e3732327c5ad0dc104fe2f0813e8c9719fc24745079a3605ca1bdc50706f519162dd87268c8742dc14590f08c234064872854521ad182e8be81f08b8f171c85d4603896e19a22e4c5010016003488f878322260fe42308088896b09a45e6447184aa449209ed18d0279045e08b89ce883301ec55e861501ba12dc00386ac874f106423785c907d102a601380a881730e9c05c836c873311c41cc4051895612d402845e989e226040c683e68bcb009c057417d8c4a22940ef817d0c8d160e03884ef0bca160c2df88c70151160e27785828bcb158c2c1c5dd1162160a2ebc42507cd0ea63128c5c874311cc1d04391875246120bec39102f9172e2e58293051a41ca2e5cef705163c1209ac41b0269171e32685c68b93000c00284390bda10322e3c69505261e7a256c5310a560eea090c02700e219a207fc0ff024212b402845858b9e174427b40df8a96037c37c44a998aa05e41b8443589de0c6c0a1843b0a8e003426c406789de02ac0338853099e102220dc4eb07f7106c1f3413587f604d421a831b08ee12a21fdc3fb0bda17c44aa84eb09de161420c85bf0286136423b800b082116162f68585081d163e2c786648b8b00a43a3409b8bba0eec2ac866480b30b84259809b00b204122e0c68f02160ba22dfc4eb063516de7918f290e363c9a2d8d1e5081516ae0bb85648b4f43641a890148b4713c434384d08b37114403d810902050fee2cd85090a0e112c23783fb01560f9a2cdc5090a0e112c21a85ed0b3610642c288bc8b371424283844b01560c6c37c4435826a0c6c21a458d80aa162601391788b0b000c1f44581909a1e1c57844a78bb6178427b83b388320fac1f3800307650d061a0885c8767129c45e410f8c5e04d401980770f2e11ec3a1810f0b5a159c5b488c9076515fe22584ef11ca17941f4457385160862218c5a508620f741f242cd804e0b321d9c3b3020a2cc41e18b148abf17e490645578a7a2f722a6c5f90ead0fce31280cd089e04d41f981df086a00141fd8c648a8f16b42da84348a7701dc3fe44a981be050a09bc3e707da12a409b452184d21fea28fc4f1007d146622b84f48a2b21648fc850d871a0b92220c351088113a6578916911b1139e2f784e3a2fe460c22244c18b5a336223cc4c722d22bc2220c5450881114e00c801b002636ea1c0c2ff07020bea18dc5550635112e22988a684330c6410c886a88433d4400d8e3e856b0c6452a821995be1b1a0afc7a1027103ee23c862b0bf215f42e1867f01f6117415a86e702be190c004844b08a628ac210814281f711e431580fb0b622f840048d7c842f085c10c8138897b10740d544b780ee113c47181df07da481c44284f6885b03b42f4433b885a0cec29b840e895f0fac8d383e889430d7c09c42a78fd6202c8ae404b85320a9c02583a5179906de28f81b689370d5409c44998a660eea13ac03504e9125627c91e889270d5403a87950271124603e840088fb13e462640a3800e00141b587ff1416159c0518170888f040c1f34445a31e1fd443044439af604241ca914f02e110ce23588311599105600a83e389fa138446643df89fa24fa1dac53d2315007e00f9178876300c442f4307860e0bea04fc09f14ed03a603980e8867b0cdc19e87b2875718cc092847307510dfe1e1837e86b301f4042869f090212e41558bc319321a74072432f851246a2193c46b02b9051e1ac8bb902630c7c09c40a7892a05a40b9858d0dbd01560058007001a11448b080690262015422180a719de106423d84771516050a098c00b067217b4219864a80cb17b4003800d028e0194034845116d20ea4308406582ae019419383ab0262136c19784e10762104c2fd842907be13fc48083b50fda39cc7338d970f0a0c6457843df82ae019419383ab0262136c19784e1076210a420985ed1f62003427e893f076a0d946cb43b580321e721d8ce6b20a6182421481771052378418088891f4d0cbe0ab8f55000e04c426d83ed089a0eac209800d028e0c9c03285ed0bf6109c0a18f3512021fb43c28145001a45b429e843d08fe3d447ae8d0f158104c61d58413064e055c0988f5507963d72098c32702ae0ec41da8131065e3b9a1dac3ab08260c9c1da83cb89fa20f21dac3270bda003473980190e8a1eb440891428763003400380b30cd10eae0038c64865f17b41d58f551cd64154412832e875700341d58e731eba00647d8874509fe20442608b090f750eae005800d09fa24fc0d1878922fe11840448f35065e393a193c10b139a17b40ab800b000e003482781470bee17ec8d8906320ca40d412d850506323bac1d48e6f1096006419343a9801a45840348b6907471e3c29883a188fe050a098c5fb20610196032810b130901962f681570016001c00681071fe617ec7fe8fef09fa24fc3c4917f13fa285c18c85eb14aa2bc4098820b00ca375a193c82f0f3a20b43dc8de5082604c4193439f86a21f02197c019119904ee197813a873b114434f439988fa050a1c3c8cf01810dfe17089b8868f3354208434397ae06d42de8410865f0d0c692432980321192150c2a102710c9e4108a54863b23ec3c0811c80af18cc36586bd1786015a18dc54b02850c1e42f82fe860b38cc12a8eea825b04b48cc81f284eb) (ReplayFast.packedGroup 6 0x45cc6d28da304b6364a3e0c20f08e111f66b187a7059a1a34317917308fa366c3b38e8888fb006c3e0876708fa042c70047c18afe42ea23ec46b0ece1eec23e8e008f6f006c00e8e408f4f1a34166862f1ac61e9c00b820f0ea21ebc3dc87c703e20c5c3db87c10dc21f0c12a81d90602214411c47c3a2e638d23e0c0170e8a1fc478583df1576113c00289908f6f005c107832f0ece1d14317867b0ce2430a3d3c7b70ea21e9c3e38dad1b1e09548b991491b691ede00d87a9803a36423d3c7450f0e19c4701479f89b621f2338c8110fe20f7c55d84c3000a2152125c0f30495156e0088668881717e43aa42cd94d217e4166410f8c5e1e5c2ad847b0ce200cc08781fb08151e3600d87a085f3008c25b40438d1a010a166ca690f1a0b3400d80171ac63672166c2f90bde0b3425d85f70f3e1e4c3bc82f88f3f07a402142f985f21e343cf47a184aa211a3cfc5f721523a4c12a87a100ee1e7a3d0c5f7215209543d08abd089e15441d085f5084e436c44283e68f4317dc854879f908e3c423c9c007096d0be617c83bf05991bbe442803e877f01dc55e844f03be154429e83a1084e1bba17cc64d0bde07a4021879285a7008c334404380fa18bc1b485e7235e0b4c15d83bf078232b402182f90e1e0c523c9c6f91e06113c3b383311bf91e3631787230f1318bc0bc4787908e0744197477f8a021d1a1d1c3a302f11c8e01383a282f301a4013845116d205e428543a380e201a48b08b6906560e8a166ca690bf215fc53482cd1d22113c391807d214e09542fb90d322921f1c4258f7a8e47006c2fb90d721a61c8c85382550662382410787f88e4746bc7e882810b471f7443544d186d2179c8d786410e450b362bf82cd0ec510c621885a287bb0b241ee84d08a8f001429485468aff15842ee8d7b0a5218bc20080050a8f113c2a3857e8ee300bc00f4767841e21b45c547638bea43523acd02b0bfa40623a9d0190c02401a3a3c31910d61edc2f785ed22a61f9a3a1c06f1a6d1ce601186728e6b00743a24591804e1642399c2930ee9127e03a8493093e0e52331c6630a2a1dea331c5a50cc51cbe1b4919123f11c9600e88cc8a871a048bb43bd854a05342be83bd1952150a391c0430dee1cf4397472180624612181c30306391c7e91189ca8e1b004c72c42838c4e0a0a382c031053a23a2306c46108261832380c01d0ea10a161429200815f009c22f826f099602bc40b83ec8df700cc0a746f9837e241488981d122691bd61a487f68de313f491246efa3960f9a20dc43f06610f9627e8130858b13c41f282c507ce16b46b640678be6055c20e86350d02106c03383e68ddb083c374c7dd14a91b9e6b0914b0de2265a16bc023005e0b5a370c7dd226908be8bd822f03851b3e27e86ce8ae71c6c2b946df8d122bb2368c68911c112162428bee8d931a1c576466b8502082c1de834d0e321b24362440f86021ea21fec68d23a10a161b483fd05f9099e26d853d1af5062e019818b081d05361de8b5d0af901163358267043a40843689013008a13f433582670916376c040814d0826397c14283f68da319ac133821d08551ab628085808d5713fc367466b9fea19ac3558267010e376c7fa80170d591b3e01386cd88be20fa361caa70fd91ab613380871bb617ec8108045202613f425d86890d5a3d2c7d088c50a2223848e88133203a408c2c0871b062e26943f287288d5b099c0438ddb0bf6011427e86891e963e8447091d1203a408c2c08317040e000c09845818b0223c2355c267008a12ec20e80350c022ddc3f784f30de218d41f3469d88b60f9a33ec8f3055119be2908cb904d2184c2ca42678cde2244133466f9fea099c022902110fa108c26d9013098620443a2801d1e95099e810866f1bb619f480f826720263d2c20a804484cf00a4801804512e6053c26d80331f42023476d850105260a2480e900d119a099c0098e5e8cfb00a46ed9003008a00ec56e8f4b1432082c2f5466fa006376c81080451fea083c7a58fa10bd7140418c8af10a37466452a449f8096093a249c1a106be124a1a0c46b0526127a098c8cd10aa1e72089c28b0ad501361b482ce808b0d04448804d202640846ed901b02620eec2ee85870d1e0d047a580450bf61e6410e91371f4214140998695203e00a42d08c6d0dae044c4d086931345011681090030bd6406c1a08f4b009a404c6ed81310776136c01482b31f420c04282804486f72f3c57843419fea04c480d83bb09e219aa098c67d00520dec33785fb043a2b9c6c08c6d0682186416f866f0a360c84098469587fe1efa33ecff506f619aa28dc66f20361ecc1cb867d0f3215e428d8c688cfb406c3378ff50cd6042c34783ff05224732339c3ff0b4a101a337d00306f6406c347810b1e9619bc01482b3085e0c0426d867309f2013480988911bb63e84022c11d008a1dfa339c5eb204119be80f85f51fe917ae18c8fa0896304cc2f5437ba03613c40268d7b0a3e23da0c5c37b0819013680d85f9138e1a3c20e8235009a25cc0148b5109e213ac03384b106561984204404d9f423d2c2118ddb204217e47fa804d20061f7c0c5404d8632083c02683ff0cd717d480f418b8bea407c0ab84f107fe07b420e80d703160f9a159c7b305660e52306c1c30b861b24361453188c218320bfc41302fd01360f887b90ece))) (q (q (ReplayFast.packedGroup 6 0xf478f84fd119a136c01f8f1d07c63afa142c03d050a028a172c5f521dd0b3e2fa90b4850b1a34142863106d2480417e8317160a17d433d82e50e1e43ba142c68d0ea2142c3a28811041a42d485b83e31ee1083601f84db098642da0c4c06f022504d6017800e82271a3414240a3807a044c09a80a30bea3c7209ac113007a3c32089c03d15f2010e3a8804281b31a1416740438d1a19ec8658b050a160c5c02140b7a1620c5c90040a38bf21942021d201214900f6021803d0d161584317876d09b2135c2a3836e80cb11ac3dd403d807a010c06c806501463fda01ec04301b200f42dd8ff6812b01dc0ef40438086028c02180770c5e02542b0868b10ae15dc21e911908fe163c1ee4095808602dc06c862f012a403c08987231cc1044e346862f022645cc81240438f121f2c05b8043026a1e847134135816e010c3d0878a821f113c09a4043816e07a43e2801b021e07a406c80430ac2177427c844f10322392087c1e9016e036402185610312402c2fc8a408087010c80740d98eb60362077c46b0516211c3ae8745065e06fc5828253073620dc106876f226603bc06040d98f9603643d38e59021e00647a2410f8e8a1fc440887a701b2043c11d800502ca3ff2087c7cb01b21e9c3058ff281b31f2c3ac84bb0f26043c34680d90eb201dc3d3862f02f60efc6ca820f094644d48b98e6289471ee42518e64877f0efc3ac410f8eb2025406c87a7089e01dc3178bb1087214f42309171202103663ac87a709760be40878f491bb20d942a840a3820e159c4ab807701460dac06c8d508eef11ac3bb850a8eb31f2c3ac87a703d2389c3e2878b851215c46b18d948eb31f2c3ac87a70f421f4c03e878a8f43006c12a87a10ea21f1c8a48edf175a17d4770478b80361e2a2ddc07b0ace255c31785ba8fa71d6400d874510221fc43d3878b000a059480847598eb21f2e2278a0a8eb3182c3ac47c58086396a305c62f0c151d663d3862f03d2397476c8f9f0036010c0df900b222609545cc8a010eb2458a2ddc1070b751bf618c8b048b771a341b587c50b761bf23e2d22906d620ac0b947c3832e040a3aec2890eb91e2e3a2878a8f5f204411d47a7897601923c6cde9002a3d723c5c8110deb1fc411d46718012053a2e6cee701f63bb2293ce6b01f639c2166d03f01f64112032c03d0c5e1c8c01e8793016e019401e8095208639bc346862f02f6379400986eb22e6418a04ac2cd0ef101960a2803d00ca18bc054406580ca025401e44fb9ce200647ad44e788a6365c00a8e3c8947455c8c984fd0f15105e73480131bbd02563468077016e18bc3b68779012a128c20b917309ce0f7c8bf8527002639c427d8e4e8a4f379c6e884fb851621aa273cde9002639ca20bc62f016e1a343b68416894718bc05b868d0eda05ea04ac76d00ee39a40bd90491bbe02541ef44178e8a1d441ef85e70cf641a2032c06500790ff63338bf11f4d019634680b70c5e302c2e6905122c61c8c0328e6b02f61de46f0903f0483004c37541a385161bd43e7403d8f1200f20b0c7450ce100f60f48043016e00f4737904307fa212c7ac403d8a4e02dc317868d0eda00f477291731dde3bb433885e70e8a464c8ab801102c900f631780b70d1a1db436c81a3007a19ec31780b70d1a1db48b1906909ce19c201ec28908d6179c8c981610ea222fc1fc83f50182030c27d803d0946105c3f988770482197427188368edb01942f941a39cd245cc824904509fa19c423581a30e8a136c009887d1bbd0ff634680b707fa247c03285e720c51bde73480191ea5149e0f48043016e18bc37b85268b9b18bc2e646f78c16199e73580191ea9149e05b862f0ea2149c305c5f922c5149e3e387b90c5e3b9c81f868d22c60194222450b8f721f1c222447d81fa0182218c3190a0a182a1c8c2890bce11ac0b08b7a81970a2c2d140a980e2009c2288b690656142c1c880cb015102de05b80710c5e0514013845116d20cac28580a90862032c1c844318f1202da166c0070a4e12da05bc0b700ee11f421882cc8477113c0ef8abd0a7a118411d43bf80360efa2a8c81100ee18bc227805f03be154429d81430a7a109c37b44318f261de2166c0b70cce0b342938e47016e149c33382cd086218bc00e87510f721a348b98ea91d4a0a2c2f3886b137910c63178e870ac210c42fa8e8a8def2a5c1f342cd8dee1a3433380b7059a18bc8b984bb00ee1db400e87450ea20f7c75787930bcd1db63778e4a8def199c05b82cd00ee3a34377c1df157a14f423091708ccf02dc33386f704aa149c346862f22e61db442587c70bea452437790fa8edb044c7c746f78a4e17d437790bc8ccf0b3405b801b0ea21f1c333825522921a34317807700361d141ef87490eda1d443dc87af097645cc37b8e21041e07c40ec8317060212dc0038bb88def0cc421f91231f2d199e317868d00ee006c3a283df0ea21ee425d8d631c06083c0f88317096e077c0038f750a7a0bfc320c3492315179e3e387b905161bd488640b783d2010c05b455780fa11f62278576808701f4317868d14d20da42f391af008635bc32086670ded087e2ab84c482cb130c42a8aba816f18bc34687a708fa05946b191730afe38cc6d980b71e4505967168f070ac2042c0f6821f1d763c2426d816488fb0b346b1847d05121e342b8868d0c5e) (ReplayFast.packedGroup 6 0x186030837487a3008c20f802f09e60dd425983d08177008c20f802f00ce2db420685b50fde178405d441180e6019c20880e1035e335205dc52f0bb202ea345ce151fbe20bc7c541c7838e0a5a33cc3170b0114263cc83210a1119ae18c85808cc73e344178fe08c8700cc14e837f118515f673a85731ce1086638d821888bb0f6c4228678815715f422e85c280cf019c01985f9021e1074055887883172df43228410825b09443b940ab831602ac34e410f806604b2033c10f00cd119e32c84670e9d04f6085868f0279182e31282348b770d44544459b96fa467c393458f8ac601ec200457786a241822b3c5370c310f062c780150032368a1c0c5770acd0db617f8c2102d90c5617d8381062a0f041b6458f9c92004c6e344e79c7e004c6de43d182020f441708ae106f9114e2738453002e1ea22c1c5831b5200746d34583802e005475b4577802a00646c945679b72004c71d45619bf6004c740455f9bba00547a845519cea004c6f545158c4e0932224c67f08910dce42687b90a19019e34786db06e6019c224450d863221ac3358a54828f0c7c19081470a1a04e2284c1dd02720c341aa839489b30c5c40a40678bf2019a21ac4eb086911b62e7846c895312a41f444d1804e160a264c44f075105f6227817c86ff0b541bf44038b9e100a24fc627093d11262fc86e6826f112409b40ff824203fa055c4eb015512d62b1859a828f478c0a343e18b5a0f82160c00305810e8e01383a2889b189c25a4091889e024206fc44d01bd09d63008274892318cc248414b8992052a1d3c449074d010e0e7804286e717e41ff837288fb17e4576424d838a09341d6852488db042c2a7846d1af5100e2c584031af511b62c9872a86e721e406b84f10a120ecc24642ed88be2e941f6841309b60f2a096c4751179013600580070099028e3e8846c809b11f41b94043814600f40268043025a17d408590e8825b020c0ab812d09fa17d40068a6106d246bc2b08fdc825b00347e78a6106d246bc28085608087028c01e80430cf604b40518043009a00f4176854d059e17d437c90ee85db3e2c00e887d09b6055c07b872d1fbd04b608590ea8087028c01e804313a6007409640438146055c0268043007a03dc176867b0a9a1542176c4fd10fa136c28a412d8cf60bb2026c0a3007a013426c86310abe159c26889d3001a042c8d78e0f21d6284c1408505063204cc09644d1807a028c02684d9175a1a1426883308acf042c86444d993a600745d682ed821642c487390eb0196284a026c0a3020e00f426c854d09761a1402682ec8ac30a043a342ed89b20bb40518bad007a15462a8820f000e151c370813109fa43c22a8ce110df237fa2a6c01d002e370a2a3cf71216e17ac7e244d990fa13cc26d842906620bb40518bad0d0a010c01e84d909a318c400684d089b3136427e8515898620242e487251e79136685b86430ad60dcc75042ed8146010c01e82ed02ae135e7e78e07041e3de42f590ce85db002c0038157066221f42148bab087e13cc1b983751ef23a3c075801d05d9128e0398334887b13fc098438d8dd63862106c5f51b91028e1068043034600f41c680a2873717d47ca438da35a1a2c1c686eb0a3e0b921c6c5f50a3e42d21b5c5f51efd028e01e80a30ea21a3433d90b10bce439a19ac02b22d5028e051820d802e007400d803d008639146bc8dc281471a3401e80a306d61d442f38335071a247c7ed8e11041e17ac106438d8d1a247c3a288110fe2008c0b2820c86d71a343118af922e61bac8654335962e3e1a106c6eb21e1028e02180a30036007400b81a31c8235e46df40a3807a010c0d180a3059e010c0d1803d0e8a204410641a380ea044a0c4c01b003a391a077c107008902f600e801b1c4902de0cb8bea80871a3448f8043007a01143ff922906d602dc19a868d23220e3418a40b78c461a34387870881472be485240438086042c021803d014602dc05e801d1d7d02f600681e90cf63b3c78d80bd0b463c7a05ec281235e172a05bc67b016e00747c389d31e7a11ac1cd40b78e8a20443f8867b000e02dc0b290f112ba3f7a05bcfd912ba439a051c043007a002c00380a3029e3c32051c0a30072055c25140a38cf602dc00580070ea21d243dc91b5029e381c7e790cb0852066414980bd16e5010e01e80431d7e0074051868b03121d443dc8f050346247c78d404381de005c00e8043007a370a077c0a3008610f48d681bf222600f4077820f0ece47f40c490b281df00f4708818901de37fa251ce070ece17d48658bad219910f6051854d014646b402180a30d161d441ee850b21521d9c6fe439189f2316a021c0a30312010c051803d087a00743458f71235a3cf41c88f86887b010c051803d235a1d44345850b1f8a257485940438086153405140438086007400d91eb1c85010e01e804287bb18c433140438846010a0c4c77b0c621a2c48f872f0e1e1452051c1890146007401e8ebe877f17d47f241d78bea44020c4c1d7007a028c00e801b03110e6e1498b7b237624220c4c1891c89075e01e80a3003a3dc40eac1d703aa44921b7c5f51c250a162fa8fdc816f006c00880b7139e108c22f8d9e816f3a3c8f58e068147028c01e80b71e31092e12585d4816f00f405186230d1a1d4405b917321cd02de34685e7016e2c12051c0a3050a)) (q (ReplayFast.packedGroup 6 0x23cc69545418a0a419226fc62516ed11a62fd8b7680931d943c182810091118e23583e3851a050204ac03124350236046809520b50ec600a8f5a811b0254046904087471414335408d811a042c1d1808d0d1e025404383b120650e8e04680951bc60f8c7d48f57002a06fc88f905f0a0a0c9c4178ee9062e00c41d143e38d1e0f8a1d1c5fb1129023604a9059074641647d4808720660a2c43e84db011a417a1d8cf570dd600648f58e6c874702546f183a3000e3d5c7d4801508790e8e04a8de31f520ec481984630d120e8a1d8c3b108c741747ab844796f226a21d8cf570d1213fc00a882f0f920c5c2358d2b05fe3ba42fd83b087e311ac14686be87c740cc1d1cf5701d70054375404988c203a4071819701d604ac1f880488283004c0a0439f80323d5a19fc33f1bd50e3e18b828117890cfe00a8f5e863717a422781df02fa014418d85bf05a7109c1f3418d89fa113c3778005107d038603d86ee81471d848a3409581c2028c04a833f0bf6021c534839f004e01a4209818d071e3d6c83482d31bcd0e3e8b084db00d2104c013838f1ebe41bc6f582d389fa0b4a1c7c38f1f6213f438d84411f3906368318f591fee419c8328de5031a0054775879d175e14144e6439f8bf629a40438453073e1d1c1d18ff90e5a41aa1d1c4fd010e114c2fd83a31ebe37ac73a83e3037e1d3c83687830006001c5bb82911f660c5c57843a389fa021c22985fb0e3611047a28e591bae2bac1f1884d0e9e3fec4788003000e1bfc5bb439fa0c63d647fb906720ca39bc0c683510e463baa19fc0e1014602547a98ff12092410c2fd808714d2377c82580150e590386051810700f645d41f7809501c2418c8348de71f5a347c1d18f5b0266005419f8e7081c3028c083807b22ea1f2c04a80e120ce41bc7d98deb073e0e8e0349161082622821cfcf5f0266005427e8e75067f19940cb844681c31d6c04a80a300f60cfc070839f0dde3d721cfc09501460cfc070810700f645d4377845300f637a47398fb109fe04cc8ea87c90cca14f42308197020610da070c10700f645d422985fb1eb241947378de50dc63bac0188baf1f5614142c08133034e0c5c3328461060e0824103819701c217c459880590a750cfe03d809520921bbc821424185fe0cfc1b087291349028e04a80a3007a18bc7a8903520760e8c733801909fa1d143ac874e814702540518f5f20ce41bc27e82411cea29640138deb05a70054098424180321d3c3a280050c4a24fa051c09501460b4c1208a5900d2458420984db073e418c1e59068873f0e7c1458463079611167ae8ffd088a37a2231cf591fee3794222c0150e7d090604a80a304823fe483184fb0e5a41a2120c09501460b4c1cf8241000e11143a384fd0afa1c243a78f34888b273438490648483025405182d304820e7e7f790350eda40ea120cd630516114c39f8ff71cb23ff46eb8f4504821d743448ffa85a740bc7a98ff12092410c01e84fd2096031c4049153223e0ca455d8e69082601a2052c47f1181028e3ad8095020e1f2c1cf807b014a40dc6818d01208a3d6c83184fb20d613f43dd879d119a48943a281bf0ea2147424b84df0a8224fc88987c70f4617c422280a2814b02543e5839f028a1a4c0528f5f20ce34246858e7509fa00643dd879d119a489423484630a3a137c2a440a5814a3d443848f34814b01ec08380a502f60b4a052c10700f60fbc229872b206a02946ee8fa311f604cc2238785032e04aa395c10700f61c247d58dd109fa0d9437585f1127d1c2628285728afb399c7378e4f09fa15f2371c46b051a1afc27e85051f551a4e397902e888f13f43ce88cd244a104c26d853d088d179e23582930d7d0e7e03d90651eba0e7c739806922c2104c26d838f1f610e7e00c827ba28e1d1488f87ae812b1a3c47a8094831b11ac1cf409587de0634268810b0d1e15fc13d9037208a3d6c7fc8e7120d6212c1a8850b23163bb429e809484f709ec2bf83ef031a134434986e30d1e042c384872b0bce3d4481e8ee306a21c8e03b81a92315179e085868f0bce212c3918eb68e57399c71487238bce05ec395470988d60e7c81e87231ebd1b8e2bf868f1fde3ffc3718ed500ee189422785e902fa17cc29d8605086a0f9a371c10b0d1e138c41b86608d27042c8178f531cd2412c7f8884b0e3620d442688650cc23b9403b8625080214f48c586e306920e5c18b86c50d8e1a4c27c8c5b208d1986235873284f71344085868f20763d748248e730e1241a20c6c10b00f6163c2b186db1af617740f684ef04f610dc2da848f031a12ac330476f88d622fa301c007001a180a3b6c4fd0e361102153d11d054d1bfe18b82908dab1c6c32b86e30cee1bfc45245e9889e13c42d280df0bd10c5618a839689db1a3c276830b0daa1ad20c3c18709951cbe82190490e5e1bba3aec01907c5061e22a883304de061c3244759800a24fa3a7c01902611d1e7ae906f1ffa39cc392854523151cbe038803d2096412460086f70e5b1514378472b88a61d42392d06f06a23ff22f4c5e9157918a631483e88e47179c4258e748db7158c6bd85dd0a5201ec277827b0db5134622884d122c11c2642585e68dcf189403b83a10dc3112c21c46db874210da338c43f109114be146856a89670014338435b86b606540b5440d883a2e921bac011029d) (q (ReplayFast.packedGroup 6 0xd466a85b908f629742c68110882307dc14ad0612082417c022912906a235347d441f7806a18045fe8295057a11ec03b85f117ce0c1c29584e50a1e190c2cf85ad03ee10da04bc05b20c23d5c01a8d510022180404b416b93f623c204bc10720be128c6f18fa90a021604466831709c20c1c344905c80b700d408380731aa2180415e847b17ce1044295805b0a1e15740d78041012e05aa054c26b015241321fec4a305f30404375425d8202199c00fc02d003d02a613580a9007a40c40d4c62f02b31a348e6415386a21eac3e3879b22ae054c0c8811514e102a613580572062413405481591fe606a43198ee702f2199c82a86fd1f4d06a60d4904e8153015c135904d2062415c82781591fe615140d48633015208661fe90548353415c2a2903f01aa41520acc26b209a015c818904f20ae05641b381db1f4e4154140910b04310566135805720ae413c82a826b207e40c47d388250ae5015e13580572099023e15181590be2149202bc26b0352021c13580571dce413c6f08101011e14f420f8fa680af180c02b41a9a0ae413c81f81a91dce0a3417c802d004609747f983510a8a2d3482a425d820e097217ccee7051a04043a2873f1fe601ec82a883719d21dd20d4c2f9209e04040d4441f97e241520d4d05500ee3e9c0d48bf082df05bc1f643e39dd2378c82083e31cd90fee01184cc813301e4033809883f301f40fc846f07c3180420f857b22e90736319807d006a07341e2858d0502118437a43d9806618cc23d879707c233421e6d15b237e21ca1b8d15306510d6e736865f08c233ac05f819702e616bc2b4417380f20d6c0b941fb806a18041d3858d039a07e423b87db03f6154c1e6814307b20fea0fdc477074e01e41b8810303f615ea0a0c0350c023bc48308deb0b1a07340fc8e75050211840a043d18c66302a1bec0a120c1023e1b886cb087e11442308e6b011e12fc0a042e19ea600546ef42c9859200d408042c988a61634080cf55002a3782030c02f00f60e9c011841f0b1a003c16486af00c20f4408084af05c214d41be4473804e11444e743f387e621e213ac07b07e6077c13a80cc88b30fcc46543dda0963bc46f58e75051a33a40a043b7826620b424a831c84d7057412d868f011a416c31984910b821344126853d069239c47ad918b1ff10576135825b021602340ae81130ef20eda0aec3dd02ba096c347808d04662e5c8e643dd84d6023412d810b0022056c1dc84d108a50f1e34785148757061c24885550a961b9c276849e82b30a8c12681c50e9a32d42f6832102b2178a135c25b011a0f7422c826b078d05761d5906120661b9482f815d1f51116613584590dca417c0d38fa888b3096c347808d07bf18cc8e643c7875641848198ee907be417a135c3c708e6116412d808d00ea042c19a826b0ed911ce12d808d1f523cd436d849109a217047ce853d0c82393a22cc08d04b6088482f43b18762379a1efc7150cc102663198098878f0234141c5fb05050ee68e48de2876f01bc1cf43ab84b602341f7807d05b90e0e22c84f485bb17a4395426b811a088412d41878c4e061a110c07d03be1854227854b0dce13ac16940998ac61f841e39119091e165c25a40578c6601f46c38031175e0a8c02b8d730a4a0e0c4dc847305ba02640828221027103ce319883304de115440680f30159096e12d905b04b6418c046807d0a623eb212dc25b001a0234083826b0c0601141d590590dca13fc48487eb0fda3ba48da915316f6031c14091af20c10eae30183ab20b10136209804c8757180c135808d020e011400683ab076e0da48d78a61050240cc3bf905e876f13fc888905f098e20242e49032875713fc02283ef054646bc82f85112222060459091710caa11845e983b70d790e8e43e811084d709ac7d4404d809a0b22135cf35139a001c046826b09523b1c2288e4f0032019427e8fb084d702343198f35139a00341d58e4f00321d141ef8fb084b7023412d826b034648042ef87790dca3bac18b80451f5606642a08bd084d7096c04681a32402177c3bc86e5062e011413584ff17a20664774426b8ef23ea212dc26b04b641620aec50506321b0c0ae425b84d60ee41d18eeb0d2640d412d90648d2702346c38eeb08d60234319906707de419428887290a0a1c6c349828103b614940d98ff703322a921d1c3b9011a01f41359067066a3794371903520ca0e8c7ac46e38bf63d1a1dccfab04d70ee43998759011a417c371826b066a1db66f1906120660e8c7ab43b98eb21ccc046826b00ea1db2135c3ef0a22417c27f808d02c61b9413590610a7a44a438d853f07722ef23b6d1751bc6417c27f82a30062003c83080111eae1db42c08525062e17b419646e380ea1b8a3b6d12924491d667d487338e661d62298c1df0a622af23acc08d00fa1bbc7d847578d1209323a7c0131cd91cce046870980fa1c240d48bf88e5f01e48ba45d580323d7a2d4c02708be2e94137880d0b521752395cabd0c2a1c8e0be8051091d049609285888e1301f467446f582823962372c46b1dd10e7e1cf8e6c897f0a041288d72858319b43a291530de909ae25f8ee8824b1144092826b06e244f416046e3a0be13f477490610bce40ca349c5050d7d19ae2fd87568ccb0664235828d237a0fe22dfc5bb1f3903d61a880f50dc915f60cb8d268a93) (ReplayFast.packedGroup 6 0x1414401414189fe11e209ec25b024b0ac40a68c74820309542d540959fa6437c86e90170a8a2fc2030cbaf00c2040402b809500221c8409290d9214e405474883511a6904963908baf00c2040402b80f50bf6025403b803103be18542278abd0a7a15b4230858b0b0e229404883e70cee094413f83890c1e184c09286b9040a2eec1408501098e20244058761223a196c86f90a90192405a092d0190c2242b48728f810b563a5a04cc5fb16ee04941484095975e01840808057012a17d404c90d4812b128c3908baf00c2040402b8031012a3f4c8548f7d21ba3a4c7058501105e0e3c2b54095806204042518721175e018402b80770c4a077c2278abd0132025429e8461084e0f9c26d84c51016218c40487610bea438436a90e280af015c828412586420c7c06a4101975e018413585fb0c4a2ddc5d7801100ee2af42308101077e17d40d39100820314c42fa86ef1fd503d62fd870481ab0ccc33e40a98ace186a030c5ff00ee120415880610d3d026631280310e42128c2278095110a0b4a04bc4f307cd025603b809508fe0e842258ac2812b01dc02086e080c300c40718059040900be326815d005e019c0308095206200f4826409580c219ac01740618c9a057401780671eaa415c0308097015202647f9864d00ce05748268095092239ac2a580f28153025c01780670c9a05740308ee701323fcc826868f0216019c12e82e909220d2429e81551f4d026604b802f00ce19340ae80610132413204bc02f00ce19340ae80611dce3d54347810b207e025c818850b0152212c2688e6a8153019c326815d2099025e01780670c9a05740308ee7207e415c085904d04ba0de42dd8ff2812b1934033815d0d1e042c82682e9092241541a4853d07990186030802f00ce19340ae8f55012a3fcc033864d02ba4134347810b00ce19340ae82e909220d2429e918b075639aa04ac3c7005d018601780670c9a0574347810b207e018481880951af2199c37540958c9a00bc347810b00ce057417c4061805e019c326815d20ae40fc0308ff306a23d540859055012a35e473583cd0a7a17746bd904d0a5201dc4468512812b00bc033864d02ba415c82a871b0b3600c481f80611fe60d447aa8de102023e9c09e8133130e1cfc07a81b7050214f4826919b232d0186326815d005e019c81f8061206219340ae802f00ce1a3c08583fc80c319340ae802f00ce3d54033864d02ba415c82a871b012a0044347810b094637847d3882710ca018418b87b305fe0c041a4831d04ce21ca030c827109a042c033882f076e1b1427c869b18b6414a017c02f01aa4162017c64d01520184488864d012e035402282bd005d0356326837c805f193401740618c9a02a457c8060816f140409780b717e100be06a809700c202a40a0802f008a06048948ee92066180401a905f03161c6c7d4834303322ab2017c0a900c203540a080970c6601f40e68545058e000c0058035005e07e4092845104950b1e2c681f90c021d520fccee31cce3e8c0a88f50839b0e9c03e86331fde07341f083c4839b3fbc76a81cd1bad050681e90610c0200d40fc814081ab035404b80a900c20f6402282bda0c23ea482f81fb863205ae280816b018d035604b80a900c20f643549032812f02a404b806102a60b5c08680d520c1054e2f685ef049903566f18f571f52417c18c86ac812f02a404b80cb821a40ca04bc061020e02a401a808f012e01e48ba881f1dd20d6c6f14097811e07ec054406180c20df482c40618152018404b904b1fe2410406582e1052a1bda065c74510220af40c84097812e0b2403083dd0196054c7a2854501aa3d720a9c0cb0152025c164806107ba054c163834b064a0cfc02a8746869744a421f433f864a1d1c3b8878c864b107c21b42c785160cbc3a28847160a2a2439f8325058e20dc1a5834f199e334c1ed88451ffa33b4233877482a73b542a28152819702a47af90610196006419f8e75052b00bc2c640cb812e0b2403080cb05290f7681e8fef1dc60d442a2828d169a40ea030c06106fa4102075c6890469018604b82c9015203ac03083dd083e0df482f43dd9f520df6054810d821a0fca030c107015240cc7a88ee300f601846ee855f15120d247d1813308ca1e1481d83e30a0214f45f6812a81d7041c7af9061207a01ec03083dd1bd603ac2c6802708a217c431442c98592025c054837d014241021bec0a908220df423b828b083e417c52e844488ef40ec7f7846f8a8a0442208c0a906fa10dc208443f808a035482f44379f3a2d647d843e397e240ea065d03d019641ba164c0a9012e0b247a9904b205e41047d2904908f6140418c858118450b26054809705920f8c208841f0142417a20fc5010ae51046050903287c702a40508fa8859300cc6a88011207a0a2c7d985a320dd04461a88d4c817700d4300849d0082335204bc097022202ec774906120820114894828d06a22d3482f40bb8222025c05480350c02062c1a180bb20963b948248ff11f4a1c6c280854503322a945f88aad0022130205dc0a9012e044413580ba852b3ecc7638f9d16de3ec205dc0350c02163405d82c9052a1d1c28088cd057b136c06642959f6616fc7634111812e02a40838111006a180440f80bb07c6118432f42758d12182a088c2750151025e054809708220a5430082bd08f6))))) (q (q (q (ReplayFast.packedGroup 6 0x2ddc12341f988b200d406b841d119607e42da8c51012e143a104c44f0c42091410442f58baa39d2104c5ff0411087e63283ed0826136c10f42eb9d3a1dbc75042e989fe13f47ef421f8e8a1eb4408821e85c701ec33442e1804e117c15f83ec85931fc44088164853f0a7c0a681c0852309541484223844604e2163c4fd037e1eec3ce8ae50c190af62138096856f141403242b188d643ba151c07b048d0a46235828d070e22e2142c55700fa0c6a141ca6321dd09fe1f290f484cf01948784209829a0822130c62b02f10426084872e84bb433412dcb950305092e38c85c2826f091c03e85fb0be60ef430a8abd091e04dc21280510d46185a123c17d0c2a2af4028864a839301f40e442458cfe0b8a0bfc5a902fd090e01384cc83f300d430080671196035c2538c4483ef00bc1d841cd8e9e378a0dbc02f1eb5069e00d801d1c89062e29683e70d6218e48e641838d0e47320bfc01b002e367a09dc02f20b5012631b804881f3007400b8dc481ab03e481f403f8c461a1401f870f0e7a0d72047c02f20a1015e00e81a680930a0c024815700ad01ae017906280af012406a8057011e42c402b806b011e0124083804521da43244e9801d06a2284c38087450f8e1fc44008e9b21d605fc5d2405780ae055c024412f805e41aa088c5fb0dbd015e141805681ab17fc63a82f511c1015e0248107011e015c02287bd209a43448528f79020203541588c75062e0c840db40d5811e015c02481070f7a434402290a51f9e432c08890ce80af03540478049020e003401880450a8a015c09d82b10bfe31d419089b9025e006c00e854d01fa391209dc0d50092041c04780450a8a015c006803102763dc479e835109fe475488d8bf9003615340cb8461056e391209dc08f01aa012408380450a8a015c00e91d501aa0124083808f008a15147e28fdb06a20f547ef40578092041c04780452082015c1588c75062e0c8409d40d58092023c8308f8d1fc2007406a416b803a47520aec01b003a390a0a0c01b003a393209ec191243a0322094c4fd09fe395a06ac0070879023e3c9804880d7096c827406189fa3faa02dc5fb011e01d41518031065a178c48d832106fe091409c85f106aa0bf41c4824680af096c02b404985060124030805b1f0a012402d806121620124130805b00c2439c024805b00c200bc0358045003a016c0ae90ec817704cc094406b80b6180401887211d3617d4874856b0d120a04183891b01a90186024826100b602ec02280611ee23e2c7c38f8d0a8a044479e40618092016c05d804500621804130806100d642cc85b90b90bea42d43448307062e05ac7e2406b808a007409e8545020201ac5f88140827b43e47f085010e420bac09e412b8bea43da05dc04900b6018413080bb1ee2016c7c58f871f1a3cf42808721094639146e1886d0ad621341408a0f11e102ee024806105d6016c0c580310c021c8405d8483030604ac2b485d9083a1fba0c1c0310bea060c709412b8e421804018813311f61e14039841d00a61fbc27c8cef02561f0c1f3418b806218042fa8fdd03071a24183831f01ab0c8406a413d9d46385c2b58a110cc502562fa8f9a80b7016c0fb40618092098401789d520b501260308049012a413c86c90a71ef6060c02287bd020204f20c1c049012a413c0c18321063e17d406a90d4830700c42fd83070d121d8a09ec7211d2102560308049214a0124030813d012a062c3de8f7918ea0c840228317056217d40c18101036f433c7e78e8f1656236c70341838bfe1b44871409580c2012409e8183031601143de80951efa3e040888f3a812b00740808095036e04443908e50836f1c8474b418b80c2012409e80310bea06dc866418380c2012409e8f8321ca00740c187bd17e23f5a0c1c0310bea06dc871413da0aa3d5402b82b118ea0c5c7d38b2b03063782035c7211ca50126030806b21620184024806b008a04f48768f85003a05763a887c70e42032412a8e9a827b0184024825b1fee44a47ac9067056231d41a8815d0642236c09e415d84b6057463a413da31639ba035c08700c20124035813d216e42e4022854d0e5904f60358061208104be8ea813c80d70184024806b010e00c4022854d025e43e47c58545020205063908ea0825f1cb470b8f8d025e105418b90f70d1217ec183412f89fa198c70b406b80920184018825b22520ac40c1812f00d6090c8ea86f11f6104ee8308f571f520d440a08de32316236c736412f88a61bc43a3404980e60cd40978c75062e0ac4018807304860124030813b217e04947e3413b98ea00c42ff82b112363f1427f8321062e3dc46ff84e9216a035607a80d4825f0124030851121623f1427f90b3216e42e47b88dff0e36160409983170bf600c409d8209060e2694156887e824b14140d38867025d01260928048827b1b4414240498946062c0308049027906de07a8098809300c403982431f0a383c7ec90eb006201243908e9a809304cc03991470ad601240d341af835e15a40b8418b827a01840398335006201cc121803101ea01cc390809903160c5c5e282810399062e0db81f90502062c27f856b04963a820fcc5fb178a246c199828509fe07e2125ce9d1b3e160472241f9816e1a2a0e6c56b0e0d06de70b8fe11f1a04cc27f882c831715ac729415d9eb20c5c6f28fab105e) (ReplayFast.packedGroup 6 0x34c061816081a73fcc81f80ff20ad030e20b855101fe1c346eb40c18da24172036c26b011d015e00f826b03f2023a00fc06d0412007c02b82411d9d015e00f806d048203dc0608f1f1e363c8475f85050bea3c7439c83ff0bf6015c6d840c181ee01b400f810b00ce3c547888f171d7a17d4789873907fe316c2fd8daf09f2015e33c8894803f007c8ee806c803f007c120806d00ae3f6c2fa80c1021601941c88fdc8183007479e40578482007c036810b00ae13e462d85050105015e02b824100da04240a2801f0182042c06185f521de3e1c1ff81830dfe20ba061c0871c210306085846b051a476c06984330fd646d488e80c3018222e40d2825304aa051c1a983f10bea3a8412190f4828f1294168892f0fb104261208057003e0114084850521e20664235828d130615ac0918ea08213007c120804500ae01b433280f70212004400e867307350426332868f0f3a104c16285f50505015e00f806d00ae09040a390b70d1e042c1b381c50e9a01e46c2832108da042427c85dd0ab220ac0ff816882131a3c0e2831721e211ac08483f91c2a0dec7c5414780da019c120816300ae007c67b8045216e042c0a3821f09f20eec2ee853d0392166c0cc815506920e545d490f921e211ac54d86dd1531087e13381c98036005c70a87431d41015e120801f00da1a3c0e4851521663dc42358056839301b40e4859b00ce09040b1801f0a0a1a3c67b80450332091410f91d72165087e235821e848b43cc7c6801d00c9087e38d8a9a8393090400f806d0216091428281c9043d091600e81a70f223dc2120c06d0afe0856347805180ce17a431282dd089e00141f683a900a210d2104c68f14c5007e03691dd003d07fe1c58139042a454207bc66b00d9007e00f806d00ce3f3c03680670bea17ec192401f80da019c0ff801f219e01b407b820906f2090400d806709a23a5a120c24700ce4062104c067215903de08580670922170403e853d0692082424885630d1e07a43a991b6803f01b40ff8067003e432c12090a50216019c07b42418466019c2fa825c803f0de4120859b0216019c67b82450036005c00f819904b2096c1a88249051a1c6c5378a8d09a6470a12dc06709a23a6212cc06709a23a0a122c067048a091c80b84d1051a15ac72e424780ce1d443e3824704aa280406490de848f019c123824989a23a4a123c7510f8e1d7c548846116d63a62122c0670bea096c85542418d1e0f7a104c1550022006c00b83cf09a236720ffc10b00ce051c2bf90cb214a03de146856b1d1e090c07b4147821647e435d83690c62051c0ff8263049107262ef920109b201120bfc689236d007e6ec801f1cb90446319875681ff0d4413e406d822203fc04380f90b06005c03685ff02fe1b441b7417f80da0fbc09bc1c1041101b600b863700da05fc6ff8e1509fa38441f88e1680db005c00d8011026e0724090866900da368a0e4c017003604846cd413787de04da07fc0870222072407f83ef048a08242ff86d1035317d487440ff8392044407f8f190352439a102c0ed052106a67ec82b721d503fe10281c9022206a407f8f07024218941828f2907de473c1208edc81ff07241028111035203fc7f1862507de3f1c0368469048d03fe090862503520fbc07f90bb21fe3a9412a91cf204a09062fd8b77054503fe31280ff0242113c1f7824100da185455e848f00a2191c1288a00848311ac1f785112182380485f8e870e361414076892b0c8a245a102c1c902220fbc09b8f1907de189c09b82050bea11a47f241378c4e01f412c8136840b1d143f890e7064e43aa0e4c0870222072410282410bfe1b44163808284830fbc104c62b0bfe458c130834300120822102c1c9022208141208f1f21e211ac3e48fde84830bac78285f50c6e36c427e83ef1e363c8478e871b0d1211042888ecf1d7e011443d81330b020c5c1208d2a85d70bcc27e8745119a0f94032879d0fe2136c0138e1108260f9c33882ea85e713f410fc065216508160e4811107de17ec5348204840f06fc88f846522a6113c312823b000a087a102c625089e2ddc123800500120fa41f684c90c261a0c103820506420ae20e4c1c9048b471c1de41c98222072412285fb0bea1b7c87a4245822207242fd82450bea1b7c78e4245822207242fa84fd0bf61b7c03290ee839317ec53083ef0489044608881c9002e00740438dc084fb14045c041c9806a0dd4088c1c9044604442ff85f50da23c4a0e0c07d038104467888f0f1e2a18dc0888f031d9a3c3478b871b0a02110476c807b0bf6137c12341118bea044478942598c061de2111c25903f1072617c832d039217fc368876283930cb417c86370bfe17d40e48009067e1b4486641c98bea23ac0e482230666041c04c90cc844718ac0bc8208839317fc11981c9063507062ff82a50c5a479c13e824f06be0bcc0e0822286671ef419943438bfe0cfe36882468667433c5f88fce865b0be412cc0350bfe107446582590fdd0be60fc82f9219207e431b832d05f243442fa90cb010e433c70390a5219a0a343448fcf1ef2140439f858115122eac3fa432d85f207e42fa82330bf60c6e8668b9516ed0be60fc82f90bf617d418d84df21b50c6e2fd831a864b137c7ea431b86360a342b5812109be3a5218dcb9516ee42aa17cc5fb03f218dc122c07d0c66)) (q (ReplayFast.packedGroup 6 0xa040f787b922ae1d440c882531f19036e08a82690c4e098c0224047822a09a43138263008a01fc08a82690c4e098c0c0809d0052011c290874104be31fc337845b061a165410584af22a2057c33b867f0ba20d7c39381b521ce036c2db87b5219109fe08a8269089a124c184822b03c1098e1b38c9c82e30d9c083807902e109860868262822b098408a807f04fb00a4301803a84e337040098e4284df1fc4408915c84cf389c5388e3482df05bc1f44261822a04341304263839601ec0cf426180fe0454130819f8c4a00a407b844f0a3212dc1f685850e6e067a130c245022908b612080191b4108a648f8fe28383151402240ab9aea35c441380ab0f72213428690fa827b0c24114412d861208ac0f241158382045409690a50052055c01d412d822a01fc0e0825f214904560e0802900fe04b4116803b116e0c443fd825102ae01147bc90d10f7a473c09e81150ac9097e2fc825e845b0984116425f80521bec12f4261805201fc37d85f904bf10744b989cf095e16146588b4903863142116c0e7038204b47bc90cd048e3f3c27087451022457c867412d8382097c0738891005200ec45b807f02ae3dec7e8822d1c12169c096425f81ce01fc0e090c91d363e1400c807f04ba1124873425780663542096c8fb037e2ca43c0876502590706073802900fe070445b8257216242e47b88e85008a3f142a2801923a9095e0e083110ff6094401488b715ba082c022825f04ae3e341308f3c84af00a40e083110ff6094445b804515ba082c12f82571d46394c130c2a70191097e03f8e9b1f0a095e00c91470ea2444c3e38a8303e107064488257005207047228dc3034a3cf212ec0291081094e00c82528383095c01481c104b73a7c00c827e838300a412d875d0381096e6cf84151d41095e03f8e0f00fe3e148758aa11fb1052e72a8da11c8e2a84754409b8dd6436a03fc02900fe1a3c12b80e7021610bc64182b3061213bc0af851906c2052c04d4259863a3e220a5c10b0d1e019c0a5844300e60db212bc30d06ad01fe03f81c78c4600a41598309061a1a3c085842f09d614640e3815e84a700546cf407f8d1e00a4085842f0f4a01fc112c0290c4a132463286050be501fe03f802905661e9434782690c4e2bb465c86070b2901fe07381e9112201fa05cc5031d6901fe01482b306120c34347810b00ce146448f815f07860ebc082822501720e5c1d6807e8173019c05c807f81ca01fa112c029085e13bc11284ce844f097c1138d3a849b0b641d2411f86920ed208dc3290f3a1e0427c81770776177426d853d023e103c8c5411982361a8408c4249923e382a03fc03700fe101a116ce9100323dea04fc22d05de2f64214833110fa027c46f42479ef20064747424580f6072a120c0150026391a111c4b7089e238c1f684f70b0a176c9038711115e192c45240bb832e02ea10fc0770395084e22789ce8397189422781ca842300a426640ab8ea220d43e387b9051644d48a4871b0f9e1dd4108821304ae19641a7845c80830104055420986be126a0ffc28917c907e68bd8537069907de13881e2839b1ee44f741c9a2fe460c54041c19c2a3f7c0d28ea082bf09dc0af41b380ea44aa0d3c42d1d3d0696009843c831b019c1ec4063803e018a0b1c1a7073d05763118b8882ab1edc37b415182ba199a0a3c5db08050426024903481bf13bc06f401f839e007a024c04900ad032e3e58418811f023c0658eeb00ce030c77340cb811e032c7738ee9031a3bba065c08f07de00bc2e68ee8811f023c08480c1028e410c827806b0332032a0a3c109011e0304827806b0bfa051c53a9066828f042404780c100ae40d40a3806b209e17f43448f5905ae379400a875102a9051e04781090182032e827844900d5023e0608057011e032c818408f8182058c0a8808f028e41320a8c18302a200f409d41518306058c06081a50d1200bc0978f5b20b618cc1268ff90a8a054419c852682a318cc1268ff902a23eb20d2c18302c600bc097905b208a00bc34481a503ee0a5427d41a585121f3c3a883510a16041c7fc41998d121a9a0c1c5fd0da2058e0608183011e19ec0b1418395f2058a0b3c3651022272a037c62700dd058e0608163209a112409d4163821a030407b808e82ab1f1c55489850a15051e31585f716ed04de2ef836901b1030609b869104d617dc060814584d617dc09b862b16ed04de09b867b04d501be013806f08be132c13783ed0bca19242c983850e2d04de13580f7021209ac82c905d20be3d5c170914d06e239b2084c0c30212019c09b862b011d04de033868f22e6023a084c0c300ce413207fc5e901ef113c33f82bf0de605f2069c68723cd015e02b801f00ce082403640c3a3ba09aa02bc01f0186015c77440c38186015c00f905880af088c09b80568187088c02b801f018603dc069905e81ef007c061905f0186007c7fe822320aa015c8e3906f0382412439287691f61030e1118057003e030c07b8fa9010e378c07f8027239210f207fc087039a0b1a07bc01f2099030e02b82230186034e8e3807b0685030e00f80c31f52030c02b85ff14ea021c111801f04c220947ce8fb31ba2393c0098bda8187015c2ff8a750446007c885851101860114894818103322a8c0b381b3170615dc82040c380ae17fc53a80870446007c31581c104c2) (q (ReplayFast.packedGroup 6 0x3de47e7801d01132fc4867406180c2010c003804701de02241f2843d1fbd0226083800b001a00742a681631e7a3e3407e84ff03820d448b7857d22350186005800d13a63f6400e80e521d501360208097008e0184826804700da19ec003810700c206d402391291f5210f48b683b9009a058a030c04700da041c003803d03020e7404284810d12336439b85b30745010604b804100c202243ad8d7909ae009c17486cc811335e404880891b8a3e4c79f820f024607f2048c0f921ae38243768fd0811302241078091226a1c043dc4091841e17d4048812504521a247f2409181921a24880408981f238746ea850502461e72030c06102f60244044809b008e114c39886f90bea029c34490da81373a5c6ce8e43041e17ac728408982f6011c22980770086026c055873101120a2c05a820f1b96373427e8ce90d7d022612a807700863e648e78f4f0bea113c02f81df0aa602247ca40ab813605ec023845300ee09ea04dc17b00ee1cc404d828b0dde369410781ef0f72464c8ab823a81371bbc757409182f601dc0488e911c12083c05a819521a502460bd80ab0d12026a044c88505a61b9a030c0430122018425180890f7a3de40218e8f008a0404868408980460224722801b07ca3e2a044c043003a1d141648ea104aa01148e790f880c30244023845300c2022405b8e428113011c2298089016f1be42fa80a70d124332053c16f041e0922044ce971b3a2ac47284061808e114c04880430112391412a8f8b014e17bc2f8868900c201148e78f8c80c3011c229856b1a961be4140834900c1029e27e804708a6029c021922502de070432940a7808e114c039804703d215ac6a5816f0692145c0f580b6811302440238453008602242f785f10d121be42fa8e9f04aa15ac6a582810692018402291cf21ed018602384530bea010c03980a705ca19d423087c900c21eea044c04708a60244000876b0e8a213c40887f1008607a4375814b011209542b58d4b02de44e414381eb0692083c17f82fd06160c3c0948e1509fa2aec26192250f761b1c24b857509ba16740e0819c825301cc0d685068113011c2298089025213f491281c1123e3ac2094c91f1d5d02260238453037e1e0c3a887b900e604a409887bb0006118475080891ca5052e37585f5029605bc107891f1c3d052e2fa891f1d5902460a584a31f0a3a6c12a8045083602420a5c09b0d120544055c189029602ac10780b5019208a4282843115420ad4230824b1f1d032648f90fc815738746ea8dc5071a212c1b9409b83ae010c0c4814b15b617d47c8910301563f92020c097008e01b40208d79073a05c4023809b019241547aa8ab11bc1032602383b903790106023806d012e01043448181036a07342518b17008e44a406441cd836a011c826804708a606f60238751037e1ee43c1905f09fa0f943dd800308c23ea400280888083011c0368731008106562408abc8083025c02381950d1a01042519129036a032610c804701921bc482f4041808e4134023817100da01047278faf1f621d7479a4041808e114c21e87c923aa000c2308041225106d6023905882e3011c8328f59209e3eac5508de482a3011c0a886eb123e434a0b7cd4b0fea0b0a04dc0471f51025e08580970135049628d84b081cb0c643a881cd0249025e0b785e900861a1c119891f18b607b412183fb11ee16b42d284f10d0e011c0f486970bc212b429684ed090e025c358863b0726187c1398231230e0b5467d910f01c905be02386870321026e04d8047007a1a3c06f80770c4a113c02f817d0dce17cc30280b989d60f9a04dc68f008e026c0b780231af206f402380450d1e08cc0b88317036a03242fa842f09b602e47c440c9808e058a05cc749058644740e881d3019202e20b7c0470d1e05bc0dec043162e01b20b7c04701361a3c1198171062e05bc3478b4b0329026e0da81bd23ba005c34785f51fba026c0f08f88837b128c0b7d1dd02de06f40da41e18dd62a8488241bd8d1e17d43758e1e836b1a3c0cac0470323247c0364181808e24b4036417182160c520b7c04700da005c00e820c8283050417a411980fa072a06cc8350cc1024600c8b2480ff005400c8d9c808f07a403f80470d1a188c06c809106d206d413483d3089a16648f08377075a0cdc16a829b0575036613e868d06221c3c359880f01b20d8c6c0834505b5024602386230d1a01fc0148119089e180c0b781c9240e1c4414b82770121046644881190302011c57c81711ee1060608c807f216105c66ff90b5214a105485b41199122078408c804715f205c412e819482e3039c0de82468233224403f81e101ce00a408a8181020e05c40c8825d000243ec7528f8f142a1df40998177023106060f080470d1a039c03f81150301078633d804683930c2431e82fa837b039c01483c1039209bc1c041b5861a099489d4025804a07da0cad0f11c223e1c5588fda83233d3468c90248297052c7484181a1621bac8734171822a380412e8e18822b09041168dc4808f011c1888689022a089c13483d30c4e34ec89d82a90456128206dc4e1165902762e785b3032a05c2023c11504d2189c023807d1ae60b2c0de809d03c208ac11e409d861209342ca4047822a32f413f804701b604541348627013a00a4290874118fe19bc186820b07d6057c26d835f0b32) (ReplayFast.packedGroup 6 0x3a6078806720fa39ec278851f1eca42446bd853d020201148ee908b09e20eec27c83ff0d0e006c119856b1a961eec14085cb0692118407483971b0a0ebc19140979eca042c3478e7b0052168421782b30392136c277914f0a320c04186815f0a06050c022855906c2025a08dc3cb211d03e63448515008a3d9400c80f92112019c28f907d02360b1207ccf650d12145402280190dbe12ec09b909101f217e483e40f98e5a423a070c515008901ee2e5908a80e31e641909165027100d602b802900ae00d4070804e806b056402b8691006a18dc04380e7005209847188db11e32069476740358d2201c401a807a812f06c40b64035806a180402b821d027e0314559833b075a05ba03dc69100ae18dc0ac82611e1901c602b821d00f601c402b829f069a45ec631853704ee0c4c09c407b80e217fc157814d040501c631080f900ad018e77b816b00e2018c03d804f0bea025c04784b3033d01ee0b5807b04fa023a03dc1211c563ae400c862502d63be40388f0100c63b5c2a281011de6102c0b08ef480c705ac77c807b00c63bd4312855b02c3058477f406380f6025c031804e826b008409a40719dfe05ac77c819500e238ac00281791b56004c1f284b31de906560e581950f1238aa0cac16b1df21a340478eff0c5e006c11a81611de905e66b18ef6812f072c04b4163802a138457b415982c605e40b58047011e17d40278159032a1b240a9819d8bd20b120cac17902d6011c04785f5009e05640ca86090dbd0656347810b09e2316c0f684250d62051c32741798d1e015c3cc8179030717ec10e91cd015232143a0832104ed060642e84990dad05e602b810b02b2142453f415982b205ac02685e91e09056634a8056809f3c740278f2502c603dc10a404f809e3ccc0a8862f02b23bf20b8c1cb00121efa027c04f1da503f6319807d021a113c55e817d095602f2027c04f1e121c240868f12809f05c404786d909760982016c799043600b407e804e82e3007c0268efc82df0ae4341861882d71a3c085816b011e3bdc0b185e900520894217416b9dee17d42f48efc82c719ac0a8857f1ded05460238043011d04fe3cc813f03ba08220a5c1e503ce09e410b413f83ba04fc2cc8c59054103460689070827f0a942cc41318e5a43d2097ce9900ce3aaa08dc413023502e622780b8825304a4249826d05e2076a094cd7303420b2a025c0750926093c02582fc824b12e42fb8d0c80b7012402d8056807b011c01e4123805e40da087c68f239903f629c8d13027e1c2a07cd1cd043a1a141a68c6303f103ce43e8429038614cc117405b8216016a070c2e70075020610e8d8114c602041a68c630d4a14da04ac095084617e407980e10dbe013486340f38dbe013470240e1883a038404a80f30bf2013410780670dbe43042f58fcc80c70e9c03140f3812a17e436f804d1eed025620e80e1012a1074070806701e6083c07c91031fda17ac88340f9883a17d407040f3883a038421185f51c45038602380610356023a068c047207e010c8574085855612e41ac8481010a00ac11f40cd803a3db205ec43b19ae10e205ac85b087502b603e8abd0c2a15fc2f482210e45029e0e7801d0841026e4068b3508aa20cc5b5858b015a03cc07e80d080c718541ae80cc809b0104206804d0082108c02384530bea026c053820f017a038405a847100c63caa070c7870df238d205ec0a7041e026c2fa8033017a02d42fc805301ae043c2da847b016e43ba05ec033008e114c2fc805301ae043c2da80b70df23ab2053c04708a6026c05387870df236d2053c5f5006617e402980d7021e16d405380b7883a17e45bb835d07ce1a7431a87cd0285029e01980d708f6384a04dc5f5008e114c04d820f097a029c0ab816f0d121122053c5fd0bea0cbc3688e36813717f425e87870da236da031c68902ae05ba026c041009a011c050808e809b0134023813a80c3011c097404d8082011c0c1404180c2011c020808f0136011c047804d01f23c44145875b0ad638ba026c04d001a001c334404d816e029c023808f01f2018c2f8868902f217d4026406381f202f4227833101c2011c04786f900c605ba070c75b1c6638e40708266817b011c04780bd14b2160a07cc047011e010c064c92d0d1203da05bc68f008e023c021892d00a101860238041011e010c03080b701de3c347bc90d10512007439f40b7820e042c023808f0086026c7908f191d9e3afc0e0816a80c3011c020808f00c202ae7868f79003a1e1a04bc5f5011d01860208061012d029e023808f00863b1400e86f90bea3cbc1478f32812f011c0478097013707543c340978136025c3448027008e023c2fa8f2505da3cc204bcebf008e023c00e80968137011c04785f501361a2478e409b808e023c05e8097923e1bac78d4061808e023c030809704861a3c27187f10bea247c5d282b10e75025e121868f008e023c2fa8f89123e007437c8f2a80c3011c047804300c2025c75185f50f8243dc1fd8e16812f011c04780431e4101863478047011e018427188370bea247c04b8c5b07f613e43bb8e9d0f82384204bc289056243bc3ba90f480c3011c04785f523ba01841fd8e31012e1d2c05a40979e5a3b046da8aa11da1024622b85d680c3011c047804d9c6e07fc2b54041809a010404b8603020e010c03087bd2192)))) (q (q (ReplayFast.packedGroup 6 0x12ec07780e5018d03be8b084510f1e02d2072c0ff1bf601f47408561058102be057803e81b7189c3ab40af815e031e0869086815f02bc84c80790dde428a057c041014217142fa903c811301248184083912237ea034c06700823dcc07b80ac8033039c00c4061a09e011c83f4055811e121409d400d811e01b4042903e800f00340348157000e3f3a006c06900c200340038fde801b01a40778083000e0154083800d09fa031c8a98f3d065202bc7294061824e01a40308043000e3f82041c10b000e180c7ec406180c2001c02a802f011e036c7d6400b8632141447840078216180c02a83d3024200fc003810b010601ac0ab90c921ce43ac085800702363e1400e895d1e32002c00680e48107003402a862d025a0bdc1278281024a023c34480070216020c097818881071d443dc886b21d5001e003812680c30f4c02a400781061a240968055008e0224003806d12220182003c04300d2022402a8107001a001c0578ea2800f006c02180690112002c003843d029e4342044c04701061a240968055020e1b64044806d011e063409d408980d2002c003814f0112007408d80830d1204b47c381fb1f15022608d80070a8a10f4044412da3ce0152041c083024f048409340db8c5a0492041c0db00d2011c08d813b0086020c2fa90f703f643ba06dc12d00d2011c08d8055001a19ec2fb862d024a17cc04782f7003a093c14085a321f2036c87a412d80d204b2097c79100dd04b602380550c4e04b40db8125011d04b62fa8f888237041c085811a80ab048402a81278216180c01f412182160b9c02440558216013402a806921610156083810b00aa046e301804480ab011c026805502aa046c0218069024242e42a28bf1216d0486034804d1f8901560058007029e01a402a804d03d2001c7e2843d012101a6085860280ab046c021804d003a2a147bb8f390a8a3dc40348055082645b47b7411b809a011c083810b011e00bc7d290431fe2411433d904b0a8a046c1ce9040823700bc0aa904123aa0b3207cc75b007d038e02080a481bf029481840d38212019c81840d18062015a00cc01909cd01fe03f82708033005400c8d98813300c43df405980ce0642020c0410db21a1c033809901a212b42f4819d0a2a0164048c03f009a429202cc09109e235ec0858243061e345c2d2868700821b6406884ad077614b4358819d04e623cc1f3863b0c3e0b542d680670c7217a42f09173090e0ffc339805901c605641058515013213e401f804d068242ca068c4f11af60eec2d680670a2502462788d7b07761a1c35b86b5028e02440934099821608442788d7b0776010436c83ff00ce015c07a80990bd223da020c68709e2019c020810b03da13542d68513095a062a020c0410bd200fa020c067008e010402191ad00d9010602381e90d0e13c403384bb00823e0c82b85e9009a034408587391af6090c706853d025e083c06f831701a5037e1cb81c50692462c02240d3808e415c00e82c280831a1c278810b0776090c27c80d30fe20fdc20983e716fe17a40338041217213c41dd8d7b0b5a15bc343851481a71ce406980df0bd2385a069c04d008e0184069904a81bf01348bf87b1008e050410781ef03e20a0418b87b30602076412880df0bd242e206fc5a5180902962fa80a1814a40e407c80df2106029481c80a12136039c08d811f81ee00fa08dce7f0026028484d811b235a425208dc0a52072427c079c02907c9037e050909b01f600fa052c0a12136477484a80a51bee005c050909b007e03ec1039082814b0284079909a8143046c841803f014211cc73f40a18236420c01f80df20f2029481c852f0142018a08dc0a52072046c00b8df701ff03fc198411b81d24254103803e81e300a410940a5814a03c457c908281ff113c01f40f181e203e64488df681e300a407890951ed200541f2909e81e302942bf803e814b029484a80e9817600fa052c03f213e428438d80e900c6193406f90791f7a11bc8028029020e427c7de85011ed212ec12b8b55210614446fb8133034a39fc0969161014a2b8439389a481d302cc85080df20f200a44488df701d24234544835105c64012074c0151ed1037e01f80df212a01f455e81df021a118429e909f22e2420a06fc1871cfe01f4319858f080217047b4811f200902ee2bf80ff042a02e6312844f01be14ec02f8143084e02e2039c5f5021100fe01f8097206500fe078803f00e5025e05d807b812e01ea05dc0e920f9025e073809680f701ec05d40e980ce01ec12f40bba11a3d9484488911be21054847407b80f641cc1e9815e80f704dc6f8811b1cf6004c01f903300520534844815f02ae048201fc11b01d200fa039d073023603e473d403f823639ec119825502c21f1c11c823706921a2448f80bb00f6115c22d803f21220d440228a8700e60aa41879151035e141a05dc6891eca0d2408d8233026e37c448f807b02ba42441a88045150e01cc15482ff061e0c5c28380bb1f7105760ae8681007d059601f86510e1e115c2a14161823639ec09b8aeb1be1057e014803a8243048483e411b82be42242c884db174a104c206811b20f9057e2788590829b26b422f8096826f04dc8f58e7b20e6224481985f501f2423209bd1eb026e22448194137884641f40749089004639ec00d81218e8a1fc44088165211d) (ReplayFast.packedGroup 6 0xfa010c0410092008409e802b043631e429c80a300e2080204bc041009200fa005c041011a013400590b100160234020807501da383a005c08d012e02dc03a80ed1c0e304460680c31c2202ec02c8e17109a002c6e940c3808e378c2fb862d0bea2ddc70940b7809a030c05b86cf1bf9030e02680470186010c82040c3809a37fc026805103d2024485c80fb0e5a011204bc04d011a025c0768075216d026e02c90f8812f3854046c04100ee025c04d804d01da021404686ef1c0102ee27e919322ae2aec1fc84c3098e147424b859d0aea1c0a04dc0cd00ee026c10f8ddd0bea028455e844f0c4a02e6045888507ce2ddc1d080b58c0a1c4c452409b8082026a04bc041012e03346fc809b8136012204bc04d019a0214701408d9bfa0216042806880df035c622887880db07a40258eca80cf0c5c056405981de054202bc04100ae020402440579ec217dc0238f530bea1b447b94051808e055200fc01f00c50106020868f0172298c02c80bb00da01bc03380870bf6031c02b80d101ea03a418f818100a2136c1dd8d7b016a23dc2a7864f0b5a041430e848703ea2e9a028c0b90d1e031c531809700de02342fa868f0172031c05d80c30602016403783950692298c04b808d00a2352c74f40c381721a3c063808714c6025c037808d017617d470982591fb902e605d8051009a00fa02cc0e70172014402680a10d1e17d402c40518d1e01040618051012e01bc531808d018f1e640c140c380a21a3c061806f1ec240bc01482b3018e0c0426d80cb1bda0c747da40cb80de030c0288891205d0146347804100da01bc0658a6300a20b3a065c0e30187011c04b806f23ba0234347806d0bea010402890b4812f010404b804700ce01bc02680d4817303fc02b40978172025c5ef80b900ae03fc04bc097017102fe13b821703c5025e347806701860de404b904d0f32298c34a8f79021e17b40dc8e071f9e02fc0998067219a432c03690d1219e06042cd871b135e1a6434d831c8187032c06180448197019c037868f00da030c85290d106a2032c01a8a63048e2a2486540cb80ce00c404b87bf2099025e0e780968187189408740b980ce02e47b1868f0052224415980c71bde0c0426d831d1f6d02e625d80e301a501b603381c7235a01b4335804301c502d62e9881a802b00547b040ad8af2208c63440a3853a0ab409c409b805202e2027c04f011d01be142809b0096011c061809b0096010c2fa806f0082008c7c490f7016a00748ee81590ea243bc06c90f480df17d402580430d1e026c0208f8921ee384c31391dd00de145410790ef1d3e43d42cd8045085a1c6c0bb815900ea127c0c7833d13c5025e03380968137012c0238067050a025e82685f500824332003c627000d01a602580470c6601f4034808e8117113c15e407d812e04a41e4804b00b60f440f4809b00fa00f404581df157a185422780ad0a7a345c230817d0cee17d405180cb07ce104c213860507ea1b9c57687eb0fda1fc42a981930f0a454c3f4917f01d60d2407e902722e240b207ed18b1d6645c475340eb809617d411981db0502196c88290fb2052066c7f440cb80fa077c319804b007a1e3c39b836701961492051c04b007a438487190db1d2a1c6c0518656809f17d40274097812e01040564097809600f407e4069981601b202dc097009603ac03e8047036e17d403485311e82025c02d80ac81d7025c0258047036e17d402d80eb015a3dfa075c10d012f012c02381b70bea01a47c38f890c4e025c0758f78812f012c0218f8d1f161c6c27e85e71d7e01d40768dc3041e0ad479e406980b63e140258047036e17d40568f9080b701040258047036e010c11985f500d23e22025c04b027e016a007c029001d016e02d804a807700a401d404b812e00fa003c0070095042e00385068213001c0d94107800e1522081c00702e503fe003872081f7001c25140ef800e068a076c007066903a6003830681cb001c08140cd800e05ea063c007085d02fe00391a0817b001c5aa40b9800e2eba05bc0071af102d6003815a815f001c8c2400f800e003a04bc00700fa025c05780bb0226046408485f50142032405640af827e016a04bc097097604fc02440978232025c2fa80a1097605fc2fb80ad800e0444344807d022618cc086844f03be02d42ed85870e2602f46c4804a812f023c042812280033f040728001207a00a407780c7210d000684c80e91eda025c0318001084637ea04bc03301ae11d424180b70149014605c80508127054404a408b80ce02b2041c027070500de0238096802302cc0474001807e02cc000800700223a040598039006e1622008cfc10022421c04180e3213100467e0806701f617e484c909d002214bc050817f20f500060008fc1019a019c84c809309b61d14408915f2145004627083028003018c00880050006009c01180291d0237ec81e8f6d000e00043b580ed015e035c83d846104aa352c05f808b0692065c0ba817702d24022074c0e9210d03be84c80e981063f02072c067210e020c07490988107020c3558e808107020c077903c8107039404140ef81ca37ec27f801b11da21f2072c4ff0026488c263853d034a00140ef803e818f12cc0038067213204d401d8dfb01423f047b68163214500ee003803a815f00fc05780bb213102be319807d015e)) (q (ReplayFast.packedGroup 6 0x122003c041009200a4190879902960c3405f40038016001c0068009008217842e9800f00060cac28780b0801f17e41d984db0846012c023808308a62b8c8934009800e002c006800f0022108c0258109004e016404a8013006621e427c85f908161b7c00481c1098e454c2fa8e130cda3a7a004c033170e0022009c04b0816011c02a4011884616a42058011000601ba008c41d0096024c02d8047011e00742058013002a123424485bd07d614fc0084015881610242d881530021004e025809300b6011c047801d080a102c2e785b90b5a0fac081801189b6070438e400f800e003c005400d800e002c205800c801f0664224400d800e002c0068199000e002c224800d8082012c023806b08fa1a2402081a88017001c02580470002002c047800d0d1201848f3805b003a003c06d80450e6a20dc00880411e31004602087510f720044235829312ba4514032865d0d823f9a008c04121cd003e0258047011e000400780e1009601647908047011e016c00e85450de23c7a007c0e10096016c00e80010e8a20440078b2d171a136c878876710fa3852007c00100b600743a287f100960164879876f01350036003800b00020034020804b008e023c2fa800f0022384c874802323d6096a008c04b00b203dc03e400f9f12358c6e4400d800e002c000800d0096016407b80410096011c04785f5002e43a416390f4801b012c023808f041e00e403e85f5009e43bc2d481a680170004003800b001a189c0258047001e0d9c29284b9050215c4135400f8082012c0428059008e003c82c905d1eae44a40b3400f80820214022800f002e17d409890e8801f012c02c804b008e04ac830400d8d12479c313800d0002012c023826b041e005c03a800f05321e52007d1ef020d003603a835f0291002602085150be214941b38079021602740dd80dd068d001e020800d000e410c023907500520f5c00481cb216100360068007001e0044023803f001e001c00880b30026081c07880008027011c04f80151bd9003e0078013008e00a401d80630142224437d8ded00023d842238fb48027001c017400f800e003c8229041000e1cc4047400f8082011c014803b00c641dc0508891097a19ec6f680010036003c0578d5100ee39dc6bf805700261c7a00dc0470012072c03d400d801a010402487bf0012072c04090b2801b00340208049043a10ac00087bf0062006c036876f00761fb48a9801e80370104024821d085600043df80310e8217ec3cc80350076226c05484db0c7e2012006cfcb0082012410e842b0002021c01d8f751c06111c86240078042043402081cf009200140068051003600840218095000e12cc2fc88cd0e3a17d427c853d038242d408b80b100a6039436885228043010401081cf00920014000801b001a014485b80071721008602081cf00920014000801b001a0144103401f9f963f248a68f38803701040e78049000a006c85f8319001a01443a281bf0586083c42791131c0207cc28685c70072108c005401b80823f1a006c041001a1d6c858400d801a1034000400d8eb61b3c85b400789b601040e78049000a21f46ff820f0a8d001601f8007000a00341038000801b1d6c0534007807e17d413a80a0800b00fc08680010082073c00290930bee1b4403980a0800b010401f875b1cfa113c312804b20ea17d405086890be6022c1988df3040a007c02f88850dce02d41f34001808200940068049007e3d8c034803d005a0004003907100560084038800503be2af429e81012002154c00d801f01160e8200dc041004a0034024803f00e200140ef800720e23d8c01e802d000200ac010853d020240042a98abd00d2095400d8a012102022c1cc4071808200940068049007e00f4016800100560084003907104aa006c25b82e3239e4002034c041001a012401280de805b01040068025007a01240528041001a0124012802b0042001c838803d1a960d240b2402b804a0104006804901f10096020800d0092001c0158090804301040038e83001a01240268e78801b011c010800d007d00863cc80e7004a001c014803b004217ec10e8ae70152360416f807f030a0c840334021804200b2012c0071ede010400390a7007642ac270804720e242b404380251f8500360b88047001a09148004067a30202b2012c21d000e14048af88091016201c4088783223a1df4038802500d22bc403390aa804b08743cc8007004a3dba038c21d0f32001c6fe8025815a0c84012807f0e8901a6274811d062e0c04067400d80820034023802902e241fc6f7803b01f2113c73c88050026136c5968223000100f6020808880570134006802b000e011c81f8dfd1e0600f40648767215100ae0038077008e40fc5ca85f52156113c05c8abc801b001c0438023001a02f4048400d810e027c0478331000e113c85280ab007d001e02580470466001c006904c800f001c02d862d0bee2ddc1b54007809617d402c80070bee1b4406490cc800f17d403e90cd0082012c03e8627003a00ac02c86df0eae1ef4003830b0da6472c4144007809601f43138757008a1a2400e802b00b2001c8688f0d21961d9c596879f1c0d018603485f702fd00ae020804b03d20184015820f1c120cc422790c88057010486b804b03d201847bd801d0dd23f42005c00b011a025c005808d0132) (q (ReplayFast.packedGroup 2 0x340058003009a0022006c003009a001c0608029001a003c079843d1f7d003e02080030052001c6f9909301ce39f42318063096e00fa006c003000e17dc53a804d0076047a005c145007d002600c80078082012424580030082012407380070052031400480ad0002045415383808013000c020800700ce) (ReplayFast.packedGroup 1 0x402680028003001c00280090002002c04785f9097a107402e813a8017002400080290426001c01b4009818222440018007009a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33785 : (runProg 6 (evenMask 217) (s33785,get4 s33785 0) p33785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h37 h50 h74 h75 h89 h98 h116 h118 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s33785 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3675,Z7414,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R Z983 u81 81),Z5125,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1799,(R Z5968 u75 75),Z1799,Z1799⟩,⟨(R u113 Z2617 113),Z6822,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z247,Z4733,Z7601,Z247⟩,⟨Z1148,Z5259,Z1148,Z1148⟩,⟨Z2019,(R (R Z6170 u74 74) u75 75),Z2019,Z2019⟩,⟨(R u118 (R u116 Z2878 116) 118),Z6970,(R u118 (R u116 Z2878 116) 118),(R u118 (R u116 Z2878 116) 118)⟩⟩,⟨⟨Z403,Z4854,(R Z7830 u123 123),Z403⟩,⟨Z1307,Z5531,Z1307,Z1307⟩,⟨Z2205,Z6385,Z2205,Z2205⟩,⟨Z3165,Z7106,Z3165,Z3165⟩⟩,⟨⟨Z681,Z5001,Z681,Z681⟩,⟨(R u96 Z1546 96),Z5733,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2361 48),Z6700,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3417,(R (R Z7263 u74 74) u123 123),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3758,(R (R Z7466 u37 37) u123 123),(R u65 Z64 65)⟩,⟨Z1023,Z5153,Z1023,Z1023⟩,⟨(R u116 Z1852 116),(R Z6024 u123 123),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u118 (R u113 Z2708 113) 118),(R Z6879 u123 123),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z290,Z4753,Z7631,Z290⟩,⟨Z1185,Z5297,Z1185,Z1185⟩,⟨(R u48 Z2047 48),(R Z6232 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u50 Z2966 50),(R (R Z7014 u37 37) u123 123),(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨Z518,Z4885,Z518,Z518⟩,⟨(R u89 Z1397 89),Z5572,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u48 Z2255 48),Z6438,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3235,(R Z7151 u37 37),Z3235,Z3235⟩⟩,⟨⟨Z739,Z5044,Z739,Z739⟩,⟨(R u32 Z1581 32),Z5772,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2405 48),Z6724,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3456,(R (R Z7299 u37 37) u75 75),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z159,Z3830,(R Z7504 u37 37),Z159⟩,⟨Z1077,Z5183,Z1077,Z1077⟩,⟨(R (R (R Z1945 u34 34) u37 37) u54 54),(R Z6072 u37 37),(R (R (R Z1945 u34 34) u37 37) u54 54),(R (R (R Z1945 u34 34) u37 37) u54 54)⟩,⟨(R u118 Z2780 118),(R Z6905 u74 74),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4775,Z7672,(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1206 32),Z5362,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6280 u75 75),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3018,(R Z7049 u74 74),Z3018,Z3018⟩⟩,⟨⟨(R Z616 u75 75),Z4911,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1452 96),Z5636,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2307,Z6492,Z2307,Z2307⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7185 u74 74) u75 75),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5065,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1644 96),Z5833,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2456 48),(R Z6755 u74 74),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3519,(R Z7331 u75 75),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z189,Z3868,(R Z7545 u37 37),Z189⟩,⟨Z1124,Z5225,Z1124,Z1124⟩,⟨Z1977,Z6118,Z1977,Z1977⟩,⟨Z2820,Z6939,Z2820,Z2820⟩⟩,⟨⟨Z348,Z4812,(R Z7794 u123 123),Z348⟩,⟨(R u96 Z1244 96),Z5427,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2146,(R Z6318 u37 37),Z2146,Z2146⟩,⟨Z3121,Z7079,Z3121,Z3121⟩⟩,⟨⟨Z658,Z4939,Z658,Z658⟩,⟨(R u89 Z1504 89),Z5689,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2338,(R Z6616 u37 37),Z2338,Z2338⟩,⟨Z3339,(R Z7215 u74 74),Z3339,Z3339⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5086,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u98 Z1751 98),Z5866,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u112 Z2481 112),Z6797,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3617,(R (R Z7376 u37 37) u75 75),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3699,Z7422,(R u65 Z24 65)⟩,⟨(R Z988 u81 81),Z5136,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1812 u97 97),Z5994,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u116 Z2662 116),Z6849,(R u116 Z2662 116),(R u116 Z2662 116)⟩⟩,⟨⟨Z267,Z4738,(R Z7605 u37 37),Z267⟩,⟨Z1160,Z5265,Z1160,Z1160⟩,⟨Z2025,(R Z6178 u74 74),Z2025,Z2025⟩,⟨(R u113 (R u89 Z2928 89) 113),Z6978,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4863,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u89 Z1335 89),Z5540,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2226,Z6397,Z2226,Z2226⟩,⟨Z3181,Z7115,Z3181,Z3181⟩⟩,⟨⟨Z695,Z5014,Z695,Z695⟩,⟨(R u96 Z1556 96),Z5743,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2376 112),Z6708,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3430,(R (R Z7269 u37 37) u74 74),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3762,Z7483,(R u98 (R u65 Z71 65) 98)⟩,⟨Z1029,Z5160,Z1029,Z1029⟩,⟨(R u116 (R u98 Z1860 98) 116),(R Z6034 u74 74),(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨(R u113 Z2718 113),Z6887,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z295,Z4758,Z7656,Z295⟩,⟨Z1189,Z5304,Z1189,Z1189⟩,⟨(R u112 Z2061 112),(R Z6240 u75 75),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2984,(R Z7020 u123 123),Z2984,Z2984⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4892,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1420 32),Z5576,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2269 112),Z6458,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3259 u123 123),Z7157,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨Z748,Z5050,Z748,Z748⟩,⟨(R u96 Z1601 96),Z5795,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2410 48),Z6734,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3464,(R (R Z7312 u37 37) u75 75),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3854,(R Z7510 u123 123),(R Z163 u3 3)⟩,⟨(R Z1090 u81 81),Z5188,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R u98 Z1951 98),Z6092,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u118 (R Z2785 u114 114) 118),(R Z6913 u74 74),(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨Z332,Z4780,(R Z7769 u37 37),Z332⟩,⟨(R u32 Z1215 32),Z5378,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2110,(R (R Z6288 u75 75) u123 123),Z2110,Z2110⟩,⟨Z3052,(R Z7055 u75 75),Z3052,Z3052⟩⟩,⟨⟨Z622,Z4916,Z622,Z622⟩,⟨Z1466,Z5649,Z1466,Z1466⟩,⟨(R Z2319 u37 37),Z6576,(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3321,(R Z7193 u74 74),Z3321,Z3321⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5069,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1648 96),Z5842,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2468 48),(R Z6761 u74 74),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3525,(R Z7340 u75 75),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z193,Z3873,(R Z7562 u123 123),Z193⟩,⟨(R u118 Z1128 118),Z5231,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1994,Z6136,Z1994,Z1994⟩,⟨Z2832,Z6947,Z2832,Z2832⟩⟩,⟨⟨Z352,Z4820,(R Z7800 u37 37),Z352⟩,⟨(R u89 Z1284 89),Z5473,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R Z2162 u34 34),Z6334,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3138,(R Z7087 u37 37),Z3138,Z3138⟩⟩,⟨⟨Z665,Z4957,Z665,Z665⟩,⟨(R u89 Z1510 89),Z5694,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨Z2342,(R (R Z6624 u37 37) u123 123),Z2342,Z2342⟩,⟨Z3359,(R Z7224 u74 74),Z3359,Z3359⟩⟩,⟨⟨Z936,Z5094,Z936,Z936⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u114 114),Z5871,(R (R u98 (R Z1761 u97 97) 98) u114 114),(R (R u98 (R Z1761 u97 97) 98) u114 114)⟩,⟨(R u112 Z2485 112),(R Z6804 u123 123),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3644,(R Z7392 u75 75),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3706,(R Z7432 u123 123),Z35⟩,⟨Z995,Z5143,Z995,Z995⟩,⟨(R Z1817 u97 97),(R Z5999 u37 37),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u116 Z2672 116),(R Z6859 u37 37),(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨(R Z272 u5 5),Z4744,(R Z7611 u37 37),(R Z272 u5 5)⟩,⟨Z1166,Z5280,Z1166,Z1166⟩,⟨Z2029,(R (R Z6202 u37 37) u74 74),Z2029,Z2029⟩,⟨Z2946,Z7002,Z2946,Z2946⟩⟩,⟨⟨Z472,Z4870,Z472,Z472⟩,⟨(R u89 Z1342 89),Z5559,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R (R Z2239 u75 75) u123 123),Z6414,(R (R Z2239 u75 75) u123 123),(R (R Z2239 u75 75) u123 123)⟩,⟨(R u118 Z3192 118),Z7141,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨(R Z720 u74 74),Z5028,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1560 96),Z5748,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2386 112),(R Z6714 u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3437,(R Z7275 u74 74),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3821,Z7492,(R u65 Z126 65)⟩,⟨Z1036,Z5172,Z1036,Z1036⟩,⟨Z1906,Z6044,Z1906,Z1906⟩,⟨(R u113 Z2725 113),(R Z6893 u37 37),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z299,Z4763,(R Z7660 u37 37),Z299⟩,⟨Z1193,Z5309,Z1193,Z1193⟩,⟨(R u112 Z2070 112),(R Z6248 u75 75),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2993 u114 114),Z7033,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z565,Z4899,Z565,Z565⟩,⟨(R u32 Z1431 32),Z5583,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2279 112),Z6466,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3264,(R Z7170 u123 123),Z3264,Z3264⟩⟩,⟨⟨Z766,Z5056,Z766,Z766⟩,⟨(R u96 Z1605 96),Z5815,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2430 112),(R Z6740 u37 37),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3496,(R (R Z7318 u75 75) u123 123),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z174,Z3858,Z7535,Z174⟩,⟨Z1095,Z5196,Z1095,Z1095⟩,⟨(R u98 Z1957 98),Z6100,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2796,(R Z6923 u75 75),Z2796,Z2796⟩⟩,⟨⟨Z336,Z4789,(R Z7775 u37 37),Z336⟩,⟨(R u32 Z1221 32),Z5395,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2130 u97 97),Z6294,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u116 Z3092 116),(R Z7064 u75 75),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4921,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1486,Z5671,Z1486,Z1486⟩,⟨Z2329,Z6592,Z2329,Z2329⟩,⟨Z3325,(R Z7202 u74 74),Z3325,Z3325⟩⟩,⟨⟨(R u50 Z896 50),Z5073,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R u96 Z1652 96),Z5855,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2473 112),(R Z6765 u75 75),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3540,(R Z7363 u75 75),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3877,Z7569,(R u65 Z227 65)⟩,⟨Z1133,Z5236,Z1133,Z1133⟩,⟨Z2006,Z6144,Z2006,Z2006⟩,⟨Z2837,Z6955,Z2837,Z2837⟩⟩,⟨⟨Z366,Z4825,(R (R Z7813 u37 37) u123 123),Z366⟩,⟨(R u89 Z1292 89),Z5499,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨(R u98 Z2170 98),(R Z6342 u123 123),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3150,Z7094,Z3150,Z3150⟩⟩,⟨⟨Z669,Z4965,Z669,Z669⟩,⟨(R u32 Z1521 32),Z5704,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2346,Z6641,Z2346,Z2346⟩,⟨Z3385,(R (R Z7230 u37 37) u74 74),Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5107,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1770,Z5943,Z1770,Z1770⟩,⟨(R u113 Z2515 113),(R Z6810 u37 37),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3651,Z7399,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3733,(R Z7459 u123 123),(R u1 Z40 1)⟩,⟨Z1017,Z5147,Z1017,Z1017⟩,⟨(R u98 Z1845 98),Z6014,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u116 (R Z2676 u114 114) 116),Z6865,(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩⟩,⟨⟨Z285,Z4749,Z7617,Z285⟩,⟨Z1177,Z5290,Z1177,Z1177⟩,⟨(R u48 Z2038 48),(R Z6224 u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u50 Z2960 50),Z7008,(R u50 Z2960 50),(R u50 Z2960 50)⟩⟩,⟨⟨(R Z480 u9 9),Z4881,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨Z1380,Z5564,Z1380,Z1380⟩,⟨(R u48 Z2247 48),Z6422,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3211,(R Z7145 u37 37),Z3211,Z3211⟩⟩,⟨⟨Z735,Z5039,Z735,Z735⟩,⟨(R u32 Z1577 32),Z5752,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2390 112),Z6718,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3446,(R Z7289 u74 74),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z141,Z3826,Z7498,Z141⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5176,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R Z1920 u97 97),Z6054,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u118 Z2768 118),(R Z6899 u123 123),(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨Z310,Z4770,(R Z7666 u37 37),Z310⟩,⟨Z1198,Z5333,Z1198,Z1198⟩,⟨(R u112 Z2076 112),(R (R Z6264 u37 37) u75 75),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2998 u114 114),(R Z7040 u74 74),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z591,Z4904,Z591,Z591⟩,⟨(R u96 Z1445 96),Z5603,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2286 112),Z6482,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7176 u74 74) u75 75),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z774,Z5060,Z774,Z774⟩,⟨(R u32 Z1629 32),Z5824,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2434 112),(R (R Z6748 u74 74) u75 75),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3505,(R (R Z7324 u37 37) u75 75),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z179,Z3862,(R Z7539 u37 37),Z179⟩,⟨Z1116,Z5211,Z1116,Z1116⟩,⟨(R u98 Z1963 98),(R Z6108 u75 75),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R (R Z2809 u51 51) u53 53),Z6932,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z344,Z4798,Z7781,Z344⟩,⟨(R u96 Z1236 96),Z5413,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2135 u97 97),Z6302,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3105,Z7073,Z3105,Z3105⟩⟩,⟨⟨Z650,Z4929,Z650,Z650⟩,⟨(R u89 Z1499 89),Z5684,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2334,Z6600,Z2334,Z2334⟩,⟨Z3331,(R Z7208 u74 74),Z3331,Z3331⟩⟩,⟨⟨(R Z904 u17 17),Z5080,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u96 Z1656 96),Z5861,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2477 112),Z6784,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3594,(R (R Z7370 u37 37) u75 75),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3881,Z7575,(R u65 Z237 65)⟩,⟨(R u118 Z1139 118),Z5251,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2015,Z6160,Z2015,Z2015⟩,⟨(R Z2864 u54 54),Z6962,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z378,Z4842,(R (R Z7817 u37 37) u123 123),Z378⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5524,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨Z2189,Z6366,Z2189,Z2189⟩,⟨Z3155,Z7100,Z3155,Z3155⟩⟩,⟨⟨Z677,Z4988,Z677,Z677⟩,⟨(R u32 Z1532 32),Z5720,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2351 48),(R Z6648 u123 123),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3397,(R (R Z7257 u37 37) u74 74),Z3397,Z3397⟩⟩,⟨⟨Z970,Z5114,Z970,Z970⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5960,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u116 (R u113 Z2604 113) 116),(R Z6816 u123 123),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,⟨Z3656,Z7407,Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3677,(R Z7415 u37 37),(R u65 Z19 65)⟩,⟨(R Z984 u81 81),Z5131,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1800,Z5978,Z1800,Z1800⟩,⟨(R u116 Z2659 116),(R Z6827 u123 123),(R u116 Z2659 116),(R u116 Z2659 116)⟩⟩,⟨⟨Z261,Z4734,Z7602,Z261⟩,⟨Z1154,Z5261,Z1154,Z1154⟩,⟨Z2021,(R (R Z6172 u74 74) u75 75),Z2021,Z2021⟩,⟨(R u118 (R u116 Z2879 116) 118),Z6973,(R u118 (R u116 Z2879 116) 118),(R u118 (R u116 Z2879 116) 118)⟩⟩,⟨⟨Z404,Z4857,Z7831,Z404⟩,⟨Z1327,Z5534,Z1327,Z1327⟩,⟨Z2208,Z6387,Z2208,Z2208⟩,⟨Z3177,Z7109,Z3177,Z3177⟩⟩,⟨⟨Z688,Z5007,Z688,Z688⟩,⟨(R u96 Z1547 96),Z5738,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2362 48),(R Z6702 u123 123),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3424,(R Z7264 u74 74),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3759,(R Z7467 u37 37),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u116 Z1024 116),Z5155,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u116 Z1854 116),Z6026,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u118 (R u113 Z2712 113) 118),Z6882,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z291,Z4754,(R Z7632 u123 123),Z291⟩,⟨Z1186,Z5298,Z1186,Z1186⟩,⟨(R u48 Z2048 48),(R Z6234 u75 75),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2975,(R Z7015 u37 37),Z2975,Z2975⟩⟩,⟨⟨Z519,Z4887,Z519,Z519⟩,⟨(R (R Z1411 u75 75) u123 123),Z5573,(R (R Z1411 u75 75) u123 123),(R (R Z1411 u75 75) u123 123)⟩,⟨(R u48 Z2259 48),Z6440,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3236,Z7154,Z3236,Z3236⟩⟩,⟨⟨Z740,Z5045,Z740,Z740⟩,⟨(R u32 Z1582 32),Z5784,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2406 48),Z6727,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3460,(R Z7307 u75 75),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z160,Z3831,Z7505,Z160⟩,⟨Z1082,Z5184,Z1082,Z1082⟩,⟨(R (R Z1946 u34 34) u37 37),Z6074,(R (R Z1946 u34 34) u37 37),(R (R Z1946 u34 34) u37 37)⟩,⟨(R u118 (R Z2781 u114 114) 118),(R Z6908 u74 74),(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4777,(R Z7683 u123 123),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1209 32),Z5368,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6282 u75 75),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7051 u74 74) u123 123),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R Z617 u74 74),Z4912,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1456 96),Z5637,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2311,(R Z6570 u37 37),Z2311,Z2311⟩,⟨Z3317,(R (R (R Z7186 u74 74) u75 75) u123 123),Z3317,Z3317⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5066,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1645 96),Z5834,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2458 48),(R (R Z6756 u37 37) u74 74),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3521,(R Z7334 u75 75),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z190,Z3869,Z7548,Z190⟩,⟨(R u118 Z1125 118),Z5227,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1983,Z6120,Z1983,Z1983⟩,⟨Z2823,Z6942,Z2823,Z2823⟩⟩,⟨⟨Z349,Z4817,Z7795,Z349⟩,⟨(R u96 Z1247 96),Z5430,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2157 u34 34),(R Z6320 u37 37),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R (R Z3126 u53 53) u57 57),Z7082,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z659,Z4940,Z659,Z659⟩,⟨(R u89 Z1505 89),Z5691,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2339,(R Z6618 u37 37),Z2339,Z2339⟩,⟨Z3341,(R Z7218 u74 74),Z3341,Z3341⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5087,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R u98 Z1753 98),Z5867,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u112 Z2482 112),(R Z6798 u37 37),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3618,(R Z7379 u75 75),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3701,Z7425,(R u65 Z25 65)⟩,⟨Z989,Z5137,Z989,Z989⟩,⟨(R Z1813 u97 97),Z5996,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u116 Z2663 116),Z6852,(R u116 Z2663 116),(R u116 Z2663 116)⟩⟩,⟨⟨(R Z268 u5 5),Z4741,(R Z7608 u37 37),(R Z268 u5 5)⟩,⟨Z1161,Z5266,Z1161,Z1161⟩,⟨Z2026,(R Z6182 u74 74),Z2026,Z2026⟩,⟨(R u113 Z2936 113),Z6979,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z4866,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u89 Z1337 89),Z5541,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R Z2236 u123 123),Z6399,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R Z3182 u54 54),(R Z7116 u123 123),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z697,Z5017,Z697,Z697⟩,⟨(R u96 Z1557 96),Z5744,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2377 112),(R Z6710 u123 123),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3433,(R (R (R Z7270 u37 37) u74 74) u123 123),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3763,(R Z7484 u123 123),(R u65 Z115 65)⟩,⟨(R u116 Z1030 116),Z5164,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1899,(R Z6036 u74 74),Z1899,Z1899⟩,⟨(R u113 Z2719 113),Z6888,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z296,Z4760,Z7657,Z296⟩,⟨Z1190,Z5305,Z1190,Z1190⟩,⟨(R u112 Z2064 112),(R Z6242 u75 75),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2985,Z7021,Z2985,Z2985⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4893,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1425 32),Z5577,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2273 112),Z6460,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3260 u123 123),Z7167,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z749,Z5052,Z749,Z749⟩,⟨(R u96 Z1602 96),Z5807,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2411 48),Z6735,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3465,(R Z7313 u75 75),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3855,Z7511,(R Z164 u3 3)⟩,⟨(R Z1091 u81 81),Z5189,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u118 Z1953 118),(R Z6094 u123 123),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u118 (R Z2786 u114 114) 118),(R (R Z6915 u74 74) u123 123),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨Z333,Z4781,(R Z7772 u37 37),Z333⟩,⟨(R u32 Z1216 32),Z5380,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2113,(R Z6290 u75 75),Z2113,Z2113⟩,⟨Z3075,(R Z7056 u75 75),Z3075,Z3075⟩⟩,⟨⟨Z628,Z4917,Z628,Z628⟩,⟨Z1475,Z5652,Z1475,Z1475⟩,⟨Z2326,Z6586,Z2326,Z2326⟩,⟨Z3322,(R (R Z7194 u37 37) u74 74),Z3322,Z3322⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5070,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1649 96),Z5848,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2469 48),(R (R Z6762 u74 74) u123 123),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3528,(R (R Z7341 u75 75) u123 123),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3874,Z7563,(R u65 Z221 65)⟩,⟨Z1129,Z5232,Z1129,Z1129⟩,⟨Z1996,(R Z6138 u37 37),Z1996,Z1996⟩,⟨Z2834,Z6950,Z2834,Z2834⟩⟩,⟨⟨Z353,Z4822,(R (R Z7801 u37 37) u123 123),Z353⟩,⟨(R u89 Z1286 89),Z5484,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨(R u98 Z2164 98),Z6336,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3141,Z7088,Z3141,Z3141⟩⟩,⟨⟨Z666,Z4959,Z666,Z666⟩,⟨(R u89 Z1511 89),Z5695,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2343,(R Z6626 u37 37),Z2343,Z2343⟩,⟨Z3372,(R (R Z7225 u74 74) u123 123),Z3372,Z3372⟩⟩,⟨⟨Z941,Z5096,Z941,Z941⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u114 114),Z5872,(R (R u98 (R Z1762 u97 97) 98) u114 114),(R (R u98 (R Z1762 u97 97) 98) u114 114)⟩,⟨(R u112 Z2487 112),Z6805,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3645,(R (R Z7395 u75 75) u123 123),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3708,(R Z7453 u37 37),(R u1 Z36 1)⟩,⟨Z997,Z5144,Z997,Z997⟩,⟨Z1818,(R Z6000 u37 37),Z1818,Z1818⟩,⟨(R u116 Z2673 116),(R Z6860 u37 37),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z276,Z4745,Z7614,Z276⟩,⟨Z1167,Z5285,Z1167,Z1167⟩,⟨Z2030,(R Z6206 u74 74),Z2030,Z2030⟩,⟨(R u50 Z2957 50),Z7005,(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z475,Z4875,Z475,Z475⟩,⟨Z1351,Z5560,Z1351,Z1351⟩,⟨(R (R Z2240 u75 75) u123 123),Z6416,(R (R Z2240 u75 75) u123 123),(R (R Z2240 u75 75) u123 123)⟩,⟨(R u118 Z3201 118),Z7142,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z721,Z5030,Z721,Z721⟩,⟨(R u96 Z1561 96),Z5749,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2387 112),(R Z6715 u75 75),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3439,(R (R Z7276 u74 74) u123 123),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,(R Z7493 u37 37),(R u65 Z127 65)⟩,⟨Z1042,Z5173,Z1042,Z1042⟩,⟨Z1911,Z6046,Z1911,Z1911⟩,⟨(R u113 Z2726 113),Z6894,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z300,Z4764,(R Z7663 u37 37),Z300⟩,⟨Z1195,Z5311,Z1195,Z1195⟩,⟨(R u112 Z2071 112),(R Z6258 u75 75),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2994 u114 114),(R Z7034 u123 123),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z567,Z4900,Z567,Z567⟩,⟨(R u32 Z1432 32),Z5585,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2280 112),Z6468,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7171,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z771 u75 75),Z5057,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u96 Z1606 96),Z5816,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2431 112),Z6741,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3500,(R Z7319 u75 75),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z175,Z3859,Z7536,Z175⟩,⟨Z1100,Z5202,Z1100,Z1100⟩,⟨(R u118 Z1958 118),(R Z6102 u74 74),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z2797,(R (R Z6924 u37 37) u75 75),Z2797,Z2797⟩⟩,⟨⟨Z340,Z4791,Z7778,Z340⟩,⟨(R u96 Z1229 96),Z5401,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2131 u97 97),Z6295,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u116 Z3093 116),(R Z7065 u75 75),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4922,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R Z1489 u25 25),Z5679,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2330,(R Z6594 u123 123),Z2330,Z2330⟩,⟨Z3326,(R Z7203 u74 74),Z3326,Z3326⟩⟩,⟨⟨(R u50 Z898 50),Z5075,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u96 Z1653 96),Z5856,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2474 112),(R (R Z6771 u37 37) u75 75),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3564,(R Z7366 u75 75),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3878,(R Z7570 u37 37),(R u65 Z231 65)⟩,⟨(R u118 Z1134 118),Z5240,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2007,Z6154,Z2007,Z2007⟩,⟨Z2838,(R Z6957 u123 123),Z2838,Z2838⟩⟩,⟨⟨Z374,Z4831,(R Z7814 u37 37),Z374⟩,⟨(R u89 Z1293 89),Z5505,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R u98 Z2176 98),(R Z6344 u123 123),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3151,Z7095,Z3151,Z3151⟩⟩,⟨⟨Z670,Z4971,Z670,Z670⟩,⟨(R u32 Z1522 32),Z5706,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2347,Z6642,Z2347,Z2347⟩,⟨Z3388,(R Z7235 u74 74),Z3388,Z3388⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5108,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5954,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z6811,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,⟨Z3652,Z7402,Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3735,(R Z7461 u37 37),(R u1 Z41 1)⟩,⟨Z1018,Z5149,Z1018,Z1018⟩,⟨(R u98 Z1846 98),Z6016,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u116 (R Z2677 u114 114) 116),Z6866,(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩⟩,⟨⟨Z286,Z4750,Z7627,Z286⟩,⟨Z1178,Z5291,Z1178,Z1178⟩,⟨(R u48 Z2039 48),(R (R Z6226 u74 74) u123 123),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u50 Z2961 50),(R Z7009 u37 37),(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨(R Z481 u9 9),Z4882,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R Z1381 u25 25),Z5565,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R u48 Z2249 48),Z6424,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3222,(R Z7148 u37 37),Z3222,Z3222⟩⟩,⟨⟨Z736,Z5040,Z736,Z736⟩,⟨(R u32 Z1578 32),Z5764,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2401,Z6719,Z2401,Z2401⟩,⟨Z3447,(R Z7291 u74 74),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z153,Z3827,(R Z7499 u123 123),Z153⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5177,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R Z1922 u97 97),Z6066,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u118 Z2774 118),(R (R Z6901 u74 74) u75 75),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z320,Z4771,Z7669,Z320⟩,⟨Z1199,Z5339,Z1199,Z1199⟩,⟨Z2083,(R Z6266 u75 75),Z2083,Z2083⟩,⟨Z3005,(R Z7041 u74 74),Z3005,Z3005⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z4906,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R u96 Z1446 96),Z5610,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2287 112),Z6484,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7179 u74 74) u75 75),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z775 u75 75),Z5061,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u32 Z1636 32),Z5825,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2435 112),(R Z6750 u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3506,(R Z7325 u75 75),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z180,Z3863,(R Z7542 u37 37),Z180⟩,⟨(R Z1119 u54 54),Z5213,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R u118 (R u98 Z1967 98) 118),Z6110,(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,⟨(R (R Z2810 u51 51) u53 53),Z6934,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z345,Z4805,Z7791,Z345⟩,⟨(R u96 Z1238 96),Z5414,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2136,Z6304,Z2136,Z2136⟩,⟨Z3108,(R Z7074 u37 37),Z3108,Z3108⟩⟩,⟨⟨Z651,Z4931,Z651,Z651⟩,⟨Z1500,Z5685,Z1500,Z1500⟩,⟨Z2335,(R Z6602 u37 37),Z2335,Z2335⟩,⟨Z3333,(R Z7211 u74 74),Z3333,Z3333⟩⟩,⟨⟨Z920,Z5081,Z920,Z920⟩,⟨(R u96 Z1657 96),Z5862,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2478 112),(R Z6785 u37 37),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3613,(R (R Z7373 u37 37) u75 75),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3884,Z7577,(R u65 Z238 65)⟩,⟨(R u118 Z1140 118),Z5252,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2016,(R Z6162 u123 123),Z2016,Z2016⟩,⟨(R Z2865 u52 52),(R Z6963 u37 37),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z379,Z4843,Z7827,Z379⟩,⟨(R u89 (R Z1304 u81 81) 89),Z5526,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨Z2191,Z6368,Z2191,Z2191⟩,⟨Z3156,Z7103,Z3156,Z3156⟩⟩,⟨⟨Z678,Z4989,Z678,Z678⟩,⟨(R u32 Z1533 32),Z5724,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2352 48),Z6690,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3399,(R Z7258 u74 74),Z3399,Z3399⟩⟩,⟨⟨Z971,Z5116,Z971,Z971⟩,⟨Z1796,(R Z5962 u74 74),Z1796,Z1796⟩,⟨(R u116 (R u113 Z2605 113) 116),Z6817,(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,⟨Z3658,Z7408,Z3658,Z3658⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3684,Z7420,(R u65 Z20 65)⟩,⟨(R Z985 u81 81),Z5132,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1808,Z5980,Z1808,Z1808⟩,⟨(R u116 Z2660 116),Z6828,(R u116 Z2660 116),(R u116 Z2660 116)⟩⟩,⟨⟨Z262,Z4736,(R Z7603 u123 123),Z262⟩,⟨Z1155,Z5263,Z1155,Z1155⟩,⟨Z2022,(R Z6174 u74 74),Z2022,Z2022⟩,⟨(R u113 Z2924 113),(R Z6974 u37 37),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z405,Z4858,(R Z7849 u123 123),Z405⟩,⟨(R Z1330 u25 25),Z5537,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2209,Z6392,Z2209,Z2209⟩,⟨(R Z3179 u54 54),(R Z7110 u37 37),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z689,Z5010,Z689,Z689⟩,⟨(R u96 Z1548 96),Z5741,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2364 48),(R Z6704 u123 123),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3427,(R (R Z7265 u37 37) u74 74),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3760,Z7470,(R u65 Z67 65)⟩,⟨(R u116 Z1025 116),Z5157,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u116 (R u98 Z1856 98) 116),Z6030,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨(R u118 (R u113 Z2713 113) 118),(R Z6884 u74 74),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z293,Z4755,(R Z7652 u37 37),Z293⟩,⟨Z1187,Z5302,Z1187,Z1187⟩,⟨(R u48 Z2050 48),(R Z6236 u75 75),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2976,Z7018,Z2976,Z2976⟩⟩,⟨⟨Z522,Z4888,Z522,Z522⟩,⟨(R u32 Z1418 32),Z5574,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2260 48),(R Z6444 u123 123),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3253,Z7155,Z3253,Z3253⟩⟩,⟨⟨Z741,Z5046,Z741,Z741⟩,⟨(R u96 Z1599 96),Z5785,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2407 48),(R Z6729 u123 123),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3462,(R Z7308 u75 75),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z161,Z3832,Z7508,Z161⟩,⟨Z1083,Z5185,Z1083,Z1083⟩,⟨(R (R Z1948 u37 37) u54 54),Z6076,(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨(R u118 (R Z2782 u114 114) 118),(R (R Z6909 u37 37) u74 74),(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩⟩,⟨⟨Z328,Z4778,(R Z7685 u123 123),Z328⟩,⟨(R u32 Z1210 32),Z5374,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6284 u75 75),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7052 u74 74),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z618,Z4914,Z618,Z618⟩,⟨(R u96 Z1457 96),Z5638,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2314,(R Z6572 u37 37),Z2314,Z2314⟩,⟨Z3319,(R Z7188 u74 74),Z3319,Z3319⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5067,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1646 96),Z5836,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2462 48),(R Z6757 u74 74),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3522,(R (R Z7335 u37 37) u75 75),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z191,Z3871,(R Z7550 u123 123),Z191⟩,⟨Z1126,Z5228,Z1126,Z1126⟩,⟨Z1984,Z6122,Z1984,Z1984⟩,⟨Z2829,(R Z6944 u123 123),Z2829,Z2829⟩⟩,⟨⟨Z350,Z4818,(R Z7796 u123 123),Z350⟩,⟨(R u89 Z1281 89),Z5453,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2159,Z6322,Z2159,Z2159⟩,⟨(R (R Z3131 u53 53) u57 57),Z7083,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z660,Z4946,Z660,Z660⟩,⟨Z1508,Z5692,Z1508,Z1508⟩,⟨Z2340,(R Z6620 u37 37),Z2340,Z2340⟩,⟨Z3352,(R (R Z7219 u37 37) u74 74),Z3352,Z3352⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5088,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u98 Z1756 98),Z5868,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u112 Z2483 112),Z6799,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3619,(R Z7380 u75 75),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3703,(R Z7426 u37 37),(R u65 Z28 65)⟩,⟨Z991,Z5139,Z991,Z991⟩,⟨(R Z1814 u97 97),(R Z5997 u37 37),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u116 Z2664 116),Z6855,(R u116 Z2664 116),(R u116 Z2664 116)⟩⟩,⟨⟨(R Z269 u5 5),Z4742,(R Z7609 u37 37),(R Z269 u5 5)⟩,⟨Z1164,Z5267,Z1164,Z1164⟩,⟨Z2027,(R Z6198 u74 74),Z2027,Z2027⟩,⟨(R u113 (R u89 Z2937 89) 113),(R Z6980 u123 123),(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z470,Z4868,Z470,Z470⟩,⟨(R u89 Z1338 89),Z5549,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R Z2237 u75 75),Z6402,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R Z3184 u54 54),(R Z7137 u37 37),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z706,Z5019,Z706,Z706⟩,⟨(R u96 Z1558 96),Z5745,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2378 112),(R Z6712 u123 123),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3434,(R (R Z7271 u37 37) u74 74),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3764,(R Z7486 u123 123),(R u65 Z117 65)⟩,⟨(R u116 Z1031 116),Z5165,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1901,(R Z6038 u75 75),Z1901,Z1901⟩,⟨(R u113 Z2720 113),Z6889,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z297,Z4761,(R Z7658 u123 123),Z297⟩,⟨Z1191,Z5306,Z1191,Z1191⟩,⟨(R u112 Z2065 112),(R Z6244 u75 75),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2988,Z7031,Z2988,Z2988⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4896,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1426 32),Z5580,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2274 112),(R Z6462 u37 37),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3261,(R Z7168 u123 123),Z3261,Z3261⟩⟩,⟨⟨Z764,Z5053,Z764,Z764⟩,⟨(R u96 Z1603 96),Z5810,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2428 112),Z6736,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3467,(R Z7316 u75 75),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3856,(R Z7531 u37 37),(R Z165 u3 3)⟩,⟨(R Z1093 u81 81),Z5190,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R u98 Z1955 98),(R Z6096 u123 123),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2787,(R Z6916 u74 74),Z2787,Z2787⟩⟩,⟨⟨Z334,Z4782,(R Z7773 u37 37),Z334⟩,⟨(R u32 Z1218 32),Z5391,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2115,(R Z6292 u75 75),Z2115,Z2115⟩,⟨(R Z3077 u52 52),(R Z7059 u75 75),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z634,Z4919,Z634,Z634⟩,⟨Z1476,Z5658,Z1476,Z1476⟩,⟨Z2327,Z6588,Z2327,Z2327⟩,⟨Z3323,(R Z7195 u74 74),Z3323,Z3323⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5071,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1650 96),Z5849,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2471 48),(R Z6763 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3531,(R Z7342 u75 75),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3875,Z7565,(R u65 Z225 65)⟩,⟨(R u118 Z1130 118),Z5233,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R Z2001 u37 37),(R Z6140 u37 37),(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨Z2835,(R Z6951 u37 37),Z2835,Z2835⟩⟩,⟨⟨Z354,Z4823,(R Z7802 u37 37),Z354⟩,⟨(R u89 Z1287 89),Z5487,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨Z2165,Z6338,Z2165,Z2165⟩,⟨Z3143,Z7091,Z3143,Z3143⟩⟩,⟨⟨Z667,Z4960,Z667,Z667⟩,⟨Z1516,Z5696,Z1516,Z1516⟩,⟨Z2344,(R Z6628 u37 37),Z2344,Z2344⟩,⟨Z3375,(R Z7226 u74 74),Z3375,Z3375⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5097,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u114 114),Z5895,(R (R u98 (R Z1763 u97 97) 98) u114 114),(R (R u98 (R Z1763 u97 97) 98) u114 114)⟩,⟨(R u113 Z2511 113),Z6806,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3647,(R Z7396 u75 75),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3710,Z7454,(R u1 Z37 1)⟩,⟨(R Z1014 u52 52),Z5145,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1843 u52 52),Z6002,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u116 Z2674 116),(R (R Z6861 u37 37) u123 123),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z281,Z4746,Z7615,Z281⟩,⟨Z1172,Z5286,Z1172,Z1172⟩,⟨(R u48 Z2032 48),(R Z6218 u74 74),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2958,Z7006,Z2958,Z2958⟩⟩,⟨⟨Z477,Z4876,Z477,Z477⟩,⟨(R Z1359 u74 74),Z5561,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R (R Z2241 u75 75) u123 123),(R Z6418 u37 37),(R (R Z2241 u75 75) u123 123),(R (R Z2241 u75 75) u123 123)⟩,⟨(R u118 Z3202 118),(R Z7143 u123 123),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R Z723 u74 74),Z5032,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1575 32),Z5750,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2388 112),Z6716,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3443,(R Z7287 u74 74),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3824,Z7494,(R u65 Z130 65)⟩,⟨Z1044,Z5174,Z1044,Z1044⟩,⟨(R Z1918 u97 97),Z6050,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u118 Z2763 118),Z6897,(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨Z308,Z4766,(R Z7664 u37 37),Z308⟩,⟨Z1196,Z5312,Z1196,Z1196⟩,⟨(R u112 Z2073 112),(R Z6260 u75 75),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2996 u114 114),Z7035,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z588,Z4902,Z588,Z588⟩,⟨(R u96 Z1440 96),Z5586,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2281 112),Z6478,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7174 u74 74) u75 75),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z772 u75 75),Z5058,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u96 Z1607 96),Z5817,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2432 112),Z6744,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3501,(R Z7320 u75 75),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z176,Z3860,(R Z7537 u123 123),Z176⟩,⟨Z1101,Z5203,Z1101,Z1101⟩,⟨(R u118 Z1960 118),(R Z6104 u74 74),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2807,(R Z6925 u75 75),Z2807,Z2807⟩⟩,⟨⟨Z341,Z4793,Z7779,Z341⟩,⟨(R u96 Z1232 96),Z5404,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2133 u97 97),Z6298,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3094,Z7068,Z3094,Z3094⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4923,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u89 Z1497 89),Z5681,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2332,(R Z6596 u123 123),Z2332,Z2332⟩,⟨Z3327,(R Z7206 u74 74),Z3327,Z3327⟩⟩,⟨⟨(R u50 Z899 50),Z5077,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R u96 Z1654 96),Z5858,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2475 112),(R Z6772 u75 75),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3572,(R Z7367 u75 75),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3879,Z7571,(R u65 Z232 65)⟩,⟨(R u118 Z1137 118),Z5242,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2010,Z6156,Z2010,Z2010⟩,⟨Z2839,Z6958,Z2839,Z2839⟩⟩,⟨⟨Z375,Z4833,(R (R Z7815 u37 37) u123 123),Z375⟩,⟨(R u89 Z1296 89),Z5508,(R u89 Z1296 89),(R u89 Z1296 89)⟩,⟨(R u98 Z2179 98),Z6346,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3152,Z7098,Z3152,Z3152⟩⟩,⟨⟨Z671,Z4975,Z671,Z671⟩,⟨(R u32 Z1523 32),Z5707,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2349 48),Z6643,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3394,(R (R Z7236 u74 74) u123 123),Z3394,Z3394⟩⟩,⟨⟨Z967,Z5111,Z967,Z967⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5956,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u50 (R u49 Z2531 49) 50),Z6814,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3653,(R Z7403 u37 37),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3738,(R Z7464 u37 37),(R u1 Z43 1)⟩,⟨(R u116 Z1019 116),Z5150,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u116 (R u98 Z1847 98) 116),Z6020,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨(R u116 (R Z2678 u114 114) 116),(R Z6867 u123 123),(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩⟩,⟨⟨Z287,Z4751,Z7629,Z287⟩,⟨Z1180,Z5292,Z1180,Z1180⟩,⟨(R u48 Z2044 48),(R (R Z6228 u74 74) u123 123),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2962,(R Z7012 u37 37),Z2962,Z2962⟩⟩,⟨⟨(R Z483 u9 9),Z4883,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1385,Z5568,Z1385,Z1385⟩,⟨(R u48 Z2253 48),Z6434,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3223,(R Z7149 u37 37),Z3223,Z3223⟩⟩,⟨⟨Z737,Z5042,Z737,Z737⟩,⟨(R u32 Z1579 32),Z5766,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2403 48),Z6722,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3452,(R Z7293 u75 75),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z154,Z3828,Z7500,Z154⟩,⟨Z1070,Z5178,Z1070,Z1070⟩,⟨(R Z1923 u97 97),Z6068,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u118 Z2775 118),(R Z6903 u74 74),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4772,Z7670,(R (R Z321 u3 3) u5 5)⟩,⟨Z1200,Z5345,Z1200,Z1200⟩,⟨Z2084,(R Z6268 u75 75),Z2084,Z2084⟩,⟨Z3006,(R Z7044 u74 74),Z3006,Z3006⟩⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z4909,(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,⟨(R u96 Z1450 96),Z5624,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2295,(R Z6486 u123 123),Z2295,Z2295⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R Z7180 u37 37) u74 74) u75 75),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z777,Z5062,Z777,Z777⟩,⟨(R u32 Z1642 32),Z5827,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2436 112),(R Z6751 u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3510,(R Z7329 u75 75),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z187,Z3866,(R Z7543 u37 37),Z187⟩,⟨(R Z1121 u54 54),Z5217,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u98 Z1968 98),Z6112,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R (R Z2813 u51 51) u53 53),Z6937,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z346,Z4806,(R Z7792 u123 123),Z346⟩,⟨(R u96 Z1241 96),Z5417,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2140,Z6314,Z2140,Z2140⟩,⟨Z3109,Z7075,Z3109,Z3109⟩⟩,⟨⟨Z652,Z4932,Z652,Z652⟩,⟨Z1502,Z5686,Z1502,Z1502⟩,⟨Z2336,(R Z6604 u37 37),Z2336,Z2336⟩,⟨Z3335,(R (R Z7213 u74 74) u123 123),Z3335,Z3335⟩⟩,⟨⟨Z923,Z5082,Z923,Z923⟩,⟨(R u96 Z1658 96),Z5864,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2479 112),Z6793,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3615,(R (R Z7374 u37 37) u75 75),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3885,(R Z7597 u37 37),(R u65 Z239 65)⟩,⟨(R u118 Z1141 118),Z5254,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2017,(R Z6164 u123 123),Z2017,Z2017⟩,⟨(R (R Z2866 u52 52) u54 54),Z6964,(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨Z380,Z4847,(R Z7828 u123 123),Z380⟩,⟨(R u89 (R Z1305 u81 81) 89),Z5528,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨Z2203,(R Z6370 u37 37),Z2203,Z2203⟩,⟨Z3157,Z7104,Z3157,Z3157⟩⟩,⟨⟨Z679,Z4994,Z679,Z679⟩,⟨(R u32 Z1534 32),Z5727,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2359 48),Z6692,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3412,(R Z7261 u74 74),Z3412,Z3412⟩⟩,⟨⟨Z979,Z5122,Z979,Z979⟩,⟨Z1797,(R Z5964 u74 74),Z1797,Z1797⟩,⟨(R u113 Z2613 113),Z6820,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3660,(R Z7409 u123 123),Z3660,Z3660⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3697,(R Z7421 u123 123),(R u65 Z21 65)⟩,⟨(R Z986 u81 81),Z5134,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1809,Z5982,Z1809,Z1809⟩,⟨(R u116 Z2661 116),(R Z6848 u37 37),(R u116 Z2661 116),(R u116 Z2661 116)⟩⟩,⟨⟨Z263,Z4737,Z7604,Z263⟩,⟨Z1159,Z5264,Z1159,Z1159⟩,⟨Z2024,(R Z6176 u74 74),Z2024,Z2024⟩,⟨(R u113 Z2927 113),Z6975,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z4861,(R Z7852 u123 123),(R u89 (R u65 Z449 65) 89)⟩,⟨Z1333,Z5538,Z1333,Z1333⟩,⟨Z2217,(R Z6394 u123 123),Z2217,Z2217⟩,⟨(R Z3180 u54 54),Z7111,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z694,Z5011,Z694,Z694⟩,⟨(R u96 Z1549 96),Z5742,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2375 112),Z6706,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3428,(R (R Z7268 u37 37) u74 74),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3761,Z7471,(R u98 (R u65 Z68 65) 98)⟩,⟨(R u116 Z1028 116),Z5159,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u116 (R u98 Z1858 98) 116),Z6032,(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,⟨(R u118 (R u113 Z2714 113) 118),Z6886,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨Z294,Z4757,Z7653,Z294⟩,⟨Z1188,Z5303,Z1188,Z1188⟩,⟨(R u112 Z2058 112),(R Z6238 u75 75),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2982,Z7019,Z2982,Z2982⟩⟩,⟨⟨Z531,Z4889,Z531,Z531⟩,⟨(R u32 Z1419 32),Z5575,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2261 48),Z6448,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3258 u123 123),(R Z7156 u123 123),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨Z747,Z5049,Z747,Z747⟩,⟨(R u96 Z1600 96),Z5788,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2409 48),(R Z6731 u74 74),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3463,(R Z7311 u75 75),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3852,Z7509,(R Z162 u3 3)⟩,⟨(R Z1089 u81 81),Z5186,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R (R Z1950 u34 34) u54 54),Z6088,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R u118 (R Z2783 u114 114) 118),(R Z6910 u74 74),(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨Z329,Z4779,(R Z7687 u123 123),Z329⟩,⟨(R u32 Z1212 32),Z5376,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z6286 u75 75) u123 123),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7054 u75 75),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z621,Z4915,Z621,Z621⟩,⟨(R u96 Z1458 96),Z5642,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2318,Z6574,Z2318,Z2318⟩,⟨Z3320,(R Z7190 u74 74),Z3320,Z3320⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5068,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1647 96),Z5837,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2465 48),(R Z6760 u74 74),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3524,(R Z7336 u75 75),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z192,Z3872,Z7551,Z192⟩,⟨Z1127,Z5229,Z1127,Z1127⟩,⟨Z1987,Z6134,Z1987,Z1987⟩,⟨Z2831,Z6946,Z2831,Z2831⟩⟩,⟨⟨Z351,Z4819,(R Z7799 u37 37),Z351⟩,⟨(R u89 Z1283 89),Z5459,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨(R Z2161 u34 34),Z6324,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨Z3132,Z7086,Z3132,Z3132⟩⟩,⟨⟨Z664,Z4956,Z664,Z664⟩,⟨(R u89 Z1509 89),Z5693,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨Z2341,(R (R Z6622 u37 37) u123 123),Z2341,Z2341⟩,⟨Z3357,(R Z7223 u74 74),Z3357,Z3357⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5091,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5870,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u112 Z2484 112),Z6802,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3620,(R (R Z7381 u75 75) u123 123),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3704,Z7427,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z992,Z5141,Z992,Z992⟩,⟨(R Z1815 u97 97),(R Z5998 u37 37),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u116 Z2671 116),(R Z6856 u37 37),(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨(R Z270 u5 5),Z4743,(R (R Z7610 u37 37) u123 123),(R Z270 u5 5)⟩,⟨Z1165,Z5279,Z1165,Z1165⟩,⟨Z2028,(R Z6200 u74 74),Z2028,Z2028⟩,⟨(R u113 (R u89 Z2939 89) 113),(R Z7001 u37 37),(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z471,Z4869,Z471,Z471⟩,⟨(R u89 Z1340 89),Z5558,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R (R Z2238 u75 75) u123 123),Z6404,(R (R Z2238 u75 75) u123 123),(R (R Z2238 u75 75) u123 123)⟩,⟨(R u118 Z3189 118),Z7138,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R Z718 u74 74),Z5023,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1559 96),Z5746,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2385 112),Z6713,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3436,(R Z7274 u74 74),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3820,Z7489,(R u65 Z118 65)⟩,⟨(R u116 Z1035 116),Z5168,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1905,Z6042,Z1905,Z1905⟩,⟨(R u113 Z2724 113),Z6892,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z298,Z4762,Z7659,Z298⟩,⟨Z1192,Z5308,Z1192,Z1192⟩,⟨(R u112 Z2067 112),(R Z6246 u75 75),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2991,(R Z7032 u123 123),Z2991,Z2991⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4897,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1430 32),Z5582,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2275 112),(R Z6464 u37 37),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3262 u123 123),Z7169,(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨Z765,Z5055,Z765,Z765⟩,⟨(R u96 Z1604 96),Z5813,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2429 112),Z6739,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3495,(R Z7317 u75 75),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z173,Z3857,Z7532,Z173⟩,⟨(R Z1094 u81 81),Z5192,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R u118 (R u98 Z1956 98) 118),Z6098,(R u118 (R u98 Z1956 98) 118),(R u118 (R u98 Z1956 98) 118)⟩,⟨Z2795,(R Z6918 u75 75),Z2795,Z2795⟩⟩,⟨⟨Z335,Z4783,(R (R Z7774 u37 37) u123 123),Z335⟩,⟨(R u32 Z1219 32),Z5393,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2121,Z6293,Z2121,Z2121⟩,⟨(R Z3078 u52 52),(R (R Z7060 u37 37) u75 75),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4920,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1481,Z5670,Z1481,Z1481⟩,⟨Z2328,Z6590,Z2328,Z2328⟩,⟨Z3324,(R Z7198 u74 74),Z3324,Z3324⟩⟩,⟨⟨Z883,Z5072,Z883,Z883⟩,⟨(R u96 Z1651 96),Z5852,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2472 112),(R Z6764 u75 75),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3533,(R (R Z7362 u37 37) u75 75),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3876,(R Z7566 u123 123),(R u65 Z226 65)⟩,⟨(R u118 Z1131 118),Z5234,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z2004,Z6142,Z2004,Z2004⟩,⟨Z2836,Z6952,Z2836,Z2836⟩⟩,⟨⟨Z365,Z4824,(R Z7812 u37 37),Z365⟩,⟨(R u89 Z1290 89),Z5494,(R u89 Z1290 89),(R u89 Z1290 89)⟩,⟨(R u98 Z2167 98),Z6340,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3147,(R Z7093 u123 123),Z3147,Z3147⟩⟩,⟨⟨Z668,Z4961,Z668,Z668⟩,⟨(R u32 Z1520 32),Z5701,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2345,Z6640,Z2345,Z2345⟩,⟨Z3384,(R Z7229 u74 74),Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5100,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1765,Z5938,Z1765,Z1765⟩,⟨(R u113 Z2512 113),Z6809,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3649,Z7398,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3715,Z7457,(R u1 Z38 1)⟩,⟨Z1016,Z5146,Z1016,Z1016⟩,⟨(R (R Z1844 u34 34) u52 52),Z6004,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u116 (R Z2675 u114 114) 116),(R Z6862 u37 37),(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩⟩,⟨⟨Z284,Z4747,(R Z7616 u123 123),Z284⟩,⟨Z1175,Z5288,Z1175,Z1175⟩,⟨(R u48 Z2035 48),(R Z6220 u74 74),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2959,(R Z7007 u123 123),Z2959,Z2959⟩⟩,⟨⟨Z478,Z4877,Z478,Z478⟩,⟨Z1360,Z5563,Z1360,Z1360⟩,⟨(R u48 Z2243 48),(R Z6420 u37 37),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3207,Z7144,Z3207,Z3207⟩⟩,⟨⟨Z724,Z5036,Z724,Z724⟩,⟨(R u32 Z1576 32),Z5751,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2389 112),Z6717,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3445,(R (R Z7288 u74 74) u123 123),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3825,Z7497,(R Z139 u75 75)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5175,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R Z1919 u97 97),Z6052,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u118 Z2764 118),Z6898,(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨Z309,Z4769,(R (R Z7665 u37 37) u123 123),Z309⟩,⟨Z1197,Z5332,Z1197,Z1197⟩,⟨(R u112 Z2074 112),(R (R Z6262 u37 37) u75 75),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2997 u114 114),(R Z7039 u74 74),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z590,Z4903,Z590,Z590⟩,⟨(R u96 Z1444 96),Z5597,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2285 112),Z6480,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7175 u74 74) u75 75),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z773 u75 75),Z5059,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u96 Z1608 96),Z5819,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2433 112),Z6745,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3503,(R Z7323 u75 75),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z177,Z3861,Z7538,Z177⟩,⟨Z1103,Z5207,Z1103,Z1103⟩,⟨(R u118 (R u98 Z1962 98) 118),(R Z6106 u75 75),(R u118 (R u98 Z1962 98) 118),(R u118 (R u98 Z1962 98) 118)⟩,⟨(R (R Z2808 u51 51) u53 53),(R (R Z6930 u75 75) u123 123),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z343,Z4797,(R Z7780 u123 123),Z343⟩,⟨(R u96 Z1235 96),Z5406,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2134 u97 97),Z6300,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R Z3101 u123 123),Z7069,(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨Z647,Z4926,Z647,Z647⟩,⟨(R u89 Z1498 89),Z5683,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2333,Z6598,Z2333,Z2333⟩,⟨Z3328,(R (R Z7207 u37 37) u74 74),Z3328,Z3328⟩⟩,⟨⟨(R u50 Z902 50),Z5078,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R u96 Z1655 96),Z5859,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2476 112),Z6779,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3579,(R Z7369 u75 75),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3880,Z7574,(R u65 Z233 65)⟩,⟨Z1138,Z5246,Z1138,Z1138⟩,⟨Z2014,Z6158,Z2014,Z2014⟩,⟨Z2840,Z6959,Z2840,Z2840⟩⟩,⟨⟨Z377,Z4837,(R Z7816 u37 37),Z377⟩,⟨(R u89 Z1299 89),Z5520,(R u89 Z1299 89),(R u89 Z1299 89)⟩,⟨(R Z2185 u74 74),Z6348,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3153,(R Z7099 u37 37),Z3153,Z3153⟩⟩,⟨⟨Z676,Z4984,Z676,Z676⟩,⟨(R u32 Z1531 32),Z5712,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2350 48),(R Z6646 u123 123),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3395,(R Z7237 u74 74),Z3395,Z3395⟩⟩,⟨⟨Z968,Z5113,Z968,Z968⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5958,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u116 (R u113 Z2602 113) 116),Z6815,(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,⟨Z3654,Z7404,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3756,(R Z7465 u37 37),(R u65 Z62 65)⟩,⟨(R u116 Z1022 116),Z5151,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u98 Z1848 98),(R Z6022 u123 123),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u116 (R Z2680 u114 114) 116),Z6878,(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩⟩,⟨⟨Z289,Z4752,(R Z7630 u123 123),Z289⟩,⟨Z1181,Z5294,Z1181,Z1181⟩,⟨(R u48 Z2045 48),(R Z6230 u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2965,(R Z7013 u37 37),Z2965,Z2965⟩⟩,⟨⟨(R Z484 u9 9),Z4884,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u89 Z1388 89),Z5570,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u48 Z2254 48),Z6436,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3234,(R (R Z7150 u37 37) u123 123),Z3234,Z3234⟩⟩,⟨⟨Z738,Z5043,Z738,Z738⟩,⟨(R u32 Z1580 32),Z5770,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2404 48),(R Z6723 u37 37),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3455,(R Z7298 u75 75),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z158,Z3829,Z7503,Z158⟩,⟨Z1076,Z5179,Z1076,Z1076⟩,⟨Z1924,(R Z6070 u37 37),Z1924,Z1924⟩,⟨(R u118 Z2776 118),(R Z6904 u74 74),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4773,(R Z7671 u123 123),(R (R Z322 u3 3) u5 5)⟩,⟨Z1201,Z5357,Z1201,Z1201⟩,⟨(R (R Z2104 u33 33) u57 57),(R Z6278 u75 75),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z3009,(R (R Z7045 u37 37) u74 74),Z3009,Z3009⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z4910,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u96 Z1451 96),Z5635,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2305,(R Z6488 u123 123),Z2305,Z2305⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7181 u74 74) u75 75),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5064,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1643 96),Z5831,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2437 112),(R Z6752 u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3515,(R (R Z7330 u75 75) u123 123),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z188,Z3867,(R (R Z7544 u37 37) u123 123),Z188⟩,⟨Z1122,Z5221,Z1122,Z1122⟩,⟨(R u118 (R u98 Z1969 98) 118),Z6114,(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,⟨Z2819,(R Z6938 u37 37),Z2819,Z2819⟩⟩,⟨⟨Z347,Z4807,Z7793,Z347⟩,⟨(R u96 Z1242 96),Z5423,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2143,Z6316,Z2143,Z2143⟩,⟨Z3115,Z7078,Z3115,Z3115⟩⟩,⟨⟨Z654,Z4935,Z654,Z654⟩,⟨(R u89 Z1503 89),Z5687,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2337,(R Z6614 u37 37),Z2337,Z2337⟩,⟨Z3337,(R Z7214 u74 74),Z3337,Z3337⟩⟩,⟨⟨Z926,Z5083,Z926,Z926⟩,⟨(R u98 Z1749 98),Z5865,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2480 112),Z6794,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3616,(R (R (R Z7375 u37 37) u75 75) u123 123),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z244,Z3886,Z7598,Z244⟩,⟨Z1142,Z5257,Z1142,Z1142⟩,⟨Z2018,Z6168,Z2018,Z2018⟩,⟨(R u118 (R u116 Z2867 116) 118),Z6968,(R u118 (R u116 Z2867 116) 118),(R u118 (R u116 Z2867 116) 118)⟩⟩,⟨⟨Z401,Z4848,Z7829,Z401⟩,⟨(R u89 (R Z1306 u81 81) 89),Z5529,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨Z2204,(R Z6372 u37 37),Z2204,Z2204⟩,⟨Z3158,(R Z7105 u123 123),Z3158,Z3158⟩⟩,⟨⟨Z680,Z4998,Z680,Z680⟩,⟨(R u32 Z1535 32),Z5731,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2360 48),(R Z6696 u123 123),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3413,(R Z7262 u74 74),Z3413,Z3413⟩⟩,⟨⟨Z980,Z5124,Z980,Z980⟩,⟨Z1798,(R Z5966 u75 75),Z1798,Z1798⟩,⟨(R u113 Z2614 113),(R Z6821 u37 37),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3672,Z7410,Z3672,Z3672⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33785 ok33785)
