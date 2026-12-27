import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s37510 : Store4 := (node (node (node (node (node (node (lf 17314627618) (lf 3408193) (lf 14093533210) (lf 17314627618)) (node (lf 1378133375302656034) (lf 1144014369366499382) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 7583965257) (lf 8043600158137004769310) (lf 7583965257) (lf 7583965257)) (node (lf 17114734831) (lf 14094180434) (lf 17114734831) (lf 17114734831))) (node (node (lf 1252047979033116695) (lf 3211625) (lf 9002902911963730853926) (lf 1252047979033116695)) (node (lf 3825541145) (lf 9371630615761105649680) (lf 3825541145) (lf 3825541145)) (node (lf 135804250415303) (lf 7822230229749414133804) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528306077785) (lf 97859890429964) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 999903581619609750) (lf 918813493921341456) (lf 8707809067571555745862) (lf 999903581619609750)) (node (lf 12819325087) (lf 7600770210677578252312) (lf 12819325087) (lf 12819325087)) (node (lf 6241755165) (lf 134151224172660) (lf 6241755165) (lf 6241755165)) (node (lf 115457138711704186097745982) (lf 891810587452260366) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 6789194545579406164104) (lf 1080950779503992862) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 48933166964745) (lf 6715425576528734748700) (lf 48933166964745) (lf 48933166964745)) (node (lf 1958087) (lf 137449758998548) (lf 1958087) (lf 1958087)) (node (lf 3473689) (lf 15838576660) (lf 3473689) (lf 3473689)))) (node (node (node (lf 109962438312073) (lf 3342663) (lf 8781397866791225835556) (lf 109962438312073)) (node (lf 93091568025198314593337380) (lf 1117004865827602499) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1522266157712302146) (lf 9298059819944828796958) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 132507192107241) (lf 16778535034) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 48932092846101) (lf 3506545) (lf 9224434977634488516646) (lf 48932092846101)) (node (lf 67624193450011) (lf 7379409277394614468624) (lf 67624193450011) (lf 67624193450011)) (node (lf 1777753) (lf 7379517380278345973806) (lf 1777753) (lf 1777753)) (node (lf 69827377979483) (lf 801731996492808204) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1315079681447600162) (lf 756688304778575896) (lf 130857722298476) (lf 1315079681447600162)) (node (lf 1056817) (lf 7379517368183718068248) (lf 1056817) (lf 1056817)) (node (lf 6376087583) (lf 1107974028146950152) (lf 6376087583) (lf 6376087583)) (node (lf 2105597) (lf 1071972167417741326) (lf 2105597) (lf 2105597))) (node (node (lf 11068532865974057410596) (lf 981877083783626787) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 128107668906181) (lf 8855274910680699322396) (lf 128107668906181) (lf 128107668906181)) (node (lf 16175145161) (lf 97867339808794) (lf 16175145161) (lf 16175145161)) (node (lf 3440927) (lf 10066542614) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1187857) (lf 3162451) (lf 127554355527716) (lf 1187857)) (node (lf 65424767508531) (lf 1144030862041055299) (lf 65424767508531) (lf 65424767508531)) (node (lf 64327135043605) (lf 9371927861033094037534) (lf 64327135043605) (lf 64327135043605)) (node (lf 1675405039931916340) (lf 738665108095533064) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 50031738740763) (lf 3449251) (lf 8560235103986494619698) (lf 50031738740763)) (node (lf 4094124077) (lf 8855211853688846254096) (lf 4094124077) (lf 4094124077)) (node (lf 16711885013) (lf 7896026217641687826484) (lf 16711885013) (lf 16711885013)) (node (lf 2072701) (lf 15570108428) (lf 2072701) (lf 2072701))) (node (node (lf 1384489) (lf 774704900767768604) (lf 9076897078030818508882) (lf 1384489)) (node (lf 2105505) (lf 6641539521041959993372) (lf 2105505) (lf 2105505)) (node (lf 17114587295) (lf 137449758998540) (lf 17114587295) (lf 17114587295)) (node (lf 3482023) (lf 891802890870751252) (lf 3482023) (lf 3482023))) (node (node (lf 11142328850567662002190) (lf 1135001672419401772) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 12249124504285802504204) (lf 9298140883638609985564) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 62129722712141) (lf 1044925284308811812) (lf 62129722712141) (lf 62129722712141)) (node (lf 3375401) (lf 108861718052886) (lf 3375401) (lf 3375401)))) (node (node (node (lf 29139004497941) (lf 3539291) (lf 97867675353126) (lf 29139004497941)) (node (lf 135801968418983) (lf 1135039055815114819) (lf 135801968418983) (lf 135801968418983)) (node (lf 1761367) (lf 8855337967672552390696) (lf 1761367) (lf 1761367)) (node (lf 1684415537923153974) (lf 9002758780282980319240) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 120958896832669) (lf 3408255) (lf 134153572876356) (lf 120958896832669)) (node (lf 16980091053) (lf 8855364976076177129488) (lf 16980091053) (lf 16980091053)) (node (lf 138003676356819) (lf 8043708259921224646714) (lf 138003676356819) (lf 138003676356819)) (node (lf 139104664395965) (lf 97859890528270) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 89464347826477860678582308) (lf 1134992876326117404) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1630279) (lf 7822176177757792567324) (lf 1630279) (lf 1630279)) (node (lf 1810641) (lf 134151224066062) (lf 1810641) (lf 1810641)) (node (lf 3440913) (lf 11945787412) (lf 3440913) (lf 3440913))) (node (node (lf 7583703081) (lf 918833285130780707) (lf 7583703081) (lf 7583703081)) (node (lf 12322920488879407095822) (lf 6715398556030482104350) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 138554573168844) (lf 17248436274) (lf 138554573168844) (lf 138554573168844)) (node (lf 3309875) (lf 1125990074983677978) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 40134926016521) (lf 3522881) (lf 16375513114) (lf 40134926016521)) (node (lf 102266796671155) (lf 1144016568389681187) (lf 102266796671155) (lf 102266796671155)) (node (lf 14027448521) (lf 7379535385880762466334) (lf 14027448521) (lf 14027448521)) (node (lf 140203907735727) (lf 17248911468) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 118209782210711) (lf 3359083) (lf 129753513033766) (lf 118209782210711)) (node (lf 12416639145) (lf 6641530507245635469328) (lf 12416639145) (lf 12416639145)) (node (lf 122609976631447) (lf 9150395803058917769260) (lf 122609976631447) (lf 122609976631447)) (node (lf 113643749955258445145505848) (lf 91262015406092) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 270361) (lf 981863889644314640) (lf 9003056051943247773766) (lf 270361)) (node (lf 17114325175) (lf 9297870665461944008728) (lf 17114325175) (lf 17114325175)) (node (lf 16980353243) (lf 88519813005320) (lf 16980353243) (lf 16980353243)) (node (lf 140204578824383) (lf 1071954575231434766) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 8560118009301034123400) (lf 1134993975837745182) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 57729796874249) (lf 8855247889082935050268) (lf 57729796874249) (lf 57729796874249)) (node (lf 1630375) (lf 747686058896179222) (lf 1630375) (lf 1630375)) (node (lf 3195163) (lf 16778215444) (lf 3195163) (lf 3195163)))) (node (node (node (lf 42334217707533) (lf 3457353) (lf 7305712384087305895972) (lf 42334217707533)) (node (lf 103915996995749) (lf 1144026463994478659) (lf 103915996995749) (lf 103915996995749)) (node (lf 119861130461395) (lf 8043708244528061857822) (lf 119861130461395) (lf 119861130461395)) (node (lf 9445818464107210014928) (lf 1108000967859552338) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 84628054252200188107210760) (lf 3277173) (lf 8560181060790966075442) (lf 84628054252200188107210760)) (node (lf 94905178124558541550665754) (lf 6715371526736136437776) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973401625) (lf 8043618181331607306286) (lf 5973401625) (lf 5973401625)) (node (lf 69827243630651) (lf 1044926379994693644) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 11544101029) (lf 918817891968114712) (lf 134156391448686) (lf 11544101029)) (node (lf 1564849) (lf 9150404799263056248856) (lf 1564849) (lf 1564849)) (node (lf 8523604047) (lf 88520752545804) (lf 8523604047) (lf 8523604047)) (node (lf 3187075) (lf 738672804676943892) (lf 3187075) (lf 3187075))) (node (node (lf 15906250925) (lf 1144006672784883747) (lf 15906250925) (lf 15906250925)) (node (lf 8560262142083443769540) (lf 8043681221830785957916) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638012073) (lf 1056794) (lf 15638012073) (lf 15638012073)) (node (lf 3178789) (lf 8781388851895389683734) (lf 3178789) (lf 3178789)))) (node (node (node (lf 26939175854089) (lf 3342675) (lf 135250937036836) (lf 26939175854089)) (node (lf 65424633258023) (lf 1117010363385823299) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704738771155) (lf 9297933724652820332584) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905641074869) (lf 945830694041583624) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1270064576834289691) (lf 3187075) (lf 9003056040948131495986) (lf 1270064576834289691)) (node (lf 4094074909) (lf 7600842263873569800208) (lf 4094074909) (lf 4094074909)) (node (lf 16711884953) (lf 8043618185729653817398) (lf 16711884953) (lf 16711884953)) (node (lf 114852675792889672658419804) (lf 16509747212) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 57727112241189) (lf 837755296490479644) (lf 57727112241189) (lf 57727112241189)) (node (lf 680003) (lf 7526983236581629083676) (lf 680003) (lf 680003)) (node (lf 1056863) (lf 90170758299662) (lf 1056863) (lf 1056863)) (node (lf 3211529) (lf 1107975676205760532) (lf 3211529) (lf 3211529))) (node (node (lf 12819226791) (lf 918829986596020270) (lf 12819226791) (lf 12819226791)) (node (lf 120960239378628) (lf 6715371534432717832222) (lf 120960239378628) (lf 120960239378628)) (node (lf 59930564993069) (lf 11140382753) (lf 59930564993069) (lf 59930564993069)) (node (lf 3375405) (lf 130851950936086) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1243022086335823893) (lf 3440993) (lf 9076599816266155704358) (lf 1243022086335823893)) (node (lf 9076653869361651925158) (lf 1135043453861691459) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232641470535) (lf 9298086847040151207976) (lf 52232641470535) (lf 52232641470535)) (node (lf 140204444672215) (lf 107761266884616) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 34636696870935) (lf 3539327) (lf 9002956971651933814852) (lf 34636696870935)) (node (lf 4228341815) (lf 9298113855443775946768) (lf 4228341815) (lf 4228341815)) (node (lf 137453853442267) (lf 9150566947541339553850) (lf 137453853442267) (lf 137453853442267)) (node (lf 9445872513900345000124) (lf 11006148622) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 97318121824421) (lf 774706000279396382) (lf 97318121824421) (lf 97318121824421)) (node (lf 1468220762355195970) (lf 6862963500321660567580) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1777825) (lf 10804740116) (lf 1777825) (lf 1777825)) (node (lf 3178773) (lf 891820483057057812) (lf 3178773) (lf 3178773))) (node (node (lf 11879702673) (lf 981883680853614644) (lf 11879702673) (lf 11879702673)) (node (lf 130855844044998) (lf 7895990176750040891422) (lf 130855844044998) (lf 130855844044998)) (node (lf 1957999) (lf 13154656324) (lf 1957999) (lf 1957999)) (node (lf 3359031) (lf 11140382746) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1188989886728962057) (lf 3260741) (lf 1062964968028782618) (lf 1188989886728962057)) (node (lf 1482805) (lf 1117002666804314179) (lf 1482805) (lf 1482805)) (node (lf 16174948557) (lf 7896044219945569435678) (lf 16174948557) (lf 16174948557)) (node (lf 140203773255855) (lf 17248927854) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 117659959230615) (lf 3244397) (lf 137450094542886) (lf 117659959230615)) (node (lf 12416622745) (lf 7822122127965194256400) (lf 12416622745) (lf 12416622745)) (node (lf 135804653068487) (lf 8855274919476792344620) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905641238745) (lf 134148203380748) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1319065) (lf 1134986279256350736) (lf 134154512400466) (lf 1319065)) (node (lf 9371806279240076607646) (lf 9297915701458217795608) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14832803997) (lf 747686057956655112) (lf 14832803997) (lf 14832803997)) (node (lf 9445881521099733975230) (lf 14093533198) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1532077) (lf 783718698635870248) (lf 1532077) (lf 1532077)) (node (lf 99135754527527676485877768) (lf 8855256896282189807644) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528037642281) (lf 1157552657650221078) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375389) (lf 1108000964973576212) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1207006484530069517) (lf 3391821) (lf 7748515306650433257508) (lf 1207006484530069517)) (node (lf 134702859460773) (lf 1080977167783411747) (lf 134702859460773) (lf 134702859460773)) (node (lf 1744981) (lf 8043735266125826129950) (lf 1744981) (lf 1744981)) (node (lf 9445818463007429755056) (lf 1126029660020228204) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 828750302635278472) (lf 3211639) (lf 9076689894855773044786) (lf 828750302635278472)) (node (lf 16845873339) (lf 6420241635954756255760) (lf 16845873339) (lf 16845873339)) (node (lf 8120901705) (lf 9150485876150976970798) (lf 8120901705) (lf 8120901705)) (node (lf 140204713140443) (lf 891810587452260364) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 30239724216359) (lf 981868287690825752) (lf 137455329034356) (lf 30239724216359)) (node (lf 1548465) (lf 9150485864056349065240) (lf 1548465) (lf 1548465)) (node (lf 14967070927) (lf 91270269943820) (lf 14967070927) (lf 14967070927)) (node (lf 3252619) (lf 945838390622994452) (lf 3252619) (lf 3252619))) (node (node (lf 130304812884133) (lf 837764092583575587) (lf 130304812884133) (lf 130304812884133)) (node (lf 8560262142083443769480) (lf 7822347314543632957468) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835670185) (lf 135250735710234) (lf 136904835670185) (lf 136904835670185)) (node (lf 3309861) (lf 91269531746326) (lf 3309861) (lf 3309861)))) (node (node (node (lf 82209907356971112272592904) (lf 3473749) (lf 9076743930354720194596) (lf 82209907356971112272592904)) (node (lf 93696104730989123407855654) (lf 1080983764853276707) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704738771141) (lf 9297942731852075089960) (lf 134704738771141) (lf 134704738771141)) (node (lf 136355885252788) (lf 1107960283042840584) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 33537051025421) (lf 3391869) (lf 7748524331441874059332) (lf 33537051025421)) (node (lf 8389107741) (lf 7896026197850478526480) (lf 8389107741) (lf 8389107741)) (node (lf 67626206978075) (lf 8855392018564662329398) (lf 67626206978075) (lf 67626206978075)) (node (lf 114852675792886373586534460) (lf 90162369560590) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 57728185999399) (lf 927827290380066844) (lf 57728185999399) (lf 57728185999399)) (node (lf 1459212463588810818) (lf 8043492070646436053020) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 1056849) (lf 107762944606222) (lf 1056849) (lf 1056849)) (node (lf 3244301) (lf 11140382740) (lf 3244301) (lf 3244301))) (node (node (lf 1450033) (lf 981880382318559267) (lf 1450033) (lf 1450033)) (node (lf 1062970472298815684) (lf 7822176178857304195102) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 68726792233005) (lf 945847192018108454) (lf 68726792233005) (lf 68726792233005)) (node (lf 3359023) (lf 9002956946363166375958) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1237015) (lf 3539297) (lf 8560172046994641551398) (lf 1237015)) (node (lf 9076653868811560468630) (lf 5756068777307456864272) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426781003799) (lf 9372080988917983051816) (lf 65426781003799) (lf 65426781003799)) (node (lf 17114783959) (lf 129751499767816) (lf 17114783959) (lf 17114783959))) (node (node (lf 52231030431771) (lf 702640711203520528) (lf 9224480030123436720196) (lf 52231030431771)) (node (lf 4228309039) (lf 6862891440528599253016) (lf 4228309039) (lf 4228309039)) (node (lf 6241869909) (lf 9298113886230101524552) (lf 6241869909) (lf 6241869909)) (node (lf 69827243729007) (lf 1098968476816801806) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 101716168335497) (lf 819741998096760862) (lf 101716168335497) (lf 101716168335497)) (node (lf 14430052551) (lf 6641611578635998052380) (lf 14430052551) (lf 14430052551)) (node (lf 876611) (lf 97867339808788) (lf 876611) (lf 876611)) (node (lf 3326229) (lf 1126007667169984532) (lf 3326229) (lf 3326229))) (node (node (lf 16174686381) (lf 1135006070465912884) (lf 16174686381) (lf 16174686381)) (node (lf 1712209) (lf 6715425577628246376478) (lf 1712209) (lf 1712209)) (node (lf 69826572574767) (lf 13288874054) (lf 69826572574767) (lf 69826572574767)) (node (lf 3522871) (lf 1107976775717404698) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 110512261243017) (lf 3211591) (lf 7231871364596804927524) (lf 110512261243017)) (node (lf 64325255864357) (lf 981896874993221667) (lf 64325255864357) (lf 64325255864357)) (node (lf 16174948497) (lf 9297996769550045495326) (lf 16174948497) (lf 16174948497)) (node (lf 111225898279995991999184976) (lf 16510099574) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 31337759301653) (lf 3375473) (lf 9076743931454231822374) (lf 31337759301653)) (node (lf 16711622809) (lf 9371648630159615164432) (lf 16711622809) (lf 16711622809)) (node (lf 9076798002144061571270) (lf 9150485875051465343020) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854497302006923448) (lf 747687700647411724) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 417827) (lf 702645107102547992) (lf 130857453863016) (lf 417827)) (node (lf 499769) (lf 7895990173451506008088) (lf 499769) (lf 499769)) (node (lf 1826911) (lf 10805641224) (lf 1826911) (lf 1826911)) (node (lf 1056893) (lf 16375513102) (lf 1056893) (lf 1056893))) (node (node (lf 26941055082509) (lf 918826688061136936) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595147973) (lf 7600896313666168111132) (lf 128106595147973) (lf 128106595147973)) (node (lf 1621361844068098088) (lf 1125988427595989014) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3490077) (lf 1108013059601661972) (lf 3490077) (lf 3490077)))) (node (node (node (lf 43433863553039) (lf 3539277) (lf 8781541981979301953572) (lf 43433863553039)) (node (lf 1098979476296319140) (lf 1135020364117164099) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 46734814781461) (lf 9371909846634584522782) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528305913909) (lf 1071931485486940168) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 972878685320454280) (lf 3342711) (lf 130853829984306) (lf 972878685320454280)) (node (lf 16845856947) (lf 7600833256674315042832) (lf 16845856947) (lf 16845856947)) (node (lf 14564384969) (lf 9298086850338686091310) (lf 14564384969) (lf 14564384969)) (node (lf 139654890217658) (lf 13153894412) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 100617059377319) (lf 1134990677303123992) (lf 9003056058540317540434) (lf 100617059377319)) (node (lf 1515681) (lf 9298239960631389061144) (lf 1515681) (lf 1515681)) (node (lf 17114587351) (lf 1318924) (lf 17114587351) (lf 17114587351)) (node (lf 3318163) (lf 90162369609748) (lf 3318163) (lf 3318163))) (node (node (lf 34637770711055) (lf 981879282806915107) (lf 34637770711055) (lf 34637770711055)) (node (lf 51132458639373) (lf 8855392004271011168284) (lf 51132458639373) (lf 51132458639373)) (node (lf 8255299691) (lf 801730904430362660) (lf 8255299691) (lf 8255299691)) (node (lf 3227943) (lf 107762206408726) (lf 3227943) (lf 3227943)))) (node (node (node (lf 96767761850504) (lf 3424599) (lf 9076897052742051069988) (lf 96767761850504)) (node (lf 105015642841255) (lf 1144034160575987747) (lf 105015642841255) (lf 105015642841255)) (node (lf 1098999269854716114) (lf 8855256902879259574312) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 69827109511223) (lf 90169080578056) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 85837127663781805736280076) (lf 3506557) (lf 115461874925636) (lf 85837127663781805736280076)) (node (lf 12685058221) (lf 8043681215233716191248) (lf 12685058221) (lf 12685058221)) (node (lf 12765570287955625000986) (lf 9371909859828724056118) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 139105067180221) (lf 134148203380750) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 31338833158153) (lf 981870486714081308) (lf 31338833158153) (lf 31338833158153)) (node (lf 116561924391109) (lf 9371657643955939688476) (lf 116561924391109) (lf 116561924391109)) (node (lf 1827025) (lf 1056782) (lf 1827025) (lf 1827025)) (node (lf 3244303) (lf 1098969576328445972) (lf 3244303) (lf 3244303))) (node (node (lf 3288703017) (lf 1135002771931029550) (lf 3288703017) (lf 3288703017)) (node (lf 61028197523471) (lf 9297915704756752678942) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104396091597) (lf 1125991177113255974) (lf 139104396091597) (lf 139104396091597)) (node (lf 3506479) (lf 1062939679260966938) (lf 3506479) (lf 3506479)))) (node (node (node (lf 47832447049751) (lf 3260771) (lf 9224254833649393369126) (lf 47832447049751)) (node (lf 8120639543) (lf 6862873421732043227152) (lf 8120639543) (lf 8120639543)) (node (lf 103367511432038939215052822) (lf 6862999537914772619308) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1144050661371592886) (lf 137448081276936) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 104464343359638) (lf 783705503086960656) (lf 130855172161606) (lf 104464343359638)) (node (lf 8523341871) (lf 6198817661073102192664) (lf 8523341871) (lf 8523341871)) (node (lf 6241820749) (lf 9298239993616737894484) (lf 6241820749) (lf 6241820749)) (node (lf 69826975227999) (lf 1062940778772611086) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 128105521160357) (lf 927828389891694622) (lf 128105521160357) (lf 128105521160357)) (node (lf 48933166964805) (lf 7822203199355556839452) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023657) (lf 115459526115348) (lf 2023657) (lf 2023657)) (node (lf 3326231) (lf 1107994367903711252) (lf 3326231) (lf 3326231))) (node (node (lf 1466419) (lf 1080963973643788342) (lf 1466419) (lf 1466419)) (node (lf 5436465169) (lf 6863008537417445982238) (lf 5436465169) (lf 5436465169)) (node (lf 69826438094895) (lf 1044943976006484038) (lf 69826438094895) (lf 69826438094895)) (node (lf 3506491) (lf 13153894426) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 1122313) (lf 3440961) (lf 15570108442) (lf 1122313)) (node (lf 1378133375436873762) (lf 981886979388424227) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 5436416017) (lf 8855256897381701435422) (lf 5436416017) (lf 5436416017)) (node (lf 16175194319) (lf 15570108449) (lf 16175194319) (lf 16175194319))) (node (node (lf 100615985504407) (lf 3260777) (lf 9076689888258703278118) (lf 100615985504407)) (node (lf 8120639529) (lf 5829873768000938803216) (lf 8120639529) (lf 8120639529)) (node (lf 119311441649815) (lf 7896017206044386557996) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528306077753) (lf 114700) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1318945) (lf 927820693310300176) (lf 9002956972751445442630) (lf 1318945)) (node (lf 17114325179) (lf 7895918115857467949080) (lf 17114325179) (lf 17114325179)) (node (lf 8389369885) (lf 137449759055994) (lf 8389369885) (lf 8389369885)) (node (lf 115457138711701987074490430) (lf 11945787406) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 8560118009301034123428) (lf 1080950779504255006) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 57729259986953) (lf 6862999529118679597084) (lf 57729259986953) (lf 57729259986953)) (node (lf 1958055) (lf 88520752578582) (lf 1958055) (lf 1958055)) (node (lf 3490073) (lf 15972810772) (lf 3490073) (lf 3490073)))) (node (node (node (lf 900812294652559497) (lf 3375433) (lf 9002758795676143108132) (lf 900812294652559497)) (node (lf 93091568025198314593222676) (lf 1135019264605519907) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1522266157846519874) (lf 7600977379558972555294) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 132507192107217) (lf 16778272890) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 84626873552489231146975240) (lf 3539313) (lf 9076897053841562697766) (lf 84626873552489231146975240)) (node (lf 67623924949019) (lf 7526983229984559317008) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973401685) (lf 7600878309163263246382) (lf 5973401685) (lf 5973401685)) (node (lf 69827377979451) (lf 882796790993436684) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 99517413531813) (lf 783709902542848024) (lf 134156257230956) (lf 99517413531813)) (node (lf 96718788214909369626001440) (lf 7600878297068635340824) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376054863) (lf 1125988426656464904) (lf 6376054863) (lf 6376054863)) (node (lf 2105593) (lf 1098993765584617486) (lf 2105593) (lf 2105593))) (node (node (lf 11068532865974057410572) (lf 1080956277062393896) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 119310502109321) (lf 9150422815860589019164) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175145129) (lf 108862456250394) (lf 16175145129) (lf 16175145129)) (node (lf 3473695) (lf 6125057705276382412822) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9346855575561) (lf 3195219) (lf 129753378816036) (lf 9346855575561)) (node (lf 34638307680295) (lf 981902372551442467) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762974726248130400632852) (lf 9298239963929923944478) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1675407238955171892) (lf 747672307484491784) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1270046982769180699) (lf 3473785) (lf 8781596032871411892274) (lf 1270046982769180699)) (node (lf 4094124061) (lf 9150359758868735950864) (lf 4094124061) (lf 4094124061)) (node (lf 14564368537) (lf 8043618184630142189620) (lf 14564368537) (lf 14564368537)) (node (lf 68727732084845) (lf 15838576652) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 26940786663461) (lf 783712101566103580) (lf 9076897090125446414440) (lf 26940786663461)) (node (lf 9445588753034933305504) (lf 6715326497336932417564) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778333) (lf 10804690958) (lf 778333) (lf 778333)) (node (lf 3514795) (lf 11006148628) (lf 3514795) (lf 3514795))) (node (node (lf 91277957943850287122137102) (lf 1144008871808172067) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100344827939109294114897932) (lf 9371927859933582409756) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129722712109) (lf 801732003941990438) (lf 62129722712109) (lf 62129722712109)) (node (lf 3424553) (lf 115458787917846) (lf 3424553) (lf 3424553)))) (node (node (node (lf 46731190542357) (lf 3318163) (lf 7748434242956652068902) (lf 46731190542357)) (node (lf 135801968418967) (lf 1144046255204073507) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426915254355) (lf 9298059825442386935848) (lf 65426915254355) (lf 65426915254355)) (node (lf 1684412239320891446) (lf 97865662087176) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 120958896832669) (lf 3441023) (lf 135253084520516) (lf 120958896832669)) (node (lf 16980091037) (lf 9298086833846011674640) (lf 16980091037) (lf 16980091037)) (node (lf 1126021967399051474) (lf 8043735281518988918842) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 139104127525053) (lf 213006) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 89464347790445215167578120) (lf 1134992876326379548) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 47834058006599) (lf 8043537106642709839900) (lf 47834058006599) (lf 47834058006599)) (node (lf 2105565) (lf 135250735710222) (lf 2105565) (lf 2105565)) (node (lf 3457297) (lf 945853783786012692) (lf 3457297) (lf 3457297))) (node (node (lf 7583703057) (lf 918833285130903604) (lf 7583703057) (lf 7583703057)) (node (lf 100949364644900102929432590) (lf 6862972508620426952734) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 138554573168812) (lf 1044932980890206258) (lf 138554573168812) (lf 138554573168812)) (node (lf 3326259) (lf 801731996492808218) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 40134926082057) (lf 3547567) (lf 16509747226) (lf 40134926082057)) (node (lf 12215287987) (lf 927851479636181027) (lf 12215287987) (lf 12215287987)) (node (lf 16174948559) (lf 7527109338470707314718) (lf 16174948559) (lf 16174948559)) (node (lf 132507191861423) (lf 15972810785) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 100066162573463) (lf 3391851) (lf 130853024677926) (lf 100066162573463)) (node (lf 12416639129) (lf 6862891436130552741904) (lf 12416639129) (lf 12416639129)) (node (lf 135804116164807) (lf 9371756731943835041836) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955257345633878072) (lf 97859890479116) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 270353) (lf 1080943082922598416) (lf 127557442535506) (lf 270353)) (node (lf 12819226783) (lf 6715371531134182948888) (lf 12819226783) (lf 12819226783)) (node (lf 14832853149) (lf 725162012505718792) (lf 14832853149) (lf 14832853149)) (node (lf 140204578693311) (lf 1098976173398310926) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 8560118009301034107016) (lf 1134993975838007326) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 57730333745161) (lf 9150395794262824747036) (lf 57730333745161) (lf 57730333745161)) (node (lf 1108016365787725990) (lf 10805755926) (lf 1108016365787725990) (lf 1108016365787725990)) (node (lf 3244315) (lf 1044950569250865172) (lf 3244315) (lf 3244315)))) (node (node (node (lf 42334217805837) (lf 3490121) (lf 97867541135396) (lf 42334217805837)) (node (lf 134702859460787) (lf 963883575726948387) (lf 134702859460787) (lf 134702859460787)) (node (lf 14363033811) (lf 8855364983772758523934) (lf 14363033811) (lf 14363033811)) (node (lf 9445818464107210014896) (lf 1071984265468428392) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 84628054252200188107194376) (lf 3309941) (lf 8707755013380910923826) (lf 84628054252200188107194376)) (node (lf 11585104751533025091610) (lf 7379454313390888255504) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 5973385289) (lf 9297996778346138517550) (lf 5973385289) (lf 5973385289)) (node (lf 69827243499579) (lf 1098969576328445964) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 12080971941) (lf 927825091357073432) (lf 135255903092846) (lf 12080971941)) (node (lf 1564833) (lf 9371765728147973521432) (lf 1564833) (lf 1564833)) (node (lf 6375989279) (lf 10804740108) (lf 6375989279) (lf 6375989279)) (node (lf 3195139) (lf 747680004065902612) (lf 3195139) (lf 3195139))) (node (node (lf 12684992677) (lf 1144006672785104936) (lf 12684992677) (lf 12684992677)) (node (lf 7969930299079227113608) (lf 9298059818845317169180) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803273) (lf 2105370) (lf 136905372803273) (lf 136905372803273)) (node (lf 3195173) (lf 9002749780780306956310) (lf 3195173) (lf 3195173)))) (node (node (node (lf 26939175837705) (lf 3375445) (lf 137449960325156) (lf 26939175837705)) (node (lf 65424633258007) (lf 1135024762163740739) (lf 65424633258007) (lf 65424633258007)) (node (lf 121510330785989) (lf 7379481348182792060968) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104664330421) (lf 1044909887320129544) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 15944730714125) (lf 3219847) (lf 8781713126461723738162) (lf 15944730714125)) (node (lf 8389107765) (lf 8855220860888101011472) (lf 8389107765) (lf 8389107765)) (node (lf 9150562459341049888920) (lf 7896134305132256542774) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 114852675792889672658419772) (lf 16778215436) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 26940786663433) (lf 837755297094647836) (lf 26940786663433) (lf 26940786663433)) (node (lf 1613893) (lf 7600770212876601507868) (lf 1613893) (lf 1613893)) (node (lf 761945) (lf 91270269943822) (lf 761945) (lf 761945)) (node (lf 3293449) (lf 801731996492808212) (lf 3293449) (lf 3293449))) (node (node (lf 16040452263) (lf 927837185984806947) (lf 16040452263) (lf 16040452263)) (node (lf 129756332400836) (lf 6862945487022662680606) (lf 129756332400836) (lf 129756332400836)) (node (lf 68727060930637) (lf 11141390374) (lf 68727060930637) (lf 68727060930637)) (node (lf 3391789) (lf 134150485868566) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1243039678521868309) (lf 3473761) (lf 7305793449980110340134) (lf 1243039678521868309)) (node (lf 9076653869361651925142) (lf 1144050653250650179) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65427317907539) (lf 8855392010868080934952) (lf 65427317907539) (lf 65427317907539)) (node (lf 140204444672183) (lf 108860778528776) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 52228882915351) (lf 684626310546522128) (lf 9076843027138708570180) (lf 52228882915351)) (node (lf 4228341807) (lf 9298239956233342550032) (lf 4228341807) (lf 4228341807)) (node (lf 137453719216338) (lf 9298140900131284402234) (lf 137453719216338) (lf 137453719216338)) (node (lf 9445872513899808129212) (lf 945846087204503566) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 101716168335525) (lf 783713199668355102) (lf 101716168335525) (lf 101716168335525)) (node (lf 1468220762757849154) (lf 7822194192156302082076) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 2105553) (lf 8657256468) (lf 2105553) (lf 2105553)) (node (lf 3195157) (lf 13153894420) (lf 3195157) (lf 3195157))) (node (node (lf 16174686383) (lf 1080962874132160564) (lf 16174686383) (lf 16174686383)) (node (lf 130856783577295) (lf 8043564129339985739806) (lf 130856783577295) (lf 130856783577295)) (node (lf 69826572574827) (lf 1044942876494856260) (lf 69826572574827) (lf 69826572574827)) (node (lf 3408183) (lf 1044926379994693658) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 92919001391241) (lf 3293509) (lf 1126015363751493658) (lf 92919001391241)) (node (lf 29140480991253) (lf 1135017065582231619) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027432081) (lf 8043618172535514284062) (lf 14027432081) (lf 14027432081)) (node (lf 1144046262788145326) (lf 16375881844) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 117659959279767) (lf 3211631) (lf 8560235097389424853030) (lf 117659959279767)) (node (lf 16711622837) (lf 8043483056850111528976) (lf 16711622837) (lf 16711622837)) (node (lf 122609976533143) (lf 7896107278036934131756) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445854497302812360920) (lf 738672804676943884) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1319057) (lf 1134986279256612880) (lf 135254024044626) (lf 1319057)) (node (lf 516157) (lf 6641602569237720039448) (lf 516157) (lf 516157)) (node (lf 16980353229) (lf 801729253485199368) (lf 16980353229) (lf 16980353229)) (node (lf 9445881521099197104318) (lf 15570108430) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1532079) (lf 810740296400142376) (lf 1532079) (lf 1532079)) (node (lf 99135754527527676485861384) (lf 9297978754052024352796) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129453998121) (lf 1062938032812687382) (lf 62129453998121) (lf 62129453998121)) (node (lf 3391773) (lf 1062977062656868372) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1207006484530167821) (lf 3440973) (lf 9002893903664964468772) (lf 1207006484530167821)) (node (lf 846777897163571364) (lf 1080977167783411779) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 48933972369429) (lf 8855392005370522796062) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007157) (lf 1108016361022341230) (lf 2007157) (lf 2007157))) (node (node (lf 972865490711134344) (lf 3252619) (lf 115460666966066) (lf 972865490711134344)) (node (lf 12819325107) (lf 6641602564839673528336) (lf 12819325107) (lf 12819325107)) (node (lf 5973286937) (lf 9298059828740921819182) (lf 5973286937) (lf 5973286937)) (node (lf 139105067032763) (lf 11945787404) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1324083581899038754) (lf 1080947480969371672) (lf 137455463252086) (lf 1324083581899038754)) (node (lf 1548449) (lf 7896134288639582126104) (lf 1548449) (lf 1548449)) (node (lf 17114587355) (lf 97867339808780) (lf 17114587355) (lf 17114587355)) (node (lf 3260675) (lf 1044917583901540372) (lf 3260675) (lf 3260675))) (node (node (lf 1062952877965025444) (lf 918828887084204067) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 8560262142083443753096) (lf 8043708243428550230044) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1117024664621220008) (lf 747687700647411745) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3326245) (lf 7748380190965030502422) (lf 3326245) (lf 3326245)))) (node (node (node (lf 82209907429036952849072140) (lf 3539285) (lf 9076861023945032040484) (lf 82209907429036952849072140)) (node (lf 101717107957927) (lf 1117012562409111587) (lf 101717107957927) (lf 101717107957927)) (node (lf 134705007206597) (lf 7379517376979811090472) (lf 134705007206597) (lf 134705007206597)) (node (lf 138554908508340) (lf 82472499068936) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 51129237069837) (lf 3416479) (lf 8560181070686570725444) (lf 51129237069837)) (node (lf 12685107381) (lf 8043618164838932889616) (lf 12685107381) (lf 12685107381)) (node (lf 52232909905947) (lf 9298113876334496874550) (lf 52232909905947) (lf 52232909905947)) (node (lf 139105067245805) (lf 97859890479118) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 57727112241161) (lf 927827290380328988) (lf 57727112241161) (lf 57727112241161)) (node (lf 1459212463857246274) (lf 8855148809891132719132) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 106390194915959185433296928) (lf 108862456250382) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3293453) (lf 945847186716147732) (lf 3293453) (lf 3293453))) (node (node (lf 3288719401) (lf 1080959575597105187) (lf 3288719401) (lf 3288719401)) (node (lf 1695823) (lf 7895963155152276619294) (lf 1695823) (lf 1695823)) (node (lf 13429788193594314407980) (lf 1044926383820439590) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3408175) (lf 747687700647411738) (lf 3408175) (lf 3408175)))) (node (node (node (lf 30238650343447) (lf 3162467) (lf 8707745999584586399782) (lf 30238650343447)) (node (lf 1515577) (lf 5829855753602429288464) (lf 1515577) (lf 1515577)) (node (lf 65426780905495) (lf 6641611587432091074604) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114783927) (lf 130851011411976) (lf 17114783927) (lf 17114783927))) (node (node (lf 86441664369572614550798358) (lf 711647908310794256) (lf 115462009143366) (lf 86441664369572614550798358)) (node (lf 4228309023) (lf 7379400274593406222360) (lf 4228309023) (lf 4228309023)) (node (lf 6241869901) (lf 9298239987019668127816) (lf 6241869901) (lf 6241869901)) (node (lf 69827243728991) (lf 1107975676205760526) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 97318121808009) (lf 837756396002107422) (lf 97318121808009) (lf 97318121808009)) (node (lf 14430101703) (lf 6862972507520915324956) (lf 14430101703) (lf 14430101703)) (node (lf 876579) (lf 108862456250388) (lf 876579) (lf 876579)) (node (lf 3162391) (lf 13288128532) (lf 3162391) (lf 3162391))) (node (node (lf 11879653521) (lf 900819985864613942) (lf 11879653521) (lf 11879653521)) (node (lf 5436465229) (lf 6862999530218191224862) (lf 5436465229) (lf 5436465229)) (node (lf 62129856700463) (lf 13288611910) (lf 62129856700463) (lf 62129856700463)) (node (lf 3359035) (lf 1125991174495322138) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 92369178460297) (lf 3227975) (lf 7305658340891777351716) (lf 92369178460297)) (node (lf 64325524299813) (lf 1080976068271767587) (lf 64325524299813) (lf 64325524299813)) (node (lf 1728595) (lf 9371783745845017919518) (lf 1728595) (lf 1728595)) (node (lf 111225898279995991998988336) (lf 16509837430) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 48929945346069) (lf 3408241) (lf 9003056034351061729318) (lf 48929945346069)) (node (lf 1531963) (lf 6198817656675055681552) (lf 1531963) (lf 1531963)) (node (lf 8191327264458147414166) (lf 8855364991469339918380) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445854496202495295672) (lf 801730896981164044) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1351717) (lf 702645109250031640) (lf 134155988795496) (lf 1351717)) (node (lf 499761) (lf 9297942723055982067736) (lf 499761) (lf 499761)) (node (lf 6376087639) (lf 1044923633363648520) (lf 6376087639) (lf 6376087639)) (node (lf 1056889) (lf 16509747214) (lf 1056889) (lf 1056889))) (node (node (lf 33538124849165) (lf 927833887449874467) (lf 33538124849165) (lf 33538124849165)) (node (lf 110514274869385) (lf 7822257242551085383708) (lf 110514274869385) (lf 110514274869385)) (node (lf 1621357445551554600) (lf 90170758299674) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3522845) (lf 1126027458379579412) (lf 3522845) (lf 3522845)))) (node (node (node (lf 43433863667727) (lf 3359055) (lf 9002902910864219226148) (lf 43433863667727)) (node (lf 1098981675319574692) (lf 1144027563506122787) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 64327135158293) (lf 8855419026968287068190) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329169461) (lf 1125974681820692488) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 32437673631771) (lf 3375481) (lf 134152364916786) (lf 32437673631771)) (node (lf 1126004373065261234) (lf 7822194185559232315408) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16711885015) (lf 9371873826633658515502) (lf 16711885015) (lf 16711885015)) (node (lf 1144052860663316666) (lf 1071964470836232204) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 12282306727) (lf 1143997876692082712) (lf 9076843034835289964626) (lf 12282306727)) (node (lf 2105529) (lf 6198817663272125448220) (lf 2105529) (lf 2105529)) (node (lf 14967038111) (lf 2105356) (lf 14967038111) (lf 14967038111)) (node (lf 3326211) (lf 108856348983316) (lf 3326211) (lf 3326211))) (node (node (lf 61026049777679) (lf 1080958476085461027) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551661581) (lf 8043744272225569259548) (lf 59928551661581) (lf 59928551661581)) (node (lf 1630370142700273771) (lf 11006148641) (lf 1630370142700273771) (lf 1630370142700273771)) (node (lf 3260711) (lf 7748515298953851863062) (lf 3260711) (lf 3260711)))) (node (node (node (lf 114359947894920) (lf 3359067) (lf 9224480012531250675748) (lf 114359947894920)) (node (lf 105015642841239) (lf 1144034160575987779) (lf 105015642841239) (lf 105015642841239)) (node (lf 1098997070630109380) (lf 9297978760649094119464) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 66528440148023) (lf 6567788562548890320904) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 85837127663781805736230924) (lf 3539325) (lf 127556503011396) (lf 85837127663781805736230924)) (node (lf 12685058205) (lf 8855337954478412857360) (lf 12685058205) (lf 12685058205)) (node (lf 104576584825608357357961242) (lf 9298239977124063477814) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067049149) (lf 738672804676943886) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 57727112224777) (lf 1080949679992365084) (lf 57727112224777) (lf 57727112224777)) (node (lf 13691846853) (lf 6862945485923151052828) (lf 13691846853) (lf 13691846853)) (node (lf 2105567) (lf 2105358) (lf 2105567) (lf 2105567)) (node (lf 3293455) (lf 1107976775717404692) (lf 3293455) (lf 3293455))) (node (node (lf 3288702993) (lf 1144009971319816227) (lf 3288702993) (lf 3288702993)) (node (lf 61029271330831) (lf 6641602572536254922782) (lf 61029271330831) (lf 61029271330831)) (node (lf 139104396091565) (lf 11945787425) (lf 139104396091565) (lf 139104396091565)) (node (lf 3162419) (lf 1071946878649925658) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1252030385236410391) (lf 3309923) (lf 108862791794726) (lf 1252030385236410391)) (node (lf 3825639465) (lf 7600743184681767469072) (lf 3825639465) (lf 3825639465)) (node (lf 119311441748167) (lf 7379508371979579588652) (lf 119311441748167) (lf 119311441748167)) (node (lf 2039929) (lf 9002956938666584981512) (lf 2039929) (lf 2039929))) (node (node (lf 122056529404054) (lf 783705504496336912) (lf 134153707094086) (lf 122056529404054)) (node (lf 8523341855) (lf 6420178589958019465240) (lf 8523341855) (lf 8523341855)) (node (lf 8389369941) (lf 10805583884) (lf 8389369941) (lf 8389369941)) (node (lf 115457138711704186634747998) (lf 1071947978161569806) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 128104447385737) (lf 963857187447529502) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259987013) (lf 8043564128240474112028) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908935) (lf 127554154201108) (lf 1908935) (lf 1908935)) (node (lf 3375385) (lf 1126008766681628692) (lf 3375385) (lf 3375385))) (node (node (lf 32439284441139) (lf 1116992771199623222) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436448841) (lf 7379517371482252951582) (lf 5436448841) (lf 5436448841)) (node (lf 13503584177088541573166) (lf 1062958374515998790) (lf 13503584177088541573166) (lf 13503584177088541573166)) (node (lf 3522875) (lf 1098986069003108378) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 22541666230281) (lf 3473729) (lf 15838576666) (lf 22541666230281)) (node (lf 102816619602099) (lf 981886979388497978) (lf 102816619602099) (lf 102816619602099)) (node (lf 7583965201) (lf 9150404802561591132190) (lf 7583965201) (lf 7583965201)) (node (lf 16175194287) (lf 15570575464) (lf 16175194287) (lf 16175194287))) (node (node (lf 118208171548823) (lf 3309929) (lf 115459861659686) (lf 118208171548823)) (node (lf 8120639513) (lf 6198808649475800924176) (lf 8120639513) (lf 8120639513)) (node (lf 122609976631495) (lf 8043591158634331406380) (lf 122609976631495) (lf 122609976631495)) (node (lf 113643749955258445950943320) (lf 1744994316) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 270367) (lf 963849490866135056) (lf 9076743949046417866822) (lf 270367)) (node (lf 12819292335) (lf 8043492068447412797464) (lf 12819292335) (lf 12819292335)) (node (lf 14832853205) (lf 88519812939784) (lf 14832853205) (lf 14832853205)) (node (lf 140204578889967) (lf 1044932977064558606) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 8560081976655523119240) (lf 1116979577059827742) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 57730333745221) (lf 7600869292068403839004) (lf 57730333745221) (lf 57730333745221)) (node (lf 2023623) (lf 738678859641421846) (lf 2023623) (lf 2023623)) (node (lf 3522841) (lf 16375513108) (lf 3522841) (lf 3522841)))) (node (node (node (lf 24740957921293) (lf 3408201) (lf 9076545771971115532324) (lf 24740957921293)) (node (lf 101716973740197) (lf 1135019264605519939) (lf 101716973740197) (lf 101716973740197)) (node (lf 120410953392339) (lf 8043699237328807100446) (lf 120410953392339) (lf 120410953392339)) (node (lf 132507192107185) (lf 17249026170) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 84628054144109948558278664) (lf 3178869) (lf 107764085456946) (lf 84628054144109948558278664)) (node (lf 11584834534455804051482) (lf 7895918111459421437968) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 5973401673) (lf 7896026214343152943150) (lf 5973401673) (lf 5973401673)) (node (lf 68727732002907) (lf 891803990382395404) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 98967590600869) (lf 837753098071392280) (lf 135255768875116) (lf 98967590600869)) (node (lf 1564861) (lf 7896026202248525037592) (lf 1564861) (lf 1564861)) (node (lf 8523604055) (lf 10804641804) (lf 8523604055) (lf 8523604055)) (node (lf 2105585) (lf 1108000964973576206) (lf 2105585) (lf 2105585))) (node (node (lf 90673421238059478307602444) (lf 1116985074618228776) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128106595131529) (lf 9297996768450533867548) (lf 128106595131529) (lf 128106595131529)) (node (lf 16712016073) (lf 270362) (lf 16712016073) (lf 16712016073)) (node (lf 3490079) (lf 90170020102166) (lf 3490079) (lf 3490079)))) (node (node (node (lf 26939175854093) (lf 3277139) (lf 130852890460196) (lf 26939175854093)) (node (lf 65425170161715) (lf 1080981565829988387) (lf 65425170161715) (lf 65425170161715)) (node (lf 102762974726248130400518164) (lf 6641602578033813061672) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104933028053) (lf 801715503818244104) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1270064574955225115) (lf 3506553) (lf 9002956961756329164850) (lf 1270064574955225115)) (node (lf 8389107771) (lf 7379481334988652527632) (lf 8389107771) (lf 8389107771)) (node (lf 16711885001) (lf 8043708256622689763380) (lf 16711885001) (lf 16711885001)) (node (lf 68727329366109) (lf 15972810764) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 31338833174565) (lf 810733699330375708) (lf 31338833174565) (lf 31338833174565)) (node (lf 565315) (lf 6862900449926877265948) (lf 565315) (lf 565315)) (node (lf 778329) (lf 88520752545806) (lf 778329) (lf 778329)) (node (lf 3547567) (lf 945846087204503572) (lf 3547567) (lf 3547567))) (node (node (lf 11879702695) (lf 819750794189783086) (lf 11879702695) (lf 11879702695)) (node (lf 130306155323589) (lf 9298239962830412316700) (lf 130306155323589) (lf 130306155323589)) (node (lf 68726792478797) (lf 882796797234806822) (lf 68726792478797) (lf 68726792478797)) (node (lf 3457321) (lf 127553416003606) (lf 3457321) (lf 3457321)))) (node (node (node (lf 46732801155093) (lf 3375457) (lf 8560090982201348735014) (lf 46732801155093)) (node (lf 105015642742935) (lf 1144046255204073539) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426915254343) (lf 7822347321140702724136) (lf 65426915254343) (lf 65426915254343)) (node (lf 1684415537855774774) (lf 8707664918298619166728) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1302559) (lf 3473791) (lf 137452107808836) (lf 1302559)) (node (lf 9298010295745849426076) (lf 9371873810140984098832) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 122060556427474) (lf 8043744288718243676218) (lf 122060556427474) (lf 122060556427474)) (node (lf 9445872513900345131228) (lf 747687700647411726) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 89464347826477860678582280) (lf 1144000075715076124) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 12027664488512367419458) (lf 9297915703657241051164) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1810593) (lf 137449758998542) (lf 1810593) (lf 1810593)) (node (lf 3490065) (lf 1044932977064558612) (lf 3490065) (lf 3490065))) (node (node (lf 11879702701) (lf 927840484519862324) (lf 11879702701) (lf 11879702701)) (node (lf 1071978771065200838) (lf 7379481342685233922078) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 131957301805228) (lf 1107983375673507890) (lf 131957301805228) (lf 131957301805228)) (node (lf 3391797) (lf 882796790993436698) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1188972293469110281) (lf 3178821) (lf 16778215450) (lf 1188972293469110281)) (node (lf 12483723443) (lf 981894675969933347) (lf 12483723443) (lf 12483723443)) (node (lf 14027448465) (lf 7600896314765679738910) (lf 14027448465) (lf 14027448465)) (node (lf 17114718415) (lf 15973228654) (lf 17114718415) (lf 17114718415))) (node (node (lf 117658348617879) (lf 3457387) (lf 134151559610406) (lf 117658348617879)) (node (lf 16711622839) (lf 7379400270195359711248) (lf 16711622839) (lf 16711622839)) (node (lf 118211661586583) (lf 7379535393577343860780) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775554793) (lf 107756703088652) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1319071) (lf 1080943082922860560) (lf 129756465823826) (lf 1319071)) (node (lf 17114325167) (lf 7895963151853741735960) (lf 17114325167) (lf 17114325167)) (node (lf 14832804045) (lf 88519813054472) (lf 14832804045) (lf 14832804045)) (node (lf 9445881521099734106334) (lf 13153894414) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12550791341) (lf 1144001175226703902) (lf 12550791341) (lf 12550791341)) (node (lf 99135754527527676485877828) (lf 6863008536317934354460) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1908841) (lf 1044923634303172630) (lf 1908841) (lf 1908841)) (node (lf 3277083) (lf 1071972167417741332) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1206988891270283277) (lf 3539273) (lf 7305793448880598712356) (lf 1206988891270283277)) (node (lf 134702322573477) (lf 963883575726948419) (lf 134702322573477) (lf 134702322573477)) (node (lf 14631469267) (lf 9298086841542593069086) (lf 14631469267) (lf 14631469267)) (node (lf 9445818464107209818288) (lf 1108013062487457896) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 101715094462601) (lf 3342709) (lf 8781541989675883348018) (lf 101715094462601)) (node (lf 12685107379) (lf 7600815242275805528080) (lf 12685107379) (lf 12685107379)) (node (lf 8120901717) (lf 9371783754641110941742) (lf 8120901717) (lf 8120901717)) (node (lf 67627146502203) (lf 1107976775717404684) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 12081004709) (lf 954846689523949592) (lf 137454926381166) (lf 12081004709)) (node (lf 2105535) (lf 8043618169236979400728) (lf 2105535) (lf 2105535)) (node (lf 8523603999) (lf 90170758299660) (lf 8523603999) (lf 8523603999)) (node (lf 3219847) (lf 882787994900283412) (lf 3219847) (lf 3219847))) (node (node (lf 15906218149) (lf 810742495423397932) (lf 15906218149) (lf 15906218149)) (node (lf 8560226109437932765320) (lf 7822338307344378200092) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136905372803241) (lf 115459526115354) (lf 136905372803241) (lf 136905372803241)) (node (lf 3227941) (lf 9076536757075279380502) (lf 3227941) (lf 3227941)))) (node (node (node (lf 44533509398537) (lf 3391829) (lf 8560235096289913225252) (lf 44533509398537)) (node (lf 65424633159703) (lf 1144031961552699427) (lf 65424633159703) (lf 65424633159703)) (node (lf 134705007206611) (lf 7600842277067709333544) (lf 134705007206611) (lf 134705007206611)) (node (lf 138555110105300) (lf 1071931485487005704) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 33537051025429) (lf 3244411) (lf 9076861031641613434930) (lf 33537051025429)) (node (lf 4094009373) (lf 9371729694952907980816) (lf 4094009373) (lf 4094009373)) (node (lf 1794139) (lf 8855364996966898057270) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658288700) (lf 1044950569250865164) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 57727649128487) (lf 918820090991108124) (lf 57727649128487) (lf 57727649128487)) (node (lf 46734412161093) (lf 7822131141761518780444) (lf 46734412161093) (lf 46734412161093)) (node (lf 761937) (lf 91268122460174) (lf 761937) (lf 761937)) (node (lf 3326217) (lf 882796790993436692) (lf 3326217) (lf 3326217))) (node (node (lf 16040583343) (lf 963865983540641827) (lf 16040583343) (lf 16040583343)) (node (lf 129757137731789) (lf 7379454321087469649950) (lf 129757137731789) (lf 129757137731789)) (node (lf 68727060930605) (lf 11141128230) (lf 68727060930605) (lf 68727060930605)) (node (lf 3457325) (lf 135249997512726) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1243039680132481045) (lf 3490145) (lf 107763280150566) (lf 1243039680132481045)) (node (lf 9076626847213796245654) (lf 1144052852273938467) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426781003847) (lf 9298113868637915480104) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130743) (lf 115457848393736) (lf 16712130743) (lf 16712130743))) (node (node (lf 34636696870927) (lf 684626312694005776) (lf 9076897070334237114436) (lf 34636696870927)) (node (lf 4228341791) (lf 5829873772398985314328) (lf 4228341791) (lf 4228341791)) (node (lf 137453853434066) (lf 9371927876426256826426) (lf 137453853434066) (lf 137453853434066)) (node (lf 9445872510601273245884) (lf 1062939679260966926) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 92919941079177) (lf 810734798842003486) (lf 92919941079177) (lf 92919941079177)) (node (lf 118211393167559) (lf 8043555121041219354652) (lf 118211393167559) (lf 118211393167559)) (node (lf 1712289) (lf 90170758299668) (lf 1712289) (lf 1712289)) (node (lf 3277077) (lf 1071964470836232212) (lf 3277077) (lf 3277077))) (node (node (lf 11879686313) (lf 1116991671687995444) (lf 11879686313) (lf 11879686313)) (node (lf 1071978771065200838) (lf 8855220868584682405918) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 62129856929839) (lf 1126007669787672644) (lf 62129856929839) (lf 62129856929839)) (node (lf 3424567) (lf 1062940778772611098) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 110511187435657) (lf 3342661) (lf 1126034055449444378) (lf 110511187435657)) (node (lf 64324987412517) (lf 1144024264971190339) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948553) (lf 8855274911780210950174) (lf 16174948553) (lf 16174948553)) (node (lf 1974385) (lf 17248977012) (lf 1974385) (lf 1974385))) (node (node (lf 1253401) (lf 3244399) (lf 8707809049979369701414) (lf 1253401)) (node (lf 12416524441) (lf 8855139796094808195088) (lf 12416524441) (lf 12416524441)) (node (lf 135804653068439) (lf 8043681230626878980140) (lf 135804653068439) (lf 135804653068439)) (node (lf 9445854497302812360888) (lf 10066509836) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 303139) (lf 1143993478645309456) (lf 137453047332946) (lf 303139)) (node (lf 516153) (lf 7822194189957278826520) (lf 516153) (lf 516153)) (node (lf 14832738461) (lf 882794046778015752) (lf 14832738461) (lf 14832738461)) (node (lf 9445881518900173848766) (lf 15838576654) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 12483674284) (lf 900812289283219496) (lf 12483674284) (lf 12483674284)) (node (lf 114912455614661) (lf 7379535384781250838556) (lf 114912455614661) (lf 114912455614661)) (node (lf 66527500509225) (lf 1071945232067444758) (lf 66527500509225) (lf 66527500509225)) (node (lf 3440925) (lf 1071984262045827092) (lf 3440925) (lf 3440925)))) (node (node (node (lf 25840603766799) (lf 3457357) (lf 9076680879959936892964) (lf 25840603766799)) (node (lf 9002857885867424759972) (lf 1117005965339246659) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 51132995624981) (lf 8043744273325080887326) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727597867093) (lf 1126030759531855982) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 972878685320454294) (lf 3277175) (lf 127555295051826) (lf 972878685320454294)) (node (lf 138001528610995) (lf 6862963493724590800912) (lf 138001528610995) (lf 138001528610995)) (node (lf 8120901657) (lf 8043708253324154880046) (lf 8120901657) (lf 8120901657)) (node (lf 140204578660539) (lf 1062947375842476044) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1324087979945549858) (lf 1116976278525206552) (lf 8707908153360427843666) (lf 1324087979945549858)) (node (lf 2105533) (lf 8855401009271242670104) (lf 2105533) (lf 2105533)) (node (lf 14967070879) (lf 107760797122572) (lf 14967070879) (lf 14967070879)) (node (lf 3285391) (lf 1071939182068416532) (lf 3285391) (lf 3285391))) (node (node (lf 1433647) (lf 918828887084392492) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 8855364982673246896156) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 747687708901818404) (lf 7449976939) (lf 7449976939)) (node (lf 3162407) (lf 7305712376390724501526) (lf 3162407) (lf 3162407)))) (node (node (node (lf 82209907429036952849072136) (lf 3359063) (lf 9076870031144286797860) (lf 82209907429036952849072136)) (node (lf 101717107957911) (lf 1117012562409111619) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002018649834406084) (lf 7600878305864728363048) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023543) (lf 9127018504) (lf 2023543) (lf 2023543))) (node (node (lf 85835946946058649289785356) (lf 3441021) (lf 9002902928456405270596) (lf 85835946946058649289785356)) (node (lf 12685107373) (lf 7527172381168909221904) (lf 12685107373) (lf 12685107373)) (node (lf 67626072694811) (lf 8855401025763917086774) (lf 67626072694811) (lf 67626072694811)) (node (lf 139105067245789) (lf 163854) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 26940786647049) (lf 954848888546943004) (lf 26940786647049) (lf 26940786647049)) (node (lf 117111747322053) (lf 9150296715071022415900) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827037) (lf 270350) (lf 1827037) (lf 1827037)) (node (lf 3326221) (lf 1044926379994693652) (lf 3326221) (lf 3326221))) (node (node (lf 3288719377) (lf 1080959575597277230) (lf 3288719377) (lf 3288719377)) (node (lf 44535523106831) (lf 8043537107742221467678) (lf 44535523106831) (lf 44535523106831)) (node (lf 13429734148749316948012) (lf 1071947978161569825) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3440943) (lf 891802890870751258) (lf 3440943) (lf 3440943)))) (node (node (node (lf 47830836387863) (lf 3195235) (lf 9002893904764476096550) (lf 47830836387863)) (node (lf 3825655849) (lf 6420151563962208682000) (lf 3825655849) (lf 3825655849)) (node (lf 103367511432038939215151174) (lf 7527055302971760164908) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204310192311) (lf 134149546344456) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 86441664369572614550798350) (lf 756683906732064784) (lf 127556637229126) (lf 86441664369572614550798350)) (node (lf 8523341879) (lf 7895909108658213191704) (lf 8523341879) (lf 8523341879)) (node (lf 8389369947) (lf 8855392031758801862734) (lf 8389369947) (lf 8389369947)) (node (lf 69827243663455) (lf 1125990074983677966) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 128104984289445) (lf 837756396606275614) (lf 128104984289445) (lf 128104984289445)) (node (lf 117661570236615) (lf 7527055294175667142684) (lf 117661570236615) (lf 117661570236615)) (node (lf 194620672196642) (lf 270356) (lf 194620672196642) (lf 194620672196642)) (node (lf 3211543) (lf 945864778902454292) (lf 3211543) (lf 3211543))) (node (node (lf 16174686377) (lf 954863182198366262) (lf 16174686377) (lf 16174686377)) (node (lf 5436465225) (lf 7896017198347805163550) (lf 5436465225) (lf 5436465225)) (node (lf 69826438324303) (lf 17248600134) (lf 69826438324303) (lf 69826438324303)) (node (lf 3391803) (lf 11945787418) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 109961364504713) (lf 3260743) (lf 91270471270436) (lf 109961364504713)) (node (lf 64324987297813) (lf 1080976068271767619) (lf 64324987297813) (lf 64324987297813)) (node (lf 50033618231379) (lf 7600959365160463040542) (lf 50033618231379) (lf 50033618231379)) (node (lf 111225898279995991730552880) (lf 17248993398) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 31337759285257) (lf 3457393) (lf 9076843010646034153510) (lf 31337759285257)) (node (lf 33539064487963) (lf 6346391609265000529936) (lf 33539064487963) (lf 33539064487963)) (node (lf 9076798002144061571222) (lf 9298140892434703007788) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056315) (lf 11006148620) (lf 2056315) (lf 2056315))) (node (node (lf 1315075283132653602) (lf 711652306357305368) (lf 135255500439656) (lf 1315075283132653602)) (node (lf 466993) (lf 6715425574329711493144) (lf 466993) (lf 466993)) (node (lf 6376087631) (lf 1071945231127920648) (lf 6376087631) (lf 6376087631)) (node (lf 1056881) (lf 16778215438) (lf 1056881) (lf 1056881))) (node (node (lf 59926403915789) (lf 927833887450095656) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035269) (lf 7896044218846057807900) (lf 128107132035269) (lf 128107132035269)) (node (lf 1621361843598065704) (lf 90168610816026) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3359007) (lf 1108016358136594452) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1216014783430656015) (lf 3440975) (lf 9224263839749136498724) (lf 1216014783430656015)) (node (lf 1098981675520925860) (lf 1144027563506122819) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 48933972254741) (lf 9150566932148176764958) (lf 48933972254741) (lf 48933972254741)) (node (lf 1675407239156768852) (lf 9126920200) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 50029859676187) (lf 3408249) (lf 135251876560946) (lf 50029859676187)) (node (lf 1548349) (lf 7895981161854204739600) (lf 1548349) (lf 1548349)) (node (lf 14564384921) (lf 9298113871936450363438) (lf 14564384921) (lf 14564384921)) (node (lf 138555311210682) (lf 13288128524) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 12282355879) (lf 711654505380560924) (lf 9003074072938827055186) (lf 12282355879)) (node (lf 1450145) (lf 6346391615862070296604) (lf 1450145) (lf 1450145)) (node (lf 17114587343) (lf 134151224066060) (lf 17114587343) (lf 17114587343)) (node (lf 3350935) (lf 213012) (lf 3350935) (lf 3350935))) (node (node (lf 11142112670088899641358) (lf 1080958476085649452) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 12249124504285802504260) (lf 8855419025868775440412) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 1941613) (lf 11006910500) (lf 1941613) (lf 1941613)) (node (lf 3309863) (lf 9002893895968383074326) (lf 3309863) (lf 3309863)))) (node (node (node (lf 114361021759633) (lf 3391835) (lf 7231925408891845099558) (lf 114361021759633)) (node (lf 135802505322675) (lf 1117024657037197379) (lf 135802505322675) (lf 135802505322675)) (node (lf 1098999269653364932) (lf 8043618178033072422952) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 69826975031351) (lf 7231871349203642138632) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12617777309) (lf 3359103) (lf 129755526299716) (lf 12617777309)) (node (lf 16980091061) (lf 7600977371862391160848) (lf 16980091061) (lf 16980091061)) (node (lf 12765696389844770185242) (lf 8043681238323460374586) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 139104664527069) (lf 10066509838) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 57727649128457) (lf 1080949679992627228) (lf 57727649128457) (lf 57727649128457)) (node (lf 14228717765) (lf 7379454319987958022172) (lf 14228717765) (lf 14228717765)) (node (lf 1826977) (lf 115459526115342) (lf 1826977) (lf 1826977)) (node (lf 3375377) (lf 1125991174495322132) (lf 3375377) (lf 3375377))) (node (node (lf 7583703085) (lf 1144009971319988270) (lf 7583703085) (lf 7583703085)) (node (lf 12322920488879407095878) (lf 6862963501421172195358) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 132507057627309) (lf 11946696754) (lf 132507057627309) (lf 132507057627309)) (node (lf 3195187) (lf 1098968476816801818) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1252047977422454807) (lf 3342691) (lf 7748524314949199642662) (lf 1252047977422454807)) (node (lf 3825639449) (lf 7895891089861657165840) (lf 3825639449) (lf 3825639449)) (node (lf 135804250415315) (lf 7527082324569524437036) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528440393833) (lf 90162369511436) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 999903581619609750) (lf 837748700024881168) (lf 135253218738246) (lf 999903581619609750)) (node (lf 12819325111) (lf 6641539518842936737816) (lf 12819325111) (lf 12819325111)) (node (lf 6241820701) (lf 10805583886) (lf 6241820701) (lf 6241820701)) (node (lf 115457138711704186634747966) (lf 1098969576328445966) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 128104984289417) (lf 981871586225446942) (lf 128104984289417) (lf 128104984289417)) (node (lf 40136939708425) (lf 8855220867485170778140) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908903) (lf 130852689133588) (lf 1908903) (lf 1908903)) (node (lf 3408153) (lf 14093533204) (lf 3408153) (lf 3408153))) (node (node (lf 11289668611578937106466) (lf 1135007169977434147) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 7583965261) (lf 7600878300367170224158) (lf 7583965261) (lf 7583965261)) (node (lf 13503521126143666798638) (lf 1071965573770756166) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3350935) (lf 13288128538) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 40133852274697) (lf 3506497) (lf 15972810778) (lf 40133852274697)) (node (lf 102266796671155) (lf 1135009369000722467) (lf 102266796671155) (lf 102266796671155)) (node (lf 14027448525) (lf 9371765731446508404766) (lf 14027448525) (lf 14027448525)) (node (lf 140203907735759) (lf 17248878696) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 118209782161559) (lf 3342697) (lf 127554489745446) (lf 118209782161559)) (node (lf 12416639157) (lf 6420169578360718196752) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068499) (lf 8855247897879028072492) (lf 135804653068499) (lf 135804653068499)) (node (lf 113643749955258445950812216) (lf 90162369560588) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 270365) (lf 981863889644052496) (lf 9224317901636362715206) (lf 270365)) (node (lf 12819292319) (lf 8855148807692109463576) (lf 12819292319) (lf 12819292319)) (node (lf 14832853197) (lf 88519812956168) (lf 14832853197) (lf 14832853197)) (node (lf 140204578889919) (lf 1062947375842476046) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 8560118005452542083208) (lf 1116979577060089886) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729259970569) (lf 8043591149838238384156) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023591) (lf 738672810918182934) (lf 2023591) (lf 2023591)) (node (lf 3162395) (lf 16509747220) (lf 3162395) (lf 3162395)))) (node (node (node (lf 42333143965709) (lf 3424585) (lf 9224119724561060380708) (lf 42333143965709)) (node (lf 134702591025331) (lf 1144026463994478627) (lf 134702591025331) (lf 134702591025331)) (node (lf 119861130461395) (lf 7896134291938117009438) (lf 119861130461395) (lf 119861130461395)) (node (lf 132506789224625) (lf 1071972170840522834) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 84628054252200188107210772) (lf 3195253) (lf 108863597101106) (lf 84628054252200188107210772)) (node (lf 11585104751533025091634) (lf 8043492064049366286352) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 8120901719) (lf 9371765740242601426990) (lf 8120901719) (lf 8120901719)) (node (lf 68727731871803) (lf 11140382732) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 98967590600869) (lf 900803493190197272) (lf 137454792163436) (lf 98967590600869)) (node (lf 1564857) (lf 8855256894083166552088) (lf 1564857) (lf 1564857)) (node (lf 6376054815) (lf 10804690956) (lf 6376054815) (lf 6376054815)) (node (lf 3162371) (lf 1126015363751493646) (lf 3162371) (lf 3162371))) (node (node (lf 11879686309) (lf 1134999473396146216) (lf 11879686309) (lf 11879686309)) (node (lf 128107132035209) (lf 9371783744745506291740) (lf 128107132035209) (lf 128107132035209)) (node (lf 16712016041) (lf 1318938) (lf 16712016041) (lf 16712016041)) (node (lf 3522847) (lf 8707601875600417259542) (lf 3522847) (lf 3522847)))) (node (node (node (lf 44531361898509) (lf 3293523) (lf 134151425392676) (lf 44531361898509)) (node (lf 30239992635415) (lf 1080981565829988419) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311307530437) (lf 6862963506918730334248) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104933028021) (lf 9126969352) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1270064576834273307) (lf 3539321) (lf 8707908135768241799218) (lf 1270064576834273307)) (node (lf 4094074925) (lf 7527055287578597376016) (lf 4094074925) (lf 4094074925)) (node (lf 14564270233) (lf 9150512901047276126260) (lf 14564270233) (lf 14564270233)) (node (lf 68727329366077) (lf 16375513100) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 22542605918217) (lf 819740898585133084) (lf 22542605918217) (lf 22542605918217)) (node (lf 581699) (lf 7379409283991684235292) (lf 581699) (lf 581699)) (node (lf 778321) (lf 10804740110) (lf 778321) (lf 778321)) (node (lf 3178761) (lf 1044925280483049492) (lf 3178761) (lf 3178761))) (node (node (lf 16040468655) (lf 918829986595848227) (lf 16040468655) (lf 16040468655)) (node (lf 130306960629957) (lf 6420223629252828135454) (lf 130306960629957) (lf 130306960629957)) (node (lf 68726792478765) (lf 891803996489564198) (lf 68726792478765) (lf 68726792478765)) (node (lf 3522857) (lf 129752439291926) (lf 3522857) (lf 3522857)))) (node (node (node (lf 46732801187861) (lf 3408225) (lf 9002812839971183280166) (lf 46732801187861)) (node (lf 7010591510958326464662) (lf 1135043453861691427) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426915254295) (lf 8855364989270316662824) (lf 65426915254295) (lf 65426915254295)) (node (lf 17114800375) (lf 9002812823478508863496) (lf 17114800375) (lf 17114800375))) (node (node (lf 17044242358287) (lf 3506559) (lf 8560235113882099269700) (lf 17044242358287)) (node (lf 1564735) (lf 8855391997673941401616) (lf 1564735) (lf 1564735)) (node (lf 1126021967399051474) (lf 8855419042361449857082) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 9445872513900345131196) (lf 891802890870751246) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 89464347826477860678565896) (lf 1144000075715338268) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1468216364308684866) (lf 6641602571436743295004) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1777873) (lf 88520752545812) (lf 1777873) (lf 1777873)) (node (lf 3522833) (lf 1107983372787269652) (lf 3522833) (lf 3522833))) (node (node (lf 11879702697) (lf 981883680853491747) (lf 11879702697) (lf 11879702697)) (node (lf 122059751022790) (lf 7600842271570151194654) (lf 122059751022790) (lf 122059751022790)) (node (lf 138554371571884) (lf 891820489163980868) (lf 138554371571884) (lf 138554371571884)) (node (lf 3424565) (lf 891803990382395418) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1188989886728896521) (lf 3195205) (lf 1044950569250865178) (lf 1188989886728896521)) (node (lf 12483739827) (lf 1080973869248479299) (lf 12483739827) (lf 12483739827)) (node (lf 14027432137) (lf 7822257243650597011486) (lf 14027432137) (lf 14027432137)) (node (lf 17114718383) (lf 15972966510) (lf 17114718383) (lf 17114718383))) (node (node (lf 963870386419859607) (lf 3195245) (lf 135251071254566) (lf 963870386419859607)) (node (lf 12416622761) (lf 7600761199080276983824) (lf 12416622761) (lf 12416622761)) (node (lf 135804116164759) (lf 8043618180232095678508) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775456473) (lf 163852) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1319069) (lf 1116971880478695440) (lf 130855977467986) (lf 1319069)) (node (lf 17114325151) (lf 8855193843688383250456) (lf 17114325151) (lf 17114325151)) (node (lf 16980353237) (lf 738678858701897736) (lf 16980353237) (lf 16980353237)) (node (lf 9445881521099734106302) (lf 13288128526) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1433773) (lf 1144001175226966046) (lf 1433773) (lf 1433773)) (node (lf 99135164195684672269221896) (lf 8043600157037493141532) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66528037642313) (lf 1044917585579933718) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293467) (lf 1098993765584617492) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1207006483456327693) (lf 3375437) (lf 107763145932836) (lf 1207006483456327693)) (node (lf 134702591025317) (lf 981897974504865827) (lf 134702591025317) (lf 134702591025317)) (node (lf 14631485651) (lf 9371873817837565493278) (lf 14631485651) (lf 14631485651)) (node (lf 9445818464106941382832) (lf 1126027460996972648) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 119307280507017) (lf 3162487) (lf 9002902918560800620594) (lf 119307280507017)) (node (lf 138001394393267) (lf 8855193839290336739344) (lf 138001394393267) (lf 138001394393267)) (node (lf 5973385241) (lf 7600959373956556062766) (lf 5973385241) (lf 5973385241)) (node (lf 13946306040904549089338) (lf 1125991174495322124) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 1368103) (lf 981868287690563608) (lf 135256305746036) (lf 1368103)) (node (lf 1548473) (lf 8855337958876459368472) (lf 1548473) (lf 1548473)) (node (lf 14967070935) (lf 141298250317836) (lf 14967070935) (lf 14967070935)) (node (lf 3227907) (lf 10066509844) (lf 3227907) (lf 3227907))) (node (node (lf 130304007577765) (lf 819749694678155308) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560262138234951729288) (lf 8043699236229295472668) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789159081) (lf 134151224066074) (lf 132506789159081) (lf 132506789159081)) (node (lf 3260709) (lf 9224110709665224228886) (lf 3260709) (lf 3260709)))) (node (node (node (lf 82208726765350394861289480) (lf 3424597) (lf 9002956954059747770404) (lf 82208726765350394861289480)) (node (lf 93694038668630720082395158) (lf 1144031961552699459) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704470319301) (lf 7822203205952626606120) (lf 134704470319301) (lf 134704470319301)) (node (lf 138555110105268) (lf 1098953083653881864) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 51129237069845) (lf 3375485) (lf 108864805060676) (lf 51129237069845)) (node (lf 8389107757) (lf 7379517363785671557136) (lf 8389107757) (lf 8389107757)) (node (lf 51133398278171) (lf 9298086854736732602422) (lf 51133398278171) (lf 51133398278171)) (node (lf 114852675792889672121417788) (lf 1099005860212703244) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 31338833174537) (lf 918820090991370268) (lf 31338833174537) (lf 31338833174537)) (node (lf 1459208065542299714) (lf 7895918118056491204636) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 1056857) (lf 97867339808782) (lf 1056857) (lf 1056857)) (node (lf 3178765) (lf 891803990382395412) (lf 3178765) (lf 3178765))) (node (node (lf 1071961176731410598) (lf 963865983540813870) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 129757137707204) (lf 7600815249972386922526) (lf 129757137707204) (lf 129757137707204)) (node (lf 62129722466349) (lf 17248337958) (lf 62129722466349) (lf 62129722466349)) (node (lf 3506477) (lf 137449020801046) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1243039680132513813) (lf 3514795) (lf 7748515307749944885286) (lf 1243039680132513813)) (node (lf 9076653869361651826838) (lf 1144052852273938499) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 47834326425623) (lf 9298239969427482083368) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775308983) (lf 127552476479496) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 52228882915343) (lf 702640709056036880) (lf 9224471022924181962820) (lf 52228882915343)) (node (lf 8523341883) (lf 6198808653873847435288) (lf 8523341883) (lf 8523341883)) (node (lf 1810525) (lf 9298086864632337252424) (lf 1810525) (lf 1810525)) (node (lf 2089087) (lf 1071946878649925646) (lf 2089087) (lf 2089087))) (node (node (lf 128104447402149) (lf 819741997224189982) (lf 128104447402149) (lf 128104447402149)) (node (lf 13893181639) (lf 9297933718055750565916) (lf 13893181639) (lf 13893181639)) (node (lf 9445732885817342951584) (lf 91270269943828) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3293461) (lf 1107993268392067092) (lf 3293461) (lf 3293461))) (node (node (lf 11879686289) (lf 1135006070465789987) (lf 11879686289) (lf 11879686289)) (node (lf 130856783569094) (lf 9371729702649489375262) (lf 130856783569094) (lf 130856783569094)) (node (lf 69826572574799) (lf 13288128545) (lf 69826572574799) (lf 69826572574799)) (node (lf 3473719) (lf 1071947978161569818) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 110512261177481) (lf 3162439) (lf 6567788577942053109796) (lf 110512261177481)) (node (lf 64324987412501) (lf 927853678659469347) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027399313) (lf 9150422816960100646942) (lf 14027399313) (lf 14027399313)) (node (lf 62129856946281) (lf 16509747233) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13745439023113) (lf 3285391) (lf 9002956955159259398182) (lf 13745439023113)) (node (lf 16711622825) (lf 9297861653864642740240) (lf 16711622825) (lf 16711622825)) (node (lf 135804116066455) (lf 8855337969871575646252) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445854497302812229816) (lf 213004) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 319523) (lf 1143993478645571600) (lf 129757942218856) (lf 319523)) (node (lf 516145) (lf 7600842268271616311320) (lf 516145) (lf 516145)) (node (lf 16980353181) (lf 891801246032773128) (lf 16980353181) (lf 16980353181)) (node (lf 1056895) (lf 15972810766) (lf 1056895) (lf 1056895))) (node (node (lf 1417261) (lf 918826688060915747) (lf 1417261) (lf 1417261)) (node (lf 119310502125765) (lf 7527109337371195686940) (lf 119310502125765) (lf 119310502125765)) (node (lf 1621361844068098120) (lf 1098966829831716886) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3473693) (lf 1099005860212703252) (lf 3473693) (lf 3473693)))) (node (node (node (lf 43432789811215) (lf 3490125) (lf 108862657576996) (lf 43432789811215)) (node (lf 1098981675520925874) (lf 1135020364117164067) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 64327135158341) (lf 8855401012569777553438) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727597867061) (lf 1126035157578367094) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7969822190145161576584) (lf 3309943) (lf 129754318340146) (lf 7969822190145161576584)) (node (lf 16845889723) (lf 7379472327789397770256) (lf 16845889723) (lf 16845889723)) (node (lf 14564384981) (lf 8855364992568851546158) (lf 14564384981) (lf 14564384981)) (node (lf 139654890217690) (lf 1098976173398310924) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 1324087980348203042) (lf 1134990677302861848) (lf 8781695129655400267858) (lf 1324087980348203042)) (node (lf 1515697) (lf 9371909843336049639448) (lf 1515697) (lf 1515697)) (node (lf 14967038159) (lf 108862456250380) (lf 14967038159) (lf 14967038159)) (node (lf 3293443) (lf 1098960780235292692) (lf 3293443) (lf 3293443))) (node (node (lf 26941189316623) (lf 927836086473162787) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535388872717) (lf 8043735265026314502172) (lf 44535388872717) (lf 44535388872717)) (node (lf 8255283307) (lf 747687706754334756) (lf 8255283307) (lf 8255283307)) (node (lf 3211559) (lf 97866601611286) (lf 3211559) (lf 3211559)))) (node (node (node (lf 82209907429036952849055752) (lf 3408215) (lf 9224443983734231646244) (lf 82209907429036952849055752)) (node (lf 135802102669491) (lf 1135026961187029027) (lf 135802102669491) (lf 135802102669491)) (node (lf 990910679573217476) (lf 7896026211044618059816) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 69827109511255) (lf 6125057697579801018376) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 85837127663781805736280084) (lf 3473789) (lf 9224263857341322543172) (lf 85837127663781805736280084)) (node (lf 16980091067) (lf 7600959357463881646096) (lf 16980091067) (lf 16980091067)) (node (lf 12765696389844770185298) (lf 9150548930943806783542) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 139105067245757) (lf 115454224007182) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 57727649128485) (lf 981870486713819164) (lf 57727649128485) (lf 57727649128485)) (node (lf 116561924391109) (lf 9297870667660967264284) (lf 116561924391109) (lf 116561924391109)) (node (lf 1827033) (lf 1318926) (lf 1827033) (lf 1827033)) (node (lf 3211535) (lf 1062940778772611092) (lf 3211535) (lf 3211535))) (node (node (lf 7583703087) (lf 1116988373153112110) (lf 7583703087) (lf 7583703087)) (node (lf 52232104501263) (lf 8855193846986918133790) (lf 52232104501263) (lf 52232104501263)) (node (lf 13429788191944845393964) (lf 1107976778603741222) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3457327) (lf 11006148634) (lf 3457327) (lf 3457327)))) (node (node (node (lf 47832447000599) (lf 3228003) (lf 9076680881059448520742) (lf 47832447000599)) (node (lf 3825655833) (lf 6715299469142098378768) (lf 3825655833) (lf 3825655833)) (node (lf 103366625961301253300994070) (lf 6715425585324827770924) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577650871) (lf 135249057988616) (lf 16577650871) (lf 16577650871))) (node (node (lf 86441664369572614550765582) (lf 774698303698001936) (lf 129755660517446) (lf 86441664369572614550765582)) (node (lf 4228243487) (lf 8043483061248158040088) (lf 4228243487) (lf 4228243487)) (node (lf 6241869853) (lf 9298239990318203011150) (lf 6241869853) (lf 6241869853)) (node (lf 69827243663423) (lf 11140382734) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 101716168319113) (lf 918821190502735902) (lf 101716168319113) (lf 101716168319113)) (node (lf 1646665) (lf 7600842270470639566876) (lf 1646665) (lf 1646665)) (node (lf 1958121) (lf 1318932) (lf 1958121) (lf 1958121)) (node (lf 3277079) (lf 1098987168514752532) (lf 3277079) (lf 3277079))) (node (node (lf 16174686353) (lf 981884780365135907) (lf 16174686353) (lf 16174686353)) (node (lf 7583965263) (lf 8043591150937750011934) (lf 7583965263) (lf 7583965263)) (node (lf 61030076637231) (lf 945864784204152902) (lf 61030076637231) (lf 61030076637231)) (node (lf 3473723) (lf 1062947375842476058) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 109962438246537) (lf 3293511) (lf 8560036937906308562980) (lf 109962438246537)) (node (lf 93089501971846011145191444) (lf 1117004865827602467) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1522263958689046594) (lf 8043681222930297585694) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 111225898279994892218925104) (lf 16778215457) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 48929945329673) (lf 3482023) (lf 9003074048749571244070) (lf 48929945329673)) (node (lf 34638576115739) (lf 6862900443329807499280) (lf 34638576115739) (lf 34638576115739)) (node (lf 9076798002144061472918) (lf 7600869301964008489006) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69827377979499) (lf 1098968476816801804) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 1315079681179164706) (lf 711652308504789016) (lf 137454523727976) (lf 1315079681179164706)) (node (lf 1056825) (lf 7896017195049270280216) (lf 1056825) (lf 1056825)) (node (lf 8523604059) (lf 1098966828892192776) (lf 8523604059) (lf 8523604059)) (node (lf 2105599) (lf 1062964968028782606) (lf 2105599) (lf 2105599))) (node (node (lf 11068316686594672459788) (lf 963862685005930536) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 114912455598217) (lf 8043618171436002656284) (lf 114912455598217) (lf 114912455598217)) (node (lf 16712081641) (lf 91270269943834) (lf 16712081641) (lf 16712081641)) (node (lf 3408159) (lf 1108019656671526932) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1216014783430770703) (lf 3490127) (lf 115459727441956) (lf 1216014783430770703)) (node (lf 1499191) (lf 1135023662652096547) (lf 1499191) (lf 1499191)) (node (lf 64327672045589) (lf 9298140884738121613342) (lf 64327672045589) (lf 64327672045589)) (node (lf 1675407239156768820) (lf 675614712372822024) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 50031738724379) (lf 3424633) (lf 137450899849266) (lf 50031738724379)) (node (lf 4094124085) (lf 8043555114444149587984) (lf 4094124085) (lf 4094124085)) (node (lf 14564368585) (lf 8855419035764380090414) (lf 14564368585) (lf 14564368585)) (node (lf 139654822838458) (lf 14093533196) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 100067236446375) (lf 711654507528044572) (lf 9076870056433054236754) (lf 100067236446375)) (node (lf 2105521) (lf 6420178592157042720796) (lf 2105521) (lf 2105521)) (node (lf 14966972575) (lf 135250735710220) (lf 14966972575) (lf 14966972575)) (node (lf 3449251) (lf 747687700647411732) (lf 3449251) (lf 3449251))) (node (node (lf 11142328850567662002214) (lf 1135001672419213347) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 12249052440094493409292) (lf 9150566931048665137180) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 68727060930667) (lf 17248321572) (lf 68727060930667) (lf 68727060930667)) (node (lf 3326247) (lf 9076680872263355498518) (lf 3326247) (lf 3326247)))) (node (node (node (lf 936845490254913672) (lf 3490139) (lf 7305712385186817523750) (lf 936845490254913672)) (node (lf 100617327796375) (lf 1135039055815114787) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269854716100) (lf 7600959370658021179432) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 1684415537923154006) (lf 91268592222216) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 14765260957) (lf 3383707) (lf 130855037943876) (lf 14765260957)) (node (lf 12684992669) (lf 7822338300747308433424) (lf 12684992669) (lf 12684992669)) (node (lf 138003542139091) (lf 8043699252721969889338) (lf 138003542139091) (lf 138003542139091)) (node (lf 139104664527037) (lf 91262015455246) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 89462576903014139050622984) (lf 1116978477548462108) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 14228750533) (lf 7600815248872875294748) (lf 14228750533) (lf 14228750533)) (node (lf 1810649) (lf 127554154201102) (lf 1810649) (lf 1810649)) (node (lf 3408145) (lf 891810587452260372) (lf 3408145) (lf 3408145))) (node (node (lf 3288670225) (lf 819754092724666420) (lf 3288670225) (lf 3288670225)) (node (lf 12322848423588720590862) (lf 8043555122140730982430) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 139104127393965) (lf 11946434610) (lf 139104127393965) (lf 139104127393965)) (node (lf 3277107) (lf 1107975676205760538) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1252047979033067543) (lf 3178857) (lf 8560181054193896308774) (lf 1252047979033067543)) (node (lf 8120639541) (lf 8043465042451602014224) (lf 8120639541) (lf 8120639541)) (node (lf 119311441748119) (lf 7600869300864496861228) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528440393817) (lf 91262015356940) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 122058542678175) (lf 900799095143686160) (lf 137452242026566) (lf 122058542678175)) (node (lf 12819325103) (lf 6862900447727854010392) (lf 12819325103) (lf 12819325103)) (node (lf 8389369933) (lf 10805583892) (lf 8389369933) (lf 8389369933)) (node (lf 115457138711704186634616894) (lf 1125991174495322126) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 128105521160329) (lf 981871586225709086) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535120453641) (lf 9297942725255005323292) (lf 44535120453641) (lf 44535120453641)) (node (lf 2023663) (lf 135250735710228) (lf 2023663) (lf 2023663)) (node (lf 3424537) (lf 15570108436) (lf 3424537) (lf 3424537))) (node (node (lf 1378131176279400482) (lf 1135007169977540662) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 5436448785) (lf 7896026205547059920926) (lf 5436448785) (lf 5436448785)) (node (lf 13503584176538449985582) (lf 1126008769299300422) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3375425) (lf 1071965570347876378) (lf 3375425) (lf 3375425)))))))
set_option maxRecDepth 524288 in
private def p37510 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x143c37452538e420a4c3238696a4a30b44367524f8a820c3c2bc8714a49b15542ac83cca49712e429b84090add49261a683fb0785487e2a9921f01ed491e08382c3017e035a922c4a900ea029a921c10b004e140406d5241820e0b3401280da9ebf085410e8f5ea34300048d080c2a47f0a1425a87638aa61d8c053523d897a02d23dfc7bf026948ee14181668ecb21bc3b2523783c61014029522189e60efa5d3c50324422e9c3684ced891a02325e1c39b06b52e9e46c879990de1e625accced17862e9c0608b5899db48dc60d80bd19d91e9e1aa83d08e8b1d143d351a9a352187a91cc39b003d48de05f80bb188148d61cd801c8f27041c3c95233895a041c14280630f2702ac3c980d6a4630424281806124411f1644f87c4a433042490c522f864602a4401877f91821dfa916c803064548ae08480ab00ae48a63bf88c10ec11fc63a287f08fd3237c3f45227918a1e0e4378782a44b075c30f5223810e46ea910c2d101b5480631b9200a43f1e74432521d8aa61d8e3bf88c110d11d063a08762a43722643cec8df0f3947ee8fd884ea43302ac3c980daa42f199490ac7dd1163232c458521382da04aa0ffc11703fd458608a9161023d48461d2835a8ecf1d143b3436586ca45568aa857490e721cc2ba47938f26234c3be489d8e822272414c89f1051483e08d823c8f8f1d143e3520d82f604a2905c3b1241316240c45207824606ca902d165102d480e0f184050c3d480616586d0a3ff0b44281868b0da222f4468c8d311a147f63d8881390c6204a8fdc8c111a947e6091823c8f0b1d143c2480d8aea20348fbc8c910e5211621187338002211444b8732a33b003c3da874791921d1a3dfc7bf233a0da28fac247026d47ce10e8120a3e31c7c29e856ea3df142c07151ed860203fa8f5c5ad0d3547a60f6812303012dbe8f482c505822dba8f4cb69059e2e92178c4a70e3609e4178865b06461a2439f88028757103c1d551e7865a156c07f40e1821e03828f1c55323c61bfa8f2c5532362478e46e8864917f0c1410688bea3c310ac27251df807200dc57d43ab86aa0eaa8ebc53123ae3072318c725082a18c28eec55b0aba0d0a8edc3550a1a0f228ecc7250c61475e282850706bd47565808035162d20064008322995f185c2fe4c1d881247542b74be5983a00e401b8be4983b307401a8caea397472c19151d5872e0f9a8e1c4a72385474e3a28870917f04e4133473f8e7e22fa8e1c5530f26234c43340d5a38603523e5c8d30f95474635984e890db043c28a80e2909b234c42647438e8621b42a951cf859e13fc2e881a507861f3c41bc86f106d473619191b123971ffc46ec8df11b91e263c4877591961dd23f2c8d30fc9472626286988f1722cc3c551c7856a09641074d2f8b621a6a696cd2f1a5a0d0a3f3c8c10fcd08d609182d9046902c608880b081f3043407c51c586aa0eca8e1c79906461d0c40351c18a6a13928dfc5130dd946f6086811115f146568ca8774816f044426380b6a377044405b51b9821a0c0407c51b7807e46d63dc91b391661d623f9c8df0fe51c0e38b85290e0546c638b8702a35f1c64281832301b620048d6c8d30f2546ae38e861d23530c8c44e889f1009215646f88549077237c41d51a78f6e04ca43ac8750ae946963dd8777912e1dda40fc863103d468e8bb87b4a3431cbc3c5473d8e7a1efa8cfc7bf06d6467639e8820a333039c064803f0f121d5e46587568677123404941fd83fa1c94390871f2332184c0c986b8826f045c19d81368fbf207c43187bc8e6b1f7c39a919b8e6600028ccc1fd0ad6156c8cbc58107cd206640c91959196210a0fec7210e3e07f435b519386a61ca640687290e4f1c9c0005181822e46023d9c73d0f6510861a48420a3234594420515f8002457c09047878196031c03787870ed323243b4518f828204a20fec5630ab607f4272518d8196031a666c5f90be2333270ac1171c29462e124846d22f5211e431884690f315d421088792313225c42247b78aea1edc4658874a2f70d24211820322db211c43187e09c2b06ec09b4de1829204d2396c117049215d48b6820283fb1c8438f86b9057207f46f0433b8f6e1cb43ee820283fb1c8438f86b9057207f4708917b0536385419d8335046e461e0c8812c83fb38448bd829b1c2a1c8c390864d0c9e10940fe917ca30b032c0375183a29a1f728bec191025107f6108829b022e1c8c38f8141230619e411f917d03f9460e08b8e1d049207fe0ff917d8fba1cb43db8134a2e7113c3264e158b6a045c19d833522e608d48be8e14a3030924101517f90f215d28bec7250e4236fc10a91710fb61f7c39487350f5221e42ba89eb13e21734090517b8536045c39287211c12178c0cb81ad1b7e45cc70a821522e204848bcc7db22ef23243d45175a2e245b42ba51738e461c8419d83350466193a8b8c21504011d3e464874ea2df085c2ba820122db21e48b5c8970fbd1cbe459872ea2d336fc0a48e06a2cf1cbc0005165919220328b1c13722af455c3db47398aea21ec39bc7390e6e00028b0c00122bf1ea44648726a2bb032c019515b86d6456640c91578e5a1cae3958000a2ab21d48a9c8cb10311cc6398887790ee15d28a8c48d085d453e4598876a29b232c3db514b868e37d28a4c117026d451e08c81fea28b10040f085930c39) (ReplayFast.packedGroup 6 0x451a922c2af041948fe35f86bd0e121b5c1a1523d842e451a91bc51705c60382919c64110f61f6a912d1470862480e1088650a4030df41b451ff83ae48b28fbc8470f6147ce20f916d228d47be36a86bca3db010c8b38751006145e68a39179024147ae12f820ea3d30d7c83951e7886e107a8efc74311cd476e33e843b0c8147561a48000a3a7211c20f51af8e56454c1b4518b842204828b7c61b1a5f22744334ba78cca108c37784cd0d7d035608380d491bf04648b748d3880649a2196c5f90659232e084923e9193041c5d348c18e3247fa45fc289117d22ce08391ae9153045c8c548a589fa48ca38fc71f249d227e8ef91d4912f12bc93548918e3a495a446c1092489222e27c924890df1c6492848638e36480242fc71d24491c8e39191ea90171c8c6974353868a0d4a345c71b0d151a2638d86888d0b1c6c34240d9820e036206bc10701ad036e08380da8dff1c5c37f47018e2e1c0237dc7170df51bf638b86fc809f042c0274051821601421a8c34506a10d3e1a2834e8d0f1c6c34346cb8e321b2a08ec11502390da61a38368823f045408f40578216015a029c10b00a5186638e86188c3f1c7430f40ab821202aa052c1090149029e08480a68147042405140a9821202a2366c7190d991b4638c86d08d931c6436446cf8e321b3a30dc71d0c351fee40587fa8f37202c3cd483f90de217a415c86f107d1ff6437882a8f4b21bc3d240018ffa00023f1c7fd0fc51de63fe87788ee31ff43b847558ffa1d523a6c7fd0e991e3e431878e8edf218c3b7475390c61d4a3a5c8630e9521ae44f886a906b227c41a47d7913e1f5a3e6c89f0f9921664608858909f230442748279182209a3f6c8c10fd921a6469886890bb234c42e483191a620c23fac8d30fe916ee46f85ba90b7237c42d4889912e22a23c6c8970f191db644b876c910322cc448475191661d4243fc8cb11011d26465874890f723244524871919221fa2ddc8890b7521ae44685ba90d3222c2dd457590f615d22a9c8710aa5219e435855290cb21a42a9480790ce154a402c8650aa50c8e40383228e77201419140018e76000220fc349083d108e1a4842281e7041407940f5820a03d202ac10b00a945c608c9170840304641004135822e04d2099c11702650dae1a3836a81ef041407b51c98802499a080c53b020146fe298925ca34f1c7c93147218e4249528cfc723239145ee390925ea2d3044c932515b822649628a7c1112479452e0859236a28b13dc9234e258e3a480a70ec11523e50eae25f83aa9c23043c8f74e09821a47b2703c28f23d137d620791da8e4b1c848df4235851e08d202dc11300b50166089805880bf044c02f405d8226017206fc10f01bd037608780dc81fb043407e462f8e4a18ba316c7250c5918ae392862a8c531c943144de18e3a451205cc111017102ce08880b2816b044405a46ed8e421bb234dc7230d351c5638f87148d331c8c34c46978e461a5a34ac7230d291a4e391869281f7043407d40ff821a03fa389c71f0e251c4638f87108e1f1c7c387470d8e3e1c32375c7210dd51ba639086e88dcf1c8437346e58e421b921d7c113075d373e16f886c9b7f0594401c32310061f0e46087c29b571b0435e48098646154c8e988088fff1ffc1914d5b8646202c4044895822e37821f7c575229e22521f4c3ef0ab20fa269dc1bb07b21cba658c4e908590d062dc834099370d1c64d47d191be1f4264ed1530f55326e08b87be989304648bd4c47a29a4522357c5b90de21aba615c04300790d9e8ac83668eb7218c3ad47a9822a1ea25ffc47306d52b465ff803715a12fbe33e8662916b225c45a4121822a0482552c03900762a925f6cad1006a2ffa101c11904052b861a383668f5304842ba91f70f512b76108864e959b16d48bf4ac78d86185c530481b9126206a466c347233e4522449c8b311291cc68a6880e8d5f1abc39888cc90fb0a8c8fa45ff84be024a2b5c5910b2632c22b1c34722b5156e3db813486831bc42ff433f9196224a19ac87d0ae90cb62f78acb006e2fb20fecc8f0d463272071c56b0ab6038c8cb83ea81c70cb40fe871f0e421ae40c88d5b0e4a178c0c98563066a0d04071833f0ad601743098d3b1c22373c704857d0b12381c6fa861707b22ed464d802515c12a8e5638add00762a8a196c32d0e4a1c7c2b5855b0b020f9c309818f0e42178c0da914b0b062b340a08e251b9e38242db8ae5822e469a566c32d0e4a1c7c2b5855b0b020f9c309818f0e42178c2b181930b0615dc274834123ce0cd407181291a7636ac7128dcf1c1236fc5ac9169033a31243518c46865b158c2ad84e90682479c19a80e3067e15ac02e871f065a0fac6d58e251ab638445668193039e2d642c386f11c392b36392871f17de2b946e781bb15962b242f78acc95cb1c7c2c485871bea38741ec86f115c92fbe392871f185600dc01c8bed0bde2fba65ac03700722faa615cc2b006a2ddc05e8cb498571c9438f8c2f185617c45f3475997ca2b5a397c0e7007e00043978758a4d7041c0318281015549a600381db004a48aa933c71d03c2164c30f526583de0172931c5330e29498629c8498875f10640fb805e875b0eb42b383aea4bf0b8c375525d880e0f9a92dc40f0a0e15ba30ec71d0c39040608880850201496620b805ca4af075c30d52558c96)) (q (ReplayFast.packedGroup 6 0x4ebe04b8010a75b19f49cf859c8033131c00c53ab8b62062a9d4c37b06a14e9e21592f5085d4e969c8807e9007045408b80050502200c0af4da1883236260fb805c9b0712e49254d7193121a8c4c64d6785123422044c307011234ce29d80fc9a2714d407f4d0d8b120fa2685c115023240aa110c7e5044134260f682d504752c0e30b891892b711041a8491992b600944dd48ef8ee22122475c11911d6045c6e18b031a52344c08781131a6635c46a789191b4123ae4779341022a045c4758d0d1a8a342468548eb867204340878333067a0cac08a88eb1a5235b46cd8d491a5a039c065893c91df1574089810d021e15b408881171ade352c6cf8d31019623bc49e804301ce00dc6888d8912a200740468d2b86da0f9a685cd851a1634a60898111274d343669893411a513426089810f022e010c477891d2682359c0658d82923b367c0658d6e9233032c02188ee91d7044c08889191ad234346a38d2b012e010c4754919821e044448e8d251a0e350c065809712312476086810f01ce24f448e8d050196342248ec10d0222039c48e93a5012e349a9a0c10d02224d029d3c16d00354e96089810d01ce010c4794db98572139a480c02512012cce1da83529607046408a8db894fb044c0868111166629f401b8b02a69f0d1c9a753a38bc6179416e85130dd14e86205860b03d618ba9cfc81f11094e762f3939b8bc64e66208862e8ae715cc2b8872aa72f105431453958a7603ea9c9c08106d64e463bc8820a71f025411f8090a71b0c0429a80fca71745348a983690cb604d29c4c117048e4c129c3c66d04e14e163378270a70712ec34c5381896e109424e537f891e10aa405c29710154df63e581a2a6f7020c05a427f84fe18dc34353798a720c2433a8710a6ef132414c80b8a647054c2ce932302694dd625c84c701214dce26480b4a6e316848ec536f816a02e4908845b08be123c282842ea6db132434d52d78a0e143421652af8c421792071c0e325ad48fe071923ea53f038c957525b81c64a7a925c0e324b5475e071924a983b038c8eb456f81c630721a1c0e30add08ee0718342847308ec1978238a6d71ecc08f5369a68a30fa656c0bd174932ae6558cad0d4232a29b3c81311554d9642388aaa6c71f8c10051fd86a247f408f5361828204aa9afc3450e71478e29682fb23c54d7617d8700a6b714b417d880895eb2d3c0398af4a6b323743804bdf975e309405d8cde97bb2cf45ef80bf17b94d5e21284e4a6ab0a1425a86890c3a230e44e88c28ab7045c2ad535382a604ca9a8c2c510114d3e08b8473049a1efa9a6cbc918ae01d4585534b848e451a9a4c67d0c2e29729a3c49704d14d1667580bb17814d0e3ab803ca683097c045533f8e7e21921f7c3ef06814c3621b83508cbf4c3432f533da2fe4cee8b59146a673164c08e518b832e462a99bc67d13d91e2607380c90f12020299ac1170f6e385260dc6a118350d9632b8364a667195437f5331859e2022997c16d00414cb607987450aa5197e378865ea6570524099532982da04a2993c21d023d138e21284e2a347052408e91a302654c9609993238e7a221a990c23f263f084410552c382824b0a98ec11510194c6e980861aa63319f432f531781ce00fa98ac7e104054c4e0dd8132901b20341a8531191a2201a987c1190ae94c3645a917e964f2c9c03a8c02a61717ac2ba5309823a4c1e3d5914d02694c168ab8134a6071d344105301913a239237bd20515c11a0e0f1840505a2140c08388d911421b3c368861b0c3e1a0c37b8322a5ff184438a52fd851a1a6297dc10b10ce21943a0877f00aa0c7405552f980ba016c0f98020a5ef157c2ab84c3097a478297ac50509d14bce18580fe8033006414a80b88b3319f42cc52f188da0daa977c28704d54bb63de8132a5d714f41f24d919b2236341a152e9897a02e2973c8d110014b961248134a5c7093409a52e188c24b7e218842a8ff320fc3fc52dd86620cdc11b52db85ba08da96cc24b04054b5e16c81e506854b56360863ea5a71afc35c850925514b4633e859ca59f09248a3463f8cfa18fa966c63103ea0d6c965c41123b14b2621b8f58a48b08a492252c7898602d2962c1f10c594b0e108812aa583092409a814125294afe45a87baa52b4a5409552bd8826007a95dc23f02694ae636384f510114a162389284a56f11b41b451cba3961c0295ac28f03114ace116820a8c6318c40fa81f1025108be117812aa563104c8b452af885a10ac23d929ea55b1af435c8309234d4aae35f86b705ae1bb2954c2dd0dd909c6146869684db09c4193826ca54f0dec1a7437986f211941b452a582a604d2951c39906b54a86227835ea53f137c270856ea53b1af437683250e294a6e227842aa5331ca41a75297903e0daa94ac211228d4a4e205862ca5231bbc332528f8c2e166a946c43b083d4a2e125926ea5130e941ae528788621082942c24d01011d563aa8814a50710c4940c39b06b949fe1428808a4fb101c1ad527b849a452293cc7a5064549de45a8ba6a4eb474c45b52738e7e238a8aad15506d149c625d8696a4df08548a3526d86ee49ae218835ca4d3198c2ca8134a4cf0dec1b45265a3be1c02931c38306d1497e108925d8cfa190292cd1d30ae9495e218925586d2494640c841ea49f025c03f87772335492639b92478fc2) (q (ReplayFast.packedGroup 6 0xbec0888b2d02262b4c38b81030ada0cf4a1b83231ab623a446391b10caa50e467391d90b1a0d9467485ab19ba100c259880886cb043c5cf856506661a743758ceb0a061a7c0868c130a5a0444596811315a6281438b88eb0206195c25a8ce50e861a2c20183f90d8633741b28ce106da37eaa1cc1031ab6228c0888b2d02262b4c2b48339080a4f6c404858d096a1a646745437821a304c29682fb02222cb40898ad30e2e15a419c8103050209dc142827d18ba33246748cc3286a339c20294370d32504c32a866f19c646c467284a323bd50de2c685b10c3a337445084b30e8550d62b6833d286716b48ec54318aca0ccc34e86eb021a043c5ac942d285615742b6833d0bd218b467385ef07d63382a17c0550e821cea93cc07304ee49e407b542d821a043c35586a326d150ae086810f0d4232b66568c18a85315742b683eaa84f0a1c137542588da4a32a11d41110422b828f7c30d0c1e073c2c387149e53141c8f74ed19da23ca2776cfd901ce3bb2a10c2ad0419507e3c580c4a2ab0d1c1bd9154a83b0a44a0dc4c30171506625686350d0d505e2bb8714a82b12942918552a8270a4c324869a88a711442298342a823045c000540f8da61af2a06c6e905ae502e114820ca813040425e8085064e02d2a03c5070799501643f87aa8c07180c205862ea807466c3b6916b280301bc9ffc0bf04014ff621b925c9e13141c1ae840f1e114fee11686529acf0bf40968d6702554fe6223835ca7ef10e421053f58eda1eba9f9c5130dc94d1e43b8893195d21e61a4887899b3067408e4cd586720434195811101164d1c0464c39845a04aa61bc29b04012cd6086811119aa30dc0398b34966f04340888cd9187201cc59b4b01821a04445808077184d1f7e3ef8ae099db04340888ceca7e31dfc91653ef8a5a0bec07a53ed85a21b3239ac5690aba161c2c4849e84071cd410153eba2ca45dc1a88065023d34160898111028200140118d0498a7018c03091fc9643044c0888c531642001456753e9870e0dec68b42af855e1ae29f3c40d27794d5e282852f26ad4f9626a84229e73006c010841722d13b4676880e71e714f8e6e5824d1b154f8610582d3041d4f7e010801b0972105c1a153dd87b20dec57053db83c6101430e5229850a12d4054922900a94f6625c8498a7af00d417b80f6a7ab0a240f3813903114f4e1428686a7a3150407e53cf868a433a9e6d3cd041e4f2e8dc830101fe12249e553cd860e022407f93cb8a6a10ba9e4c4d508414f1e2aa856107d54f160d881af0475464620f919106a14f0618485390cea1c52997c2dd0e41432e40988849e0f12ec3494d0b8e8e003a518c46f083d282e3b888149397145c07049bb94160a4409548f79376342c08c88f7035a42da47bc8f70252342a4ddc9bb0b12272a505c01b22b64cba47cc6e70dda155428487150d7d23de4dd88f90392071468588eb02d623dc11d49cb937623e40e5811913360fa49e081c50b7a18ac4e58a3091f326ec08c85830b1223e44cdcf0312d742e41ec90a691f34f044dd85831a1623e40ca81ad034e18ac2c483e90232266c85c8a31023225aa4cdc62b146226ec6858119218e432c78389d3278623cc02c915b02da282c2c9899aa7870c3c2a080fe939704644e586172171272e08c90b492d7185c85a49038a121baa47cc1931a1626ec47c816b22f923e64dd8d0b032223e4094816902da016247cc1911376342c4758119025204b40b482d304760c042c4858307d23c0c479c8f912f225ac47948f9939623e401d8902939700d44b589caa78315f44dd53bf835a17929dec1e900b9298e35186ab14ad274e53193bd13a617e451853bd8be217bc4e553bb8a661ad43884a639476298c2f989daa7731314260835ca76f0c3497f4f098a5e0d0c25c84b706b9360e2978d829e0b0a240934ee1835a179a740c53b25e525ae01c803712d52c0e361864293634c4436649898082007a4b4c51101c12546096828f025125062108919a6ca4972488c1770255242e25b849e91ef045c08c90611a164a4c19880591a1606ac09682dd12a2160c19882d3142e18ac08c8919216e286c16d8325249a23dc07f890b122200dc4c085cd1311244608c8e811e0a2c0c784490b823226c44a08969006e02ec77048f791ee24442e6890aa76b010c00753b3882a18ba949c16d136d3f8e01b80c494bf1b0c4df8961004a244251bc50d068526de09482d90255125e24b809092a305bc09449199a1606ac48c8951136e285e0d58331064a06540968129039e0b740b7939c92a3342c48c81ab025a0b744a885e29233046408b89190b0641824ddc119022e41824dbc2d30259254668581ab0232045c16982db032a160c7a5860b1d4225440658fe29233342c0d5833102322464949862d136e104420c8a17120600a475a85d127660b7451b49199a1624640d5819505a6461a3fbc1a10f9a1fda48cc331064a073c68581ab13760cc468581191e0642dc759812d26520b7416d80591cc6246402188f69377342c0d58119216e26ec16e812c879f101c1f543cb879e15841e54a1b9376286c4d985cd144526ee4dd85cf0b9626fa4ddca5f13754ece0968d0a94bf174452f4919923217345118961146e0094203805d122124665188a1b1232101c02e890aa5ff14f497f53b1806a24520b8c171027d) (ReplayFast.packedGroup 6 0x304c2b48103064620043c188d1241e33744058c3d19c613f42578063101203ac053520f8f061d942598cfe987b18cc32293450a061b3211ac11315a6077c0f18c5d286a339a111c05102260434081810f06ca088c05d82c3154e08d42a2854f0a9612bc25484b3096a30c461a8c1f187a1bf45df8b5910a633f46ad81df03c62f546f18c3a99fb15a4086828104fa2f545fb86491015214e2b48339021a23a446d86ff0caa1a5c319864510a52efe2b4855d06720cac33494388dfb043408782e905de300413fd43d16b108d608682230176044c55382c306ca014419c8103021e0ccc11a8bd5000a077c14086fd16b209fc61d871d080a1f9c1748c01287a30f42c88bbf2456015c030876117ee1cfc3e1868b247618cc9074bbf8502077c002810d021e0ccc19e802501962f7405581b30f02046c3e2923a8fcf0a040ef800506462efc3b287e684ff044c0868aa7020615b419e862d0c0e09fc6148beb07f232d41758cfd285d1bf61b282810226043405d8aa703be001416181030ada0cf438b82ef177e356c19180cb11d21d9402b8547080a1c0461d85e90c5908d608682230176044c553836500a2040c08783330aca1bf411a831504ee0a1413e8c01187a2fdca1a8c3b080a50f45ac86f90caa19bc61a85250dfe239c3a18a051c6f191c37646f9821a043c05d943d16b2044c5538405058615a419c810324a61a641388a05187e1aec2c686331c6e1b3446b88d9113a1d0c37c93daa87b15a42ae8339065619aca1cd4170d3108d611180bb021a043c11a82eb05d20bbc5f58c01267e2d629d5c55d0656490a99fc55d0656183c97fc6730e29490e35e871284ff15b419e86090c5908d611180bb0dfa044c0868aa700a2040c08783330ada159419e823503aa078c5f58c3b0c5a378c2f4860b0c12307c6148b590d7e100c29486eb0e0228148ef4235844602ec37e8113021a2a9c161836500a215a40818d5b245a0c8c46d877f0eca33fc60f827f17ee08d461e880b0c66191c50288538d9a30fa11ac2230176043413f8bf706ca044c55381030dfa0b0c916877f06461d9467f8c1f1bc630ec3cc87ff0fe6356c42988db12fe23ac1998565046a1bb4319864b186213f4903427f8206088c05d86fd058648b43bf836500c209fc055520780c6490c94c8444846b088c16180bb00a204340878a05187e21bc36686370b9a18cc5fb8bdd046a07e41534de38ada0cf42d791d899ff001c2018bc181561f9e06580568dfb043438e871b187650d461e427f821a088c05d8113154e0d942b6833d000e307c13f871d26e230ea13fc223021a02ec1b28113154e01841618103021e0c8c3cc924317be15b42b283cc84470d9419c8113021a040c08783330aca0cf45a88a9305da09fc5e086ed0c661bf43238645170e2edc15f827d00ca12bc67f8bbf16c650d45de81e3245a1dfc3f380ab0446000c003811b27562ea25dfc00503be4fc405546fd8aca0ccc087827f17821bb40868b5105da0d942b6833d177e1bf48ec8bbd267e4bfc16082bf053a2db45c3920716c616446f1822d0365481e199833d240d4bfe08781131526078c25a82850e3618cc0868b510aba040c1958d5b0ffe231c3e893d30caa1c54a1c8035006e2dec97f8bb2a87317a408781c10c1e2deaa0cc00307614cfe087827f1782159419991cb8d7e1baa37ec56506661bac35f86c58aba0cac2bc941684ff04340878b5105da0d94162933f177e0a1425a8dab0e32043c0898a93021a2d44028855d020615b419e832b1c6209fc3888b590a5a1b142c691d9177a078c30b91ca8d8b04340878b510a5a1c640898a9302061bf45de81e3080a356c40488c70d8a1a2a37ec10d021e2d44296871902262a4c081856d067a18b42f4870111c6239c474873f1ab61a2c0ea86c516f61d0c30583f9176509fe38c810f02262a4c028810d020615b432a827f0b1a1a2445d88c711ba356c0ed81d503c62db45bd8bbd258a18242f486fd16b109fe32a80511c621c640878113152615a408681030ada159419e91d91c5e2ef430b81e30b1e16442e585cd1ab62ea45b18bdf16da23a446386fd0d0e506413f8b590c662edc5c3823506aa11541078675085d4cfe16287190d8204340878b5105da044c549836500a215a419c81030ada0cf499f86bb16b238c4a1c91d90d321a6c7178bbd0caa18cc30b81e30dfa238447488d11ab61b3413e84fb170e50ee3248bb6a87301440878113152650dc6918007000a2ea42d88b62a86f044c08894310b62006aa18c1130222007299fc6c10aba0cac99f86bd0e214cfe360810d021e2d441b28051022219ac3348b8f011e01cc35e8d9880a31574195869d00a24bee388857f0e2537ee089810d153e078c60a4ba3821a043c60b80bd174532b6086810f19593396089810d153e10141fc8c150c0e3032578c10d021e044457880bd15fd32ae8a580cb014d2c165df80bb1879281605d8503187d0d96086810f02222c1405d8af683fb1c6c14284b5267e1a22028c56506661a743758113021a040c087856d067a04445ac8717285a50ac6098ad319d62e7c596852d0a0650c41b281db03c6077c0ea81fd19ce317465592c523b216b42d7860b19d2337467084b5000e100c01b886725f61d04065805086cb043c5cf856506661a743758ceb0a060b440868c130a5a)))) (q (q (ReplayFast.packedGroup 6 0x43c08680bf0aba0cac28d851f169e2d645ce810f02ce070c05f80c1021a14745a5851f0c1a2d620e1c113021a15b419e81c3153e088c2028403182a4dc4604422382ce2bc41118ba3096a0a14362810d021e070c5a284f702262a7c02881030ada0cf41ee8b590a3e1d0c2a988e70ece1e14189862d0bd21c0418b8cff178230240028de317950c4e0b38af104462e8c25a8103021a043c0e18b4509ee1b141ee8b590a3e1d0c45088d911ce044c54f897500a223ac1998565182a1cdc34386830bd21afc38086fb0dd60c4c33e86cd19591a1e98593da8d07043408981c3153e059c578810f168a088c5d184b50d8a13dc08183dd16b2147c60a874300a20ccc2b291cb021a043c5ac8cad0d761a0c30b8e3487bb059c5788223174612d414286c5021a043c0e18b4509ee25d402888eb0aba040c199856d0aca0cf41958d910e86231446c83dd0c5a1c5460a86550d0e18cc3768cad10de16fc39c43dd8ada0cf471b810d0386183460685e90d8a059c5788223174612d40878b4509ee040c6c885530f0a1d9c402883b050a044c54f85690ada37ec2bb8cff1782302400183b106c20f725e0c7850ece2f026c8c167021a070c28d851d182230345d2c60d17493066086836d1812163c7024ba58aba0cac5cec6710e2922ce2ae856d07ca122c70047618af21c52111c6c5021a070c0b3810f174a1d84111851b0a3e30445df8b588d8b04340e1810f0ada0cf438e8717182a2d6436291d88ec304340e1810f168a059c5788569067212bc25484b3181e30446048bbf16b22e746fd8c190ec21a6434d94130cde19145f98bf9195a0b2c030827d05ea22ca3b0cb9d1bf6043460a8ba502262a7c19e832b0b1a16c45e580050502015c3b087650f8622840b2861d025e17a42f881cf17c530660868113153e043c5a2856d0aca009c3d38c0a973b15b419e8b9c974b04340898a9f0ada0cf42028403182a30245cec5ab23b1088e0b3810d021e070c5a284f702262a7c57881030ada0cf43a188070aa623648d6884d0ece1e141118c1523b250d42d58bcb1812077c1408cfe8447059c086810f03862d1427b8113153e2bc402885690672078c11186330e0b1a6c2bc8696844704340898a9f021e2d144ba88eb066615949f68c190dda19143238c0f17e609f41648cff240d070e0e185650666472c3828113021e059c05e8a8b046a2e8420281e3021a070c5ac8717044614845788051020632b435d84f51c6238d430b8e2f173a2e8c14284b510121d0c36388c50d152e76089810f151650dc6918007000a2e542d88b5a8e0b044c0878167017a2a2c11a8ba1080a078c08681c316b21c5c111852115e201442b4833902060ccc2b285e90e022394473889d0c3a163435f86eb195a13d43a184b517461a6c31988e111a2239c081810f09ea1b343a182cb095e2e0c3248b9a846b15b419e91e28387043c0b380bd0ada0cf40e182351741070e111810f02ce02f457880510ad2157419c810d0656044491d8b9d03862e8ca1e8bbf171a023c0398d990e0a50e20e1c5e90226043c05e8a8b16e600d420281e30e3a252c2908af111d6040c25a8ba50e8620143ec88a10f3a070c30e93d70b2201cc9824ba5821e15a4199856d0aca13d427884cf174a2e6c37685770b02357c6ae858f089e0ea45ca4b9d82ce02f4087923b16e6088c0898a8b0a422bc42ae83330aca0cac38a87131b2219545d184b51b2e13d45d286ed0c664f4c338867311762e745c6879d00f24f5a91dc55d067a47ba6cbc16715e212d41428113021e02f454584050e3a148408183330aca1d0c46286870c661bb435e4d918aba0cac38a8113021e02f4545840503c61c742908af10672043408183330aca0cf4088943d177e2e340478b9d00e609dc6c984a91b2a185c6c8868d0dda365c95c8cac8447043c0b380bd021a0bec17b82f316b22dcc99f8b8c82cf088c2b6833d02ce339c8f1c62d1c6f15dc8ec4c3d8a5a4d720b3c11104462cb40b38ce9096a0a1461e810f173e044c569810d18260ce4081833d03c6101471b8cab05920b3406680d11986323c9158e078006001462e81231c0e15f40c54e3782222cb40898ad3021a304c08782fb01da03a417b82f316b248a46548cc90d8a000c00293d518b932ae655840503c6202419180cf01a61d943c1914b01ce029a655c1e3195526c60f184b5050a0b444d88cab81e203bc07583230eca1e0c65549b185a2140c20281e3096a0a14404855301da03a43b3914b0196232a0b3cc3d04460444596810f173e044c569810d182601442b4833902060ccc2b28e3702ce0a0413b827d18ba33246619435287a339c5ac84050a5a26c4376869710164d1432a8cdd0a0612cc8f149b182222cb40878b9f021a304c08186330c92191c671934509fa12bc4d84c3d84460434087856d067a1c7438b8ce716b208d6300862c82cf088ca178e37046a0444596810f173e044c569810d182601442b4833902060ccc2b2833d064620049168783241e23443e18cdd24763174002889719c630f4376869b268a16342d5850310de059c673811b0b9a06cc647523b844650bc71b823502262b4c028943524761014673542f821a304c08782fb05e62d64a1e8cc89c6f043c1118b9f021a304c199856505920b446618e37268948ee0888b2d021e2e7c0898ad3021a) (ReplayFast.packedGroup 6 0x14b42a786470c9232346718503095e018c36888c911b200940138743191e2f7c20285dd19cd153e0888b2d050a1efc13b87350ad24e1a078c111165a15a431980f104ee0a1439a93870f7d03c602883330aca18cc4d88ceb0dd2044c5698d95191e00940ed80d102222cb40868c131b4e16f42b4855d0672040c195854f019e018c0308ce31986116411e82371992046c10787bf085e1afc0d2871b096a19dc3e58715100217a4307860101e20bdc3418cbe8a9f044c5698d95191e076c0688111165a369c08188d30a9e152c25a92410f7e1e64a17832291a7044c5698d95191e00940ed8111165a369c2b4810d021e15b44698cdd1a0a153428084fd24562f7c6718003000a0d5462e85a9076534160898ad302222cb46ca8c8f11a6337401281db0c6603440868c131b4e15a4081924124321e543cc80050efe3174053880b01d21efc38d8322936326c43df863519c618dc6618111165a0a14682811315a63654647802503b618cc0688da700a216f42b483390666159411e845f02360d540d28cdd241e1f3a4d8c63302262b4c6ca8c8f03b626c4673871901a204445968da70ad20ce4081869b285e1c8c2d58c5d19ba0a0490783229a0b18cc0898ad31b2a323c0ed89b119ce00940888b2d0ad20ce466f8e070f7e1a6c39185ab1a0a3172703c11315a60ffc6ca8c8f004a076c319856906720ccc2b286370c6a330c671823d08be046c1a591ce9b2b18cc0898ad30ad20ce419980db191a1a9c0ef81e318ba339c39187bf0c6e47e466146a781b632340898ad3021a304c028855d0ada26c467385dd19be0ffc01386a70e82014c01a80371952338430583ea8d4f044c569805101b632344d88ce70bba337c0138111165a0ce4199879724621a9c66149b18a061c64068811315a60444596810d1826369c02885bd0ad20ce4081810f136210143df869b285e163471288a1114622743b28d5b1b2a09dc62e8735101650f466e8b59096614b443340db81a2044c5698111165a01442ed85df19ce337c01385011c0e1e5c06d8e3500c2330a71ac05106720ccc3534e0782262b4c20280510b7a20d41e040d19b4e014418c831b059a034416480cd05a2323c6618ceb0bb6339c703811315a610140888b2d00a216f42b4805724561d9425784b51142338c3df861f0b1a504a703cc8f1986044c5698111165a0ce419e8e069c63048c2d4818a9c5f1b441ff93109bc7078c20291a89bb3043c0898a93173e369c02881db03c62db42ed8bbc9b33157419592fa9a5f1764a154d23880a34bc7124d2187fe009c4038831078133a60868da71a42019405e8af10c8a303c0318d7680cb369c6908af100a2503c31985bd021a043c6748b591a4619143238b9b170601946bb4d23821a043c5a282fb0a42044c5458af10ad20ce40888cad285613d436488cf11ae237444e86ff0e0219542f486990b1a38945d085ad0b56348c5ad4d2180a2503c3198da70b7a15a419c8113021a043c08880bf01822a0c5768ce916b21aac28f82ef1a422d5c16286cb119e235c46e889d0dfe1c0432a85e90d3216347128b530b5a16ac6918b3a9a430434088810f15da19143238b4d168230ee0328d80977b04340878bbd017630ea56cc10d021e369c2ae832b0e222d642b483390d320d940288113022218842d685ab0046365c690800500162b626cbc10d021e2d8c05d8bd49b2736446c94d95800a0a0402b80d11ab5364e2b483390d32044c5698111165a014431085ad0b563174691c023000a34866918d210de234726c8c56d067a1a346c6c57f0c5d33a62ae832b0cce1c423dfcda70f7e33a2664c3390ad20ccc11b842f270a083a646cda7021a043c9b44c4185de1bfa60dc1b503292fe619e832b039e06525cec1ad03292e368c287690e4d2c1605d8b868f7f04340878b048e6b369c086810f19922fe405e8b8c8e4321ec32146fb8c224eaa362c46101191a9e0d6823c8d0f078c30d468383c610148b7460d896a49fa1eec20f085e097c39a433f8de21992189c20d0e4210b2138c007191908d627a86a709b9088e308942883870cfc2fd416782ce1a9c3518c4082cf306c60940519b4e15a419c8113021a040c08783330aca044402881670386030405f8aed150608d45a9871d03c6101411182710bd20c4c5ac86bf05de1bac3808b5711c2239446e84f5058a234444e88050d9a187425a86330b1a1a6c5aa431384e2043c0b381c30182043405f823516a6043c089810d150624fc4758569067215dc2c085830afe183c3068699167e2d2c5aa80391ac6354c6af8d4b0b1e16449c5872a84e3043408781670386030405f823516a60444576855d065609c438a86710af219cc0478b4f168601dc6ca8d930c2e3632138c2710c66088c087816703860304089810d017e2a0c11a8b53080a078c38e811115da24fc02888eb02060ccc2b28b590d7e0bbc3758e311c6a2d5c30b84f5058a1b3471788d911b615f42bd87431ab637646ff84a909660a0413b87be84e3088c087816703860304089810d017e2a0c11a8b53080a078c38e811115da01442b4833906661594376831316ae1af45ac84f5058a38c471a82ef0c2e09c471784b50af21a5c5aa4271821a04440878aed0ad2040c402880911ba09dc14286ff16862d5432a82708627159419986ed2755088e0b381c30182)) (q (ReplayFast.packedGroup 6 0x32340b3854309fe13ec5ef8bb7034606945ac86bb05420f0402a875d06ca237499943c18222043c57b811315262564475800717524a641d5c3551bd90d960d1810f009e2e7c64682c50e3204345a882ed02222bdc02885bd0ad20ce4081875f0eca234419186cb050a18cc34b87be85430434087804f16a2044c549855d0ada00dc5d983eb009e043c0868b5102262a4c01b8bb3006a2dec6d381a516b2068c0698b9f00a216f42f4860b187a4c6c5de41a5821e04340278b5102262a4c0d28bb3054200d437d8b7a8543013c08781a5176632340b384fb176e04346d384ff17be150c5cf82c50e32034c5a882ed02222bdc0898a93020649e45c7943d0f7e0a1439d83230e821e9402a80f70006001c03a8ba917760db41d541a5821e013c646816709f62edc0868da709fe2f7c2a18b9f058a1c640698b5105da044457b81131526040c01b9279171e50f43df82850e761d0402a80071bea2ea20b3cc8d02ce068e34e855d065604340878da7191a013c5cf86a325f62d620b3c10f009e2e7c162871901a604345a882ed02222bdc6d380510b7a15a419c81030d9e233c46c88db11ba356c13b828504fa2e3c3df8b87287a2d6429686ff0e861954257943b0d2d034e087804f173e04345a882ed02222bdc0898a931b4e01442de8103067a15442a683ff080a0fe45ef8bbd176617742ec8c8d16de034c36788db1ab60a041428b630f7e16b430140d39b4e1574086810f06561a7435180d196b2181c389404f9b4e01442de88eb02260434068836501762a9c4bf8167034a034c18a82a105d61bf43df84b503463234502886f11aa235c46d877f0e820f040558bc10152032c1fc872f009d0f066d380d1017604340898aa706ca059c0d280d3062a01442de82a103462814646886f11b2483c60f88d7113a0bac5f582e91802000c0028bd527aa16342d78e251779068e6d380d106ca02ec0b381a501a6043408782ef16b20bac5f582e91802044c55382c300a216f41ed8bbd080a068c5ee85df184a009c280854f114220dc1e0454f8226043455384050aba0cac34385e925fd068e202802503461f3c3e587651136015c30f8003000a16349ea8bd487b715742b6833d06561a9a0d2c113021a369c06880bb154e014438e8719177a30fc2ec8c25004e33ea0b3c113021a369c06880bb154e01442ae810f0656076c0ea81e317ba2fac5de85db02ce18249214167822604346d380d101762a9c0f18bbd00a2043c0ed8bdd0bba309401385db191a1aec0b38d4081a704346d380d101760b0c1b28103021e0ccc2b280d30a8a152c25484af096a12cc61a8c310f7e307c5df8cfd16b2356c429869d285a191437440d3821a369c06880bb06ca01442de810f01a609dc142827d18021efc5fb943d16b203c46468a050d7650b443788d9119e23740d28525186a19bc56c86f917790696089810d1b4e034405d8aa702061d0c20286ff177a195456c40f18666159432380db8d7e1ba2069c113021a369c06880bb154e0b0c1b280510b7a15a4081810f0ada1cec6ad880106461f3441a889d11b646b43c1920f183e036c3f380d301e220245028501019e13f45ef80ab186217640018355177a0ecc2c68de281e3369c06880bb021a2f5460f8113154e0b0c02885bd0ada0cf42a180f10c362ef42d7862f034a323436781670c0e182465a8c28834b044c0868da701a202ec55382c306ca01442de810f0bb617645ee8c25004a06949208c53078503c60868da701a202ec2ae856d0bd20f6c1f58c2881a7040c06882c31002036c6ad88db0e7622743a08113021a369c05d8aa700a216f42ae810f0656034c0298543004a009c5ee8bdf0bbe17746468bbd0d9e1a1c34e81670bd21c4a06dc113021a369c06880bb154e0b0c02885bd021e0ffc2028bdf177a17745ee802526f903466d3805102260434081810f067a04446098b2d15a60344078854f11921efc38d84b501b6503c6cc8b5905f632ac67388d30b1a31743018ce098bb040c6d3810d1826044c5698111165a23243df871b096a153c068810f00a2036ca078d9916b20bec6558ce70a5a03c42de83f9006e034c0ed8c8f0bb63234281874311b21b42069c73b10121d04069805281b7044459688c90f7e12d438d854f01a2044c569810d1826369c08180db19ce078c2028cab01da03a417b82f3245232a439a8003000a001c62e8cdd0b524f5206dc10d1826369c2ae810f0ada0cf419580db05f60bdc5ac8ca90d4f18243b0862e81b7044459688c90f7e12d42a780f101a2044c5698051020615b419e88d30b1a18bc06d86a7191e009469e49b18a061b4206dc111165a23243df84b50e3603c4068811315a604346098da700a216f4081810f03b607546478ca901b617743048c8d19be2d6428186d107fe14b498848d38e3616f4460868b19d6231c2ed8d5b03b6323a464c54f01e203440898ad302222cb46d380510b7a15a419c8103285e2324680869b0b1a378c67387230b56317401180051a3d23266d3942f0a9e03c4068811315a60444596810d182601442de8103021e503c6cc8b590e2e232467381e31956356c2a584af11b6338c368864519d52326086810f1b4e0144a078d991b262d622a7c0f101a2044c5698111165a04346098da700a216f4081810f063e09dc142827d0e6a1efc661943d16b2) (q (ReplayFast.packedGroup 6 0x77c18bc0eb0aa61d9c02a40db8226043c54585bd020615341ff8b970bba17645b78cad1ab6236c36740659b4e01240288113021a043c54f8b4500ca2d6406d82a107fe10146058c150bba17645ee86bb004a3502032c10d00ca2f2c0898a9f009e01246d380510aba0cac18b83ff080a33946058c150e26176435e431795e204340898a9f000a077c0878b4509ee0a1425a871b0b7a1574081832b1782228c2a9851d181a0c5460a80d30c0e1d8218ac5911c4901960868113153e369c028810f0ada0cf40328dfb03b607545ee8be30bba302c1ff80db0b4618243174065809204340878b4509ee044c54f804f1b4e2bc414284b50e3601442de810300ca2d6428f827f1812069415080db07fe10141fc8c0b182a30342ee85d927422f746568be3059a1b3c17c92e681b7369c024810d021e2d64150851f168a13dc0278af1096a1c6c02885bd02060ccc2b2874311b221bc06d8cac85430ccc2b2869d0dd250aa0d2c10d02262a7c081858d0b5e069213fc0070806068e5e0855280cb0124086810f168a13dc0898a9f009e369c5788285096a1c6c02885bd020601940d1858d0b4606966918c14834704340878b4502262a7c2b481030ada0cf40d18c150c5e034c2f48ce50c123034402855317c620ec3b38785178200e41f18cff00060d841d88c08834716f42ae833902060cf419584050d06154c2f48bc10e2a000c2c3818880cb04346d3804915e2013c02885bd0aba0cac2a384d30a3a146c6068c1100ca034c60a81a311661c520d1c10d021e2d140898a9f050a12d42b4856d0bd2306434388a11146483c5e094191811034e2b6833d0c0e18ba032c10d0a8e16f42c680650c3e168c60a4065821a043c5a28113153e2bc414288a1241e16a4604404f8092369c02885bd0ad20ce4089810d0206043c088804f017a13dc05f8a9f15fe305c06981a310161a6c3918c090b1a019460a8dfb09661c7471288a1241e1d0c13b851f04fe1cd20d1c0d30092369c02780bd021a02fc60b84f700a216f4087856d067a18cca078d9919d22d64656851f28560b4436888cf11ba068c18b8dfb0e0216b42f4862e834718cc0278da7009202fc05e810d182e33a465682d109ee01442de86d111ae227446788dd021e503c6cc8b592856147c0698113153e15a419c81a3062a1bfc32a86990b1a16b4032861f1829068e319804f1b4e012405f80bd021a305c6748cad05a213dc02885bd0da2236c46c810f281e36645ac871701a6040c6ad81a305ea1cd20d1c10d02222bfc0898a9f0ad20ce49078c090b6219b434c40d38092369c02780bd021a02fc60b811115fe044c54f84f700a216f40878bcb000a034c319940f1b3233a45ac8cad28560b4436888d50efe225c607864917e601846c040d39b4e012402780bf021a02f460b856906721c12032c405080630542d58c08809f01246d380d300ca013c19c856902cf15e434d40f1825e0434087833d065606ec0e78b3e81df1aac62040d3821a043c5d180c116a9013e02485690672019434b40499b4e15a419c8113021e013c5cf8a9301a6077c0f18b63177a01243df87230b5a364434c4049809e034c0878113152601240ef8b6303aa2dec18e810d16a2044457b8339065612d407780a900e201cc03a8b8f177604e433b826e81df013c0698dd9191a043c0898a9303b62db40288da7173e078c5de85dd175e13fc18d85bd0efa23440d186ce81d7039c077804ba43a02a2024c10f02262a4c02580491a49034e086810f009e2d440888af702262a4c5cf8da706720cf40b380eb01ce00d401b8b7b1766088c0d2831905820afc5b68b8701e21efc25a80d30152000c002800716c638c45d440d380a2043c027816701d604345a88113152600d45bd80371766088c5cf81a5057e2e1c07887bf1b4e0b045b685db177a2d641b280ef01a60bb42de877b0f02237444e83c10c3e16446cb41a5821a043c6d3804f02ce03ac5a88113152600d45bd80371766088c5ac871706ca03bc0738b9f05da044457b85690672040c15083db0f7e06943ff922d11ba1dfc37f80a90caa12bc34b8645176d0f6e25a8285245d0a861b2810f009e04345a88113152603ac01a8b7b1b4e03bc0b38b9f05da044457b855d02060cf4002800716c62ea415087bf0e360a143ff88dd078247bc5ac43c1821e0cf419586ff0e0219642f48b8f0272073a1b2c10f009e04346d38b9f12b223ac1b240eb821e013c5cf8da7021a256447580eb06cb1a746cc8b590d521ce2075c111021e013c57b8113152603ac0028b63000e2ea40018569067215b419e85a924150a86088810f009e2bdc02885691016503c3238645170e30ec5db40eb82ce034c087804f173e04345a882ed02262a4c02885690672040c02a876501d60a843df8697034a494ca078b871a060afc19142a1821e044c0278a9301a604345a8811115ee15a42ae8339065648a4038807300ea2e3c5dd826b04de0f7424e40eb821e044c0278a9301a601543ae88dd0eca2e7c0868b5105da044457b8da70caa0a843df922900e601d40758b8f17761bfc33a8b588543059c087804f173e04345a882ed020606941508323057e2e1c33380f08543043c6d3810d0e2e199c5ac41a58222043c0278af704ee09f45c78b87287a03c20b3c0d3021e013c5cf8da7021a2d4417681131526) (ReplayFast.packedGroup 6 0x12402680bf021a044408780c115da0a1425a811315061c6c02885bd02060b143678d5b11b2078c0ed874316a62f741ff85dd169101960278da70092013405f810d0222043c0608aed050a12d40898a830e3601442de81030d56147c177806516ae13d416286cf11b2236c3a18d5b07fe10140ed8b4916a617745ee4065809a0bbc024851f0d56013c6d380bf021a044408780c115da0a140898a830e3601442de8569020615b403284f309e22d245a685d90bbe2d4c5ee81e30582378c6ad858d0b1e23a45a387010dfe0d542f7865707522d2c1b68b4e80cb01446d38049009a02fc06080d105de147c355804f021a04440878aed096a1c6c0818065168e201446e885b0e021bfc32a8657169e034c20d84d681a70434087893f11d615a42ae849906da2d2c2fa873881a3043c089810d15060ffc2028b490bb22d4a032c04d05de012428f86ab0dde013c6d380bf021a044408780c115da0a1425a811315061c6c2b4855d0672040c199832b000e100c402855311ba1e1437f80a90caa196432b807116862d3c24e826b0d7e0c4a026c04f0e3601246d380510b7a044c0868103021e2bc425a828500ca18cca07804d017a13dc54f8d9916b2147c0688007080609fc06d87430636076c46c86d117ba176c65640d1809204340878da700a20194a07804d017a36645ac851f02262a7c27b804f15e212d438d85bd020634840248da7009a02f40868c09021e0144032940f1b322d6428f84f70c66013c5788285096a1c6c2de85690ada0cf460580d101a60d2c06d85d9195a23042c683a90b0218ba06dc10d02262a7c0818c151bf610140d140d3821a369c0328049009a02f427b8633009e2bc414284b501a6303c1aa8de881a7018c0558445109a1df2068c10d181630244ba8113153e12d438d88eb0ad215b4001800517961cdc94c81a501a60ecc45e8355109a303c0318444809b0144032940f1b4e012457888eb0226043c545894b01a2001c5ca804d09e613c42688b9725320eac5cd404d8092369c086810f168a23ac0898a8b15e203444a58737000e00140288065281e36645ac82fb0a4218cc0278285096a1c6c2de8103009a034c46288c70e86356c1ff8405172e2e842ee85d916dd034e4428285096a1c6c47581030d16166c9858682809b043c0898a8b1b4e012457880d1000e2e540028b5b021a2d140288065281e36645ac82fb0a42013c25a871b0b7a040c0f181db03aa01345d08b6916e620143a185af0bb61fa446c8cad10c603a2068c10d021e369c0288065281e36645ac8049168a14840898a8b0c66013c5788285096a1c6c2de810301a2034c5d080db0636076c5b485dd0bb62e5c7178cac81b7043c0818af102262a2c0868b450a42034c5d082fb062e0ffc06d8d2f172d034e0f18405062d03466d3805100ca503c02484d11c4101960278da700922bc414284b50e3601440898103021e019429080bd151603445d081e3080a03ac5b480d3062e13d42798cad0bbe2e5a069c10f0092369c03280bd01d62da40898a8b01a22e842028521009e2bc425a871b00a216f42b481030ada000c0038b9501a632b42ef8b9709e6348c433858d106a0ecc1a583bc81a701246d38065017a043c5788113151600145ad800301d62da40688ba1080a078c290804f050a12d438d80510b7a0ce4081833d09ea348c2a980d30b1a356c0c582cb02462e0a075c113021e01246d38065017a2a2c57880eb09e613c45cd8223000a0a845ad422380a2369c02480eb00ca02f408784f3172e13c45cd8113151603445d0840503c6252c0278af1050a12d42de88eb021a0c640738035006e02a45b98b990f02088c44e8b590c3617ac39c42a1821e2e5c0898a8b000e0a842d48b948633044c0878a8b080a078c2b4856500aa1d944508e250b1e117c1aa8b948543044c0878a8b0ad215b40018007238a2e52075c113021e01246d38065017a2a2c0688ba1080a078c4a58521009e2bc414284b50e3601442de88eb02060c643418d23100a154c3a18b5b0b1a1fa43b380d306460b1c07580e916e617b439c40eb81d60152074c10f0092369c05e894b009e2bc414288eb06720cf4001818927aa1cdc09787350fc201cc100824e81a7013c6d3804915e212d4089810f00ca02f454580d11742101438d85210206154c3b380510b7a348c2c6828506322d6c0f180ed05ee0bcc02a8b730e6a000c9ea40d18226043c0248da700ca02f45458521009e2bc414284b50e3601442de855d021a040c195836501a22d6c069855310ce1d0c3b3883511b20f045b481db05422e5c2ec80e9195a2dbc34e86a110122d6417b87130c122dca1e0c365021e16f419c83330bb632b443191f917050a86089810f151615a42b681db0052015c1e18003000e0d2c5ca85af076503a61b285bd021e17742ec8b6f0d9e32b2069c0491b4e019405e810f01a22d6c0898a8b009e2bc4142871b00a204341ff83f908062e5c5cc8b950bba16bc5b480d303b62d6417d82a101b503460288da7009202f41b28113021e2a2c290804f15e20a1425a871b0aba0434081832b06320ffc1fc8b971732176465680e90d3a1a8406840e9817a043c0898a8b02062bc4290836506320ffc5cb85d9195a17745b7800503be16f406d86cf01d223543bf80a886cb043c27a84f3195a17645cb4319800a))))) (q (q (q (ReplayFast.packedGroup 6 0x16042c4908a8ff31fe415540c981ce03248cd4cdd8cf6480a664c7770101330e45a833e998311c48e94cbf81ce32d6378898c9607085c5814caba6c204d23dbc1190f6e32aa657c6b7195b0c0c38a4cab848e1a9c96181349953194c646c64d05264e0a62ec1170e71314e12391629893085c81d47db8fb621ec92e4c4188720c6c8ea8814982f04540a48c16987f14fc1f5434f868a0eec0ce834e987b091c9244c3b85a608da101c247040530d610b86a6986316d46574c2988824612612c09700d9307ea02928e9833056c5cc4c17a2ae4c4a1c2c385087a0d421f7c5b907dd1d560ce83bb01961d541a94bd5868a2f5260ac345232503263c680c8982711c41258c11a4ea2fba607c2471c2930361c1809702a60042605c43b084130260fb81f5003d2d6e08c8b5a87c3201441d83e090670e4c4138832980316d48454bff8b6a44a25fbc5b521bd2fd64bf91b909ae1afa5f9c107021201a25f8c04d244e02a25f5c34722b22cea505c3bb141646125f1c5b71f112556065844112a92e8e0738ba28eab1d540194bdf877606740194b8d822a08745c64bd58776464a5e5c19d1c391cce08c83470e65206659d881914612f068c282010ed21f6a5dfc01b22b60082451c3bb0d051f1e1098e9082cb05943e388a2977b0eec9534bbb886e4ea222ec45d230621da3c7c78f0fc12ede3f08200976711cc1259392975f085c9a54ba9a60e2e625d2c3471a752e8e239808097431ef48a44b9f8c2e054c992859a973716d439c4b83868e2e0a5ccc213023d2e5e0a38b95a60e047a5c7c889053613346d58642970f0d1c39b4b8396e60cd25bdc149023d21de0a4887696e70d1c000488182824b9243bc24702691756108811e869f15d443b8873102622048bb85d5069d2dbe125921696a3087421d8b5096db4fd40364b69842e01b25adc001280621242104b5782b645825aad1f7264d2d4603693f5264d2d3e1be895a96931ecc9934b4786fa2b8218cc319003d282e5058352968b02c400d45d5a67217525a1c38302b64eba59fc46f06d51ca6394831a8e671ccc5184b3b88de0da2058c0b1016a131c00f4b2d8a624bd258fc4b708bd1eb60a0811e8d53041435445d78242175c44087ac963b08ec582c305041d2bfe11c823d05720a1c107480d86f60d144064afda2da107a57bd21517dd2bc65788af7168202fc5fb4af781822c12578cb83198602f45f94ad98d660b5c3744ad388e63bca553c8ad24b92a7e2aa855708bd2a2e2b0856708bd281640a8350937733045f88075163925fe29a80fa91b323645fa8073163d25d614580b491b301e403b8afc919b10ac466842e91a716d478a48c191823b641098f0a919b141422f48cba6761eba464c5090dc9231e44486409183085410e8ed291670ba46df486f852e1a6a431c25f0415214e1a281150e71213614d820c908b0df41a8480b88da1a1a401c4c10d251b461268135257e2fba365c6d10d963c8a368c4370da11f9e10a92ce8f7f1d34443478386f60d4490292b68def1bdc1a8478186a21df690283688ebb0ae4106473586f60eaa22ec2152695116e22e855f08b51cc639883508e470ab411d47058a9a0cd237ecf1d0b6e3c5237dc14906f647f237cc2a309aa3122368c4411dad1b3e42493c88d9710dc21c8ed88c1b042430646a98e2e4d6a353c11926791a862da93468d0f0d2492c465f8b72197a341c345253119d638e8d228cdf0464422460b822a45d2301c10b100517b6261936e83fb04240fe45df87ea50522edc119000116c60b689ba8b5b045439b45a9809248fa2a8c71b1195153e203831280a3075c02840f18bd203c22a6c3472821151e1f99220830f0d1c5ff404d896a01320c2c187066e06121d0c3a127f113fe145937a89e314bc9c044ed8a0621ba027c303009d13ae260941289af0c3c9e844d1868e4f3a1eec29926d90f6e14c937287870c0c9dd43c18a2e45ea1d9d38b0b390eae21b8365a56e11b49284323835a04b218dc38706a10c6614a80b4862f103402e4315841e0b4c11e431388120d6a150c3d90376233213fc30503ce073a111c4ed0aaa13aa0d2c43b10f1068e239836881d7098c10540e98962163c34440db8a121ba2069c291046d0346084827d100101960eb861c80a317cc30e404f8d6a14cc389404d850a1a22024c10d021e369c0328b590092013406080bf00a2013c28e8b4b0a362e945a740518d3a3662027cda70092013405f80c1021a043c027806516b20ba45a182eb267e2cfa027c10d021e369c0328b59009e012402680bf022203045768285096a044c541871b00a216f42b4855d020615b419580d31146036c5ee82c103b603442a684f509e613c45ab8b49169a17645a98de30c3616342c785e9168e1c541aa85850751034646d85bd021a040c08785530d9e03445ab40db821e044c0868a830206036c2a983ff080a2d242ee8b5281b7043408780e881a7013c6d38049009a02fc0868111021e0304576828502262a0c38d80510206036c5ee80d301d313d42798b570bbe2d22069cda7021e0434024804d0182040c027871b017e044c541811115da0a1406d8bdd00ca2d6425a80510b7a157419c833d0656034c5ab80d110ce22742ed8b5303c61a0c6918315101217a42c68b3b057e1c545a081230b0e060a06dc2c103b6356a069c04f1b4e) (ReplayFast.packedGroup 6 0x296438b8a0311ee23ac08c87d50fa61f443f687f50a2a186c18380f901fe08ec04182630aae0af449787ff054e0a1413e8a6314a6494c4f3461b841e23da28ac8f70232045c193827301f201c412a882a878302dc02988f711d6046408b82ad056646e411d80ff00e209cc12a853f13ee28bc12780390fde1f5c0de40b785f20bdc52c93c312f902c605889d1022e02dc0df42c380a64882058c053016227420b1c8f711d60ae435f81950d7a083410782e1050e0c2411d40b793a2014c47b87d111320c5c02e915b145e0fc42b384130832283450c8a510be6014430d8de10b1a163c2e585cf1342294c52b89b9052e1a6c3238191041902c605b922114a1021e05d82c30549014e47b81170652074419880b113a2014c48381f703de07cc4d08163078225f407c922b27860f8c29f8a590c260be46ea80868783274408b810505ee021e04381be83430f044ab416380a6241c0fb8a510162274405bc5e90be217cc52c8a2f081a14f41f5408794a21c744dc81150fa61f443e5808712ae0b343ff819f034209ec141802b0b7a17344f38a531432295c3238724810f26e408a80e10a2a145c52b8a1b059e0682029c0b113a20cc40e88117010e26840f681f513722944029897d006a0bdc0de87d90eca452c012802912ae21b450c40878652021c07c8337010e02dc05889d103a2045408b897d006a0bdc0de87d90faa1d943e187cf1dca01540b1815f080616341418587141a467c52940b7800a02dc49747cf828248623e4c27b0ffd021e0a080b113a20cc40e888f7022a045c1f187c91dca069c4dc805312fa353404347c98162274401a805312f90f8e12f813e810f239404340538162274419488f7279a4f0c07f8a590a3214fc29d83e3145e290c0298956810f01c40858117006a0bdc0de82810fb21f4449787a50ffe03dc13a852713ee021c52140b1865223dc0e381eb03d2079c0f28a5113721c743e780ff12fa1f2452c87150e260ae450182ed0582083c13180b08f930ca43e781e503d2241c0f389a103d6294438e80ff12fa26e447b82fb0326280c16080b100e21f241064eeba04a409c37890208f930cc40e887c90c0703744ab40b1920e2684301892f066e02c205bc003001202dc50647c98a5a0bec08588f7022a00940cf87c90f961e7440080f304ea02ec4fb82051405239616782cd14ae1f064e58956850323dc08a8119022e0014140860302be0b1c16087c113ce280c3f482051057093c4fb47cf83d2241c0f58a51080a079c0f285570aaa26e44d083370662074408a80e112ae0094166819f0f9e1d9402b8003000a02e449743e38aaa0cc4070405387f2074408a811700720be42fc81bf0fb21f5c3b2882b11ca014c1f18703004a11b44dc81a71dd548ae19480fea453155c08b85410b0614ec52c8a43211e195432b865d14a627dc2bb92fca44f368447952218832017290ec2b305721c4290cc1a70251359e6b3820ca42f1d1c0a393eb002148568a387dd22a6068a907c30503d608ea905c4c50d25481e329864d098a0a4c34c480d822a2032902c621240717942f082e10a1e1ba21b3c38306cd055e0ab811ea3fb141425b852f068547e61ae835f1b0610b28f7c5310685478e0488093098614fc1a14a3786ba0d6c25b8a36a3ab13540644d05822e3412615c1bb1855473e072803ea3070df40a38c9a9883045c6204ba5822e2e9213fc13d04fd19d60858674a2f70d1ca11460383be180a2d8c3370b613c26784835e8e67045c8ea405187ee014203dc07b0e660dec8c1473380f645ec8e7873283ff04b40ff8128a3a706d45ce5179838e08ea03dd17900f5473e21c8f7ea2f316248bc51cb88723b528bcc58502320d148bc872b1a5e45348478c0f238b160489551798b0a0d146978f1a80f745e42c3807aa3531b4c35b407b868a3c3c073917b02321cac8a6877521ea41ec123938918a6080c03d92a5028206d414d80951cd63ce40ca4c538232314a8cac1492611460e08c8beaa2f715f41a2917b0cde1ccc76bc4391ea119be123846f0232466c3378ed7040545ee2bd857922f30d1469790fc987b046461e517582f604aa8b7c5b521ed2cce8a391790fc2065c4098b32a2db10e421b8f84a2c71b4c2f351598da64e728abc1ad20771b4c2f14f0b9e163e0a7e9c81d104245ac791c73d25812bf62368afc9e1716d47c04ed991624a423d6c2110f593b5e3bb80c101013b4e90a866295fb2bf420f8843109245343f181fb259d3a462fa86649c6b0dec0a48c9a83f708440fd8caa9c6315fc8034afd88da2bf48c04e2f87763aaa703c46d083d37ee108806e9bdb0d140004de38d1a19326ecc54d140936ae26a90fe9b33412c2dc90449b2f045c08a8fd28bab45dc2ea46bb8daa1aea6cac1f300bd364e29c870c9b23465420f4d418d8219f431e4d3d8da6503c35c939d0652469a69dc44124b907fe108814103fd0c3e187871496672ccc2f34d2f88e2092c08c919b0cde1ddc8b5808101824b62657c6d3195e503a691d14d1c29348636986529a3f092470a4d05a2ae3852681c09700fd340615193c922da460267fc4e5009133f689385b92241080e08c820299f733a47c44ceb8b724032674c5b91f05339e42a847899cb08dc1914ce39f9e16e47e44b6d96da047a670c5b52259232e4658b989993039c664919a99bf)) (q (ReplayFast.packedGroup 6 0x23dc15c82b3055a0a6c475823b0442186c0e381c50502365a30dc115022e04fc30181f711e63b92301c115022e184c4e99020844314d40f381f303ea08821e0c8f705660ab447581170782089411d81a70162067e09481e703e607d44798613033d0f0647b82b3055a23ac08b820b0322049c144823b03ce07cc0fa88f30c26274c0b48efa859f04544bd8a2b149a27342fc803b1ddd0a0608a81171dca408447b81b5039e07ac0f482cf1f460b2c1e08a3b0502145e13180928783045408b902107b200dc80d89150b0a0a02165c98d059625e2167c0e723322634165c5ef13010a9610794270419068608a8117203904660d082cb022a045c08c901c8273045453689fd126e299c0398138823323dc0d081c9038a23ac08c82518476094c10741398cb23eb208cc8f7041e0cbc0d081cb0392014c47b88eb04be098409c91a70a2e038c47b82dd04560b6c15e81a104a20b2c08a82af0c06186c76881190782258208cc11502320b3c4b289a91386282405d81d905da3f7415286c30fed0b3e08a86a312920b3c0658e930196039c73e461b9ae225ca301c1152095145e10688f68a2b045428a85170d863bc47d58cbf20b1145e08a8fa720a63bb465a45159fb21b0c7ee43c194da281c05d82cf9fbe1bc47ed42cb91ee077447b82cb041d0b36166906f20ea10ec7a642cd859a4b247a942cd888210e484b42cb91ee089411488eb060a08ec07182c583ce04a2161c2550522022a140c115022e3baa128c1a100a614d4979421f8de2276c9d8898c8343014c0d088f711d6083c10f8d1304a20654106828705b208ec0f781f103520a0408a81170b064072140c22111ee083414093c707d2139497f86b925a6192c1b9842a850323dc08a811711e63bbc77289d304c21c52110c1150441094647b821f1a26083c0d088eb022a0834143819505b208ec0f781f104a2088629885330c260882128c22309d24e9c127856126f2184c1b983e6849f04542748713278e088647989d31ddd087e47b820f060e0c940d088f7022a045c708820f04b2096c7728d971d323e8c07382511279068647b820f043e0c1c0d0421f91ee0834112822911d608ec0edc1a70329068647b820f173a065419488f7022e0c2412c81a103b613a42ac853100ba23cc0de8efb258a274a0edc20d045a4b4a0d0c5550ac206848cb81bd9c6e184a0d0c1170ac24f1c02e92c511e6067e4e98efa81a30c1c10740b7a0f21b0c83940b182d24862043c2bf0f91014e47b8087016e076c05b861b010e02c402988f711d60acc0c6823b044a04940b58295125e014c47588f7056608ec04380b1031a0894092817713ce26e408b8059120e03744ab802500c23a2205bc0870162014c47b88eb060a087c11d8225051202dc0de8a02816f014c058830511d623dc043821f04760a34529871b04aa067c4be8225051624bc4f380b702320afc17680d103421fd4152421f845207760c9820c83b70ab41148206834325f408280b1060a021c05b805311ee23ac11d8273044a0a3414489e714a6058452b81a1037b063409341a192fa280c05d87c0833f0c1407c4161822a0464165863704422002043c08702bf04547744087834202c402988f711d604540de81cb02be094c130823b055a280c04382dd0d7a1c3c52c8a632095021e47b8053034223ac0de815f04a608ec05881391342098412f81cb016e279c13d80f911ee0ab450182bd022a04644be810505da058440087f5010e0a9c4ab869d05c61c3c5318a5882c336740738d8682bf06f40d080b70162014c47b88eb022a04644fb81db12fa0414179861b055a063411d89b904e6093c3f787eb0fd21f143e687e502be279c16387ff033e087c6ce80cb0c05057e13982f3022a045c1488293051e24bc52989a100e61c6c0af81610502000c2c88907075e29420edc8f7041e23dc0d089f70162072c02988eb022a0ab48dc8e8125e64f0c11d857d1486156429f8a59012218bc517865d0532294433c85ef20a906f60d080b100a623ac0e785e9037a25f40ee89f703b608ec74092f32786290c29f8a59145e0bd432e85150e061fc447441db822a045c0ed89571b2e3a64128c0cb1e7d07760d080b100a6073c05888f701f24bcc131922883b723dc16d9420837b068402988f711d6045408b8d9701ce03b47d181bd04aa08ec1568a030176255c16d820c837b23dc08a81171b6e36cc0d080b70162014c47589f70c360ab415c818d047626e4139824f0fd21ffc16382cf059a279c52b8957044e145c37441a1816223dc1598b04816f02dc48381db1372063c05840b781620b0c52881dd031e26e2058c9d10162075c0ea8a510586241a058c9d1016e014c47b88eb022a045c0588907078225f401a81bd0faa1f0c3f681a1055a0acc11d8273049e27dc144828b134224bc002815e849f09cc47b8119022e093c128807900e61954521892f0532294c32c8a590a7248720d0c9d1022e02dc0588907078225f401a81bd0fa61fd43e8810b00a623ac08c8a03010e255c16f89cb14ae1c6416287ff04e6068411d42df85be06520d0c61b1406274405b80b1120e0f044be803511ee014c0b18115022e0c2412c8a591dca3b7c77f8b9d0176068453143c193a202dc05889070216014c1e081172786296432381bf0bd217c42fc8a51145e102c61f4647a786) (q (ReplayFast.packedGroup 6 0x4d3a0dec3490e6d0686369940f0d7214cc28284e4833f22c48a6915308da09240c6d269256d058e105820d025604b412a825b1a11058646c89ba82bf1414299834282734ffc21040f9839a45e205bcff921b21354872405380a603e40d04053816e014c26688f705721afc0af813911d6083c184823b034e0b140ca415f81f202dc47b82b90342089410640f9827223dc05b82b911d603e40e481c504a104e647b80b700a6133415c86bd022b0b74a1040f991ee014c26680b705721afc8f584d7022a058c0ca80b103de160c2c483e911e63ba205bc8f703ba045402980b7037a083c15982ad099a10b4105932f01f2058447585830afa161c2c490450e1e13ac1f4815f038a063411d939d049e0a44113862b033e0b2c28a813882bf02dc47b811502c216242c1904502be0fa40ee820f0566161c38780f9244e274a0eec115016e3f5c47b811500a602dc0de84cd085e4de40b0826104be03e410f8fa51dd2039c4c681dd0b06411210fc115016e412a0eec6f1209106f67eb904b09aa40fa07cc16111ee06f412c825f01f106f647b8161037a14ec0ee81c9038a03e404888f711d6218c10782910e45077647b8161037a15642c18d0d022a02dc82293c313a6087c07c83e303ea077210fc32903bb15f431741bd81fe0b0c12c825f01f9067e08a905b1fc23ebc77a80e712de261432c898c82c3068405bc0b711ee089409582890415045e844906d07763a9a05bc8f711d602dc0b082ad056608ec05881170dd61ba41168322822f014c26681170a1e067a0b0c8f7281602dc10f8053099a045c37386e9035a143c0b0819f885a046205bc2df016e067c0de88f7041e02c412c91dd035607720dec053022e04640cf82df016e156402984cd11ee10bc10785370a720b941948305173a065428881bd2589144608b89d30c26422a0cfc2df016e014c47b88eb022e0ab4159823b0162046447b8053099a0acc47582ad047602c40d38117085e14dc29c853b033d0b962178489090e09ba16fc8f711d608b410f82ad056608ec0d3812c843f23dc091c22d041902de47580b7034e06ac11d818f11ee0acc0d681a700a6133408b820d0246087c08c842f085a083c25b825b0cee4de424f858106e615ec845862b13a5087e12c813e816f23dc05b82ad03bb08a417281dd05bd02de47b88eb02c202dc2f1821f03d6483c11d82c38566083a10fc8f711d60654159823b038f07d4094416191ee23ac058823b056607240ca40b780a6133447b88eb022e02dc08c842f085a071c25b834302c2101c20980e102524f3428b88f30326079c58e4161838e038408b81612121071e02984cd022e046421692d70a22112c0b08eaf21423fcc7ae90790776032c4a64161822e422475386c30c8d0466842909109aa3fa205bc1172119014e47b88eb022e014c08c82ad05660ae40e3821f0586384431b80b70e4a058411d81a70eca3b843e08eab213e41d41dd8a1b03ee180a3e0c765043e23dc08c81c70572014c97a93fa8ecb23dc08c81c705720b3c0294161843e23dc08c82b9055a014c1128161120606b4782820a82c323dc10f805302320ae40e387250c6e02dc1568e1105863b840c981608e4b0b0c97a835e82c323dc1128273022e0f0410583c305120a3412a938d02c2193c84f8e2f20e90586511894d13c2271c5138997143e25dc38c810705f6074c0b04637843e23dc08c82b3055a23ac058823b0c370894129820a816f23dc08c82b9055a014c31980db1c22071c16186370c3602dc32386c311ee046415c81172121191e4b08a23005626fa05bc6370c36087c02988f702320ae40e382c3055a18cc06d8ee11c220acc47581a70476089497a835f041602dc14689ef147e18e453340b7822e1b0c05b83bb129a3fcc0658f5c8c6f045c753461b843e014c47b81190572071c16182ad0c66036c77081170c364bd48f4461b91ee046415680531c22045c10f82b9038e0b0c31980db1dc23fb497a89551ead180e4d989011299145e08b8eff1dfa3be452f8e7e8783089412b820a859f142427442c38a0e13a210fc21f03410a062478516843f071c47b8119056603fc10f811900a6160c027421f8232064c10f424f84a60b0c105421f8b06093c2c4821e849f071c47b811905720acc156805311d6097c04583e3052a093a10fc281043e071c2c3849e849f08ec0fa81f3049d0a060e388f702320ae402982218abe13a210fc1c711ee046415c829b022a17fc2c3822107a60fac205840d0b120b3c140821f1de63eb47ef919901ce26342f88980859f04544bd8a4d139a291448285f1006a3bba10fc11505020b3c76d821f1f5d0b3e08a84731faa40f465f8ee6844323dc2c385ff022a162416741c791ee046415982ad00a623ac08a85310a6614d429783c10442082c0e385890b0617fc2c3825304760714167c2cf0502274c6d088f31dce2b4c76d42819f5241542399038838f046402985310a6614d429783c10ab223dc15c82b3055a0a6c4758d970c06186c11d81c70501186e08c80530a6214cc29a83c111ee365c110820b047e0a6c08a811704aa095c1468fa3204a3b943c480e7131a195c4c24603822a045c3018ee51b1223ca110c8f700a6046410285310a6614d41e08115022e0884147861b027e407230dc1930231088608c80530a6214cc29a852f0782) (ReplayFast.packedGroup 6 0x379c105834d1bf50bd651d80f1868e28bc0868111140604d204ec3a92682043408880f119da0234230809d1aba351c6a587331092108c9f284cd1aca0b1e15c8048813b043408883a901e2022c11f808d08c2270c6769341013a367c6d68db11ad21ccc21188491172133420f8663009210c421d867b040a19446d7409d8752044408680f1011a1184676809d1af2108c26684d500920ae46c0409d81e234e417a810d02220ea4045808d138633b42ae8113021e159402180cb11e22a0c5388a8d0e4e027404f836d0e8e1d3c547800f005a00bc1f981d909ca0124549921d040a13cc54c89fd058e1aa2078c6c51a6e35cc3628da301960ea49a082f500061b144dd857701e10bd636283a92682044c086811105ea371c68b808b047e006c4be814100a5297e26a842294b32474698497b8872464217ac111021a0234676855d022615b42b284e512f601240c98d19286248d41b683c91aae0bd469c4a579afa15dc6bd4a53828e047a528c347145e04ca1d4c3a91bb929360788a459b4628ee6b980cb1a6d20ae51d882b1ba5290e40e88b517dd287e6e38a1f1a212636089810d131a2ab401a8bce947f1b4c3274a3b828e054c6e04a2f8e6e1ef2515c1bd0f7928265b580271575108e1a4842285eb044c086810f05ea2a8c5048c75004a2dd2504c0350072308a4f7c737174127368a988748847281421147eda31a1e2c47943ed842646121d4c9ef0ada15a44e683ed19da28241d494310fda1b12513c737248d288e2ae856509d128260fc8339021a0cac088857d0af22822465c21311952826134808a922b0d1c48a49cd939a0ddc362c347021a044400088210d8a0da24e6c3ed03f20ce4089810d06560444046808b003a11842478269139a0d1c000882106d215f450449cd87da07e419c810d0222022c195808d091e09a46768113022200744e6835c93ef27dc91e49cd884a01240c9857d1399287e1c18dd294370ce4199856d0aca0d6c1ae844f19ca0f3250cc03d236a04ca506c14722c1282668383831abd15ae19c833d0312346c6888d1d037631342b58cb687db27bc1b08a09021a04440458677011903c66e38dfd0aba044c087856d067a0cac6a983ed039e06ec0788a87006e2dda504c5690aba04340888499011927be4f78df0940f0d242108a0580022122501c23f011527f6089810f0086032c54449ef8b1227ba4fbc7370fc127be0fc8cd493cf000450249c3821a04444e142f58226043417a89e713de00ac54e803b156127be089810d021e2a1c01d8a8293cf04340878029006e009c59e42f593ce009c17a49e78226043c55c802b151d273668c89cd1be127866ee8d77042e384a4edc46f08e638a24dcc55d0ada0f9c08689a914fa332c0398c268fdb26e43f68de693a711cc2b149cd939a38124e8cd2906d234641c1857d1c0927362b4855d0ada0d841c183e707621d624e5cb29164a195c59549c7848e09346f249c384c6022a4dfc67d264526ee2b483390226043c2b6833d022206241d88d17151a2bcc0028b5c93731fb46f583831a2926ce5f788b511d126a66f889a187b238324cbc32b05490cb603b807915f50bd6086810f16ee00d45a542c995c2000441040a386720cac137855d0bd21c542b683eb022604340878111065a327c65b8b1715922ddc5f38cbb19460184164871d03c60bd4051432d86720cac1378113021a0cb470c93e3194d26360898111162e2b240028c4c930b04345808bfc93030d24700497d868e37c24bdc55d0aca064467f48e586720ccc19e832b1a92366c6c28d6d1a5a039c06588e492f30d14220893692ef16e439c405380a64c120dec05303790d9e02983669017014c40548a380a6228a4b9c0531bd91c16029870492df014c9af496580a633224b0c0531735255e0298bd4869f014c1a7495580a62e0a4a6c05322bd25260298b72927b014c5f5493780a6464a497c053170d1ca60298728922b014c8d7490780a645520d2c05303491ce6029873890f3014c43c46a180a61a82482c05315991a1e029868687df014c1f7465f80a6197a357c0530d5d2406029930a91ef014c927472b80a61caa393c0530e4d23ce029916691d7014c8cd433580a60cd2474c05322fd21ce02988728aeb014c2ba487580a621d2000c05300011cbe029872e8ac7014c2b148e580a6468246cc3d906d5032602980c891330df4341482b82b6054c6da47f780a647b23fac05323a91d66089810d0eb11fc62c282a48d07014c341473780a61cda3f7c05318291fb69f48d1b06fa37e23accbe50eb22b1401d8aa08eb3044c08687588fd7133414d80488fd307b40c447e587360e640c447d9852a453a3eac4c301651f4e28684588fa310ec60847cfa7721a623e6c3830b3a4e7c1b447cb845a19420f7c17303de008a3e4c37b0f01034618080d08f8b1c9405a47c38256342409647c18a6610ba373c6e70dda137c287842c8ecb0a441054725897a130c21540a3820a01cc13b93f101451c8e25b850f06851c3e183809101f51bae16e86e88c8f14a438b81e30bde473231bc20525dd180e1ad84568a2f13cc403885d09b914562f7861d26021c02288c4110791135e106826685cb107426d42df834e0b6e0b981288597139435f42c5845a359a0f7c1ef0251038616d80e084a31134216421f8516488a0eec1530706)))) (q (q (ReplayFast.packedGroup 6 0x28c04e87eb0226040c22780f10ad2157424f8339021a0ccc1958111047a1d7413589e102c1044e0818431014637c407882fb13b6028c4be88eb2312107c700410f814637c2081c2fb01e215a404e855d0146127c0a58427009225f419c8113021a0cac15c826b021e276c2b1810315a226144e385831b95052e05180f10ad202742ae849f0aca4782087c0a31b4629143628d52814715ec087804902221fac089923506720cf4051920922f9040e07882fb1a9e358c6a38d5d069234ba051c32b0666060404e80f1067209ac08887eb022648d417d85690aba15b419e818b0b12160435a862f039e099c24e8371085a08cc227814b020634440518d1c821f15ec2c0810e84cf15ac337410f8fd603c404e810f09e20dc41ae410f8ada0cf4317832b013a03c419c818104d60cb408887eb022648d42c48189039e0bd408782c6830303c404e8589132e1fac0c083390222044c91a8589067a15ec0c4917c830304443f58113246a03c404e85690aba0ce419e8267093a16240c087f10eb215ae2b582fa8fe3157404e8569093a04443f58113246a0ce419e832b04de060433787598af61ad64158d1b1a1e0524688466f85f60434088934c8ad715ac03c8077237915ae17d810d02222c340398bd285eb15a419c86990656157438a82fb05ea2cdc6528cd718ae17c42c88e2a85eb15a419c86990656157438a810d05ea2f846038c050be2195c71942f58ad20ce434c82fb022201d417a89cb16161644716432d85f60434088832d164e2cd2163c2fb021a04441638908821f0bec086810f022215ac03c8077237a2bb40988a588ad70cac2ae80f10e2a0ce404e826f05f604340878111166e2bd42f88a59049a38ca196c2fb021a044459a807900ee2c1a163c2fb021a0444196426784ce1fac2ae833906661594163823d089e32c2163c0f1013a0ce4195820b0b1209ba133c2c701e215a419c87eb0af61a6404e8333065616243f8826f0d66082c8b9823c81e303c413382c70fd615ac07882670cde161c2bc856906724a6c34d86b50afe0ccc33982b917f21d7457f81ad25a519be07882670cee033a2b5c26701e215742b284e5058d099e133857f0b0e16146d382fb0ad60d1c47591890cde37447138ba51ab919be17d846f27ca38822b5cdf71bfe37f41a4897684cf03c4511842d085e10c4230848b0afe161c33b820b042229341a3856311d62684771876d1a4a46146a140f1813a0ce4195858704ce0bec2b4855d01e226042bf8585093626146a58d471aa635743378d4e81e3161c2bf856b0b0a03c404e87eb12fa1cdc3f083390656099c17d844f26ae26146a58d431a9e2ebc6b040f18b0e1fac2bf856b0aba159427485790b0a15b419e862f06720ccc1af835d079a03c43ac915719c91d6619c8113067a04440c1801a8ad70cac024858512fa1fac2bf856d067a15e43178587039e15741f5829b013a15a419c89b9085a0d542278a1b28621a6c0c188e5029626a43ac856b143e051c4c649b98092161c19987eb0b0a0ce4216844f046e06443f585790672044c19e8111025a060c1ad801b01e126164d4855d0ada0fac17d8111130a26e403c807516451ad62ae832b041e19e435a92fa93771db4034468386f61a0a49bc345076a24da48ec5b50ae924265f48073163123f62db85748fd71fac6f446c585f623ac3c686c48feb11bc2b147eb9b4e0d1469c88f30f160bec6bb8d5701961b1607380c30fd60ea2354cd571c020bec3fa8e2089cf11c421143a981ce507c4794381868a28149fb437f828206d452842fb813a362a17acb2900ea335a0a5c09d1a9635146af8d4f1ac211746a440a3813a06ec0514103829620ac04e83390656099c17a81031b8616144e34103813a0ce419582671056040c12585851bad0bd6089811105e9040e089810d048e040c5e48aa9006e315217acb211552001c585414f835a04a20a5c33902260cf4088801d0311040e04e833902260434195811103f2091c1338b0b17922aa403a800718ae0db459040f18ad215b42bc83b0819f0ae4107409d813a033c68c409d813a0ddca1840cf813a0ea49a08113021e044406780f10012002c52c8a7081e30ea49a080cf000602741bb8d311ade24740a7814b1b8e0d1c1be87271b8a1d3c3b4835b06ba0ed4218802f000e01aa067cda7000602740868111019e33b4045823f01e2052c0a78103000e2484029414f8226043c0888a85000e2bba0a5c3a926820ce419e814a8207033c67680f1021a04441d4808b047e000c9a0833902260cf40818a9b029715ec0c44103875215740898565017a02ec09a87bd0e6e23f46dc890881e302741d4855d022604340878565022200240058a7114e602f405d8a7f1b7229e2067c09d07521574089810d021e159408880f10012053c0058153029629c453980bd017629fc53c82b909ce0a0490e8a810a5a0bec51d8717013a040c1c0837f019a04341d482811b02295c3788d7e819b033c066880881e302742ae810d0ada0444078800705ea28ec36280cb14a234940da83e7113d0bd604e80f1000e0ddc17a837d0d511b1669380431a851aa6088810f021a2bb448d8a510e4e00d43b48d431aa249ac03542f581e234dc0218d5281e30ea4089810f013a0ddc17a88f101e235cc69b87370e4e1ef43a78769005e0ed409a835b047e) (q (ReplayFast.packedGroup 6 0x163c321868a8f4f31e405d871b020e0af464084ad100e154c8d6874501ae00d4030407985c20b5c16e8c7905da0b8c5b380bb0e36041c15e83310f4e320c03c88590f2246b43ce885b01ea00dc559805f0006286464084ad114a201c58983f5002a31ea50cc2e105ae0b7463c82e316ce02ec24e855d190a14e426ecc8b0d56137203cc2dd05c21e9c64182e316ce13f403c84b71901216616e82e10f4e320c16b8c7905da0b8c5b380bb0e36041c19782bd01ae21646408061095a453c01a807107b6272c559485985ba0b843d38c8305ae31e417682e316ce02ec38d832f057a143c24e84b70aba321429c8c8b10b212d4589914f00e2122450c485985c20b5c16e8c790d560bb41718b670176041c1988a1f04fa1c0463e85e90bde321c404c5d90c591e9e17082d705ba31e417682e316ce02ec38d8107065e0cc42538a230f3a1d1442c85df100a31ec1fc83f707e62acc6438c7d00be20242ec85130f4d2166198832f05ba0b841718b6705ae31e405d82ed14461e8442c84a7064a13f427b8c81190a01e42ab84c3097e2c4c63d807506c611e432a865719161ac4388407985c20b741718b6709ee321427780790475288e253871b020e03d4079803700e201d45598b1300be004c0018015188a31ec2ca83f506c60e44414886709fa4b1c6404a1f820e239c3a183f913b501e617082d705ba31e417682e316ce02ec29785331906322c2538657143e1c0c47387a501e601c403c807518ee25d45894a1f85c20b5c16e82e316ce1c6c08383310bd217bc643862d0c5e17642c68c7d0a020fcc40281fd0f3a00d45894a1b8a3214f429885371916321464186ab0cae1bfa50cc0f30f3e46b43ce871b020e036422b8a19100a12c425a8c7b16260d5405c8c7d002a009c5594a1987ea0fcc63d835518f9280e322869693fb01c417082d705ba31e417680f30f3e46b43a2879d0ace0fc42b082e316ce041c15e850101b2009c5598419082e10346438c7b18fe1c742ef8805190612c42598c89162619144e1848f08b122fe05d80bf17b6344c64243db857a1d143ce82e105ba019c2188061065e0cc41ed80b9002a31ec25588bf0aa61c746d08c86917f0b8416e833107e20fec2008c7d190e202628985d925964a241e843db8ace132426384bd00be322463d8c8300261c6c62285df050631fc3ff93e703a631ca01acc7905da02ec197833101e603d403880b507b6453c2b384a1098e32246418c7b00f231dc4ed871b18f20bb405d8105057a00d42018c73100e46b406c804510120a0c45f8c4493c30fec40391ad01b2009c4edc05d156501860308b1300c63202030c06700c22c524e8c20d04d1075601a81d500a9272e08283f9006e14ac90f49c781064f424e1c4c905321a5a4dcc65d0dfd26a64d489b9161a01e458549b980e601d462b49a997a62be403b8bc89343042425a8742930b1c748ff46698cd249c23e1c6690a722612202c4050f85265e20383cc931b01d40544985a82e4e0a4c0c447047525f62068d9492ef2dbc96c490987b206ec50c48e5a43603da415ce5b1cc2085472b47f39f963e9410a8fb68fe3109432947eb9e7e054c7a347938292390a303c607081608ec24192ea8f0b2734570470f86fa485a07fc70f01fd154610e8e8a8a2f3e1410990ba863f0c7c109821d21910c7e7cb82151ec909f628e83f30a2d09c625085570ace0424230827100c2018c6428c8118f6321c28d84c10e3a154c4328c890f0a1cfc41382850b1e03a42a880a908e60e42138c56704fa000c138805f0fe109c600184a10ace042428d831f0aa61e6c02f914504e22ad218fc71d192202fc6b5427d894204243f5851b04fa154c38e831f192202fc3c9427d8f361e148a280ab04fa31e23f5c4a10aae323c642827d0f2602ec07f8bdc8f87078c02a45518212000c02f87c30fd61fc427b851b0fe61c6c40391ad0aa2018463d8007156515462a8807100ea035c07e8bdc8fe732640038ac28fe332540038abe8fd71fac64b8405156d1fae003840115811f0e649800715791d6693d80e7236d0a9e2988505088e08ec153927c8e47032c1d440a3811a024c26180a28d8b081404946b58a6a14ec21746a9a2924694040466f8b724cd20e1c617038621d22b7c56f1cce0874722456f842a084c727456d873a0d6a2b5c42b165a10ba2b4c44f02c5126625b849882c715a421540498092058a162c049058915a602491f881f3012407c4565809228da2aec0490e45057e024815e893b01248fe445380921f0a213c04923c50dbe0248452868701249e2433d80924f7a19cc0491b050cce0248f08865b012468440e38092038a195c049253d0bee024925a85eb012492542c78092475a153c04918390a2e02491f084cf01242b7423b80920d0a0c5c04904750606131820e829704a4095835b06ba17742d98579098219241498696822706bc0e34111868a043e1a98103a2ca21ca078c08d01470a2c05c409d80920e6c2468375013a0d748a892d7080e111c8f7409d86de0d6a024cda7014625f42ae8565020613a40788569013a127c024842f05361aa2086c77b0fe60a9a081cda7013a1fac08980a312fa03c417d83390656043c39591530222068c081810d06ee286c13780ce822334fc6b18d7f01961b12086c0a312fa0bec087872b22a611cc4e8810385f6) (ReplayFast.packedGroup 6 0x3114009897c85530b8416e8c810bb20b5c63c82e316ce0af425e8b130552196463b808917b602ec4528003000e0ebc55942a985de013445d88dd0e06265c63f41d580f20aac11d81d505c20b7407a8c89002a31ec1718b67076a0aa4296852517b6320c2ae84bd190201841a6808918ee19641ab8f6e85530b8416e801518f60fec03c82d718f20bbc07a8c89096203cc1718b67020e201446e82a90bd246c432b8659190631dc2ae87a701122f6a154c32105c60b8416e8b67020e01e4079801518f603d464484b107f6201446e83b5055608ec16b8c7905de0cc4316862f0b7a16341ed91b10cae0aa21edc2e105ba0b8c5b3810701e6005463d84b107f6219c41a86f103fa2c4c2618c8107a30d341de432185c60b8416e8b67020e01e4079801518f603d464484b107f6201446e83b5055608ec16b8c7905de0cc437f87010cae17a4641862d0aba12f436c8c8100c20d5c1a68f7085db041c05f851f13c10aae17082d705ba31e4177801518f603d464484b101e60b8c5b381070662144c371850918fa18b464283fb0bd21aac28f926483ab15e40ea42a99906157425e8c8106ae01841a68f6c83ab0cc46c640f5865e0cc42cf862f23b21b7c2bf869481e70b74170871d0e2e1c6c6438c8b1912167c19886010c5d01e617082dd002a31ec1718b6705ae31e415e83310d1601e463e80f51b5203ca07ac5570aaa0b8416e832f095612c425284b3190232246418b130c8a280c34d8495090e46ec908845481e71a2c28c810713c101e616e82e100f22acc198805c80f30b7417082d718f20b8c5b3868b002a31ec083832f057a100c03c80f3162612cc07a8bdb0a6a150429f853b190a322c63f8c830d561c5c17785df0ff60aaa07ac5570a32155417680f5006e31fc14585371916320c38b8075265903d607a87a30f3a1d04402832100a903ce17182e105ba2d9c16b8c79002a31ec197807908061464083833103aa2f6c01a80f30f460f6c3a08c89080a015464381df0bb250cc62241d58aae146429a85410a7613fc6428c8b190631dc355871705de12948ef89b881e7100c2ab85190aaa041c01b803518fe1e7414585371916320c38b84a5100901e62ab80478006001c05c8b12802b0b8c17082dd16ce0b5c63c832f057a00543cf8ab3098a08ec34583ff01ae03640138c7d008e000c05c806106aa2a7c36f83d0808f0af416e82e105ae31e41718b67020e00543cf8ab3098a08ec34583ff01b2009c63e80470a320cc403c8c8b0a820a2c5ed8c7f05da03d41fc87a30e8210140ea8c8718e618244044079857a0b7417082d718f20b8c5b38107002a1e7c55984c504761a2c1ff80d9004e31f402385190e2e03cc29a853106722f6c63f8c8327de01e41fc87a30f3a32244028741094612a42028c811626321c32285ab07b903ce15e82dd05c20b5c63c82e316ce041c00a879f1566131411d868b07fe035c06c802718fa011c28c8c850d5603cc26d924d1bea1b7c36c8c8108764052079c2e105ae0b7463c82ef0662218441f876711ce10143808c870bd22022023c23b0a3226b402380f317b614d42a0853b190a322c64182ef0d56118c430883f0ff6239c15489b9144d03ce11d851905da00dc63f82c7051614c46418c8b190a1c5c355846310c2216c41f8745100a239c07984670dfd118e26d841d1bea32021ffcc7916ce08ec34585190f2223743ce885b07fe118c5ed82ed006e03cc63f82c7051614c46418c8b190a1aac37f847109b5118e28c85350a82137464243ff8f22216c3ce88dd0f3631e45b3868b0a32041c24e8c8307fe2f6c29a85410a7e32146458c7f0e2e0bbc35586ff07f2136c2318552898b0b7417082e316ce0b5c63c82bd064a155c25084c50972131c2778c8919062c4c14280a7917e035c3ca877f014e223403880fd17b5017e001805e8f3f0cc48ad468b817602fc5ed85351909127628c8c790a7614bc5ed8af107ff0bb407a401585c60b8416e8b6705ae31e419782bd0662157c289850f0a1231f464280bf0a961e543cb877f0e82005424e8b6719022c4c02f8003002e225c622401596ce31f400a8c79190a02fc55980271d09005603080b90032000c00a8c451566009c1ff81df00ad152e06c80d7004e0184559849d802a02e21edc2f505c20b74022807918fe0b5c63c82ed05c62d9c05d8107057a1e7c3d291ad11ce036406b8a1b093a31ec277823b0a26143c63e8c81004e0f6c55944ef897e131c030449d85ea0b8416e82e316ce1d14022871b020e0cc425885530806276a17ac2e105ba011403c8c7f05ae31e417682e316ce02ec19884ef0a9613f427b8c81190a14c424e823b1906130c25f8b1318f601d414280f30f421dfc4c680998006001c02f8ab2808b0b8416b82dd18f20bb41718b6701760c942ac8567008a140427b8c7d190a0bd42098411080e31ec5598c8718fe163c01b80f50f4622749ed85e90bde322c3588712808b0fc417082d705ba31e41718b6701761c6c083832f0d821e9c022879d100a12c425384b518f6320c589840f229e27f463e404587e2158463c82ed01761c6c08380f5008a46b440384b1094e31ec64182c7082e31fc01b8ab2808b31e417680bb01ea03cc1f887a708621c6c4d682bd01b2035c01a8737162622ac30684b50132268402288c51566106420b8c8718f6))) (q (ReplayFast.packedGroup 6 0xb8416b8c7905c62d9c00a85590e3a0134642805f191602fc0838417081a31ec63f84b104fa1a7497d40838e3a041c01380d9235a201ca0484b5162501e617082dd00be322c0268015065e0c9432287c30ace1584217845880bf0b8416b82dd18f20b8c5b3804d190a02fc27b80150ace158419782ef0d56147c02f8c890c8a280c32a86ff11c22174032c4db0836116202fc51f05c20b5c16e8c790d560bbc1718b6709ee1c7400a83f1020e0cbc0228bdb00be239c3a189a1094e2c4c1548c8280bf1bfc32b86591906022463b404d802a159c2b082e305c20b745b382d718f20134644805f0d3a1b6436b86b119160bbc03c8c7d0a020194641842508b101e61f88413081e101c5598c7b18fe078c2c785290a29017e17082dd009a322400a805f081e31ec2c784131566078c2038c7f0ab20fc41718b67020e0b5c63c832f057a0c9497d8c8b05de14a42f7804523562f6c13c8283050a31dc6228b13010604ec26b405f85c20b7402680150ab215841718b6718fa140402f84e30dbe0b8416e8c89002a15641928c8300ca4bec6454065894e1c7400a83f10ac20b8c17082dd16ce041c16b8c7905de195c29283f923ca163c2f78c7b081231fa02fc2e10c2a00542b085e50dc9013600a8567065e017a00ac2dd05c20b8c5b3832f002a13f4640804d1912130402fc64502ce280a026c2e105ba0b8c5b3801509ee32142a1832505ea344c5ed401585c60b8416e8b6705ae31e41978325002a31ec03c80f301ea321c201805f1916013411d86db0a1e1b8428487130d3632142f48c890b1e01940ea8c7e809b0b8416e805f1916005463d80f5190e100403c82e316ce0b5c63c82bd06620c942508099009a12ec2648c831626018413886b10e2219ac63b8277014d013617082dd01323204250805f1916100c00a8c7b01ea321c200807901e60b8c5b38107064a32242c780a50e86154c40288c511421e6c42d804d190603f438987110bd2195430e831d0d1103f617182e105ba2d9c16b8c790d3a1ac464280bf05c9013617182e105ba2d9c16b8c79057a0c9425e8b1300c2451402686b11909029617082dd00be322c03c8325014a17a438987150d62321428d851d190631fc24083e4814b0b8416e801518f603d46438c890b1e026402f8c8b080601e41718b6705ae31e415e8331064a029464184bd1626018402686b10641013638893791f3619540268209117a3d948d682a301ad029617082dd18f632242c782e316ce041c15e832508c2146c29185270996321463f8bdb0d621c4c3088c7303ae0bc44e38c7681330b8416e805f1916005463d80f5190e100403c83250aba130415584c3190632243588b130b1e1c4c38885e90caa4d540fe81d70a4631cc3088c7e80bf0b8416e80f5190e01e400a8c7b05da08ec02f84c11912163c1ed405f80f20bb411d84a108060b8416e801518f603d4643840101e60b8c5b382d718f20af41988325013232242c7805f0b7a1b640528525190612f458980611f361bcc37a804d11861862052c5bd020e1d0c33a88a11566186442f85ef18e64f9c63f40998942041c25d84c919062c4c030852510ca154c3bf879b01ae02ec5ed80fd00e20264052440385c20b7407a8c8700f20b8c5b3810705ae0cbc15e8331064a16342bb84030b7a1b6437187130476322c250840518f20bbc2c68c87191215e42be89d118ee196413c86890e7e26140e78c72880b128425d8c830a4a19d44ed44038aee0b8416e801518f603d4643840100f203cc1718b67020e0b5c63c82bd064a100c644840519160bb411d84a1097613242608c8300c21494055c5530f3602aa176c0f305c20b7400a8c7b05c62d9c16b8c79057a0cc4289850f0a1231f46408c8509560bb2202c3250e261c5436d868f0475100e2bb858d05c20b7403c832500be1d84645405f85c20b7400a8c7b096201e407982e316ce0b5c63c82bd0662017c11d85130a1231f41768c8480bf0b8416e83db05ae31e4177801518f612c407a8c87080203cc1718b67020e0af419883250abe0fe464184bd1626018402f852d17b6022463b8659009a0ffe45e91ad015722fc06b405f850a041c432860d0efe078c02f80aa87f3149432b874311ce231437f86850d3a18cc37243db85c20b7400a8c7b01ea321c20080790a1e157411d8c830986149432b81fd162501962f482e105ba005463d80f5190e100403c80f305c62d9c16b8c79065e0af4198823b0a26143c63e8c81069a12ac1768c8b0c2231cc03288a10f321ff48a2839300c2000c05c4321990231e45b38c85017e31ec643840116260184138914519061e5c25d889d19124f6c452805f80be2aca155c2e105ba005463d80f5190e100403c82e316ce0b5c15e8331064a157464184c304e22c4a0eacc8109561004083851d0e86154c450879b1bc24f6c8a28c45156601840098d9481eb01e417082dd05ae03d464581d50c120652154c085229d075619883250e261b6431640f585c20b7407a8c8900f20b5c63c833105de0aac11d81d518fa17648ec862d0b1a17a4154855d0986320c58985250cae46c4939804c85530cc417082dd03aa31f42ec862d0bd247642c68079055608ec16b8c7905de005463d80f5191212c407982e316ce041c1548c830996149432b91e523620fd420188e318fe2acc39f86890506) (q (ReplayFast.packedGroup 6 0x11047dd431f82b60c7a259c43b086e3cb21e8c4f907f60f42257ce4b0f263902256c64510050a6626482990d31129e7a28f8f042a3d8a251ce9f0f8e3ada250c71705de4d64043449d8d66240a24ac5590ace126a240c21d24ba05245a488ac88ff461432184778ee222b2233c37b12b5118e90593f90d2511561bd897a888b05245ca4419898213ac97e820a809f083c33c857f009d10161a48872880706ec3504401889e10b21ffc3470ae90fe695992fd0f950f6e217842d077f12141c9c44b0475029e053925c86c71acc3f843218426500217bc91d07b24a5a17ac37b01aa499a178c44f06b90bb623f80af01210b962388d9125090b86395877500f90b565f78081058b1de445c42bd8a5e13a2155c37b0f090aa61bd92b6850b0934354428382ea04a213ec81b06d509c611280e281cb03942308092840b16e42ba41fd898e130c0f9c5670abe0d741e441d78d9a47ec22141d58a62101c11d41678a6e15920b2c2fd025a04ac144832c8277281420f4109842e1f6c96741018f8a130c4ba876481fb04b409482110282309493693ae81ef0a3433685a5233d03d610292ac801f003c09940f383e60162077c249254903a629f808c80234c0c00840d98c7e1a7c98c40d7849226fa06ac46125be0d42055c641014f21ec43940a581423f3424690fc8143122c2478fc081330dec3be8bbc801f00e40074089a79a0a02041c10909fa018c3b14079a39200242c9816480a3014401d82f711c90196179852b01ed01860038277096602a202fc53107d5015e1248ba8809b0b14959404785aa011615b818a806b0b444d8401583ea16bc9d9401385c20b7416b82e3065e0af41928c7916ce041c00a83f10ace011464084fd008e00d45598419082e10342098c8718f631fc63e871d069a013403080b50172015c001801310ce311441485930725013617082dd002a00d4559804519021064643871d064a0af419782d718f20b8c5b3804709fa0fc408380ab05c20b7400a80351566103463f841718f6106464382e316ce011464084fd0ab20b5c63c832f057a0c9429485230a3a322c6418c850d621f0c9bc8711191231dc32a827907fe03a201ac045002a0b7417082e316ce0b5c63c832f057a0c9401a804d0a92017c63d840f0812105463e8c7f190e009c29485230a3a078c6458c83190a1ac43e19379191231dc13c88bf05d2035202fc325057a0cbc17182dd05c20b5c63c8015008a00d40268b67190213f41f888bf01ae1e543cb873f106a017c643806518fe101c63e8027069a0efa032c0150ab20b74170832f064a14a4291851d0a56322c6418c8517b61ac43e180890e22322463b865504f203a202fc2bd05c60b8416e8b67008a320427e82d7002a00d41928c79117e035c3cb88350f2a213c197804d008e102c2088c7f18fa14a428e8027069a322c642888b088a1ac42de8633119101365b3804716ce320427e83f1020e0134643871d015501366408b67082a104463d835918fa0d340138e8c806b0c9415e832f18f22d9c0238c8109fa159c1f8810700c202d401a8c87082a102c2088c7b06b231fc63e834d00ae009c69a805f0aa500d6030832f0ace02e400180b500e20c9415e8c79008e320427e83f1020e1c74026802718fa103c2038c7b18fe015c40288670f3a2154414803517b602146418363071e10e423b40578a4614ac641808517b501360f18c8109fa0fc402b875f235a0132023cc8109fa159c2a284ab095a12bc2518c7b19122c4c641840f0812105c20a87c318fa31fc5598c8719160bbc2f780470a9602ec1548bda808f1e443cb88dd113a46c49ed86550b1a1a62022c0150ace0b8416e832f008a321c20a841118f6011c25884b319122c4c3228a030bda0f72023c2e305c20b745b38015008a321c2088c7d0a0210645598027081631fc20a8c7b0ace0fc42b082d718f20cbc15e8325008e017c41c8065105a0d2c1c7854706c6321464184250c05019619282bd05ba0b8416b8c7905c62d9c00a83f1008a321c20c8ab3082231f401385010ace105463d805f081631fc2b081071516115c3228c890e36154c2ef851d19061094642405f8f36013645f80d8808b00542b383f105c60b8416e8b67020e0cbc38e804d190a13dc0228413081e101c5598c7b18fe147402f8c83094a0d8c4328827008e0e3c1c8834b0b1e2a2c3228c8880bf0b8416e804d190a0054022840718fe14742078c7b08262acc16b8c7905c62d9c05f84f70e3a159c2ac83f10ac2041c192805f191212c42c78743100a228442d93db0bd217bc64587130d3a1b5c032405f85c20b5c16e8c7905c62d9c0268c8500be451400a8045080e31fc28e8413156613dc38e856707e21584083832f057a0c943228a030f86116432a8c8b091e0bbc2f787c50c8e47940508b1280bf0b8416e804d190a0054022840718fe14742078c7b05c62d9c27b871d0ace0fc408382d718f20cbc1928791235a237440384b11912280c3e1865501de322a022c2e105ae0b7463c82e316ce013464280bf09ee00541f882bd064a31f4022851b0a3a14846418c7f17b610342048ab318f6009c0f180d90f2e1d040808057000e2c4a022c2e105ba31f416b8c7905c62d9c0268c85017e13dc38e801507e2041c15e8079191201145ed805f1566009c04180d92386320a02fc32505ba) (ReplayFast.packedGroup 6 0xb661a490d8855b0ab416c41b38366065216cc2d903291a860a4866c824b069c09246998292014a348c1c50d1f0ab40c541c38de2070a345ca4324cd1a2623087c88d0b0d144f3467588761202336c3450cd721cc19a91770ccf1cf42714653841a083c1528287064a08f2323c4a3193a498a322c15b0f9918de9b38d3a8c5b08448b04625925e1ec230fc42b08621ca230ec725119907a60a4824d1729006e010801b03d2456a08ac1150dcd186623683ff108e4f92308c46d087604ea040c0e708de0202306c215144d0bb617688cc8c131c6438d863c8c0f4c8409a460384224b5407a44bd897a0f0a147c289051e082a300c41300b5126e25c849a8bdb0e1c9da4435868e10d4040877711d510d61a3854d10420dac01d89ee8867508410582530315107649e80cb086610d41a48915059223ac393841d0f1a1d3c3f680c5005e0a7c4e542e581ce0b922efc43b0bb10b86073809705c117661a48b5a8b571dbc61245a7935205840ad8149105516965ff91228b1b4c9c8fb928c838716d40e1455fa166135485f45518cfa11c41258ed3251515261a487388a8f05242964545847e289a296c52d1731150e10993628a832d54605452d8b5a1ec2294c1c9031504e609c806e8a4f06744a644ff91d61db461244fd82a64c4a260c64f0ca6130497e44fb8706054c43f83b289db12fc0af44dd880e059c29b8d2a898b08340b2820a8947056c08f42c9868e0b220d0c1a10069127e1a3852685ef0d1c17b449d88760422221c53d0c0d0c761a2872883e707cc096430f868e247217fc2fd0c6d0b5e16b849c85cf142456c42d18a820c3a119c3470e09005e20b80171b2907ce1af932f0bcd00461c181530022498a0f8c25f0121078e26e835a82770d2409d400ba2a60da48a6877500fe002c09a41e18b1206120efc30b060a022a0ebc3d922410756123824917e1020e04190af1ebe40a20e8c85d10ad071e27f84a30aa23a6a0d4c4310d0d020e0418213042a3dda041cc491e8101e61a481bd261d01961098f8680ab0bec217405199ce201201ac1c7006a348416c86d30c9a0a4c0f8818b00a21c240f14051838e00d469082d90da6193414981f10316167c31785670abe1a6201acd21038e1b4c32682930b7a18cc34e85e103e616346f18691010601842d380350af615dc2be85a504d206a435e86b902161c7c29691a704764ac417383f105fe498424f841b00e2373c03c81d5020e014403184fb046601940ef84ed063a09d446b805514ed01960e88b091672131458d405189fa075c0e880510886212c428879d113a07846218cdb00ca00dc57540518a8a12ac6108cf300a232ca0ebc4fd020e077c16884ed04ea075c467854509561e745678bfb27ae328227dc01f26ed077e38c82d109da235c46d889d1ab607840e981df15951316295805080ab1d0444e805503c20024597428b8a6a38220d4cd210da6193414981a9038d075627d84ed119e235c3ce889d03c2075203cc28b098a2eac54b8bc516fe01e45c945038a7232b227dccf119f2334c57480791979075667a8c3319a2075457344c58d9213ec2a18bb917622de40288b4c8517233c46b879d113a0a2c0f0c1e10c3d0a2e5da8b9116a62a540eac03700c907466778ccf19722b8c03c8cf682171af429986b8810715dc2a34061880e075414591a8806b1b4c32681f30d22378c2c685e11a42071c16c82930b7a18cc34e82ff0af615dc2be85a504d2151c26286b92352038c6e783c30a5e0fc4209849f00e2042c042830103160744030803518da31c46318c5b16ca2c4438b84ab04ee31a42948082806b13ec01a8b6080c3235446b877f113a187c6308b0f155e018462c44c58b1a16f434e871f0a5a14e411d849f07e2104c0388dcf0217042c2a184c5113623443648c690a562f62262c4c50a562ab47128c66898b2f5c42f8bc68217042c5af8c5f155a319c6328c690a0612ac33a410b898a042c6378c5100a22f62262cbd1189e0144635410b821613ec2a488cf09561e745e68c4b27ae2aaa085c10502162a6a134c0f5255a0bf413442ff8da6071c3268d21052613142ec40e385fe038a262c42b1a421b4c3268293038e178416c84c503160c0c38586bd1e5213920f9c6d30bc2348432682930b561a6490381f28bb31ae40d4c2d9035201122d5c6d31a42071c16c864d052613140c5855f8e0e078e15b86b880f3078c03c44c58352071a257c4af098a1faa27dc4fb0d91152638c84fb0a91154e2af85670791152e0f8862e8a93201c46886c88a8f15542838cae8a5b0c34071407984ea04c403c43c38a0e14bc11d4233913e29ec539803b14e9071e36985e30c9a167c0e386bd0d72199c1e141c78572458c69086d30c9a178c169859f052608cc0e386250089071e20881c70c5d0f0e36985e30786180469e452787b216e44e6836a8a4b0e8c1ae84c30039013e105842f0856013c2bc84ea844314bc110849e844f089c115818a8a2b06ec3ac44ff83f2128c10b82151d0d008e01184f985224b1a092c173024913be40a87b3101e4534271c1352642047a26ec14f002a4efa26dc473012e0e0c9d281a2829705ec1d2814a89971b4c36a83cc84fb09f41a044c987b24c4c0dd87b9112617f21b3c34706cd131e1858d32898b051c0ad8f54896712cc79b8fbd08723f42259c4b31e62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x65c0ce902f07f207fc852438d868a3ee4871906d049a436c2b885d3232a223c817914d11620fe409a866304da16544f942cb8b021342162c3451d721afc35b92371ed60d148718fb909a20ae48528ff90496032c4a3858904d901ce039807f86920d1c2c090f280e70d241a390f3068a01cc2b384b9097612dc16c864d09960d5a039c07300fe0a6c2498537092215640318349068e118415c85890af642cc136910f0e063f0c842862923ea0924666897680ff01cc29786be80e701fc03982c50ac20b2a162c23b07861aea03fc073069201fc8874295a2163df4139c14900ad01fe1a282d900c60d2488682b106e215ec8008ebf06ba15948858f7d12d2104430b80cb12b901ce1a2827305b1018e2308073052a0d1416c848d1f72122c8718063058a43841a2857b21b619f403f824d07790b160398345052a0b642458485091a0b142c0803509e232ba162c345052a0b6403180730916438c246870721ca0e3404d858121be364c378893a813725d43b280b480c70a541a2807305b2122c871809b058a11342c0803521be364c87286f1085a3dac520850b00c6259a162c295068a01cc16283f38af6436a162c345052a438404a8295068a0b14039409b812a0a541a28073013643842bd90db058b0b141dec58920d90b161628295068a01cc16c848b21c612347dc84610da205040a980211cd1026e3838073068a0a5416c848504760fc4162848b21c612347dc85bd068e11841f984f11ed6025c04d858121be32bc8728d930de2296c50a838f1046209441d8831088628a427983bc88870fc41a28347080e104c2c48a3d122e41b428e83df007215ba1f9c345052a0b640398485006a32c21c6c345052a01cc16c848d1f72122c87190a5049643942c4858104da364c86f86f114010a56039870706920d1c2308295078e0f1411d84910e0612142498fc3071a44441b883490b124214126857b221619f4368807f0282054c04a80211cd90e361a480730e0e0a541e283c7047612142498fc309220d1c3818539078611848d49115058a1624842824d0b0215ec887910b0de2285450086d725fa165453542c586e201ca14ac07304e70dc41ad421f81963d420b3cf7f0196400a04fce8f1d3a3b047538ec909023b1a03ec3491d7e39b40218f1080e70d241a390f30e0e0d141a390cf00e601f41f883c502ca087c1af8085868e39ac04a8def1be60d148678431084a113c3ea941d283643ec7b9937700e202141058273052a0294853812b16d2085c81b876d0ede27a44ef899312da27b44f187af115609140aa85210cfe13cc70e93310c8501f60398345068e433c383834908c201f4225844f0476121c381848902021f540b390a680fb0d1c1a290cf06be01cc25e842c80e70d1c7b98073068a0d1c867807d089e027c1a38345219e113c38382c480fb01cc1a28347219e1c1c03e809f058b08ec1e3835e813f0d141a390cf078a0d7a03ec34700e601f41a290cf0e0e112c212823b07e20f140b28e6b012e027c0528fc1014215b41a390fb1bde37cc38385bd068a43d433e869314aa288427983bd106e20c445088070a3e148428e8a6b130e28d49db844305a2275c52e85e9112105961e2839f06b501ce03e8345068e433c1a48461090e14bc29c853b0e0612247e0842d089e43ec7b980971cd6059c853816500e609344c7907b0cb215f420c898682cb0d1c7b98431058a43d420c867d17de27ec457887b0c82084410e820d02ca40da162c345068e433c7b983a50afa052c83d9037043a2e540a0802082cf0d1c7b990fb1f820d1486781f90496085c05e90f50afa052c136823913bd02f657b923c80fb0d1c7b98345068e433c383834908c201f433d80bd078e0f1411d83c3090e1c0c2448fc100fe0934125907b214e10b42be841880ff01fc1628662817b0d141a390cf06be24a41a38345219e112c1c683f30b7a0d141a4844b084a24c4279851d077a20bc42d84d9017a037c48d40bd817a02fc48f93cb124901f61a38def1be60d1486785bd069224d436e90fb0e1610c422584251262059c49484f309ee1c44495851d07e601f41de8773105e1da442d8b6909b2429c05e93cd123d1c461a387070a6e08ec75e840d004e23b227bc929084a24c422584310b7a01ac3b5877500fa0e3649582c706b501f6279834506920d1c230851d07e60ef441788311076216c40383df09b219fc05280e700f9059e49a86dd0e1610944988431068e43ec1a290cf1bde37cc1a48461078a0d542b28167124e146424385390e06122449584b1127619f47e083f50cb20e3403f88290ee6219c3b484f700d51c2e1a390fb125a18d449c8ebd246e246c0658ffc8dbb0d141a390cf0de6113c32686dd057a10b2383c4b9096e0d741a2834909a211ec86c47058cfa257a381d113090a43f2380c471043a10ec48c928c8dff497449788aa8deb08fc06746f3889e00d2371c44b09be10b21d0c3a10dc20f142b646e184760bec244842e8dbf08e457f80cf065e0b7413446db8862058a22bc50d08ad15be126856f24f51b5e12692e30adf4afc332431f863e15ba2cdc1530b350a0e141818a82d305a40b5818a8dab010c484402b89860242014c35d0fa60d6a012c025152200a45d64025804a00ac56f46cd8566062a364cb3b24da28c2358c5b51d891aae67e85b719c1) (ReplayFast.packedGroup 6 0xcac78990031f8a131c25d44f39f9a197427945d38cd2174c33e864c8ba7174c52446699cde025c7bf465d9f9a3f1433e8fca8c6b18d420385810cb3017c21746358c6a0dd2326ce77012e3e1a31ac635079101d603b807512e10f7e36183de8c83446473990b92252035c8454429891a10a41ba863586aa10aa214c4070b02017c8a843c9868a10a420383c8885319041a283c98c6a0d2486c8429079119061a28635068e433c31dc40f06e918d603183ca8bf314344c045d7a56a04b22e9c075130d163e88d8e75224642345cf91288853141c2868428897b0cac25e4537812e2482004c34700e643fc00390f721f61b943618008897b131c25e40099226284c00489a68a5717e42f98a648a43293c2f78a4688eb0d241a3852308e913f627e81532339147e7908f270de23c9228ec76d00dd142e499893b0be2248a27bc90d11fe163c48744f394d6292432e89fa89bb29ac4eb85f114b913460968951187512ee073898a87bf0f7c530444d88fa12e425883b106920d1c879844d090e4b5c11d444d868e0d5419c834921e601cc03184bb08024fcc22644cb82a6162484244b186e211f61ae850d00c60f32221c581221d0fe625b839287bf29bc2f78a388787172c4de40f3868e0fe47e04007800e0d141ef84d10916438c2468fb902820d1403990e508c213441a285890b0241b486f86f10dad001e1ef83c308f6123425883bf0fb2001c91a84131785001e1e183df08f612c41df8395091a1f640318073089e112c372847d01e6132c26e84f70886001c27980970af63c1c26389350cfa44cc3619124800f24e40038a12888715ec0398e7900c639c43618e771e0e110c73744f7922623b427980971cf21b0c73844f39f8e1b0c7e744cb9e3239d476384cb008623b2278c24b017913767c08f891d1e391c76a86c30921136665485090801132e7e58e75012e3e12263d11f222e1b0c88d44bd927229a44898a1314c2001c2c78e6e87870f7c1e1816289770d1c03190f700e643fc36086c3195243ea1e1c3471d7a3c3c03190f700e643fc23e83df089e112c87d86e50d860f0c73580f30923010c48943c3868e018c87b807321fe0f7c22790fb0d86112c37283c3089b0d1c87d90fd074a482c22643c3868e018c87b807321fe0f7c22790fb0d863dcc2b883c306b605ec1da9037033a08742eb447d87be01cc03183470916121c247847d014243fc87b8f0f0962113c22583f921f608ec37286c3073e0d6c26e84131472244c01b80390922262a258c16307bd124626389d887f30d1c73590f721fe43ec3618345219e112c3ea86e507f23dca226c44321e90f0e1a390f521fa018c87b8345219e01cc87f8f07078643ea221c67d14d10fe604b893887bf0d241a390f30af60d1c1a490f306e20f7a1e1c6c30cfa29a4372850f07850f7e1ef8349221605041fc834907be444c885834505b2018c886834721e601cc88a85890b0206148878d93259a110a1fcc34505b20d248898063221a0d1c8798073222a11842c48bc3210a0fe424985650b0210448878d930887185c3788a6487f30d24889834721e63f0c36b85810de2443a1efc3470692161487943c38a260d62039c0c10b020f0c1ef80c10af60d241359113221e018c88680732222442c783862926910f7e2c280c08787159c2b0834504d60b64060807308b20a4a199c1bb1e2109ae060858104d50cae1958a5d1422164c4d2432b865626542c789a2865716542c88a0e84d70304245826b0ac2137c17f850f06550bfe35e85030d6d0a4e1ca835c84d703042bd80c104d61214245871500e60c9c334832900c60f0c1c7426b80c601cc060848509160e3c21284cd08f6123423083df04d61094199426b8d720d148708ff921c63ee415b826b052616241a28fb921c641b412683f90eba09b2149c34505260a1c221426b868a3ee487190e10d721a5c13582ff08871624836824d13f627fc31a89f484d70d147dc86b9053609ac105823f0f123c32135c3451f72438c852826b04960fe64ff89f50c76277a1efc06300e60304242848b071e1bb4198832f0af601cc060848b08f61a5c03183c3884a18ac199834521b6437c87090e3269243721c7d2ab0a064a72060c0c106e6137c1a28347219e112c21640c1818201cc03192ab06e60d141a384250666433a1c6c347033a3af21b9c349068e43ca1b1c39f047503061a4834721e60d1c1a290cf1ee619c487e807321f63ff41b984b7084a112c75e80df0182032c1b1838d05a103061a38ffd1ee619c487e807321f63af406f80cb12b203044a58503071b15dc87a86930e090dce1a3834502c6433a1b1c347068a433c22582c5868e3ff47b98ebd01be032c49f401380261bb2039c073068e0b141a28569219d0b2e1cc82f080e701cc162848b0a72018c1a2837306e216242bd85810e2a0b441938329061a4e0c31582f121ba436c86f8345068e185c507898313aa297451984b10a5616541fa803b13460f7c0c4883d0006209c1c742c580e614e40318349068e4434879807f221e4f0433885890af61c542819113210a442c19486170c5627e4124820f216501ce039856900e61344245848d0af60b1416586b9084a32341b142cb80e6018c1a290dd09a2123424582c5084a11ec2bd90db21c63ee475c84610d820b2c86f861706e21624836824d071a)) (q (ReplayFast.packedGroup 6 0x1d41a390f705e2018c17c81651cd6030481b800905ce4a6c87d8f73043a07dc00285e913d608e4215941d1266025c7e0808903e21b7c90142f985e20b9c0fb800505f210bc215844b088e08ec0af85310a5628ca17cc2f105ce00142f985f105f228f4217842b088e057a17cc07505ce00142f483e50a6210ba060c07503ee00241a380c1277e43da060c2f100120d6c03a81f7000a0d1c0608409082e0e7487a8617146612e448640c180ea0be406082e705e200241ad835f097e015217cc5bd00ea0d1c17382f100124a8487d835f08960d6c0fb80050bd243fc37286c314c217cc2f88a3914de102497542e780ea0dca06dc00913820f0c4da407580ea16240028349066501d617c81f70012178417c8063085e002417882f900c62f0c1ac81f707fa0e541af844b04761244059857b09624a6c0da8589000a0bec153815f0a6a036c17386eb0a5613742c2850b064a0cbc4e88a2d00ea197217cc2f100120d6c17882f9072a110c215842f00120bc417c835903ee0014153815f0a5628f42f88a3287b7421c7bf90411cde3f140a3853685f30bc40048bc303ee0be42bd800506920e648858e6d0793132c4d143998692442c30b910c85f3162417c43979cbe3ec484390891ea24a3c3df93ae85f300141a482f906670ccc84242f985e200240038bc30af606141ad8397072a0d7c0fb8005036a4a6c2258055003208ec24882f91cbe3d447d880970a1613b41ed42f983ee0bc400285e9001206ec0f18f150dca3c6478e8ac71e2507de17880050bd200241e482f100120d6c17880050bd2002420a835f097e0be41cc839b272e4ecc2a5806303ee1044227844b0662179c02a86e888230d2421442f9800a0be41a3907b03763c3a17cc0050bd20be403183fd0b424e5a1fec42705e10be6178800906b60bc417c858906920d1c879929b082a0d1c0da858921f600142f48f73027e15f42c380f721ea18bc31490fd06620cdc089867d047a40dc10e89ec85f30bc400480050bd20f22178c345000a0bc483681bb1e190bc61a283470b12433a002c345000a437c1a382978b02433a098c4bf082103362aa855708b1001614b800906920d1c87990f9000a484495090f508fa10c4223844b05e240dc1ad8377073e08ec28c84bb028204ac275821103a60d1c7b990fb1be637bc004857f0b0643f483d867d24ba05440988a21114e22ac43f88b10ede165c5f7866100da01bc1fe82f9095203347fe44bb80120d6c1bb8347069243cc95090fb242243d42bf858321fa41ec33e859d110e220c39e888925ca04d492e9321214d0d060d681f285e30d1c1a490f308fa3dcc2188009254243ec90890f5043a0bc41a381490b0641ea002c005084d0bc699387af111249741a04005852e0d1c00280858aee43e2002c297068e43e417881b500120ec42b083f10812105c20a8613097601cc9bc835f068e01cc87f806321ee001c735834921e60024227808521f61b943618913134e001449c44bb852e0d1c17883b1069243cc94d834721f643e4204841721ea15fc87e920b0cfa243c51a84b980723c3a178c349068e43cc22382f1082312e421543418afe43f2178c349068e43cc223800906ad0a5e178842707360e541bb800906b210440da829708864a6c1af844b04761244217858902be0a9c3098585223244a48958e7321160d047e444b1a53616149054491814614d48a8447d80120d7a226c6412255110e004848507f20d7a213c00906b50d66223839706b1104617882970b02104414b800900c64e5c1ad4411a232002494d91290b1216145e1842b211644ac739844702a619f434989a5079300541ad40f181e2024a1a0c24d137d0bc61a48442852f0024951405f80fa23d2004c349068e0024879857b089a0bc41a480091e220d1c87983c9052e0e6c2c085890b0a0d741ba910f278e421488981bb00be452493d823f084e3f0a02fc349068e002487982f1052e0f241cd8375089a16041f5853d0aae16248428f11221e06ec02f83d306ba10c42c29113278e442c3da87b910f6224c6188341221a445403086b71a82444214bc349001239b4885834721e6180403e8411052e07d496585dd0b12175c0c2441186920d1c004841121e50a5e004829706920d1c879858900120d2488583771cda01f4788834721e6421427e8442852f1804004807d121a0d24885834721e60f242c488ff09ee164c47a8185052e0d740c484eb03da04b2226c2f106920d1c00490f3080e18ea178c349068e002487983c9000e0bc4209857b247210a68858e6d00fa104626588f4867342fc36190b685e312c41e4403b847e024a004c009007610ba162c76f00b7461475e403b8792002402d82f1067214d48df8507068e3dcc7fe8f0f1d7a037c16280cb12a600dc01d88f1277a250a19cc5070bf2478202dc2f1068e3af420984070ab215847fe8f0f1ee6037c065895311e200dc01c82c525e6250a004c34705e20f240318073000e016c23e85610ab2104c27484010012007c735405b868e0bc403990ff00c643dc7fe8f0f0792103c25c8339089a0e94735840121f61b0c20885131d7a016c2484411868e01cc87f806321ee43ec361823b0dca14ec244898b01ce3f02178c3c90c6a0bc4207839908990bc61e484290c6a4e54245800700e6018c23e8561082215ec1788f070dca) (q (ReplayFast.packedGroup 6 0xd141a38007052d01ce0028345000e0d1c867801508c2122c24690e31f720a147fc80e71e19018e02d800500bf27140c789ae80b70d141a38007219e005402d848b091a438c1268fb880b708fc1a28347000e433c00a805b21c609341248fb9214a0cec21580cf085e1ad497a405b868a0d1c0038585219d005e1a28347000e433c002858920da468c1f9400780120d6c00b834700b643dc02f801508fa3dcc227844b0012001c03185e70dd20b8c99789451ffa032c75e4063802e0d1c004805b21ee001c1a0903700be065c0478120800f005c1a3805b21ee018c00a847d088e002400381e3277e188c02a4007802e0d1c00a805b21ee3ff4039805f08fa113c87d800721fa002481b8121032e17942f385a10db212b487a8aff266d01ce00b834700be01f202dc0a1002e0d1c039903700be016a050c017068e023e02f8ffd00fb11f47b98431058a1ec2039c017068e005402f8ffd0b7a11f422790fb1ee6112c218800906b63af406f847f01961b0416385a103ed017e00b8347002a11f422790fb1ee6084410b821d214e131481b405b802e0e340904007802e0054002834700b601cc05090ff0b0e41ec00390a7048e017c09b4007802a0024950847d002a016c243848f000e01cc0318017089603cc080833c80bf0a8c7fe405b80be005494d8017068e10bc215844b088e08ec02a815f0a6a43fc7fe85790b0e41ec02d804f0cf2429c1ee807d011e3f0202dc017068e005494d842b088e10bc02f858720f6112c11d8ffd0a6a10c47b990fb000a08fc8a487bb22d648f4853828104ba095c02d8211043a135c229903680b700148a487bd0ede0d1c02d407d800a21f202fc0150856017c004856c80bf10c42b383f1002a4a6c00b834721ea109c204839f1cd6017c03e869b09d60a34095820b206e020c0ad899280fb005c1a38009002a3dcc94d90fb0caa37cc6f780050b0e41ec0a99353133226944cf899d0f7a1ed4340852308ea1dbc8bb8855264e201481b85011bf604aa02fc377068e43d47b990fb000a050400c858720f64d4c3de87bb0e9645ac9d78fc1012208fc131923d214d005e2c28009002a0d6400b81e1077e0d7a00bc0c1002e0e541ba4017801200541ac929b25461a4c2c48017178601f4059858103ca07ac02f818f02510586582827080bf002400a8017178601f41ac80b325464a6c3498581018216240f281eb02c2017c0c982a480bf08e402f4161864a0c9c186830b060a08f4279820b02c107ae002899113ae2754491865d0b2219a202fc3db06560ddc136844d00be058416880db148e24cc03b89f881b7036c2f78a350b22267206dc0db1355079600a929b000a18a4317832906620cdc0f5811304de08f44e78923138a082c03b805e818316049e38009002a0d6400b8bc300fa02cc06081e500c601cc242836d0dca08ec206840b0af61a4c25e41e5802a16040f0865882c326a411c83db095e169c0b09047042e40aa0f0c009072a0d6a03ec581001200545e1835900fa01fc29f81e104ce0d6a0f0c01500120d645e1807d278e01fe246837522a20e5429a8393085501f624680f0802f00249518bc3002e078202fc7f30cba27b200bc581002a00241ac800725460d6c1af8395089616142c48bc3047612441bb800503c6005c7e38fc91f623f145cf8e52802f00241ad8377000e4a8c5e180152536162400281e30b1e0d7c1ca8359089608ec24880190282017c02a86e5002d017e2c4800906b60e5400a835906be112c11d8019000e4a8c94d886f1786001414786b50fca174c0f38922802f00142c7826d089a0e5c00b8a4b127201dc4ff4017800a04cc3dd916b0f6a21c42638339251e091c91e8f80802b01fc02f81e5002a005c03e41e580120d141ad82d880fb0d24004834721e60d1416c8bc300fa0d24004834721e60d1416c805f25462f0c03f910f121a0e640f181e080bf01fc1a282d906920d1c879800500120b9c73682f103c64a8c81f910b02b6264402f85e503ca01f402c88f480bf0d241738e6d00120d1c879834505b20bc4951910b00fe078c81f815b075e017a178c34905ce39b403f834505b20d1c879800925460d2488782f1068e43cc002910b0c56132c0f5899085e30d241a390f30af6442c1cc83c885cf0d1416c8349068e43cc0048bc2858f00244a7895d0b96258a013c027128507de318835a81b7164453540c1889e4a6c163835680eb002406d80750b9a174450e4075801228942e78a6080270a8c100400581820b9c03a81f705e20d1c81b83130666112c2278f7321f6087400285bd0012004a002c075068e0b9c1788333089e43ec223844b062616f40fb800500124aa41ad837305f208ec03982c70a720f7c87f437386ee01d40608347206e0bc417383331ee6113c87d821d062600141cf839d1cd643d40ad8c1f09450cce23e82f0865f084c7b9401393c627ac2e585cf002627c2189c07501820d1c81b82e705e2001400490f700c64a6c7b990fb043a0be419785f3066608e418989e4866701d41a390f705e2018c17c816505ce10ac199907b06e61f54a0e886286e701d41a3833320f643dc0318005065e17cc17882f902ca39ac7b985e903e23f0404b83e912550cce03a834721ee018c173842b05e20be40b28e6b018240dc004929b21f63dcc10e81f7172e08fc0679202865f) (ReplayFast.packedGroup 6 0x26c8008907063610c40c98583200a16d480342818136161c1408ff9003a3ff42308fd7047e03fc7fa82f1201208540af90030c8e395404d90012016092c33e8fa10912160c0b1900708620fe405581650b6a4012178c31305033f5c11f80ff1fea00747fe815f20060dec167900b0502402410a8f3d0c6e256a171d2d1280a047a167c58701350a06800823f01fe3fd4805824b02e33e84244801d1ffa118480190010136160c8038171200a064c2189357101a32bc6754193995210b401a82ce82e300747fe82f71dc503fe04d8461003a3ff4800820b041e084407f861b2566402479e857d200605c47fc81630862038c72a9263102e1da443d8c2524ba0b8a071c16d2652038c09f4171803a3ff4230837b0efa119a07fd0010416084410793e10136118400e8ffd1fae03fc7fc82810afa400c3238e55047a064c0b84281841e113c2c3857d050103fe002809b08c20bc4804815f2006161c80585830cfa401c32f80fe85e3082c107809b02be160c2c39007003a3ff4801837b2002140c140843126ae192c1a886b7102633ac1ff4281885a32a4297850923a1057e2be809b88c200747fe90011fd20a04801809b05e23fd41869009017a402c2478fa11e7a057c91e87dd22a645342bf836b229217dc803430d861a0c4e1638ff881ef052407b430d85e23fd404d8281200600747fe8fe908c20dec9338e35193620747eb814122d64a52178c09b0502400c00e8ffd1fd2118480080a72016123c7d084351dc50b9e80482d9a64e3cf2053d001003a3ff40538fd7009a40243458bef1ff222bc43d8163098a10c492f40a7a00200747fe8e35112a3fe43dd88b517de15a4804409b8502400c00e8ffd1fd21184800823f05ce3fd410593e1041e0b647fc82f1044a058c79e844b088e029c805848f090e3e8404d80111caa02d40f786cc8023025c00840a7800a0a0480190011fd20b9c7fa823f05e24acc804801d1ffa118410582d91ff2058c9ab843104224f84126925d014e3e844538489116213ec1fc93191caa059437790050dce16dc35b900c85f345349898ee285e300148008281047e3fa41738ff50416400c7eb81490c590b661089267102e45dc8b28b7b1fae4acc80484671e79002e612800b0ed50a067f4801d1ffa118480082d91fea0a04173c249048e0b8e805848f1f410b66230801d1ffa0b64140c5770502401a16cc01d1ffa11842bb90070dea403424f8ee28157001405542d18ad23fe2163c56920010a4e0268fd6851f084c513428185423b8a07fc0cf2019015e02b8ff4803b162407f8ff90af6400c8008fe9003a16042c2900b1e7a0a3c80482931fae0b147fa828102124a0c72a42c5800a401c21584c50862111c10880a719d616d402a9005078a078a149d2df09010a3e80080ff1ff215ec7f4801d25350a0612480ef0f7645ac91e8f3c803b400c230847b090a12342458fa120160dc42b490090da2054c1ad8e55003a104c2b241e98916121423d844f09b20a4c11d40ff8b1203fc2bd90011fd207a42c08281051d0a5e2188108851f0d2c21588cd15162a7c25f83eb06e90a062c2900b0b02401c1408ff504920a32133c5b504cd0a367718285800a3412140c005201610ac217822d08321334106864f05361acc357900c84e316dc133c1ad200907a60028fe9200212342458fa1201609342c090071a0a3b8a05ec0bd1e7903fe2bd90031fae07a47fa85890b0a3fa4805814901fd07a68008fd70af6400c2c485810b0a3fa4803900b029207a47d0848d085610c4133900904d7120479e4267885619b40478cea83d305240f4866d04221d746754257a016401c67582518c061d720fbc6270b65009e218802683d72a7c97a41e5a00a07860d681fe82bf00141238c351e7904de2c38fe881ff092407bcba91e7903ce0028a2e81bb001439b40db86f6228a060c4df04a102d61d183628167118494d408f8eba0ae4067864b0b024ab203ec13506f61cc203ac21316d9007618c801c80e73c4c88c83d921e9018e12482471f99017e0028ae480b70f441a688328093159c05a402786ee001498e401781fe023200ac3830fbe4d4a004c0050e71001e9ab85052382024a002c017032e0d141a38007219e005400280090ae216042c485850af6437c83690e321b6016c8a487b50f7221ec44980270bfa17ec37890e504d610ac218804922c6179c6a090e0809300541a28007068e433c2c290e30b02437c37890e504d60f4c013857b21ba01249cb8374809300541a2800721c61bc4872826b0dde005c0cb80750a4212b432b8a5c804f0d140038347219e15ec86d858121be005c0cb80090c2a185c2f290dc802f0d141a38007219e0ef40318345068e001c867805f1f72005c81780731d7201f416f80a1004e429412a825b009208a40c54027868a001c75c800500b600240ff818f0356272447d80dd004d01f61a28007000a016c8a487bd0ea639a47fc8f0d011e032c7b5405f800a016c03e805e8143456c18b8374811f010c016407d868a001c03e8347219e04bc038858504d901f60398005068a001c02d91490f7a1dbc00a842b086201f43ae8ff904223ae48c28f6a80fb0d1400390e5002a01cc217842b000a016c8a487b911260d1c86785710ad64bd4299807d21be0dd42c2857b01ee438c86d86f113ba17ec13f80da80fb)))) (q (q (ReplayFast.packedGroup 6 0x3ff47fc80a720060dec800803126fe10c46ec40a78af200c600581f9004e026400e8ffd2002402c01880d1014e15f40b69293200604ac0718fa1049611cc05e40e3a53608dc0698287012102f605e929b201103460028ff9013200747fe9001014e15f4801842b06f610c44f340a7800a009c005900b1fd2026e124872b0e6e289c8a687e103f64602018d00b0062026c7f48005003a3ff472a800b013240046d28da90afa4a6c8019009070619f479e8217059200044758915144e148c44388ad22d61194120824525a2165c92e863f040205741fb843f26a1026e002800b20160924018809920024a6c80489f71e7900c60028e551ff200c42be90012006026430f4031a002002c8058fe91caa00747fe8ff906fa026421584310062050439892e48063402c7f4800b04920014005802702560844513400b804e02648008ff5001600c41e0804f04ba131411482df031500c604d9003004e40047fa804d2012026480580a71fd200c42c182c48063402c00e8ffd00623e8423990010136400c04c842b08621f247fc40a7803a3ff40188fa108e6026c8018ff5049a029a018c00b1fea009c0188fe90c36097c43180e3041d00c601390011fea002c02690090136400c33e8099085610c408182c5098a0844114822524ba229c455914d10fe1d4c018814102e604d40c5823f01a2024a018c027001640047fa84c50132026c801842b085e1414094803106ee0e7c05a84ed0b2e14c429a86150d8a05843094031804e002c094819706b6007c1da804100623a5a081d0010132009c7fa800b0136400c026842b085e1414218801d1ffa3fe40be845f026201f40a081928137009c8008ff5001602640bd804d085607dc90883a50296493495e85f88017400404c8ff5003a3ff472a800b0112013c2c38fa1047e3fa404d9003254a1ef43a58c0d1e79026e2bc800b9caa02648008ff5085e10ac013801d1ffa402c005900308320e0c03a90090cfa026c7f4861b0b060b1479e941b075a07c459880971f41026e00e8ffd1caa0e0c04d89be80eb08b4959820d09820c8c16b400b8afa40040138ff51e7a00747fe900b1caa026421584311fd2026c2bb800b000a026c8038075200a16d419a873d1c2a3b8a03ad001013210ac00e8ffd0862395479e809b00ea402480381031ff210bc28283a125ea14d4051410386fa2d3c07f86f7101e17dc623400b898a3e841088473001503fe0028103169d01d604d8e55013200747fe900125363cf47fc837d00ea3e8423981a32722340a03ac02720023fd41168099085e10ac05186b50eba4bd2013c027026e400404c801d1ffa3f5c01380ff085610c40af90031e7a084c0bf8ff9253640240a4845d088a01d49c78fa082ff1bec09b40ff804e3f5c04c90011fea161c7f480ff2012013c11f815f2006052444a87b522ee0b620afc579004d03fe80080271fea026421585871fd210c47eb801d1ffa4a6c7fc857902bd009e013900b1fae026400e8ffd200210ac21880ff201215f48018f3d043a1bfa07fd00101324a6c7fc842b086200747fe857d2006160c1bd900706a2203c8a993dd1dc5009e8058fd71fd2009c1248005051e3cf2013cfd720163fa404c9001085610c4013900901fe09ac80140ff9fae402c7f4802720123fd407f82571ff20e9479e821d05ce05040bf8b95047e0c5410542e7a016009c07f8021003e270c168cda10b65095e8058fe9004e402407f834b02fa095c0a08b95043a3cf212bd00b01fe009c1a58099200207de2178193026223320c9c02125ee23320bec099200208fc12682ed1f41009e80080991fea10ac218801d1ffa4a6c7fc802702bf400c0a4837b09de0d42013cff501fe057c013814102fe05f45ca82110416083417e868e804f03fc2bb90070326400404c842b08920e9c013805519d5064e00f80051fea057c800809908563b8c6d0866f0b664034324875c804f400404c929b1ff2009c215415fa00202642158449085e141411f824d0416083c7d086490d8a0c0435a8227047605f41d381f681ff39540a3809b026a1ef43da881322ee026400e8ffd200210ac21888451ff2113c173409b8132400411f824d04923e847fa842b0416507404840998136161c0c9846120160264804815f2006095c05e8ff48133400416880050132064c04d80ff02da484c026858304223fd480386a7059f16d40a7900481ff00747fe900b0326026c2308e552402205c40e916522d622d407f86630cf615f48019225063503fe72a900b0326026c00e8ffd1fea03fc12f815f1f423cf426d900281330b3c7eb815f2006064c230900b013240245f788b90fc6095c9378ff484af001404d84610326402c5f788af10f626cc07f858304ad026604c831282e3191466e86468133402c0af90030326118400e8ffd01321a2c804409981323fd47eb815f2006402c00e8ffd06f6064c8008f3d042648540b84099813611840af9003003a3ff41bd900101fe097c3c08431085a088401a900501323a5a140c0050d4d064e04d823f0502064c0b69329031e04fa0c9c09b08c200747fe8e55032640242be900324c60e0c40b881d103e21c445a82f70b0e402a17bc0050cfa4c642cb890105e3160c80341939caa026c2c3823f01fe3fd404d90012016092c7d084890afa0b44230801d1ffa400c931881722ca) (ReplayFast.packedGroup 6 0xfba163c0050d5d0b1600285ac857b001447b4293800a1caa147c0050e4d0a3600288f284ef00144754271800a0cd2135c00511d1099e002887284af00142ba4251800a21d2122c0050fed0906002872e83f700143d441f7800a237a0f8c0050e5900c601880ce83ab12d40ea41ef85222efa0f6c46d084507a6227929b0802136415e41e5842a064e0028a0c831307a494d4161899a45420aec1970329043e002860a81d7001434c4031847e0ae4106821108890046108884c8017002c0088009006215f42c485870b06400c7fe900b200e16d46759005016206b4994939d1caa1b4c1c19009231e0582018c0090022002c7eb8031201203ac11f810f201615f42c4858320063ff4803846d19d62fbc45788b910f61f8c93782511fe9043e00280eb047e00c48048fd7002209843068ff481d700442c38fd700624024008800b201616247fe846d0312402c7eb80eb200600c4804800b03ca00442c48ffd0b06401c236867d021e39540678ff50aa23e840ae841b01ee0ddc77183d925e2205c40e881f10e222d417b418982820622018c0090022064c00880090b0e402c7eb800b083616242c18ffd200e00c42da8ff5200a00d40d084310536381c79e8543109107960048193002105760ae858700210576805815d1ff106a60458e810121064e67582f082bb002c00885891ffa11b4075900308aa3cf2075c57d002102f68c48e06803b330c40e4011801200440a0801d0afe00147f4900705f21caa008c01d1c620b3c0084001800a000203bc323029e06b42d793a280233fa40058fd70022000c0c99003029202f480480771fea117410a8f3d087616349938b510a82232c25487af04ee02a428d916b11121dec100864310b608d203bc0bd20123fa47eb81932006052400580eb1f423cf42c68b51043a01dc5ca40bd800a02f47fa8fe91fae064c80181490a5a3cf205ec005003a002c0758fa10b0a3ff40ae80bd06ee273459d40bd82ba03ac7d0800b017a00742c28ffd08de06a41ae415d803a00c471840eb800a00747f48fd70326400c0a480ea81ef0084057802880233f5c7f4800b1caa051c07b8fa10326400c04c8ff5002240240ae8ffd070611bc40c86450c72191a0aec585003902660029388802339547f4800b1e7a02647fe846f002102667f48147013205720c9c579003903de00280f71fea3f5c79e82131caa28347f440f7800a3f5c72a8fe9028e0074075c62d01d50076002801d017a03dc0058fe92016064c7fa81311ffa15ec801839b049207b423083750b020f4c8038ee3080607920f6c01d017a03dc0058fe92016064c7fa81311ffa4a04218824923e6107c108884302564534440419381ee007480580bd1fd2002c20d81931f4211c41268f3d03da400c0f787d1201107be1168c39122205043e792e30f961ef42188cc083db45d49089289029608b428687d30ace0f320c9c0bd01ee0074005900b083601348048f3d0876057c7fe817f88da04ea0afc39b250200a4241852509860dd40f7831681ef402c7f4815f1fea09247eb80f720163fa40af8ff50492002c7eb801d017a4a242bd84311ffa11b479e821323e5057e05e900b02be05fc7fe41898b1a3cf20bfc00b02e311b448a926d0275057e7eb815f2006402c7f4800b1e7a05c433a900882e3001404c873882c34eb495b415f803a002c80580bd251215ec2188ffd1c0e21242a68fe8803b002c8058fe9017a36946d48e55003a057c80481611fea09240ff81311ffa15ec80180ef02a6035c33e87bd0f6a1eec068837707120e2c423887110f645ac45a827106ba16648c08bef0cc210c42f582ef08d6108431e84f524c904c67e9813082c3057c804816120063fa40b8817d825604b40f681890512461c1034171800a002c1088f3d0876504455341618af63ff479e86110015057e7f4804d01363fd2098cafd00af49b495b401d9fd23954805800b1fae051c79e81312012015c7f4814700160074801815d01323ff4236838324ae05c20aec0050cd504c621d821d264e16345ca87af0cb6231a071c471049a340c8d292e2803b0014071801d1fd1043e2368644817b3fa47fc80bd1e7a16147fe800b087215e4801837b1bb102f67f480bd021e3fd4805809b800a026a087cfd7021e3fe48058fe9017a3fd4124800b1ffa11b40988f3c826f00145134131842610e48f9410f9fae402c7f480bd1fea09242bd80f781ee400a05ed00b1ff23fa400580bd2012043c80181310e6a3ff2098c131047e1604146900682633fe4804900b021e002c80180050e6e22ac98f93fc821f002c804900b1e7a15ec3088ffc82074c3486592d0817b0a4c05e8ff91fd2040c0879002817b002c05e8ff8821f0524087807d1ffa0264068410f800a08fc105821116f61bec8bb8ffd013221ca081d00b1ff2002c79e84390af63ff440580e3806215dc80340d1800a156a05ec4391e79029e00283bb021d02660188581200d00c6005841b19d616d480282b90341009e002801d828e21d4439914d22ee04d49908a52801700c409b8005001600c40138f3d003a402404c8fa1048e1edc91e87dd229a15fc09a900702820b3a04cc00500163cf400e9009042e15140188099014e0074049809107ba4f0c33c401d858e00c409b8005001600747d08247004e00c43db81ff0afe099c803401d803a)) (q (ReplayFast.packedGroup 6 0xa4c3ab83d903762e9417e82850ac600fc10d8fc480cb24bc3d8869d070201940db80c5223a44940a48cd91d910316149819f1c0603120dbc7b1216e42d40a48cd91d65019634e85bd036e068401a829b00c90f7605482190af21a741c08577225642e470580c487030a4c3ab894910420f640dd8ba5050a158c978803f1f9a086e11f80e480cb252442484311c0e24bc3f090bd00ca0802062c92f116e1f843de846d03da134c0624219925e0fe2054c0a91e22086c054c21901520e0474181bd0f623c542088f12870315dc78a82d185e23c5a054c219015215ec16883810b023b12168c1bd0f620e042c082d087030bf4178911685a3448420891188153086405482d11d7a06f43d8838087834b4c1064381a1ee104487a430382924aea168c39105a23af487b90a707ba43ea168c57721f20f6c1e983031cd6050434683a505a10c0e14290fd0492429a10dd0f3060616142bd80dd04361ef41c08581226e06e489f43818b02430a10dc2fd050a4304124913a8433086410d858507023c0c2c28f1b0af63c4c1398ed487033c6c2bd85811e26052415c820d041e068410883c11e31086e787821987c6161406e87e10f7a16f434e84010af6108421e81b781ba1f843de81b704321f9c10a83812239086688d912f0373052497241b781ba1ef40008ddf1bb642ec85a8149265609c41a281b9036e21ac10c821b0e7510f62c28408884306842c085850536102485c91812255102617e90b51a3e4472200c0dd0f7a15ec2c083532232052437a813487f31ef415c80cf041a0fce11f82112292057617681b502b90f8e06e87bd07c643d40a482fd068a43e4108857f0eba43f497290a687c71f842bc90fd0722429c3f3918121f60a6c0d043918aee43e41a9c6f5050902a60548eb901520d4c867438182920d121a9c0dd0fc20d4c8528f6b051e1da4065821300d20c0409b92cf012a3ee411f849721c50d4e2bd803121b50c660ae82ec860700c42bd910a81db0f6c85c40c58492347c9729181259e19940a184a08153031407680a91d7e42cc7be83470af61022054c0ed018a07e4147874f1d7e3df406583e322222f7c88680a9070103b606280ed063209dc8c4835304ee462414787690e9e03743d883f907220fcc0ce83bb19b245740a4830287f345b421043f39f020fe485b4391a50e00d21a9d3f71d1d0c661f980c501da09dc8c4842108720c0e2bd8f7e81db09dc8c4828f0ed203743f080ed06063a3c75984390273084c09c4303899e134c266827723120a3c8b2876901ba22ac3f0831906a60d444ab83b507f60e4421e8303080110f617391e70c1235d47b084a500f61f9c02844019f0a145c8c243919f020fb485b4303880216048d4940f0da6458c2c285e106061c542ac854a81db03b41f9857b1d8103b613b9189051e45943b480dd11561ec418c835306a20fec4ab84cf09a61334221843d05ce479c3048d75094a2194413839101d910f621e8f8488870e047c0843da30a0e46108875c87030ae4a07431981ba1ec42188439086e3e1401a8f8105e233647c18149021b15dc7bf40ed83262dec1c840c5851e1da42218f7321e6133421c8ebd05ce1d548c290fb21ee084ca0782b9214d02a622280a91d060a3c3b484cd062e0a6c106821105da46140ce84390d96068478f40a9899a1a741c08ebf04ee1e341478769099a0c640658317018a0a6c076820d0422064c1768345230a01a40cd8145087a043405444459daa033c11f82850b023e0a221c27723123dcc9fb90f2887f010c1c18153086b342c1474429848e0a12213c3830b3510660a985ec882f092409b4415903e211c02b441390d61cea19ec3d9067910460a48cd8881b05041bb898880af015c703440b88620b9a150c23f0541102613b876d04260bb48c2819d0862110489a80352271100e23983d08767153414988870765100601a86d308621fbc1da91630bc2065c2cf8add05d90b46168801e87ff120c057801687870a6c1e143fd8b6a09c2053c5b5014d0fe621c83ec87ef1b4c11e434f8b6a0d3a1f8c19707e10fce0a481bd068a1ef430343f184220bb21f7d0a905fa3c021f5c23f00a50f96124828487c7110417343df833a07ea1eec21506710f6e0a383d381e64c4a1e8c24d05f10f2612a820a878705241ab820e844f04f40e4822704110e7e1cf8fef0b123ffa1e0c60326d622b21dfd18924ed0ea643187ad07c50e9e20992f887471d742b48aff055a0abe16e860f055d0e7e2c185811fcd0e7627d82928733113c940439788da0a821cac2490727084c09b438d8eba15a436f438b81ba0c52165c2cb03110e2606e830e848b065c122437381ba1f82130c261019d0dc610e834486db04543ae80f5019d0dae125813686c71ecc13843598376017a1abc23f01a10d3606e8bb681ef0e9407b43498426451a155d16504cd001600282aa838700140e142e1800a0b821a3c0050a8d0d160029160867b00142014339800a149a19ac00516ad0cce00284fe840b0014102432b800a247218dc0050cdd0c660028722862f00143f64315800a23f2189c0050751014e002805281930014064430d800a314a180c0051879080e002820285fb001460b42f9800a259217bc00518b90bc6002896085df001461a42ed800a2532173c00517190b6600285da85af001448242cf800a) (q (ReplayFast.packedGroup 6 0x4232280c24d112a446227fd12d1f9e10cc84844fda1be3ee4836844d02864392018c581006113de1b9918089eb16dc13844f3837616e402f44ed84263b52275c2a3058d13a6109801289bb16e442944db842610a6151834c80631624018904520563ba40b0d01d0b0a0f9482440318b1200c426d85890062058477b8f1d1e2e16e42c284b11e3505862148589006213740b0908b0b0a44ac124800b0546037498a41618b0a16e4138873d02c206ec68f932b09bf15ec88e41619f62423c00582a302c20b1a26ed091225a16141f2913288531624018842908eb3c7421e8f16885310a421e908b08ea080a214d091085244b226dd061217e42e478185b90376017c0a484d98af642d20a1c24d0635021e0a18086850316e418d828108bf084c7a8428ba17e10f485c40318b12131c26c84c3091a45442c284e1002e1c940189045205641241f2901c80631234215915109be16142bd803120da422c7539087069e4224145845e89b31614265c4c701ba1ef426584d7a05640746079044899711348479061088a3d42263cef700623ba2261cfa500623ec2260c24b20c112fe137836c83d710bc0f5842a897b085c81144bb9e7e08547ac44b9a72a25fc21744b581a24b0c14041ff849207fa258c00b054607c2257c04d090912962bd84a4895b09bc0d944a5a79a123423d9151011a10ac26f80750e4a117a137c75d019e0ae4112826f060a2e720d9c1b306d91286246915109c2005c392828b08f62332145c57b0da60a2c24bc2690981124609587e90259121e0d681e3029e178c0fa9398874f0e6c5e183a7246901fe246809d085e01fc0b142ab85560d4204cc301042204ac0a08098890b4f34246861d011910ce126828484b306ec167425384a60964219818b05ba03d2241c0b103161176114942084571aac00441b38eba033c15c822d04560a94194830503650a9e246842b22a24bd404e845c80ff0a9c223807f01e111fe12582f888fb0ed4770447b813a028a145d15106764f0c14586b888eb0a8c005446b8536474a232c74f051d0fee11f82f880b70fec02d4227838a089a1ffc55707fd1176246849088871554221445583921a42219d1c70865113608d803084d30a1c13441d584f20752224c24b042e04da222c24b0725110e284855d085910f606e8204884308fc142439181ce0e421e0c2b90781003604b800c88231d1c14744099f0e15fc7c143f384260d321f7c57f22250f8e89285b522550f7606e92ec87b700d48b18431126d0ece73985b51ce10e36236846f1f7d0e062bf8e76806300c4005421ba81e140c8d4421990f6099a0dcc37d0002245440a846125be21120dbd217051d04d60b286e3018b058c22386e0806300c406283dc81db02241b640c580623b541f98f030426105c10c40a3a2a21234270842b002e028ca0d83271a25022e2bc838c810b03cc9714065a2a2123427083ff119900ee051842a8063019401d8085036e00ec032808505260314018914d028e04d411f80cf216a086c27d90bc810b021406e80a50f62022c0a38b990b0a3dca045ce6f068e391a042c0dd010a1ec42f48031028e047c108875d0802429a018ce6f0062398a042c08506a600c488c40658076022c2bb857900c9022e01d857707e602160768e6280cb019473b83db03710196149914d0caa347c0dc403b81160194042803b036f03141c080a585264534052814925ca0d1c7c340a59efe0e5488e403b810a00ec2bc81b7174a0eca01dc08504ee1db401d80a5091e0ece2bb81b9a2560e547c140a5885610c42bb81b880770a4c3ab83d900750216149914d010a02941d985851f8221dc87a43b3852645340db830110ee0f8a052c085014a15fc2c290f905fa43d2052c293229a09dc3b681f908120294246842b0b0210c40dccec507da3e0a052d0fd037243d2042c0a5010a15ec7e0408585264534607857b010906de79783951f99029613b876d00e215ec7b982131d7a4614218842b082e0292045c06501160fcc7b080dd0f620fbc85a80c5036e052410d9327217a42ec1d986f306f642921f7c3ef1f6e2e942bb90b887df15dc149875706c225ac85c803b8376473c01d439188e609349c942d588e6093416a4183899a032201dc3d90ac60a14230803a81170e44045818307dd10062c090b887df160485a82fd2171060e032812f0eba0ae40678287011e161415283290f8a060c5df408f8eba022424685810856023c36f408b872201941f990a902920a4c06e83ef068a45343d890ad265604d408e8eb1036a08fc0cb819d032a42ac9e5808b1f6a09342bf90b0811708440458093010602b42479383147d0fce3ae80cf05720a4c8a683f287a311841e843918af60e44853435981ce2eca09dc6b90a121bb2054c14906b101960328f110152019409d43e1a786024a09dc13b22160f848898031216603141c043e182760f8488543f984b6062a1f0c149052600c48a692e5216504ee1f090b30526453409d83f58af2444a09dcd1f02750f861a9813b8aee443a032c0a900ca04ec1eecf1300623c0c1a38ed4827704ec10cc5791e3504ee6ac8d5504323c5423681ed0ac6245409d82f109a6133c1fa84ab07c10866236813b086200d478c86111da90196054821907ba0194062838104350f8e1098f7e870315fc88c83471f05086e2bf90b8818b) (ReplayFast.packedGroup 6 0x1b4c24b80072352086c1f0427b804e162466f908f023213ac8484139886204e47a8426fa46608020e9ce9d03a6255a101c5b7223d074e21c8f428383009c85985850b12444c84285810492443c0e085b90b6a4454886844d03c240fa0e0c0270b1242142c291130492070425a903e838311340f882a32229045e2bf809b22250446108832282031f8c79140a39ce616e473c407f82a6017a03ad08b0b724242032c0a321bd00c625d82130979009e01380310222019403f858502c615a42628edd1daa3c6c2bd843102023c641088f1324ba0e9c45585ab1c7901962bd81110062009c2c2806500ea3b72032c031004e045c08885851e36162477b8f131e1a093402681eb1e3225cc2308064822f00c47868111004e161408b875d042208b40058ed51d063c642208a0b1e2a16241374111806214140188f03022200c4013807f1dba162404c8ef6822300c432a8f0d02223b740e08f1d03a616e42c08f1683a700c47868f030caa044476e81c10b123bdc2588f1c8383123401885810b1210ac7418f17094210c40538f14822300c4781824b1aaa356401385891dee105c186808504060afc13d82eb03a61cec0f080090fae3c542da81c08063009c018807f02220a047db8569098a16140b18fcb042213e47e6857b086216241d38fc51f62394c92e8153114e45342c093131f910a06088803100fe0a042c28fcc85030444018807f0b1216047d883e51f910446013803100fe04442628163042213e421883a70502161473b83331f0d0a0601380310222058c2628281265e15ec2c0848704550a0632a80270062044403f85890b0212b2088c5810062009c16585890b0a0444847809921790446140809902210a068308f5108924232077c2a309ed00c62bd8581006203bc2c28063a25610f489940318b0203bc0318031025e16147e6912b0942081606e832b2249018e2c0807101de00c409780270b0a12b485e912b00c60a12077c58101dd070e7e785b71f8d06ce76585b71d85060e2db90dc81df19540778183038606cc0138ce300eb454403a84848367070c0138183036609c4133873d10f6081411f820b256608442428fcb1f8a34ec79742058062009c70a84af1f91070e004802701de00c40c186ab0646002c11683d103d506ce01380ef0062060c86d90df21ca06ec0e190dd064608b424284331f71060e0778031004e060c85c90b5217e06ec27981c3031305040a790b6830700c40778249004e00240f086aa81df00c432a812f004e03bc2568117894a009a077c0310caa04bc077811721723edc250814385e242da08bc0310136009a077c03101de044621990b881df00c404c802681531ac476140a387fa4372018c33b0b0200c2032c8b917dd00c60188589211610f484840318caa009c0188065015212fc013861b238e120a032c065014502a62c48fb100621954836826d20c2092c843908d0cfa1954013800b01ce02a472f831d08823d42054cbf5180a0a64905869502ee0082018c655004e00c495984a5001601d411f842f08c2162417c8fb080631954018848d0856162421884a120da42246008117022100c6018809d8b123ec2018c09d0b121304018409d8b1241b484590871cbe0c741788431006a4222018c00b01ce009c32a858917ea41b413680310da600d4218847d0fdd00c6843908b2112185c601862b272e3022013c57b0b0202a42c484c71e3a00c42c28f1b1dd23c4c77b81491e2e16e4138873d25c63b7404e8e3d01de009c78140a9815210842bd81b3015200c48208183209606240a184f31f4a054c04e8e588307060c0548655036604bc018847b0986081415c8652840b002c1cc929b1e86396423082e0830702a40d9902b0492060c825831b031316048224183836602a4820812f006211ec2618189208e19f42c0902b049204bc82284d70f76453445a82510cc2002c2fa8514815306cc2c280a90af61134899911d029213cc8e240a98af6160401881b3089a161410282a7089a060c7e48fc519c602a20c1c189025e002c329829b07a2060c21742058b0206cc2268031054e113409782051f6e3f247e782490501081621982c683670fac19d857b0b0216240d98031054e3ec42809090836716042c480310af6081423d81b2884316148244205840a0fae2c4901c840b081419d43c385c2002a19dc58909fd081666f857b0bd2002c32a8031040a07a42c4906121224234087c5b9021d081632a803108f6162410242c7a1723e0c2228fc8821f0a8c08742058996130a047cd930f821c32027c57f22660e2c89240318b0200c4027808f208a162480e8ee9279a108419d408f8062013c2c4857b011e422c88c8149279a0fac19d408f8062013c8a884cd0b1215ec044808f1e36131c77b8f1d1e260b1c2dc83c2811f013c01893cd067608fc246842b08621624245808f0ad60dd41bb8351101e204c8a682051c2a4242047c031009e1624047448ba0da113418d90e4809f00c427e90451dd2162480e85032092122c210804e8a073e942c48433203913f62c484fd0a0614162c28f1a8a0716142bd912b211e0bf488e44ff8b0a423a27ec58909fa3c5c78684c709ba3c7227ec589006213f42bd81b309fe14047d88ce30d423f12280c0dd0f7a0814280908a836711348438001115a1954067875d057206cc95686030da6))))) (q (q (q (ReplayFast.packedGroup 6 0xab672984a31f890a9e274878f23190a862be910a84f70dec1be8e6e837b033c106808b050e08f20b0c5e902c206f413d812f06a6131a13dc5e907d6028212cc0010d9d06f621e904a82c340ac05081bd0b12058426341bd837a0074013843d207906f681580c7a07e412c0058f430546135416c81bd04ee21243f0878d2792031c03380128143007481b408b864a0cc415682dd039e098407a401da08a09ec00e800b01163ba412c901d174a130a045c27b003a033c11f825f05263ba4691901c803b007482582a71dd240740458fa5174a002a045c1bb014209ec04482ca803b0074150902e803b028413d801d03f20d8412c808b00c9096615382b904c247ac167401d86c209ec0fc82d500ca09642bc904b203a0a9c824801d1f490b562c38259054e0b3e82489d31f49096613d80a101120b1c825901d054e3ba412c9048858f218c12f820f27c24f2c1278569047909ee822827b20560a8480e8ee9054e0b24142837b04920b1a150c2a705920dec15042cb859e4122163d0410af24122150c57d208109f6207940684f740bc050827b04fa15e48208ee9125e02743de832b0706410c72c8587026a135c7d242818cfa2e2a13ec0a10016412481582a71dd20d6413e8fa504ee11843b6842f253610ac270904708623d0c00b809516d1098e91e8f428143411481f82a101420a0406782a7047e002c131846f2726039c7744263819e08fc16382cb04c63e92165cee9203a0e5c82442c7857247ac7d24281854240aa050c0a1207d0076239824d003a061a050c0a105020d842bc806481430284140c58705010afe15188a8856f092c5d142a1a07e0adc15081f9054e2cfc410873d0b0e135c77442b785423e942c382a7203a3ba40dd827d050a0a4c230823f0eae473c04942a787b23ba2150d03f05034124236827d83e23ba2050d04908da3ba482580a1203909ee6cc800884df0df4128915306d24b84155421b885e10b410d82ff0a1e2c7a11dc42d121610ba0f8c3d90ac5070602193430525063606580c281d70a8c075418987b21fd20a8c43b160502861ec81bb04f902361ec92f080cb40dc820901d00ca40bc046903f06f63d0c21c8dd8811b410403d902e80cb4074820902b01420194046903f02a2412c15c820f047e0ae42bf904908da10541df87bd116e20740c64151814240ac032808d207e15fc824814d88da297c005408da03a0e8c820904b0b6e410c2bf904903d2411c74e800b1e8609dc06582930eda13ec72c816502c63ba49e684310896111c052806b04763e9404a84890119019680e9041208a36642da90430572162c0c08fa500ca39640b2814d207e11bc06782a11dd1053606781630cee111c02a40579092015a09cc4d503d904063c18f4881d7135418b40a581ce0b52050c2f7203902761ec82c880f70dec028401587b206ec00a406582a60e0c2a6917b14a2221c2f9859a80c30e0c48a4051851e24548b280d4800f002c0038f03000e014403d902a80a3001c2c4906100a20e6c0e08027089a42fc2af858106ba42e421885b910f1001e2c2806100a215ec1cd81c100ca0d742c08431013a001c6cc86ab06464cbc2434007838201441cd857b00c201942c0835d086202745e18007225641242da82df224a4e64191848722ae0402003c1c100a20e6c2bd806100ca16041ae8431013a2f0c2868249000e029409c8027249a0f3c272838f06e9001e218812f004e3ba482282e50b6a130c821800707fe116204ec44d013a447478d912b22660524279409d84923404075406580a201841cd81c106ba1604218806503820144030858107360d74218809d014104e6191848702030b7406983a6814b15ec5e1858105be4e641cd835d0a1a10c40139157079a49342a784e506ea0bfc230864b083e461c4218ed90d7d02861cd835d086216045e182710d0e21e43f18461099a0dd41e7853d0d7e0a6c15b81f104024124108891108a50276226806584e221e439e84d51e3a44cc68f912c80c3161403280510af60e6c0e080270b12421c847835d1786160413d8431180242240b28061211a0274609901d02be3ec204ec26f210d0186286845100c21b4c1b783750a5e0bfa032c58500a207042c48065203a15ec1cd835b0b020b7c9cc835d0a1a10c4013827b0d0e11841ba80a1080e149422c9157079901961cd825704e21dbc42387e302720d72028c05100ca40ac781807b8b12418417b84010b6a06241e9406580a2070485280270b124184226855f12e621249fb8f6080a316142bd809d00ca0294028810102a203bc8254051838201ec1b08e171c36137c76482d9109220547c3843927ee0e143f7841f09a6133c1db80508203027434e81c100ca040405281510299074e4698f1682a309240e08417037a08443de8caa829b09246dd8dbd20823ba4142805309ee074c4348151029a0a7c14e8800814b15ec05240eb889a03ac88f410185ee0272032c585013a438c140902f21c609240f081010b020192140c249089a439415191810fba15ec8a6889521b502762c2802705020ef40e0807b013a162480e82df0af600242c0827b180242240a781ad0646001c0bb92db27390a0600483bd0b1216140e0807b1f62009c84785810af609ec60090872112001c846843704df085433e925d128209bc45580bf0ede01bc7a84007806a) (ReplayFast.packedGroup 6 0x43fc2a482638b7243e2113c43d21bd086e1658008821f15f408741fb88e206761fd800a821f1624030810f0572089c0abc75d07e20652087d0f30b0e043c08fc2b923d63f02087d0fb21ea43f43808f72820f205441082f481ab098c8234073a09616dc821406180e600ec2c1801c80ab085c2ef403b80e6015401d80611e1a15f403d8f1280c3160c01d806100d2152478840699e3a16e478b406180c200ec0398f110afa01a205fc8b505360b52034c069017e00d42188f130f060a9a05fcf171e263c541bd85b523960aaa034c57d1e323c4c1bd83ab054d018601d80551e1900ee2c1803b00e601541b0899b214a15f4164837b216900ee2c1806100e6015401d857d000220540348003017e035488c40bf800220841ec93dd023e3dfa034d0df03e2118413b876d1d72002c215843107da3daa030c58300e6041c02a803b0b0e24bc00087b1104202fc005806100d102fe05f8f7c80c3084c005892f05320182034c2770eda084c5cc8137028208fc09f8069036a006c19d8095096601b2083c107216e041c039892f061e0c9206ac37b01aa2452083c07300aa00ec0838583021e075c0018f81023f09dc3b682930eae24bc3f087b10b0604bc1098bf3173204dc1768201028208fc1748275058207642be813f0592002c0da837b00d24c5c6c78dbe821f160c497830f021e084c7c1410f86721ac44294107a1ba160c497830f1eda0d4c75d40bf86923e1a059cbf721b901560598f030b0602fc059803b00e60d844cd814300aa0cd44aa40558592158c1bb846106ba111c0b28054817f160c05980732166086c85c40b38b0601cc059803b017e041c78b800b0afa3c4c2c38f1b021e15a478c410f823e043c78e411f826a3b7417c8ed4820f02cc78b8f15033a3a0a059c583017e00ec0fd800b00e60d841f4857d0b0e0594001812f020e1bcc05980611f05041e0058009125e1f843d885bd08c6041c8948e0f1c16446410a917124de055c009811f053e0a7413a8412820f002c004828f0ed224bc3f087b105b222b41ec85b9013a0ddc1ae82390862112c22380df056e08548b8926f0c12048408f8cc7170a0a7c14e827503b216540838dbe856f44c47c2851705f60c8466241fb80e602fc16c82710016252449787b105261dd42c383e3056e0d641098b99028215a403485a51d2a2f2c7e3419d8b6a067427681fa854f161c78d40bf817e3c442c180bf0afa01cc0058f131d063c5c1c48f151daa084c1538f1d0b0e0c7478d8f19284a4d9418643599f020ff47c141898afe3e1a05fc58300e60a3c3b480bf0016443c75f8f7d013a032c109837724d601ba05fc0730b0e24bc0008057001644ac7c381891f9a1f8410982010b0e02fa1a9c21306710d3e85b85b521710cd685c85b9217d015e410805686670e0c86d432f83e244b2193c47303e10ab6764857f1d89095e1ec91288077095c01d8f0284af00ec731832500e60f641b3857d2169086e4a48821011a161c85e415b92922052059c0b303e102ee1ec8b4680c3084c4978137047e1ec45cc8257028204fc0da833b00d2338a01dc03b1daa00ec2be8213068a38f40ad8f128077160c005821b00c201cc05d857d055a0cd4230803b085e14d46898017064e1c9405c42ad9f1a39241978f8a817701cc10d8213068a0504034c2930eae09dc3b6892f0fc204dc100823f027e06d40d4809500d202ec065803f07b23b1210dc00b00e609dc3bb85870afa0ab419982b704350ab62be8587042624bc3d88b99028204dc11f813f036a0ab419dc2930eae111498b83d922550cd60f88f8284373ccc71f832f1e690186039821b0016252441083350b0e15f419d8060869302347c1433b925e02fe3f08349047e084c13b876d0f622e640a0813f0352025403480bf019607b47644335925e1f844a488210402084c2c3857d00c30ccc046846d1f2a018472643339f323e74728832f87b20d9a10dc21b00e507061ec81c08437002c4a488210b0e086c7e6808d1f91086e237821b018f07c4895407380e60cbc81b4073865e40ac013832f00e6031a197c589065e429a153c4d505460a9a197c5891ee60cbc198c4db00150cbe2c4807321fd0cae69d847718510c962c190b8863f001c731431b808610d2186c21723b501ce0398589214d050e0a190b8843711c423f407380e6162481b40738b12086c039832f0afa39ac19a90f480e701cc75e800b1ee6084c2be90f321ea160c18d90fb061a0c7601a81a108620a6c5e0431b842610ec8c2876f1156497417f4073801615a404182391e1e3af42b48f73019643ec2c18073061b0b841ef90f680e70fa42b4857d026a1b8c2c384b901be118c5a08b851716039c039867d1f99086e75e821b061a43ec867800b21e63dcc21c8213230a1d543b790f705331f8461b81a084370c6c867800b053208442c38f7321fa0dac2c18fc121f215f487a834f21ee00d4369821b08622ccc2668425047e1e1c049829b27861ae214cc5871ee643f4109836b0b063f0487c857d21ea0d3c87b80350da6086c32784e1084a0a6400b431ba1f60c3675e82150016161c8678f7321fa1104614876f0afa22ac92e90f485ff161c87e400d8e92003217cc47309e10bae0b0904485cb443c2da910c85c345bc87c411d823a0c7c09042d588da2e9a167c16120ad0b2e88a85b9221d)) (q (ReplayFast.packedGroup 6 0x8940bc812a81ef441c1c59100804703dc011408f9d7e3b2c7638e8f09aa023a066c0cd249a0d7a079c96910da0d7a078cec3023e3b2a00dc00b00361314112822902c6111c026812f02220ae406781eb279a04541e086bd061219cc21280f301e20a92088c01b098a0844026811102c610c410d411180360884262821102c610c40888172844313141128229009a06b41a0814f2746044c2d193990c0a062c1598b9c8223058c2188111023f1b0c2db811e84373e140878ec682e73e240878eca823f1c8413341119d863e04087c26104ed03ce16f84c5044a062a00dc00b004e006c02690cf21f6009c75e8f730882009c13b89570eda43dc0888c288037006c92282b9019e1d7411f822d044a07ac1e083090316069c0ca81b501e5006e00d810f009a438408f90e102e601bc1bd911a82e701ec767411f80f63e5a087c10f009a047a087c01b021e01347c2410f8036043c0b9806f06fa013473a4173809a3b1a087c5770a9a09dc45c876d21c2439475c90df2566004411f8461067e03b62bc90e2803718cc10d810f248a0ae4067875d044a07ac1e083090316069c0b98195003603e407687c483d7053c5ce80f904fd043e10d82210c66047c14e82210882086c319811f03d60adc4bc895700f60ed488b810f1dc1088610d8633023e0374004888521b643940c185b9035a0c8c0a793a321be15fc0a086150b32438a08fc02722ea0a8416f8229044a062c159820f04b609740f58221023d086e10d826f04f6014215bc1eb0d123b02137c21b1d723dac03783331cd1086e31982a104360adc1618f890b7209bc72342c38aee3e0a15bc633054215dc15b806f06fa028c00442b78c660a842bb805106fa38e421e8e3a854315dc15c80cf0af20db45ce827f029d086e7b58eb90aee09dc3b6801108c2086c786429d80f63dfa14cc18b06860b6a037c277122a1db42308011819610ac2178431099a01bc008831685231104505428384ba0b0a079c0f32291043e087940c823f10b454f811e84d7032c1af835d240e0ed41bb8631246e457420e85c31771008e0bd920d22ea0e9490892892562008a10cc26b22c505462db821902a109ae2a9845684c31db48c241838306439212fc5b72229095e80985b72021094e159868e849f42dc2db90be848b18bc9cc85610dd63b82100c29304ee45348b582008477440c73d8fd12282077489c42078e1204ea100c13308d6080209dc13b0d7d080e73b911d087e3b220fdc343050507e6101911683d344cc2db9124838b43dc2db90fe833f09440cf826a81ef05ec07b41c186ae081a0cfd18922a61b220ced12921f639d476381bb0381016e255805a827b1b8c1d0411f804e08ea087c561088503662d880048077046c01d40d586f61a12064c005098d02fe21c8258811f1ccc4248c0a80c70ed4122401d85d600742c09036803b023c81f8005203a001406a801d06c2018c00e80c92092043c81780d90492067c15487dd1086207405f9180821f092400e85772082067c3ee884323020a6c16a8415116d0356002801d06c2018c064904b209211b412480d481af032c13b82170a39035637c800a811f009c0479036818f0e0c06b408f800a0074063857f011e407482482490ad20dcc06a40c7804e40dc063902e81b315dc82040c98afe0072047c08f2055031e00e857700f64102047c005003a009c0fc80638aee0192030c019005100162c182eb000a018408f858308e900162c18061000a4f340478063018e3f2406490df0afa04f43d98107223103261638060818f01840028063011e4f3406380c90bfe118446c881722ee04f2064cce312a9031e312810e811f161c002802707d203640318061279a002c49787b1021e031c230842b085e133404780e701920a6c106932f226644ac1ec8c2f0d4630b206cc063000a0364239800103e2041c2be911881b3018c239819d05b20014030819d011e009c1f4806308e64f3400580e7065e07147c1892f0afa274c00488ab116e07a488c8257043a03620e2c3d90de230ba0cec19d00c7160c031413d84be093c1d48455041d018e09e8063000904f6030811f81ba1ec4087c0cf0eba0ae409e81c480c7009c14c4005823e3c442c1811f021e00141658954800b001408f8062838b462c0ca406380c2098488940058b06043c031811f038a0b2c88783d9000a0a820e2c061023e043c32a82b6833b11cc0ce411f83f6047c0e28f1d0b0e3c6c2c180690591071608f8061038a098478d41c58caa07120fdc29d023f161c08f8063038a44cc2c184dd225507162c181c4823f160c08f8655038a002c2368a5f065d071603080cf057208341298211038a0c6208fc583023e162417f411f8b12018400581fb023e3f040f6825f052107ee0fd84e7019e36aa0f6c26321fd0676030819d019d018e03181ed21b10bd612f80ce83db018c786858703d90b2630c800a83db043c03182c9016e07b487142d9a1be127c87242c98b06018415c91eb071a086e0f890de80c7043c0318583043601842c38f11056f0ae48f58fc3221e0c9c88942a78002445427a910c8523218c107829106c60ea2148c25f08aa0a440d440638b06043c030858700c605c478d4063854e05c403142a7857247ac0b880c708de3f3214ec5891e1d043e2c18589021e43ca14cd0ff04c60022087c589021e) (q (ReplayFast.packedGroup 6 0x3c00c8033214e42cc18f8c4109b1006601580290066006405c81ad0882003c0498eb2803300ac014800f0066110400c806d042e03c47618151042e1764070406d9d66255c85b4019801e00ac8598217003100ce00790a51d72436410b80f6805300cc014800f00da42ea019c0330053003c014403380fe00cc040802b01a2026421d8217021e09dc1a6809b140e1db48c4888916d24a3432184a90a3608d40e8847881a34434178809b07de443a040c07f00563afc75e857b1d8212742c28ec8806701fc007802b214e42cc2bd843b216e0bc400490b90afe00ca03fc02b00fe003c04080d1042e034c07bc43b01e3043c00540e18876085c2a68137069a281c42488ad04864a3432184690d8e1fe411a40d38466026c1f782e481a3003c04082171d7e3b0c21d813101e20ab42da82d7034a2e3c0fb4081a166184411990bd0afe0d3a03fc00f010100ae03f802b01730c8c10880aa805700ac03f806da246026c897857f05e244a2015c07f001602e403680d103c208fc12382491d2a3b24247937f00562332036c06d01a3085c180810f082e10c422090e326fe3ee2036c0271d863af475c844100da02a42da8577055a042476040b9801601fc10b800f01720344087843106ba0d7c13e842c81a33b0c17b86b10b6a15dc1568ec1052e058a066d20d02f645d41d281ab01a6008205cc1ad064613444a88195046e0b7450b80af8c0a178a055c14f02820802048c1c5001101fe00790bb00fe003c04881ad1d66429422080938016043c108812c812301fc00790b71d6642941dd8978810306b40a784d106fe065203fc00f2176003c03f8081035a0c8c2688951142e08da047c34f0465020603f800f028501fe0078081035a0c8c2688951173a08dc302807e8103009c00790a70afe02040b184310aee002400780331d6a43347fb90c7021e0e741088e65024a04b448881ab008e0092019ceb3217a002c85a80dd019619f4455828d0c7a1d442e285c7006502060078081005306b40a784d1028200a2040c00f049e0bda036c2170882099c17780ab055603fc3b4837b03aa01b2011c023256901fe16e85e280470cdc96e8490801f04bc0078023057211740d68b9d041e04a4182828903ce03e40e74077844a0f2202bc15b08cd008e00782b90246003c22e82b90276015c02680230e2a23e408540238046003a02bc309019d013615c845d0276183c3ae8195044a069c012c2070315008e1e08673019d006e15a81788033002c888910d1efa0a4475f400f809a003c01181ad003600640128057001645b4147827722ca46249e491311f1239e45a7805f8af643fa02bcf7d222225e400483b5255e0b2a012c01b001e008c00c834b08b606b402b800b22da023c3f783b51dc24efc91b83af004a282202bc00b051e1d1c0478e6d221610647884023835a0b7c08a920d025a08a49d18299048a0acc0e68b9c8033003c0118019001e06b4191812912a208a40a081fb05662e740da8a2b026500a60488b9c8047006c005801921b2006c0d6822303e60c8c094857b0af2254403b83c704524e8c05c814100520d7407081fb0c2a18842ab84b705660b2c386801701f6443c5ac851f099243ca00cc12f035a0c8c09493a302264ad2007c00f00360a9c005916d011e255c12c9126801f003c03f801b0046006c066805f022a0b7c02b815f01ee005c0578029003204a44db819102f2062a02bc05725024b1c1d34057812600240e181e90dfa071402b824d0ef2020400540938012097c12b81c303d21bf40e2913d014a44d202fc11505be131411482830315003e007805f00ff060c004405f80fe04a40968951028208a404981750316017c15981948127006c066807f025a04bc09492b503ce024c115405f836a03e4355805e80ff01fc2bb822a80ff04bc03f817c812306d41ee407f835608940688225034e06ac0c582b302f202440d381ab044a062c03f823f04ba002435581c303d2160423881c5057a10540ee8f9b062a3e4a03fc22b0b02006c06681ab034e08940c5807f04560acc2bf80fb00b20c443778009038a070c0f486fd08de09345f6856e812306ac112809101a303e41154091812239ac00485810765024611280b9034e06ac0c5801b019a0d8406881a70356062c159818104b603dc04840d186c2033403f80d104ba0c1c11f8059001207a437e81c3001611b41c880e7154a1aa205cd41d017207f41af40f7a7b212641ae40d186c2033403f80d10d56067c72940d1856615fc07d805906221bbc00481e90dfa070c005846d07222a942b7400f80364364007822a812706542c08172801f006c007858101ed003e00781530222024c095812d02ea06ac0c582b302821aac0e040938452006c066800f0222034410d812902ea062c159825b032a4bcc0ef92e90125086e1148111034e062c159817984b6083a068c179003603420bcc579001d054e2bb800e81a308cc0f486fd0386100c12b400f825e05f400d80d10d56003a03fc49509361592007ce6d221609448a9826710e209c439e874d0706054c03f842715c2003c2f98f2081a30894114801b06c203e42bf80cd02e606540d3818b041e39b41b0823f04b608ec885838302a626fc0f480d082e715fc112822901f20acc90e818b034e04a496686130a9e0f9a08fc4d50015045611289108223) (ReplayFast.packedGroup 6 0x15fc2bb804f0c2243aa027c21d089a10ec0a48481264e150487887af22ee222420286a50c85011e2c0857f0aee160c023901b1fce41ac83f908321023d3c752821d0655011e2c182cd0aee16042bf80471d46406402e9074808f011c7ac8f531eaa1cd47ad4047808e0dec1a8881510221dc48c48889009e428c7039096809f015469d804f1d590156018821d00c9013e69d8c291fe1011e7f5909321363aa480f909d284a08744778c28807b417c7f3906b20fe420c8408f4f1d4a085c195403b82c24082009c03b20c2004c2c2803c8027422c009805520f601847a88213008e4214027908d0876002c0878ea6809f084c02740479ea21bcc005908d008e3a9a030c03d0af241b4843837b013a3bda02ecfe505ce3d3202ad07b07124222009c075212209c43f1845f0026002a023c6db05cd00f608d800520c2046c002803d180201d402390891ea2084c02e908d004e421402a800a80bb009c027c00b063a3a9a023c11b000a00f483d908f2116011c7d8824b009e1f7422f9146809f11cc8a988b11d22061a023c11b000a00f460090892116423c83d80751ea2011c842804f1c0e509421880352119013e4219153011a3bda023c11b000a00f4600908900ea011c08d80051ea2373483d8dc920da084c4a4834505da0d3409b81b9020e076413a82c11165011e09e858a807b046c002803d000e397c7a882710f6630642bd9086807b046c002895520f500e60a48028806f003c167402980a64c841a24025828e0df42778351086210ac2309183240208fc40b85d5041500660a481070f66199a00ac1932642014a007c015001e3d8405c8015003200242bb8f0a8033005400c80090b023c2a00cc0151efe3a3c7c08f730032036c7b54019802a3e04040800f002a3d8400c85690afe3df40988f86802b00542bd812f001e006400a8007004a00dc04d8028806f003c00a80090b020d3a014c00f002a001c00c812f005215ec0124029802a16042c28205225500960d6814f025a4ad40fa82310652079c81d82bb1739005600a8025003200a401b8033007100de012802901720242014c061004b005400c8029007a00cc012857701ba1ef43f092c1001215e41f1402580320054014803d006600dc012804f0a9a03740048821102a074c02393dd061e445a027c07f1d850096027854d01ba20543de87e125820092027c5e901ba0ab43de87e12581011e8908bbd223100962bf8025177a449201ec029017200f43558232807b00a405c80dd0f7a1f84960804e806f00a400a8037008e437c01e80190066437486d833d1e19011e00a90e50052005401b8226807b026c076403781ba1ef43f092c10afe438a014c0150032003c01b8033216e429475983bb007a42d400580291132065c9068e62806f003c01b828a807b3acc06d90a4806f005400790a50aee42d41bd8973102a0d4421c8107216500ce0d68035043206b48ab80c10a22458a012c57f0aee447200ac019001e00dc00a90f7214e3af419185690422002c87980eb063a43fa00ac019002a053c2b481410172003c8598f0300660f4c85c4015806e003c85b8025221a04c48928579222e003c85b8025221a04c4892857f22420a348d98f1503ae00541e9809d037600f42068e70806f017401b85bd0073026c00490fd0afe0b8201bc05d0b7a00940498131006e15dc2bc83e300f100de02e8025011e024c0238037223216d403c403780ba00940478093008e16f400c83e905a2037421f80790fc20ecc16f806d0c56002c0658039032e06ac01b802901e617045da4039825204b40a0821114a230dc60d403781960a343a88197035600a401680f30316170401c803716fa0c2c5a94047826216f400c857f1c363c6c1018079051a0b7c03681e90ea2002c1358431021e281c10884cd025a011c2d440938126442c04d83f48127045c887833d1e21023e75f81311d9215fc2bc807f9d8a3b0419e8e8280db05dc117405d80ba018600790a680bb009400790b30066003c2de808e806715fc015c171217900962b480198056009400c800f025e008c7c0402b803200ac00485b501361022015c00f00323d82011c1ad000e15ec19180230251009600c8f85003200940158f730032003c7b58f61086e2bf40368e8f1ed6029c204402b80323dcc012841b0066006402e802b1f01017600780191ec20b7c0d68165029e0784268805d047e091c0ca85251e5e01840d4402b8032003c7b081311f0e10242bc802b1efd009600c8f730032003c0128f6b1ec225bc03685bd1e163a3c1dd85770d063dfa012c0330032003c7b080251f0206b403f857f03fe3e1a012c019001e03347bf802501033e0c015c33d1da9009600c800f1efa03347bf857f1f0e3d8412485bd05be12d40ff8be30356058c005844b088e3b540528f2f0dc206442ac8025015a00aa03fc1ad0646052c243895125b501b605c8f80806701b400c80331ee604a40a080191d1e391c7c186d51da901b60d680191f0200cc00c8f7300323a3c7238f83061e1d6c76a83d9185500ce2bb8019006600642bf8f7300323dfc00c8e47018e3e1a019c00f1ec100ae0bb80b5004100a6232915c803300ac014801922223b1c8708439001e42ec05c89572245006600c8217015600ac01480330882006410b80f10032085c76182f1082e0ab200cc02b0052)))) (q (q (ReplayFast.packedGroup 6 0x16c216802f099a3f8a025c0cb051e1da43f7806b0772012a046c16502c617e41ad4077806244b40248259086210e486f928900724462036c403223215e48954061806233ea027c01d009e0cc4674404f803a00c400280751f12084c0348417226600c489682fd0af2447a026cbe31f0101260518031809200c40308177066e07bc0954049809200c4007806d00ee397c0468091011e01340038207001e15dc049804f0ad241b2048c1ab001602440964093a0f63a9c84480db210d0246007821104623a9c8468f51021e10c421d8441210a058c836408f831603e40ed408d835a2e7407c86d9015d01de018806d0092003c02a8e5f035a2e7450b920d05b604b40e79159060a033c11b406d8062011416f8061806201240078e5e809300c4024806102d6053c036406180620124058804500c22e74036c5830765018605881c90396062c50b83b2808b0ac4022404981b205b405893292526063c0c5813f04ca0122018c061006201e403b806c8103004c80e4077803a004c002908721160154064801d0572002c03b907b07b2083c106808b042202040468fb102ba0902046c055026a01ec8364081841e0834143805680ef009c15c81a10379015e0d0823c806301e40368077000e001483d8031000100f60028f5080630184002806d00ee0204005803d00ae15fc09a86f30dc6118c753803101be02347ad836b1e55023600280310472032c5c5808d203e408c33e9024811b09b40658b8104f21c6c2f48bf50c4a2d040908b99020a0bcc0cd81990e7636fc3eb8591037e2e243028b7080af15fc80b90651e9641a475080cb00021bcc37184630472419c06f821d050100f6030806d010201dc0058005000e00f401a843100ae41ec06a908680af001482e90191e9a084c0878ea2807b01dc003857f000a41b401e90871ea2015c8464081800a407403b807fa11241847a8821300fb0ce475340778572083c106828700ee0abc07c40778572055c00e406d800a397a030c0050aee01842bd80a100da0ae42bc820f041a022c07a828707ed01b6226801280c301e402acc01211101265a28f39009245a200dc01b23d6218c1698168808f003c03c40379f1216042c2857b006e447c8998273007242fa015c2fd1e3900062bb857f009e01dc0008055072a0d1c88e4001809e003c00e8001009e011c030857f0aee1134036911c8003013c0238061000215fc01c802a80ef011c0308189009e003c00e844d029a3e22030c0610b023dca030c04f0b0215fc02a90fd0b0215dc030827321e901862c0857701190156032804f8b06000402380610afe05c4847404d809a08b43ae4047809e15fc8898577008e0a540404047801e00742bb90b30072442a000c00121b200042bf90e3000201542c0804700ee003c816844d21ad01de02a806500020154226846d016e108a023c04700aa01f40a4807700fe11b400593e5108621048a6917709c501fe2c08001219d01de2c080550002433c34e80b7214a0afc0054047800215dc86d40018aee01dc885807d00aa15fc2c08077008e43cc0008887102a05241bd83510b3a444c218938b0f5601fa040c00f207d01de02a800f003a015422680770afe44cc00580bf1f0d01de2c0805500ee15dc0078081206e023687a8039214d02061248f73001e0e4c81b407780aa011c236807706f60aa492a8817086245dc438807d00ff2dec0a482110b3a19ec328407d80ca015203bc055001e01dc03cc44d003901de2bb806d829a447a032c00f0039015602a80618b0601762c0907a80ab15fc2c1804f0aee41b484790871dae1e0a027c5832109011e2c0857f0aee160c023800f059a013c02a8f591ea63d3c7aa8f5b177602f440840558b0615dc2bf8581008e013c00782cd00aa426c85190970f06420202ac5830aee15fc2c08047009e003c166805520fa4264849867d06f6119c155880f1022454c43f88890346165c2ce925d0c7a3ecc2df81410422085c84a812720c606c40d7807707f2082a02ac5830aee15fc2c08047009e003c16685e900aa3a9401e800f20fe420c262821106560e7a02ac00f0aee160c843800f0afe160c5dd88112312381c847404f801e0b3483a90771e9a41ac83790710cfa5094236884310821a1c8a988b110f6498c5f7931924ba0c3431e8e5d047e084482e869f1222082483c812d02560ad419640478b0215fc2bb804700ba015481690d121a63da402790d480bb011c02e806100ca007403684410b0215fc03c848121f901e62c0857721e901b600e821d088215fc2bb86fb0c224472032c061088216042bf85770b0601b4828904d02120192036c4410b0215fc2bb806d1d9a0b9c807406d843a110424086fb220901862bf857700c2413c8a0913904e6052401490c480c310e42c0857f0aee01848a1817f221101862c0857f21f610e41bd8365225d01762c0857f0aee01747cb8f771f3e3e3c236916d0f9101762c0857f0aee01747c58f451f223dd40a4867d06f6167417188870422129c39e8303041501762c0857f0aee10dc02e8f4102023d1a02ec10d086e16042bf814900ba3de437d807d0422085411f820b1ecd01760a4844d086e1604081837b1ef6096479d40559ed6011c2bf805521da43a4819844d21de04e47fd4055808e15dc02a903121ce05241b840558afe0154308903480ab) (q (ReplayFast.packedGroup 6 0x9fc5ce40198006001c00782eb089a006c2dc8f8921ca0064147911f0e1e017a00dc00f05d6113400380031f06437c896801922320a3c387857b04c500660038387036d005e8368003803600c40088019078e0f1400180c5002e3d447b98f7d0b0e05c47c3401b806a00b401780030022053c00d802f005a15f40018011016206b48ac802a806b160c016c031000e00641da800b005a3a9a017c0310032000c1da80070016001475380cb051e1d3c0178043019100c60238003801600c467d8003001600c400b80350ad2000201ac007001e3d0c2bb8f7f032600a44608083087e071a014c007028e00a2018c00300320ed401880070006003c00e81470326014c1088213047e082c7594031800e003c06580dd051e1ec43a7802f003a010c0a3819300a62e64108823f04163c0a001c00300320ed47538f510016001c016c0cb051e1d3c01780431ded000e00285830005008e0e58b9c800715f400b801100320f140038003029e121c191932f05ba0d740b483b104ca4dd200bc581002e008c2c480748047004400c83c70b02005c01382cb0446001c001812f001e00dc6cc80df19d2047c0a38193140e019c2bd818516c5005e023801100320f142c08007000600c40118589203a15ec1ae8487064600b4a0e855d002d008e018801100320d5401a80390b1240740118010807300c400885810eba033c15c801d011608940f5403180221604013811b00261d7406782b90116095402b402d89260d741ba941d01d100661af8011003200b4018807506820012018c02d003210c40188005007200640188005203a00b400584310022113c2bf8f51240a4234173809e8073421408c8a06806300b41a08010805b00b4000802d003210c40088031000a4074009875d019e0ae40c0821104d2068436082c5211a22ac321403183c60042016c02d00221bcc01380310072078c050403982360012018c00b003210c4008908d1ea2078c75382e7007500b622380110dc61b8400c84310c4617842f286c1032e00b408d8007002215dc2c186f3004e000c1d1811d0f621ebc49788890106190c840402d803a06b40084019801e01e4003800f086200b400082cb1b32051c0298193003208fc108820b066900660038a070326047c00c402d801e04bc00880070006009c2279203003a00b4018858b01120cd403481e5033900c62d0835a805b111c0138011000e000c2bb862307620d6a015c01112a204b42be92dd046e1b64015402187b6004200fc007070e0df487a401984263e22008c0110b060064753800b000e007c021801921120a3c3a7802d0b920082016c28f0e9e010c10f802c8043087c017401f80323bdc2c1801183a600c4010801f07d20b84008801900aa02c4003800300720b942be862b007e0eb405480590796010c56d8ad715aa17040eb403f8016004409580a90422058c218810f1e1500e600f82e10032015448a846d0b0e0f8a018c021003e0b84008800706ee0df4059835b0252018c0544021803e0b84008801900aa001c0a0816f01520c6c1c191190b6a445a00fc0190b120152008c0050032007c002801921124074008875d042201f200fc07f203900660238011800e013401f8011001e01cc0a3834500a60844109823f0416093a008d0910b6e4222003c011003e16dc01880070092424400786ab0032007200fc00700924224007801d006200443558019807215dc0fc4011800e00c4127801100924244893800f003a01341098339036500460188007009216dc844800f003a0cc40264007800e012c0278011001600c473c80191cc603bc1c04019800e012c027801d002215dc01c8e6e800f0064010801f000e01840278011003a15dc85a814900a215a40204051a1760dc47b0404180f64292010c06100de013c008800b003a0a8c19880dd0fc246040c4401f800e01840378019009e0044005801d0afe007c07783311f0d007e85981392179001e0378019000e013c00e90a706623dca00cc04f003a0044005806100e215dc2de8019003e00e476090db2236058c2058f7e803f15a401c90da8033009c03680191d823dfc0b3805104ee00a414783770eda05043a7801f0042010404a802f00b601aa038c04f00020042037c0610062013c008801d001617a42de85bb00de42fc2bb8039223d01be70f8e2301ba1ef42bf9133082e13dc972829f010d01b601c90f480c301240189091009e0074024806100923a9c005804f003a0044036907b1ea20004037857706ee421c1bd906d0ad20d74205908c80db013c2c0801080c341841988f50809f0124018800f035a0c8c03a89510422013c5ce80f904520184005842920c1018602480312121013e007804b06460b4c0d6895105320acc14d821100920d34830404b9cbe0126002804b035a4ca42c18048809700c401fc5830d5500ae9cd8ee0802300c4002807500d2007400885b90376002c0158293050a447c3ab823f0096338c2bd81ed07b207c4072803e80972e9402f401180c200c40278335000a01d4034801d0022338c005803100ee0b2c01381ed007201b2008ce0b1c1e00740308031009e0cd435585bd000a01d4034804900e2002c03b828f05260a34165874f0ed2454c3c58027011207b401c802922563b140a2806f019600441bb84610912158c1eb83d5011a437c1bc804b0862) (ReplayFast.packedGroup 4 0xb040aa81590ffd003608d80051ea200060008065089a3e2467480031e5e001c0a3857f010a3e1a000c00f003a005422680030032003400b844d000e00040f6806908de0f0a000c0150001003600a8007028e000c7e180071e223afc2b980430019005e00a801700361614889401b802a000c7e18007028e021200bc015000e051c2268003002e038c00cc00119c5005e00b85b90b0a0054000912a802f001c0a3844d00063f3c07185852265005600b80290029005e0038213032500562268335004e429c2bf8003000e3edc85e81dd0aee42d2001c01b002e0064023857f001e00740058003000e009c00a8f6b1ee63e247c380ef004a3d8200ac019000e003c00e814700060a3c8bb8b99003e0054852401f8032001c007801d002e0a3c00d8027242e15dc00f40198036009c00c8003000e41b40dc907a8037000400b40198b06005e00c8011005601d400b802d0101005e00c802b002e01d47a8800b000600440d68033211a00bc00d9060805f110406b8ea68057001401782f5005500be0018007005e16e487280690ae6454c05d858921fd00be0058003000e3e0c86f912d005e07b41be89150d0a1184218843908560b2a017c027017e0b2a016c2b9019e1d740c0825501ea022c1fb402b8022000c01981ad0055006e15c80cf0252))) (q (ReplayFast.packedGroup 3 0x3c03a80070aee421a003c00300023ec400384111685003e0078005001e0034008861b0572004a007c00300023ec40038f51012e0034753800b0eba09dc065821113750036003800d001e0004008901d035a41840018fb105260a3c3a487690032005c00a906c8033003c00090610002424477b8ea700063ec413b878d0016039c151818d1ea1005e0008011035a0084005908d005e3d4200ac0fd1ea1003e0088005035a04b44a880130536003a009c0b100462e7450b8528801f084400280b1008a160c1a68334801b000400680130bd2001c08d8005002216f46e48dcd20c2084c19883f3068a04dc17685bb05d2) (q (ReplayFast.packedGroup 1 0x3ec48488ea704ee032c77b878d0626039c35680c280270014006800100223d44003c61b002602c41294005800200f40078001000a01d480e805d0002) (ReplayFast.packedGroup 0 0x900260044002800f001a0004001800b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37510 : (runProg 6 (evenMask 217) (s37510,get4 s37510 0) p37510).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 44] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [63] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6271 := (m.poolC false [10, 51] [63] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 54] [63] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h37 h50 h51 h57 h69 h74 h85 h115 h117
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u70 := (R u85 (R u69 (R u65 Z226 65) 69) 85)
  have u71 := (R u85 (R u69 (R u65 Z232 65) 69) 85)
  have u77 := (R u85 (R u69 (R u65 Z237 65) 69) 85)
  have u101 := (R u85 (R u69 (R u65 Z239 65) 69) 85)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have good : Claims4 f s37510 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),Z3615,(R (R (R Z7461 u37 37) u77 77) u101 101),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9)⟩,⟨(R (R Z1279 u9 9) u57 57),Z4511,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u48 Z2047 48),Z5253,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u115 Z2818 115),(R (R Z6602 u37 37) u101 101),(R u115 Z2818 115),(R u115 Z2818 115)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3794,Z7602,(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1430 32),Z4750,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2223,Z5436,Z2223,Z2223⟩,⟨Z3066,(R (R Z6890 u70 70) u71 71),Z3066,Z3066⟩⟩,⟨⟨(R Z775 u71 71),Z4013,Z7777,(R Z775 u71 71)⟩,⟨(R u96 Z1601 96),Z4929,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2363 48),Z5943,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3235,(R Z7119 u71 71),Z3235,Z3235⟩⟩,⟨⟨Z1036,Z4237,Z1036,Z1036⟩,⟨Z1827,Z5115,Z1827,Z1827⟩,⟨(R u115 (R u113 Z2613 113) 115),(R Z6230 u74 74),(R u115 (R u113 Z2613 113) 115),(R u115 (R u113 Z2613 113) 115)⟩,⟨Z3436,(R (R (R Z7267 u37 37) u74 74) u101 101),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3651,Z7497,(R (R Z191 u66 66) u67 67)⟩,⟨Z1329,Z4611,Z1329,Z1329⟩,⟨(R (R Z2108 u9 9) u57 57),Z5275,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2867,(R (R Z6626 u37 37) u101 101),Z2867,Z2867⟩⟩,⟨⟨Z581,Z3831,Z7626,Z581⟩,⟨Z1482,Z4774,Z1482,Z1482⟩,⟨Z2242,Z5522,Z2242,Z2242⟩,⟨Z3108,(R Z6960 u70 70),Z3108,Z3108⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4059,(R (R Z7808 u37 37) u101 101),(R (R Z908 u2 2) u50 50)⟩,⟨(R u32 Z1640 32),Z4992,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2405 48),Z6022,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7154 u71 71),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z1117 u21 21),Z4293,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨Z1858,Z5144,Z1858,Z1858⟩,⟨(R u115 Z2660 115),(R Z6306 u77 77),(R u115 Z2660 115),(R u115 Z2660 115)⟩,⟨Z3463,(R (R (R Z7299 u37 37) u77 77) u101 101),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z353,Z3697,(R (R Z7540 u37 37) u101 101),Z353⟩,⟨Z1364,Z4671,Z1364,Z1364⟩,⟨Z2156,Z5306,Z2156,Z2156⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6750 u74 74),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z634,Z3861,Z7712,Z634⟩,⟨(R u32 Z1521 32),Z4809,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2280 112),Z5592,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3158,(R (R (R Z7010 u37 37) u70 70) u101 101),Z3158,Z3158⟩⟩,⟨⟨Z989,Z4129,Z7830,Z989⟩,⟨(R u96 Z1657 96),Z5060,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2437 112),(R Z6098 u70 70),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3335,(R Z7206 u74 74),Z3335,Z3335⟩⟩,⟨⟨(R Z1172 u21 21),Z4363,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R Z1948 u37 37),Z5185,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨Z2737,Z6378,Z2737,Z2737⟩,⟨Z3508,(R (R Z7362 u37 37) u101 101),Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z471,Z3741,(R (R Z7580 u37 37) u101 101),Z471⟩,⟨Z1401,Z4715,Z1401,Z1401⟩,⟨Z2189,Z5378,Z2189,Z2189⟩,⟨(R (R Z3021 u51 51) u57 57),Z6815,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z3882,(R (R Z7745 u37 37) u101 101),(R (R Z720 u74 74) u77 77)⟩,⟨(R u96 Z1560 96),Z4879,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2333,Z5727,Z2333,Z2333⟩,⟨Z3203,(R (R Z7071 u71 71) u77 77),Z3203,Z3203⟩⟩,⟨⟨Z1011,Z4181,Z1011,Z1011⟩,⟨Z1765,Z5081,Z1765,Z1765⟩,⟨(R u112 Z2478 112),(R Z6158 u71 71),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3394,(R (R (R Z7240 u37 37) u74 74) u101 101),Z3394,Z3394⟩⟩,⟨⟨(R u32 Z1219 32),Z4433,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2001 u37 37),Z5223,(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨(R (R Z2781 u114 114) u117 117),(R (R Z6504 u37 37) u101 101),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,⟨Z3560,(R Z7410 u77 77),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3619,(R (R (R Z7465 u37 37) u77 77) u101 101),Z160⟩,⟨(R (R Z1302 u81 81) u121 121),Z4549,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R u112 Z2061 112),Z5258,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2822,(R (R Z6612 u37 37) u101 101),Z2822,Z2822⟩⟩,⟨⟨Z557,Z3801,(R (R Z7607 u37 37) u101 101),Z557⟩,⟨(R u96 Z1444 96),Z4755,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2228,Z5440,Z2228,Z2228⟩,⟨Z3077,(R (R Z6904 u70 70) u74 74),Z3077,Z3077⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4031,Z7784,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1605 96),Z4935,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2377 112),(R Z5962 u74 74),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3252,(R Z7124 u71 71),Z3252,Z3252⟩⟩,⟨⟨Z1040,Z4245,Z1040,Z1040⟩,⟨Z1837,Z5123,Z1837,Z1837⟩,⟨(R u115 (R u113 Z2617 113) 115),Z6242,(R u115 (R u113 Z2617 113) 115),(R u115 (R u113 Z2617 113) 115)⟩,⟨Z3443,(R (R (R Z7271 u37 37) u74 74) u101 101),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z263,Z3656,Z7513,Z263⟩,⟨Z1338,Z4619,Z1338,Z1338⟩,⟨(R (R Z2131 u73 73) u97 97),Z5287,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2887,Z6646,Z2887,Z2887⟩⟩,⟨⟨Z590,Z3847,Z7699,Z590⟩,⟨Z1489,Z4787,Z1489,Z1489⟩,⟨(R u48 Z2249 48),Z5537,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3120,(R Z6965 u70 70),Z3120,Z3120⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4087,(R (R Z7812 u37 37) u101 101),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1645 96),Z4999,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2409 48),(R Z6038 u70 70),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3318,(R Z7174 u74 74),Z3318,Z3318⟩⟩,⟨⟨(R u85 Z1125 85),Z4309,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1865,Z5152,Z1865,Z1865⟩,⟨(R u115 Z2664 115),(R (R (R Z6319 u37 37) u77 77) u101 101),(R u115 Z2664 115),(R u115 Z2664 115)⟩,⟨Z3488,Z7316,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z359,Z3706,(R (R Z7544 u37 37) u101 101),Z359⟩,⟨Z1375,Z4683,Z1375,Z1375⟩,⟨Z2165,Z5325,Z2165,Z2165⟩,⟨Z2988,(R Z6757 u74 74),Z2988,Z2988⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z3866,Z7720,(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1531 32),Z4818,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2287 112),Z5658,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3179,(R (R (R Z7014 u37 37) u70 70) u101 101),Z3179,Z3179⟩⟩,⟨⟨Z993,Z4145,Z993,Z993⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5064,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2459 48),(R Z6114 u71 71),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3352,(R Z7213 u74 74),Z3352,Z3352⟩⟩,⟨⟨(R u85 Z1185 85),Z4387,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R (R Z1972 u70 70) u101 101),Z5196,(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,⟨Z2744,(R (R Z6417 u37 37) u101 101),Z2744,Z2744⟩,⟨Z3527,(R (R Z7373 u37 37) u101 101),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R (R Z480 u2 2) u9 9),Z3760,Z7586,(R (R Z480 u2 2) u9 9)⟩,⟨Z1408,Z4723,Z1408,Z1408⟩,⟨Z2200,Z5395,Z2200,Z2200⟩,⟨Z3031,(R (R Z6840 u37 37) u101 101),Z3031,Z3031⟩⟩,⟨⟨Z736,Z3886,Z7751,Z736⟩,⟨(R u32 Z1573 32),Z4887,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R (R Z2345 u77 77) u101 101),Z5744,(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨Z3207,(R (R (R Z7087 u37 37) u71 71) u101 101),Z3207,Z3207⟩⟩,⟨⟨Z1016,Z4193,Z1016,Z1016⟩,⟨(R (R Z1789 u3 3) u51 51),Z5091,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2483 112),(R (R Z6174 u74 74) u77 77),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3412,(R Z7248 u74 74),Z3412,Z3412⟩⟩,⟨⟨(R u96 Z1235 96),Z4451,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2026 u71 71) u101 101),Z5229,(R (R Z2026 u71 71) u101 101),(R (R Z2026 u71 71) u101 101)⟩,⟨Z2787,(R (R Z6538 u37 37) u101 101),Z2787,Z2787⟩,⟨Z3572,(R (R (R Z7415 u37 37) u77 77) u101 101),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3637,(R Z7469 u77 77),(R (R Z165 u2 2) u3 3)⟩,⟨Z1307,Z4579,Z1307,Z1307⟩,⟨(R u112 Z2070 112),Z5262,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2833,(R (R Z6616 u37 37) u101 101),Z2833,Z2833⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z3813,(R (R Z7611 u37 37) u101 101),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1451 96),Z4761,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2232,Z5460,Z2232,Z2232⟩,⟨Z3092,(R (R Z6914 u70 70) u74 74),Z3092,Z3092⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4041,(R (R Z7800 u37 37) u101 101),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1624,Z4950,Z1624,Z1624⟩,⟨(R u112 Z2387 112),Z5978,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3260,(R (R (R Z7145 u37 37) u71 71) u101 101),Z3260,Z3260⟩⟩,⟨⟨(R u85 (R u69 Z1076 69) 85),Z4259,(R u85 (R u69 Z1076 69) 85),(R u85 (R u69 Z1076 69) 85)⟩,⟨Z1843,Z5134,Z1843,Z1843⟩,⟨Z2646,Z6272,Z2646,Z2646⟩,⟨Z3451,(R Z7276 u74 74),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3672,Z7524,(R (R Z270 u2 2) u5 5)⟩,⟨Z1351,Z4633,Z1351,Z1351⟩,⟨Z2136,Z5293,Z2136,Z2136⟩,⟨Z2892,Z6686,Z2892,Z2892⟩⟩,⟨⟨(R Z612 u74 74),Z3852,Z7703,(R Z612 u74 74)⟩,⟨(R u85 Z1501 85),Z4799,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2259 48),Z5548,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3134,(R Z6983 u70 70),Z3134,Z3134⟩⟩,⟨⟨Z941,Z4103,(R (R Z7816 u37 37) u101 101),Z941⟩,⟨(R u96 Z1649 96),Z5018,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2429 112),(R Z6050 u70 70),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3322,(R Z7181 u74 74),Z3322,Z3322⟩⟩,⟨⟨Z1139,Z4325,Z1139,Z1139⟩,⟨Z1869,Z5165,Z1869,Z1869⟩,⟨Z2674,(R Z6342 u77 77),Z2674,Z2674⟩,⟨Z3495,(R (R Z7324 u37 37) u101 101),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z375,Z3712,Z7550,Z375⟩,⟨Z1382,Z4693,Z1382,Z1382⟩,⟨Z2176,Z5338,Z2176,Z2176⟩,⟨(R (R Z2996 u114 114) u121 121),(R Z6762 u74 74),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z679,Z3874,Z7734,Z679⟩,⟨(R u32 Z1535 32),Z4843,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2305,Z5689,Z2305,Z2305⟩,⟨Z3184,(R (R Z7039 u71 71) u74 74),Z3184,Z3184⟩⟩,⟨⟨Z998,Z4157,Z998,Z998⟩,⟨(R (R Z1736 u2 2) u50 50),Z5068,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u48 Z2468 48),(R Z6130 u71 71),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3375,(R (R (R Z7219 u37 37) u74 74) u101 101),Z3375,Z3375⟩⟩,⟨⟨Z1201,Z4401,Z1201,Z1201⟩,⟨(R Z1976 u70 70),Z5201,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨Z2754,Z6422,Z2754,Z2754⟩,⟨Z3536,Z7380,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z512,Z3764,Z7591,Z512⟩,⟨Z1412,Z4733,Z1412,Z1412⟩,⟨Z2205,Z5417,Z2205,Z2205⟩,⟨(R u115 Z3042 115),(R (R Z6858 u37 37) u101 101),(R u115 Z3042 115),(R u115 Z3042 115)⟩⟩,⟨⟨Z740,Z3979,Z7768,Z740⟩,⟨(R u32 Z1577 32),Z4910,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2349 48),Z5772,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3222,(R Z7092 u71 71),Z3222,Z3222⟩⟩,⟨⟨Z1023,Z4207,Z1023,Z1023⟩,⟨(R u115 Z1799 115),Z5102,(R u115 Z1799 115),(R u115 Z1799 115)⟩,⟨(R u49 Z2500 49),(R Z6190 u74 74),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3420,(R Z7256 u74 74),Z3420,Z3420⟩⟩,⟨⟨(R u96 Z1242 96),Z4463,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2030,Z5235,Z2030,Z2030⟩,⟨Z2796,(R (R Z6570 u37 37) u101 101),Z2796,Z2796⟩,⟨Z3579,(R Z7421 u77 77),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨Z187,Z3644,Z7491,Z187⟩,⟨Z1322,Z4601,Z1322,Z1322⟩,⟨(R u112 Z2076 112),Z5266,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2861,(R (R Z6622 u37 37) u101 101),Z2861,Z2861⟩⟩,⟨⟨Z568,Z3826,Z7616,Z568⟩,⟨(R u96 Z1458 96),Z4767,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2236,Z5470,Z2236,Z2236⟩,⟨Z3103,(R Z6946 u70 70),Z3103,Z3103⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4049,(R (R Z7804 u37 37) u101 101),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u32 Z1632 32),Z4973,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2401,(R (R Z5998 u37 37) u101 101),Z2401,Z2401⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z7149 u37 37) u71 71) u101 101),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1107,Z4279,Z1107,Z1107⟩,⟨Z1847,Z5140,Z1847,Z1847⟩,⟨(R (R Z2650 u50 50) u51 51),Z6290,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3456,(R Z7281 u74 74),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z310,Z3679,Z7535,Z310⟩,⟨(R Z1357 u74 74),Z4643,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2145,Z5302,Z2145,Z2145⟩,⟨Z2962,(R Z6727 u70 70),Z2962,Z2962⟩⟩,⟨⟨(R Z617 u74 74),Z3857,(R (R Z7708 u37 37) u101 101),(R Z617 u74 74)⟩,⟨(R u85 Z1510 85),Z4805,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u112 Z2273 112),Z5564,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R (R Z3153 u117 117) u121 121),(R (R (R Z6993 u37 37) u70 70) u101 101),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z967,Z4115,Z7820,Z967⟩,⟨(R u96 Z1653 96),Z5052,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2433 112),(R (R (R Z6070 u37 37) u70 70) u101 101),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3326,(R (R Z7188 u74 74) u77 77),Z3326,Z3326⟩⟩,⟨⟨Z1165,Z4349,Z1165,Z1165⟩,⟨Z1942,Z5174,Z1942,Z1942⟩,⟨(R u49 Z2692 49),Z6358,(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3501,(R (R Z7354 u37 37) u101 101),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R Z400 u70 70) u71 71),Z3719,Z7564,(R (R Z400 u70 70) u71 71)⟩,⟨Z1397,Z4705,Z1397,Z1397⟩,⟨(R Z2185 u74 74),Z5359,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3006,(R (R Z6798 u37 37) u101 101),Z3006,Z3006⟩⟩,⟨⟨Z695,Z3878,(R (R Z7741 u37 37) u101 101),Z695⟩,⟨(R u96 Z1556 96),Z4863,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2317 u37 37),Z5697,(R Z2317 u37 37),(R Z2317 u37 37)⟩,⟨Z3193,(R (R Z7050 u71 71) u74 74),Z3193,Z3193⟩⟩,⟨⟨Z1003,Z4171,Z1003,Z1003⟩,⟨(R (R Z1760 u66 66) u97 97),Z5072,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2474 112),(R (R (R Z6139 u37 37) u71 71) u101 101),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3385,(R Z7224 u74 74),Z3385,Z3385⟩⟩,⟨⟨(R u32 Z1212 32),Z4415,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1996,Z5206,Z1996,Z1996⟩,⟨Z2774,Z6446,Z2774,Z2774⟩,⟨Z3542,(R Z7406 u77 77),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z531,Z3771,Z7596,Z531⟩,⟨(R u32 Z1420 32),Z4740,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2214,Z5432,Z2214,Z2214⟩,⟨(R Z3048 u121 121),(R (R Z6862 u37 37) u101 101),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R (R Z771 u71 71) u77 77),Z3993,(R (R Z7772 u37 37) u101 101),(R (R Z771 u71 71) u77 77)⟩,⟨(R u32 Z1581 32),Z4921,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2359 48),Z5848,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3228,(R Z7102 u71 71),Z3228,Z3228⟩⟩,⟨⟨Z1030,Z4221,Z1030,Z1030⟩,⟨Z1820,Z5108,Z1820,Z1820⟩,⟨(R u115 (R u113 Z2603 113) 115),(R Z6206 u74 74),(R u115 (R u113 Z2603 113) 115),(R u115 (R u113 Z2603 113) 115)⟩,⟨Z3430,(R Z7263 u74 74),Z3430,Z3430⟩⟩,⟨⟨Z1254,Z4499,Z1254,Z1254⟩,⟨(R u48 Z2039 48),Z5247,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2807,Z6578,Z2807,Z2807⟩,⟨Z3595,(R (R (R Z7445 u37 37) u77 77) u101 101),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z3616,(R (R (R Z7462 u37 37) u77 77) u101 101),Z141⟩,⟨(R (R Z1280 u9 9) u57 57),Z4533,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u48 Z2048 48),Z5254,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u115 Z2819 115),(R (R Z6605 u37 37) u101 101),(R u115 Z2819 115),(R u115 Z2819 115)⟩⟩,⟨⟨Z544,Z3797,Z7603,Z544⟩,⟨(R u32 Z1431 32),Z4751,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2224,Z5437,Z2224,Z2224⟩,⟨Z3067,(R (R (R (R Z6893 u37 37) u70 70) u71 71) u101 101),Z3067,Z3067⟩⟩,⟨⟨Z777,Z4017,Z7779,Z777⟩,⟨(R u96 Z1602 96),Z4931,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2364 48),Z5951,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3236,(R (R (R Z7120 u37 37) u71 71) u101 101),Z3236,Z3236⟩⟩,⟨⟨Z1037,Z4239,Z1037,Z1037⟩,⟨Z1828,Z5116,Z1828,Z1828⟩,⟨(R u115 (R u113 Z2614 113) 115),(R Z6234 u77 77),(R u115 (R u113 Z2614 113) 115),(R u115 (R u113 Z2614 113) 115)⟩,⟨Z3437,(R (R (R Z7268 u37 37) u74 74) u101 101),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3652,Z7498,(R Z193 u66 66)⟩,⟨Z1333,Z4613,Z1333,Z1333⟩,⟨(R (R Z2109 u9 9) u57 57),Z5277,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2869,(R (R Z6627 u37 37) u101 101),Z2869,Z2869⟩⟩,⟨⟨Z586,Z3832,Z7630,Z586⟩,⟨Z1485,Z4775,Z1485,Z1485⟩,⟨(R u48 Z2243 48),Z5524,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3109,(R Z6961 u70 70),Z3109,Z3109⟩⟩,⟨⟨Z920,Z4067,(R (R Z7809 u37 37) u101 101),Z920⟩,⟨(R u32 Z1642 32),Z4994,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2406 48),Z6026,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7155 u71 71),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z1119 u21 21),Z4299,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1859,Z5145,Z1859,Z1859⟩,⟨(R u115 Z2661 115),(R Z6314 u77 77),(R u115 Z2661 115),(R u115 Z2661 115)⟩,⟨Z3464,Z7307,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z354,Z3699,(R (R Z7541 u37 37) u101 101),Z354⟩,⟨Z1371,Z4673,Z1371,Z1371⟩,⟨Z2159,Z5308,Z2159,Z2159⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6751 u74 74),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z3862,Z7714,(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1522 32),Z4810,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2281 112),Z5603,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3163,(R (R (R Z7011 u37 37) u70 70) u101 101),Z3163,Z3163⟩⟩,⟨⟨Z990,Z4135,Z7840,Z990⟩,⟨(R u96 Z1658 96),Z5061,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2456 48),(R (R Z6102 u71 71) u74 74),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3337,(R (R (R Z7207 u37 37) u74 74) u101 101),Z3337,Z3337⟩⟩,⟨⟨Z1173,Z4365,Z1173,Z1173⟩,⟨Z1950,Z5186,Z1950,Z1950⟩,⟨Z2738,Z6406,Z2738,Z2738⟩,⟨Z3510,(R (R Z7370 u37 37) u101 101),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z472,Z3756,Z7581,Z472⟩,⟨Z1402,Z4717,Z1402,Z1402⟩,⟨Z2192,Z5380,Z2192,Z2192⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z6831 u37 37) u101 101),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z721 u70 70) u77 77),Z3883,(R (R Z7746 u37 37) u101 101),(R (R Z721 u70 70) u77 77)⟩,⟨(R u96 Z1561 96),Z4881,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R Z2342 u101 101),Z5733,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3204,(R (R (R (R Z7074 u37 37) u71 71) u77 77) u101 101),Z3204,Z3204⟩⟩,⟨⟨Z1012,Z4183,Z1012,Z1012⟩,⟨Z1770,Z5083,Z1770,Z1770⟩,⟨(R u112 Z2479 112),(R Z6162 u71 71),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3395,(R Z7241 u74 74),Z3395,Z3395⟩⟩,⟨⟨(R u32 Z1221 32),Z4435,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2002,Z5224,Z2002,Z2002⟩,⟨(R (R Z2782 u114 114) u117 117),Z6510,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,⟨Z3561,(R Z7412 u77 77),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3620,(R (R (R Z7466 u37 37) u77 77) u101 101),Z161⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z4557,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨(R u112 Z2064 112),Z5259,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2823,(R (R Z6613 u37 37) u101 101),Z2823,Z2823⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z3803,(R (R Z7608 u37 37) u101 101),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1445 96),Z4757,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2229,Z5442,Z2229,Z2229⟩,⟨Z3078,(R (R Z6906 u70 70) u74 74),Z3078,Z3078⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4033,(R (R Z7797 u37 37) u101 101),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1606 96),Z4940,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2378 112),Z5966,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3253,(R Z7125 u71 71),Z3253,Z3253⟩⟩,⟨⟨Z1041,Z4247,Z1041,Z1041⟩,⟨Z1838,Z5124,Z1838,Z1838⟩,⟨(R u115 Z2626 115),(R (R Z6262 u37 37) u101 101),(R u115 Z2626 115),(R u115 Z2626 115)⟩,⟨Z3445,(R Z7272 u74 74),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z267,Z3658,(R (R Z7514 u37 37) u101 101),Z267⟩,⟨Z1340,Z4625,Z1340,Z1340⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z5288,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z2888,Z6658,Z2888,Z2888⟩⟩,⟨⟨Z591,Z3848,Z7700,Z591⟩,⟨(R Z1490 u21 21),Z4789,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2253 48),Z5540,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3121,(R Z6968 u70 70),Z3121,Z3121⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4091,(R (R Z7813 u37 37) u101 101),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1646 96),Z5001,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2410 48),(R (R Z6042 u70 70) u77 77),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3319,(R Z7175 u74 74),Z3319,Z3319⟩⟩,⟨⟨(R u85 Z1126 85),Z4311,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1866,Z5155,Z1866,Z1866⟩,⟨Z2671,(R (R (R Z6320 u37 37) u77 77) u101 101),Z2671,Z2671⟩,⟨Z3489,Z7317,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z365,Z3707,(R (R Z7545 u37 37) u101 101),Z365⟩,⟨Z1376,Z4687,Z1376,Z1376⟩,⟨Z2167,Z5330,Z2167,Z2167⟩,⟨Z2991,(R Z6758 u74 74),Z2991,Z2991⟩⟩,⟨⟨Z676,Z3868,Z7723,Z676⟩,⟨(R u32 Z1532 32),Z4822,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2292,Z5681,Z2292,Z2292⟩,⟨Z3180,(R (R (R Z7015 u37 37) u70 70) u101 101),Z3180,Z3180⟩⟩,⟨⟨Z995,Z4147,Z995,Z995⟩,⟨Z1712,Z5065,Z1712,Z1712⟩,⟨(R u48 Z2461 48),(R Z6118 u71 71),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3357,(R Z7216 u74 74),Z3357,Z3357⟩⟩,⟨⟨(R u85 Z1187 85),Z4389,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R (R Z1973 u70 70) u101 101),Z5197,(R (R Z1973 u70 70) u101 101),(R (R Z1973 u70 70) u101 101)⟩,⟨Z2748,(R (R Z6418 u37 37) u101 101),Z2748,Z2748⟩,⟨Z3528,(R (R Z7374 u37 37) u101 101),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R (R Z481 u2 2) u9 9),Z3761,Z7588,(R (R Z481 u2 2) u9 9)⟩,⟨Z1409,Z4727,Z1409,Z1409⟩,⟨Z2201,Z5399,Z2201,Z2201⟩,⟨Z3032,(R (R Z6848 u37 37) u101 101),Z3032,Z3032⟩⟩,⟨⟨Z737,Z3973,Z7757,Z737⟩,⟨(R u32 Z1574 32),Z4899,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R (R Z2346 u77 77) u101 101),Z5745,(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨Z3208,(R Z7088 u71 71),Z3208,Z3208⟩⟩,⟨⟨Z1017,Z4197,Z1017,Z1017⟩,⟨(R (R Z1791 u3 3) u51 51),Z5095,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2484 112),(R (R Z6175 u74 74) u77 77),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3413,(R (R (R Z7249 u37 37) u74 74) u101 101),Z3413,Z3413⟩⟩,⟨⟨(R u96 Z1236 96),Z4455,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2027 u71 71) u101 101),Z5230,(R (R Z2027 u71 71) u101 101),(R (R Z2027 u71 71) u101 101)⟩,⟨Z2789,Z6546,Z2789,Z2789⟩,⟨Z3574,(R Z7417 u77 77),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨Z184,Z3639,(R Z7473 u77 77),Z184⟩,⟨Z1315,Z4583,Z1315,Z1315⟩,⟨(R u112 Z2071 112),Z5263,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2837 u117 117),(R (R Z6618 u37 37) u101 101),(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z3820,Z7612,(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1452 96),Z4763,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2233,Z5467,Z2233,Z2233⟩,⟨Z3099,(R Z6918 u70 70),Z3099,Z3099⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4043,(R (R Z7801 u37 37) u101 101),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1627 32),Z4953,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2388 112),Z5986,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3261,(R (R (R Z7146 u37 37) u71 71) u101 101),Z3261,Z3261⟩⟩,⟨⟨(R u85 (R u69 Z1082 69) 85),Z4263,(R u85 (R u69 Z1082 69) 85),(R u85 (R u69 Z1082 69) 85)⟩,⟨Z1844,Z5136,Z1844,Z1844⟩,⟨Z2647,Z6274,Z2647,Z2647⟩,⟨Z3452,(R Z7278 u74 74),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3674,Z7528,(R (R Z272 u2 2) u5 5)⟩,⟨(R Z1354 u74 74),Z4635,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2140,Z5294,Z2140,Z2140⟩,⟨Z2946,Z6694,Z2946,Z2946⟩⟩,⟨⟨(R Z613 u74 74),Z3854,(R (R Z7705 u37 37) u101 101),(R Z613 u74 74)⟩,⟨(R u85 Z1503 85),Z4800,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u48 Z2260 48),Z5549,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3141,(R (R (R Z6984 u37 37) u70 70) u101 101),Z3141,Z3141⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4107,(R (R Z7817 u37 37) u101 101),(R (R Z959 u3 3) u51 51)⟩,⟨(R u96 Z1650 96),Z5030,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2430 112),(R Z6058 u70 70),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3323,(R Z7182 u74 74),Z3323,Z3323⟩⟩,⟨⟨(R Z1147 u70 70),Z4333,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1870,Z5167,Z1870,Z1870⟩,⟨(R Z2680 u114 114),Z6349,(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3496,Z7325,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z377,Z3715,Z7559,Z377⟩,⟨Z1388,Z4697,Z1388,Z1388⟩,⟨Z2179,Z5353,Z2179,Z2179⟩,⟨(R (R Z2997 u114 114) u121 121),(R (R Z6771 u37 37) u101 101),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z680,Z3875,Z7735,Z680⟩,⟨(R u96 Z1546 96),Z4854,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2308,Z5691,Z2308,Z2308⟩,⟨Z3189,(R (R Z7042 u71 71) u74 74),Z3189,Z3189⟩⟩,⟨⟨Z999,Z4159,Z999,Z999⟩,⟨(R (R Z1737 u2 2) u50 50),Z5069,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u48 Z2471 48),(R Z6134 u71 71),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3378,(R Z7220 u74 74),Z3378,Z3378⟩⟩,⟨⟨(R u32 Z1206 32),Z4405,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1977,Z5202,Z1977,Z1977⟩,⟨(R Z2756 u50 50),Z6426,(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3538,(R Z7398 u77 77),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z518,Z3765,Z7592,Z518⟩,⟨Z1413,Z4734,Z1413,Z1413⟩,⟨Z2209,Z5418,Z2209,Z2209⟩,⟨(R u115 Z3043 115),(R (R Z6859 u37 37) u101 101),(R u115 Z3043 115),(R u115 Z3043 115)⟩⟩,⟨⟨Z747,Z3981,(R (R Z7769 u37 37) u101 101),Z747⟩,⟨(R u32 Z1578 32),Z4911,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2350 48),Z5784,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3223,(R Z7093 u71 71),Z3223,Z3223⟩⟩,⟨⟨Z1027,Z4209,Z1027,Z1027⟩,⟨(R u115 Z1808 115),Z5104,(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨(R u49 Z2501 49),(R Z6198 u74 74),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3422,(R (R (R Z7257 u37 37) u74 74) u101 101),Z3422,Z3422⟩⟩,⟨⟨(R u96 Z1244 96),Z4475,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2032 48),Z5236,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2797,(R (R Z6571 u37 37) u101 101),Z2797,Z2797⟩,⟨Z3589,(R Z7422 u77 77),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3645,Z7492,(R (R Z188 u66 66) u67 67)⟩,⟨Z1325,Z4605,Z1325,Z1325⟩,⟨Z2083,Z5267,Z2083,Z2083⟩,⟨Z2864,(R (R Z6623 u37 37) u101 101),Z2864,Z2864⟩⟩,⟨⟨Z569,Z3827,Z7620,Z569⟩,⟨Z1466,Z4768,Z1466,Z1466⟩,⟨Z2237,Z5484,Z2237,Z2237⟩,⟨Z3104,(R Z6948 u70 70),Z3104,Z3104⟩⟩,⟨⟨Z883,Z4051,(R (R Z7805 u37 37) u101 101),Z883⟩,⟨(R u32 Z1633 32),Z4977,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2402 48),Z6006,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R Z7150 u37 37) u71 71) u101 101),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1112,Z4281,Z1112,Z1112⟩,⟨Z1848,Z5141,Z1848,Z1848⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6294 u77 77),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3458,(R Z7282 u74 74),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z320,Z3680,Z7536,Z320⟩,⟨(R Z1358 u74 74),Z4645,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2146,Z5303,Z2146,Z2146⟩,⟨Z2965,(R Z6730 u70 70),Z2965,Z2965⟩⟩,⟨⟨Z621,Z3858,(R (R Z7709 u37 37) u101 101),Z621⟩,⟨(R Z1515 u77 77),Z4806,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u112 Z2274 112),Z5565,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3155 u117 117),(R Z6997 u70 70),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R u115 Z971 115),Z4119,Z7821,(R u115 Z971 115)⟩,⟨(R u96 Z1654 96),Z5057,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2434 112),(R (R (R Z6072 u37 37) u70 70) u101 101),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3327,(R (R Z7193 u74 74) u77 77),Z3327,Z3327⟩⟩,⟨⟨Z1167,Z4353,Z1167,Z1167⟩,⟨Z1943,Z5178,Z1943,Z1943⟩,⟨(R (R Z2705 u21 21) u37 37),(R (R Z6369 u37 37) u101 101),(R (R Z2705 u21 21) u37 37),(R (R Z2705 u21 21) u37 37)⟩,⟨Z3503,Z7355,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R (R Z401 u70 70) u71 71),Z3733,Z7566,(R (R Z401 u70 70) u71 71)⟩,⟨Z1398,Z4707,Z1398,Z1398⟩,⟨(R Z2186 u74 74),Z5361,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3009,Z6807,Z3009,Z3009⟩⟩,⟨⟨Z697,Z3879,(R (R Z7742 u37 37) u101 101),Z697⟩,⟨(R u96 Z1557 96),Z4864,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2318,Z5703,Z2318,Z2318⟩,⟨Z3194,(R Z7054 u71 71),Z3194,Z3194⟩⟩,⟨⟨Z1005,Z4173,Z1005,Z1005⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z5077,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2475 112),(R (R (R Z6140 u37 37) u71 71) u101 101),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3388,(R Z7225 u74 74),Z3388,Z3388⟩⟩,⟨⟨(R u32 Z1215 32),Z4417,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1997,Z5209,Z1997,Z1997⟩,⟨Z2775,(R (R Z6501 u37 37) u101 101),Z2775,Z2775⟩,⟨Z3553,(R Z7407 u77 77),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R (R Z533 u3 3) u9 9),Z3773,(R (R Z7597 u37 37) u101 101),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1424 32),Z4743,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2217,Z5433,Z2217,Z2217⟩,⟨Z3052,Z6866,Z3052,Z3052⟩⟩,⟨⟨(R (R Z772 u71 71) u77 77),Z3995,(R (R Z7773 u37 37) u101 101),(R (R Z772 u71 71) u77 77)⟩,⟨(R u32 Z1582 32),Z4923,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2360 48),(R Z5879 u70 70),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3232,(R Z7103 u71 71),Z3232,Z3232⟩⟩,⟨⟨Z1031,Z4229,Z1031,Z1031⟩,⟨Z1821,Z5110,Z1821,Z1821⟩,⟨(R u115 (R u113 Z2604 113) 115),(R Z6210 u74 74),(R u115 (R u113 Z2604 113) 115),(R u115 (R u113 Z2604 113) 115)⟩,⟨Z3432,(R Z7264 u74 74),Z3432,Z3432⟩⟩,⟨⟨Z1255,Z4503,Z1255,Z1255⟩,⟨(R u48 Z2041 48),Z5248,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2809 u51 51),Z6582,(R Z2809 u51 51),(R Z2809 u51 51)⟩,⟨Z3596,(R Z7450 u77 77),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z3617,(R (R (R Z7463 u37 37) u77 77) u101 101),Z158⟩,⟨Z1281,Z4535,Z1281,Z1281⟩,⟨(R u48 Z2050 48),Z5255,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u115 Z2820 115),(R (R Z6606 u37 37) u101 101),(R u115 Z2820 115),(R u115 Z2820 115)⟩⟩,⟨⟨Z545,Z3799,(R (R Z7605 u37 37) u101 101),Z545⟩,⟨(R u32 Z1432 32),Z4752,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2226,Z5438,Z2226,Z2226⟩,⟨Z3073,(R (R (R Z6902 u70 70) u74 74) u77 77),Z3073,Z3073⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4025,Z7780,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1603 96),Z4932,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2375 112),(R Z5954 u70 70),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3248,(R Z7122 u71 71),Z3248,Z3248⟩⟩,⟨⟨Z1038,Z4241,Z1038,Z1038⟩,⟨Z1832,Z5119,Z1832,Z1832⟩,⟨(R u115 (R u113 Z2615 113) 115),Z6238,(R u115 (R u113 Z2615 113) 115),(R u115 (R u113 Z2615 113) 115)⟩,⟨Z3439,(R (R (R Z7269 u37 37) u74 74) u101 101),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z261,Z3653,Z7499,Z261⟩,⟨Z1335,Z4615,Z1335,Z1335⟩,⟨Z2110,Z5280,Z2110,Z2110⟩,⟨Z2870,(R (R Z6628 u37 37) u101 101),Z2870,Z2870⟩⟩,⟨⟨Z587,Z3842,(R (R Z7689 u37 37) u101 101),Z587⟩,⟨(R Z1487 u21 21),Z4778,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u48 Z2247 48),Z5526,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3113,(R Z6962 u70 70),Z3113,Z3113⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4079,(R (R Z7810 u37 37) u101 101),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1643 96),Z4996,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2407 48),(R (R Z6030 u70 70) u71 71),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7156 u71 71),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1121,Z4303,Z1121,Z1121⟩,⟨Z1860,Z5146,Z1860,Z1860⟩,⟨(R u115 Z2662 115),(R (R (R Z6317 u37 37) u77 77) u101 101),(R u115 Z2662 115),(R u115 Z2662 115)⟩,⟨Z3465,(R (R Z7312 u37 37) u101 101),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z356,Z3703,(R (R Z7542 u37 37) u101 101),Z356⟩,⟨Z1373,Z4677,Z1373,Z1373⟩,⟨Z2162,Z5314,Z2162,Z2162⟩,⟨Z2984,(R Z6753 u74 74),Z2984,Z2984⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z3863,Z7715,(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1523 32),Z4816,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2285 112),Z5627,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3175,(R (R (R Z7012 u37 37) u70 70) u101 101),Z3175,Z3175⟩⟩,⟨⟨Z991,Z4139,Z991,Z991⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5062,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2457 48),(R Z6106 u71 71),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3339,(R Z7208 u74 74),Z3339,Z3339⟩⟩,⟨⟨(R u85 Z1175 85),Z4375,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1962,Z5188,Z1962,Z1962⟩,⟨Z2742,Z6410,Z2742,Z2742⟩,⟨Z3512,(R (R Z7371 u37 37) u101 101),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z475,Z3758,Z7582,Z475⟩,⟨Z1403,Z4719,Z1403,Z1403⟩,⟨Z2197,Z5390,Z2197,Z2197⟩,⟨(R (R Z3025 u51 51) u57 57),Z6834,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z724,Z3884,(R (R Z7747 u37 37) u101 101),Z724⟩,⟨Z1570,Z4882,Z1570,Z1570⟩,⟨(R (R Z2343 u77 77) u101 101),Z5738,(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,⟨Z3205,(R Z7082 u71 71),Z3205,Z3205⟩⟩,⟨⟨Z1014,Z4185,Z1014,Z1014⟩,⟨(R Z1786 u51 51),Z5086,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u112 Z2480 112),(R Z6166 u71 71),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3397,(R Z7242 u74 74),Z3397,Z3397⟩⟩,⟨⟨(R u96 Z1229 96),Z4439,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2024 u101 101),Z5225,(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨(R (R Z2783 u114 114) u117 117),Z6526,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,⟨Z3564,(R Z7413 u77 77),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3632,(R (R (R Z7467 u37 37) u77 77) u101 101),(R (R Z162 u2 2) u3 3)⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z4569,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨(R u112 Z2065 112),Z5260,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u115 Z2830 115),(R (R Z6614 u37 37) u101 101),(R u115 Z2830 115),(R u115 Z2830 115)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z3806,(R (R Z7609 u37 37) u101 101),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1446 96),Z4758,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2230,Z5454,Z2230,Z2230⟩,⟨Z3080,(R (R Z6907 u70 70) u74 74),Z3080,Z3080⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4035,(R (R Z7798 u37 37) u101 101),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1607 96),Z4946,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2385 112),(R Z5970 u77 77),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3258,(R (R (R Z7129 u37 37) u71 71) u101 101),Z3258,Z3258⟩⟩,⟨⟨(R u85 Z1070 85),Z4249,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1839,Z5127,Z1839,Z1839⟩,⟨Z2628,Z6270,Z2628,Z2628⟩,⟨Z3446,(R Z7274 u74 74),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3660,Z7522,(R (R Z268 u2 2) u5 5)⟩,⟨Z1342,Z4627,Z1342,Z1342⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z5290,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z2890,Z6666,Z2890,Z2890⟩⟩,⟨⟨Z599,Z3849,Z7701,Z599⟩,⟨(R u85 Z1497 85),Z4791,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u48 Z2254 48),Z5541,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3125,(R Z6969 u70 70),Z3125,Z3125⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4095,(R (R Z7814 u37 37) u101 101),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1647 96),Z5007,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2411 48),(R Z6046 u70 70),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3320,(R Z7178 u74 74),Z3320,Z3320⟩⟩,⟨⟨(R u85 Z1128 85),Z4319,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1867,Z5158,Z1867,Z1867⟩,⟨Z2672,(R Z6322 u77 77),Z2672,Z2672⟩,⟨Z3491,Z7318,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z372,Z3708,Z7546,Z372⟩,⟨Z1380,Z4689,Z1380,Z1380⟩,⟨Z2168,Z5332,Z2168,Z2168⟩,⟨(R (R Z2993 u114 114) u121 121),(R Z6760 u74 74),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z677,Z3869,Z7725,Z677⟩,⟨(R u32 Z1533 32),Z4825,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2295,Z5683,Z2295,Z2295⟩,⟨Z3181,(R Z7016 u70 70),Z3181,Z3181⟩⟩,⟨⟨Z996,Z4153,Z996,Z996⟩,⟨Z1723,Z5066,Z1723,Z1723⟩,⟨(R u48 Z2462 48),(R Z6119 u71 71),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3359,(R Z7217 u74 74),Z3359,Z3359⟩⟩,⟨⟨(R u85 Z1189 85),Z4397,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R (R Z1974 u70 70) u101 101),Z5198,(R (R Z1974 u70 70) u101 101),(R (R Z1974 u70 70) u101 101)⟩,⟨Z2749,(R (R Z6419 u37 37) u101 101),Z2749,Z2749⟩,⟨Z3531,(R (R Z7375 u37 37) u101 101),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u9 9),Z3762,(R (R Z7589 u37 37) u101 101),(R (R Z483 u2 2) u9 9)⟩,⟨Z1410,Z4729,Z1410,Z1410⟩,⟨Z2203,Z5401,Z2203,Z2203⟩,⟨(R u115 Z3034 115),(R (R Z6856 u37 37) u101 101),(R u115 Z3034 115),(R u115 Z3034 115)⟩⟩,⟨⟨Z738,Z3975,Z7766,Z738⟩,⟨(R u32 Z1575 32),Z4904,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R (R Z2347 u77 77) u101 101),Z5746,(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨Z3210,(R Z7090 u71 71),Z3210,Z3210⟩⟩,⟨⟨Z1018,Z4203,Z1018,Z1018⟩,⟨Z1796,Z5097,Z1796,Z1796⟩,⟨(R u112 Z2485 112),(R Z6178 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3417,(R Z7253 u74 74),Z3417,Z3417⟩⟩,⟨⟨(R u96 Z1238 96),Z4459,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2028 u71 71),Z5231,(R Z2028 u71 71),(R Z2028 u71 71)⟩,⟨Z2791,Z6566,Z2791,Z2791⟩,⟨Z3575,(R Z7418 u77 77),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨Z185,Z3641,(R Z7487 u77 77),Z185⟩,⟨Z1316,Z4587,Z1316,Z1316⟩,⟨(R u112 Z2073 112),Z5264,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2840,(R (R Z6620 u37 37) u101 101),Z2840,Z2840⟩⟩,⟨⟨Z565,Z3821,Z7613,Z565⟩,⟨(R u96 Z1456 96),Z4764,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2234,Z5468,Z2234,Z2234⟩,⟨Z3100,(R (R (R Z6924 u37 37) u70 70) u101 101),Z3100,Z3100⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4045,(R (R Z7802 u37 37) u101 101),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u32 Z1628 32),Z4959,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2389 112),Z5990,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3262,(R (R (R Z7147 u37 37) u71 71) u101 101),Z3262,Z3262⟩⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z4275,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1845,Z5138,Z1845,Z1845⟩,⟨Z2648,Z6278,Z2648,Z2648⟩,⟨Z3454,(R Z7279 u74 74),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z308,Z3675,Z7529,Z308⟩,⟨Z1355,Z4639,Z1355,Z1355⟩,⟨Z2143,Z5298,Z2143,Z2143⟩,⟨Z2958,Z6698,Z2958,Z2958⟩⟩,⟨⟨(R Z614 u74 74),Z3855,(R (R Z7706 u37 37) u101 101),(R Z614 u74 74)⟩,⟨Z1505,Z4802,Z1505,Z1505⟩,⟨(R u48 Z2261 48),Z5561,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3147,(R Z6987 u70 70),Z3147,Z3147⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4111,Z7818,(R (R Z960 u3 3) u51 51)⟩,⟨(R u96 Z1651 96),Z5043,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2431 112),(R Z6063 u70 70),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3324,(R Z7184 u74 74),Z3324,Z3324⟩⟩,⟨⟨Z1148,Z4335,Z1148,Z1148⟩,⟨Z1924,Z5168,Z1924,Z1924⟩,⟨(R u49 Z2682 49),Z6350,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3498,Z7344,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z378,Z3716,Z7562,Z378⟩,⟨Z1389,Z4699,Z1389,Z1389⟩,⟨Z2183,Z5355,Z2183,Z2183⟩,⟨Z2999,(R (R (R Z6785 u37 37) u77 77) u101 101),Z2999,Z2999⟩⟩,⟨⟨Z692,Z3876,Z7738,Z692⟩,⟨(R u96 Z1547 96),Z4859,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2314,Z5694,Z2314,Z2314⟩,⟨Z3190,(R (R (R (R Z7045 u37 37) u71 71) u74 74) u101 101),Z3190,Z3190⟩⟩,⟨⟨Z1001,Z4161,Z1001,Z1001⟩,⟨Z1749,Z5070,Z1749,Z1749⟩,⟨(R u112 Z2472 112),(R (R (R Z6137 u37 37) u71 71) u101 101),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3380,(R Z7221 u74 74),Z3380,Z3380⟩⟩,⟨⟨(R u32 Z1209 32),Z4407,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1984,Z5203,Z1984,Z1984⟩,⟨(R Z2757 u50 50),Z6433,(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3539,(R Z7402 u77 77),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z519,Z3767,Z7594,Z519⟩,⟨(R u32 Z1418 32),Z4737,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2210,Z5422,Z2210,Z2210⟩,⟨Z3044,(R (R Z6860 u37 37) u101 101),Z3044,Z3044⟩⟩,⟨⟨Z748,Z3987,(R (R Z7770 u37 37) u101 101),Z748⟩,⟨(R u32 Z1579 32),Z4915,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2351 48),Z5819,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3225,(R Z7094 u71 71),Z3225,Z3225⟩⟩,⟨⟨Z1028,Z4211,Z1028,Z1028⟩,⟨(R (R Z1813 u67 67) u97 97),Z5106,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R Z6201 u37 37) u74 74) u101 101),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3424,(R Z7258 u74 74),Z3424,Z3424⟩⟩,⟨⟨(R u96 Z1245 96),Z4487,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2035 48),Z5241,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2801,(R (R Z6572 u37 37) u101 101),Z2801,Z2801⟩,⟨Z3591,(R (R (R Z7436 u37 37) u77 77) u101 101),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3647,(R (R Z7493 u37 37) u101 101),(R (R Z189 u66 66) u67 67)⟩,⟨Z1327,Z4607,Z1327,Z1327⟩,⟨Z2084,Z5269,Z2084,Z2084⟩,⟨Z2865,(R (R Z6624 u37 37) u101 101),Z2865,Z2865⟩⟩,⟨⟨Z579,Z3829,Z7621,Z579⟩,⟨Z1472,Z4769,Z1472,Z1472⟩,⟨Z2238,Z5501,Z2238,Z2238⟩,⟨Z3105,(R (R (R Z6951 u37 37) u70 70) u101 101),Z3105,Z3105⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4053,(R (R Z7806 u37 37) u101 101),(R (R Z906 u2 2) u50 50)⟩,⟨(R u32 Z1636 32),Z4979,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2403 48),Z6014,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R (R Z7151 u37 37) u71 71) u101 101),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1114,Z4283,Z1114,Z1114⟩,⟨Z1856,Z5142,Z1856,Z1856⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6295 u77 77),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3460,(R Z7288 u74 74),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3683,Z7538,(R (R Z323 u3 3) u5 5)⟩,⟨(R Z1359 u74 74),Z4647,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2151,Z5304,Z2151,Z2151⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R (R Z6740 u37 37) u71 71) u101 101),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z622,Z3859,(R (R Z7710 u37 37) u101 101),Z622⟩,⟨Z1519,Z4807,Z1519,Z1519⟩,⟨(R u112 Z2275 112),Z5570,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R (R Z3156 u117 117) u121 121),(R (R (R Z7001 u37 37) u70 70) u101 101),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨(R u115 Z980 115),Z4121,Z7824,(R u115 Z980 115)⟩,⟨(R u96 Z1655 96),Z5058,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2435 112),(R Z6090 u70 70),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3328,(R (R (R (R Z7194 u37 37) u74 74) u77 77) u101 101),Z3328,Z3328⟩⟩,⟨⟨(R Z1169 u21 21),Z4355,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R Z1945 u37 37),Z5183,(R Z1945 u37 37),(R Z1945 u37 37)⟩,⟨Z2734,(R (R Z6371 u37 37) u101 101),Z2734,Z2734⟩,⟨Z3505,Z7359,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u71 71),Z3735,Z7578,(R (R Z403 u70 70) u71 71)⟩,⟨Z1399,Z4711,Z1399,Z1399⟩,⟨(R Z2187 u74 74),Z5368,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3018,Z6808,Z3018,Z3018⟩⟩,⟨⟨(R (R (R Z718 u70 70) u74 74) u77 77),Z3880,(R (R Z7743 u37 37) u101 101),(R (R (R Z718 u70 70) u74 74) u77 77)⟩,⟨(R u96 Z1558 96),Z4868,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2319 u37 37),Z5712,(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3201,(R (R (R Z7060 u37 37) u71 71) u101 101),Z3201,Z3201⟩⟩,⟨⟨Z1008,Z4175,Z1008,Z1008⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z5078,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2476 112),(R Z6142 u71 71),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3392,(R Z7226 u74 74),Z3392,Z3392⟩⟩,⟨⟨(R u32 Z1216 32),Z4419,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z1998 u37 37),Z5211,(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨Z2776,(R (R Z6502 u37 37) u101 101),Z2776,Z2776⟩,⟨Z3555,(R Z7408 u77 77),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R (R Z534 u3 3) u9 9),Z3774,Z7598,(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1425 32),Z4745,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2218,Z5434,Z2218,Z2218⟩,⟨Z3054,(R (R Z6887 u70 70) u71 71),Z3054,Z3054⟩⟩,⟨⟨(R Z773 u77 77),Z4007,(R (R Z7774 u37 37) u101 101),(R Z773 u77 77)⟩,⟨(R u96 Z1599 96),Z4924,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2361 48),(R Z5883 u71 71),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3233,(R Z7104 u71 71),Z3233,Z3233⟩⟩,⟨⟨Z1034,Z4233,Z1034,Z1034⟩,⟨Z1822,Z5111,Z1822,Z1822⟩,⟨(R u115 (R u113 Z2605 113) 115),(R Z6218 u74 74),(R u115 (R u113 Z2605 113) 115),(R u115 (R u113 Z2605 113) 115)⟩,⟨Z3433,(R (R (R Z7265 u37 37) u74 74) u101 101),Z3433,Z3433⟩⟩,⟨⟨(R Z1275 u9 9),Z4505,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R u48 Z2044 48),Z5250,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2810 u51 51),Z6586,(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3613,(R (R (R Z7453 u37 37) u77 77) u101 101),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z3618,(R (R (R Z7464 u37 37) u77 77) u101 101),Z159⟩,⟨(R (R Z1301 u73 73) u81 81),Z4545,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u112 Z2058 112),Z5257,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2821,(R (R Z6608 u37 37) u101 101),Z2821,Z2821⟩⟩,⟨⟨Z548,Z3800,(R (R Z7606 u37 37) u101 101),Z548⟩,⟨(R u96 Z1440 96),Z4754,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2227,Z5439,Z2227,Z2227⟩,⟨Z3075,(R (R Z6903 u70 70) u74 74),Z3075,Z3075⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4029,Z7781,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1604 96),Z4933,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2376 112),(R Z5958 u71 71),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3250,(R Z7123 u71 71),Z3250,Z3250⟩⟩,⟨⟨Z1039,Z4243,Z1039,Z1039⟩,⟨Z1834,Z5122,Z1834,Z1834⟩,⟨(R u115 (R u113 Z2616 113) 115),Z6239,(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩,⟨Z3441,(R (R (R Z7270 u37 37) u74 74) u101 101),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z262,Z3654,Z7500,Z262⟩,⟨Z1337,Z4617,Z1337,Z1337⟩,⟨(R (R Z2130 u97 97) u121 121),Z5286,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z2885,Z6638,Z2885,Z2885⟩⟩,⟨⟨Z588,Z3843,(R (R Z7697 u37 37) u101 101),Z588⟩,⟨(R Z1488 u21 21),Z4779,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u48 Z2248 48),Z5531,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3115,(R (R (R Z6963 u37 37) u70 70) u101 101),Z3115,Z3115⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4083,(R (R Z7811 u37 37) u101 101),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1644 96),Z4998,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2408 48),(R (R Z6034 u70 70) u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3317,(R Z7157 u71 71),Z3317,Z3317⟩⟩,⟨⟨(R u85 Z1122 85),Z4307,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1863,Z5147,Z1863,Z1863⟩,⟨(R u115 Z2663 115),(R (R (R Z6318 u37 37) u77 77) u101 101),(R u115 Z2663 115),(R u115 Z2663 115)⟩,⟨Z3467,Z7315,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z357,Z3704,(R (R Z7543 u37 37) u101 101),Z357⟩,⟨Z1374,Z4679,Z1374,Z1374⟩,⟨Z2164,Z5316,Z2164,Z2164⟩,⟨Z2985,(R (R (R Z6756 u37 37) u74 74) u101 101),Z2985,Z2985⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z3864,Z7718,(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1530 32),Z4817,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2286 112),Z5629,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3176,(R (R (R Z7013 u37 37) u70 70) u101 101),Z3176,Z3176⟩⟩,⟨⟨Z992,Z4143,Z992,Z992⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5063,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2458 48),(R (R Z6110 u71 71) u77 77),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3351,(R Z7209 u74 74),Z3351,Z3351⟩⟩,⟨⟨(R u85 Z1178 85),Z4385,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z1967,Z5194,Z1967,Z1967⟩,⟨Z2743,Z6414,Z2743,Z2743⟩,⟨Z3515,(R (R Z7372 u37 37) u101 101),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z478,Z3759,Z7585,Z478⟩,⟨Z1407,Z4721,Z1407,Z1407⟩,⟨Z2199,Z5393,Z2199,Z2199⟩,⟨(R u115 Z3030 115),Z6836,(R u115 Z3030 115),(R u115 Z3030 115)⟩⟩,⟨⟨Z735,Z3885,Z7748,Z735⟩,⟨Z1572,Z4885,Z1572,Z1572⟩,⟨(R Z2344 u77 77),Z5743,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3206,(R Z7086 u71 71),Z3206,Z3206⟩⟩,⟨⟨Z1015,Z4187,Z1015,Z1015⟩,⟨(R (R Z1788 u3 3) u51 51),Z5089,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2481 112),(R Z6170 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3399,(R Z7246 u74 74),Z3399,Z3399⟩⟩,⟨⟨(R u96 Z1232 96),Z4449,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2025 u71 71) u101 101),Z5227,(R (R Z2025 u71 71) u101 101),(R (R Z2025 u71 71) u101 101)⟩,⟨(R (R Z2785 u114 114) u117 117),Z6534,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,⟨Z3566,(R Z7414 u77 77),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3633,(R Z7468 u77 77),(R (R Z164 u2 2) u3 3)⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z4575,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨(R u112 Z2067 112),Z5261,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u115 Z2831 115),(R (R Z6615 u37 37) u101 101),(R u115 Z2831 115),(R u115 Z2831 115)⟩⟩,⟨⟨(R Z561 u73 73),Z3811,(R (R Z7610 u37 37) u101 101),(R Z561 u73 73)⟩,⟨(R u96 Z1450 96),Z4760,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2231,Z5459,Z2231,Z2231⟩,⟨Z3086,(R (R (R (R Z6909 u37 37) u70 70) u74 74) u101 101),Z3086,Z3086⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4039,(R (R Z7799 u37 37) u101 101),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1608 96),Z4948,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2386 112),Z5974,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3259,(R (R (R Z7137 u37 37) u71 71) u101 101),Z3259,Z3259⟩⟩,⟨⟨(R u85 (R u69 Z1071 69) 85),Z4251,(R u85 (R u69 Z1071 69) 85),(R u85 (R u69 Z1071 69) 85)⟩,⟨Z1840,Z5133,Z1840,Z1840⟩,⟨Z2645,Z6271,Z2645,Z2645⟩,⟨Z3447,(R Z7275 u74 74),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3671,(R (R Z7523 u37 37) u101 101),(R (R Z269 u2 2) u5 5)⟩,⟨Z1348,Z4629,Z1348,Z1348⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z5291,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z2891,Z6670,Z2891,Z2891⟩⟩,⟨⟨Z600,Z3850,Z7702,Z600⟩,⟨Z1499,Z4795,Z1499,Z1499⟩,⟨(R u48 Z2255 48),Z5543,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3131 u57 57),(R Z6970 u70 70),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z936,Z4101,(R (R Z7815 u37 37) u101 101),Z936⟩,⟨(R u96 Z1648 96),Z5017,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2428 112),(R Z6048 u70 70),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3321,(R (R (R Z7180 u37 37) u74 74) u101 101),Z3321,Z3321⟩⟩,⟨⟨Z1134,Z4323,Z1134,Z1134⟩,⟨Z1868,Z5160,Z1868,Z1868⟩,⟨Z2673,(R Z6338 u77 77),Z2673,Z2673⟩,⟨Z3493,Z7319,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z374,Z3710,Z7549,Z374⟩,⟨Z1381,Z4691,Z1381,Z1381⟩,⟨Z2170,Z5333,Z2170,Z2170⟩,⟨(R (R Z2994 u114 114) u121 121),(R Z6761 u74 74),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z678,Z3873,(R (R Z7733 u37 37) u101 101),Z678⟩,⟨(R u32 Z1534 32),Z4839,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2302,Z5685,Z2302,Z2302⟩,⟨Z3182,(R Z7024 u70 70),Z3182,Z3182⟩⟩,⟨⟨Z997,Z4155,Z997,Z997⟩,⟨(R (R Z1735 u2 2) u50 50),Z5067,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u48 Z2466 48),(R Z6126 u71 71),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3372,(R Z7218 u74 74),Z3372,Z3372⟩⟩,⟨⟨(R Z1199 u71 71),Z4399,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R (R Z1975 u70 70) u101 101),Z5200,(R (R Z1975 u70 70) u101 101),(R (R Z1975 u70 70) u101 101)⟩,⟨Z2750,(R (R Z6420 u37 37) u101 101),Z2750,Z2750⟩,⟨Z3533,(R (R Z7376 u37 37) u101 101),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),Z3763,Z7590,(R (R Z484 u2 2) u9 9)⟩,⟨Z1411,Z4731,Z1411,Z1411⟩,⟨Z2204,Z5413,Z2204,Z2204⟩,⟨Z3035,(R (R Z6857 u37 37) u101 101),Z3035,Z3035⟩⟩,⟨⟨Z739,Z3977,Z7767,Z739⟩,⟨(R u32 Z1576 32),Z4905,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2348,Z5766,Z2348,Z2348⟩,⟨Z3211,(R Z7091 u71 71),Z3211,Z3211⟩⟩,⟨⟨Z1019,Z4205,Z1019,Z1019⟩,⟨(R u115 Z1797 115),Z5100,(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨(R u112 Z2487 112),(R Z6182 u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3418,(R Z7255 u74 74),Z3418,Z3418⟩⟩,⟨⟨(R u96 Z1241 96),Z4461,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2029 u71 71) u101 101),Z5234,(R (R Z2029 u71 71) u101 101),(R (R Z2029 u71 71) u101 101)⟩,⟨Z2795,(R (R Z6569 u37 37) u101 101),Z2795,Z2795⟩,⟨Z3577,(R Z7419 u77 77),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨Z186,Z3642,Z7490,Z186⟩,⟨Z1317,Z4589,Z1317,Z1317⟩,⟨(R u112 Z2074 112),Z5265,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2841,(R (R Z6621 u37 37) u101 101),Z2841,Z2841⟩⟩,⟨⟨Z567,Z3823,Z7615,Z567⟩,⟨(R u96 Z1457 96),Z4766,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2235,Z5469,Z2235,Z2235⟩,⟨Z3101,(R (R (R (R Z6938 u37 37) u70 70) u77 77) u101 101),Z3101,Z3101⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4047,(R (R Z7803 u37 37) u101 101),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u32 Z1629 32),Z4971,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2390 112),Z5994,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7148 u37 37) u71 71) u101 101),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1095,Z4277,Z1095,Z1095⟩,⟨Z1846,Z5139,Z1846,Z1846⟩,⟨(R (R Z2649 u50 50) u51 51),Z6282,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3455,(R Z7280 u74 74),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z309,Z3677,(R (R Z7531 u37 37) u101 101),Z309⟩,⟨(R Z1356 u74 74),Z4641,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2144,Z5299,Z2144,Z2144⟩,⟨Z2959,Z6710,Z2959,Z2959⟩⟩,⟨⟨Z616,Z3856,(R (R Z7707 u37 37) u101 101),Z616⟩,⟨(R u85 Z1507 85),Z4803,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2269 112),Z5562,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R (R Z3152 u117 117) u121 121),(R Z6989 u70 70),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4113,Z7819,(R (R Z962 u3 3) u51 51)⟩,⟨(R u96 Z1652 96),Z5046,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2432 112),(R Z6066 u70 70),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3325,(R Z7185 u74 74),Z3325,Z3325⟩⟩,⟨⟨Z1154,Z4337,Z1154,Z1154⟩,⟨Z1937,Z5173,Z1937,Z1937⟩,⟨(R u49 Z2686 49),Z6351,(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3500,(R (R Z7345 u37 37) u101 101),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z379,Z3718,Z7563,Z379⟩,⟨Z1390,Z4701,Z1390,Z1390⟩,⟨(R Z2184 u74 74),Z5357,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3005,Z6793,Z3005,Z3005⟩⟩,⟨⟨Z694,Z3877,Z7740,Z694⟩,⟨(R u96 Z1549 96),Z4860,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2316 u37 37),Z5695,(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3191,(R (R Z7046 u71 71) u74 74),Z3191,Z3191⟩⟩,⟨⟨Z1002,Z4169,Z1002,Z1002⟩,⟨(R (R Z1759 u97 97) u114 114),Z5071,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2473 112),(R (R (R Z6138 u37 37) u71 71) u101 101),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3384,(R Z7222 u74 74),Z3384,Z3384⟩⟩,⟨⟨(R u32 Z1210 32),Z4411,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1995,Z5204,Z1995,Z1995⟩,⟨(R Z2759 u50 50),Z6442,(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3540,(R (R (R Z7403 u37 37) u77 77) u101 101),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z522,Z3769,Z7595,Z522⟩,⟨(R u32 Z1419 32),Z4739,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2211,Z5431,Z2211,Z2211⟩,⟨(R u115 Z3045 115),(R (R Z6861 u37 37) u101 101),(R u115 Z3045 115),(R u115 Z3045 115)⟩⟩,⟨⟨Z749,Z3989,(R (R Z7771 u37 37) u101 101),Z749⟩,⟨(R u32 Z1580 32),Z4916,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2352 48),Z5833,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3226,(R (R (R Z7099 u37 37) u71 71) u101 101),Z3226,Z3226⟩⟩,⟨⟨Z1029,Z4217,Z1029,Z1029⟩,⟨Z1818,Z5107,Z1818,Z1818⟩,⟨(R u115 (R u113 Z2602 113) 115),(R (R (R Z6202 u37 37) u74 74) u101 101),(R u115 (R u113 Z2602 113) 115),(R u115 (R u113 Z2602 113) 115)⟩,⟨Z3427,(R Z7262 u74 74),Z3427,Z3427⟩⟩,⟨⟨(R u96 Z1247 96),Z4493,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2038 48),Z5242,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2803,Z6574,Z2803,Z2803⟩,⟨Z3594,(R Z7439 u77 77),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3649,Z7495,(R (R Z190 u66 66) u67 67)⟩,⟨Z1328,Z4609,Z1328,Z1328⟩,⟨(R (R Z2107 u9 9) u57 57),Z5272,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2866,(R (R Z6625 u37 37) u101 101),Z2866,Z2866⟩⟩,⟨⟨Z580,Z3830,Z7624,Z580⟩,⟨Z1478,Z4773,Z1478,Z1478⟩,⟨Z2240,Z5513,Z2240,Z2240⟩,⟨Z3107,(R Z6956 u70 70),Z3107,Z3107⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4055,(R (R Z7807 u37 37) u101 101),(R (R Z907 u2 2) u50 50)⟩,⟨(R u32 Z1638 32),Z4985,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2404 48),Z6018,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7153 u71 71),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z1116 u21 21),Z4291,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1857,Z5143,Z1857,Z1857⟩,⟨(R u115 Z2659 115),(R Z6298 u77 77),(R u115 Z2659 115),(R u115 Z2659 115)⟩,⟨Z3462,(R Z7290 u74 74),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3686,(R (R Z7539 u37 37) u101 101),(R (R Z326 u3 3) u5 5)⟩,⟨Z1360,Z4665,Z1360,Z1360⟩,⟨Z2155,Z5305,Z2155,Z2155⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z6748 u74 74),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z628,Z3860,(R (R Z7711 u37 37) u101 101),Z628⟩,⟨(R u32 Z1520 32),Z4808,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2279 112),Z5577,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R (R Z3157 u117 117) u121 121),(R (R (R Z7009 u37 37) u70 70) u101 101),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4123,Z7828,(R (R Z983 u67 67) u81 81)⟩,⟨(R u96 Z1656 96),Z5059,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2436 112),(R Z6094 u70 70),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3333,(R Z7202 u74 74),Z3333,Z3333⟩⟩,⟨⟨(R Z1170 u21 21),Z4361,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R Z1946 u37 37),Z5184,(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨Z2736,(R (R Z6372 u37 37) u101 101),Z2736,Z2736⟩,⟨Z3506,Z7360,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z404 u71 71),Z3739,Z7579,(R Z404 u71 71)⟩,⟨Z1400,Z4713,Z1400,Z1400⟩,⟨(R Z2188 u74 74),Z5374,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z6810 u37 37) u101 101),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R (R (R Z719 u70 70) u74 74) u77 77),Z3881,(R (R Z7744 u37 37) u101 101),(R (R (R Z719 u70 70) u74 74) u77 77)⟩,⟨(R u96 Z1559 96),Z4869,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2327,Z5720,Z2327,Z2327⟩,⟨Z3202,(R (R Z7069 u71 71) u77 77),Z3202,Z3202⟩⟩,⟨⟨Z1010,Z4179,Z1010,Z1010⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z5080,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2477 112),(R Z6146 u71 71),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3393,(R Z7239 u74 74),Z3393,Z3393⟩⟩,⟨⟨(R u32 Z1218 32),Z4423,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z1999 u37 37),Z5217,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z2780,(R (R Z6503 u37 37) u101 101),Z2780,Z2780⟩,⟨Z3559,(R Z7409 u77 77),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R (R Z536 u3 3) u9 9),Z3793,Z7599,(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1426 32),Z4746,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2219,Z5435,Z2219,Z2219⟩,⟨Z3055,(R (R Z6888 u70 70) u71 71),Z3055,Z3055⟩⟩,⟨⟨(R (R Z774 u71 71) u77 77),Z4011,(R (R Z7775 u37 37) u101 101),(R (R Z774 u71 71) u77 77)⟩,⟨(R u96 Z1600 96),Z4926,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2362 48),(R Z5887 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3234,(R Z7106 u71 71),Z3234,Z3234⟩⟩,⟨⟨Z1035,Z4235,Z1035,Z1035⟩,⟨Z1825,Z5113,Z1825,Z1825⟩,⟨(R u115 (R u113 Z2612 113) 115),(R Z6226 u74 74),(R u115 (R u113 Z2612 113) 115),(R u115 (R u113 Z2612 113) 115)⟩,⟨Z3434,(R (R (R Z7266 u37 37) u74 74) u101 101),Z3434,Z3434⟩⟩,⟨⟨(R (R Z1278 u9 9) u57 57),Z4507,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u48 Z2045 48),Z5252,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2813 u51 51),Z6598,(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3614,(R Z7457 u77 77),Z3614,Z3614⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37510 ok37510)
