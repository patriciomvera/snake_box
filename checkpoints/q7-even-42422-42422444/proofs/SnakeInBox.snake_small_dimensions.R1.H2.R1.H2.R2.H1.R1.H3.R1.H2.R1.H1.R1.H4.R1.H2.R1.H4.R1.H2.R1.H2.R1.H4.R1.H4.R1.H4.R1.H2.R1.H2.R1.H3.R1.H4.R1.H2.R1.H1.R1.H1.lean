import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s39807 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 1056889) (lf 7231889373497756303386) (lf 1106053)) (node (lf 57727112224777) (lf 9150485859658302554128) (lf 57727112224777) (lf 57727112224777)) (node (lf 178126521434181) (lf 8043744296414825070664) (lf 178126521434181) (lf 178126521434181)) (node (lf 6241820749) (lf 1157560358258262098) (lf 6241820749) (lf 6241820749))) (node (node (lf 95118293082253) (lf 3424553) (lf 108862657576996) (lf 95118293082253)) (node (lf 25841409253391) (lf 9372080982320913285148) (lf 25841409253391) (lf 25841409253391)) (node (lf 8560262142083443769480) (lf 725164211529007112) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1925315) (lf 7453250292487068925960) (lf 1925315) (lf 1925315))) (node (node (lf 14295670941) (lf 3318163) (lf 8560181056392919564330) (lf 14295670941)) (node (lf 11437512784544570728486) (lf 8855274917277769089064) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 5436448785) (lf 909815644944941070) (lf 5436448785) (lf 5436448785)) (node (lf 1080992568731861164) (lf 8560027917512914272268) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 1302559) (lf 1144046259834699888) (lf 9224416980828165046342) (lf 1302559)) (node (lf 4094009373) (lf 9298276001523035996206) (lf 4094009373) (lf 4094009373)) (node (lf 135804653068499) (lf 945847192018108454) (lf 135804653068499) (lf 135804653068499)) (node (lf 66528440393833) (lf 8560036925811680657422) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 11208302727) (lf 3383707) (lf 7748524308352129875994) (lf 11208302727)) (node (lf 128105521160329) (lf 7895918115857467949080) (lf 128105521160329) (lf 128105521160329)) (node (lf 8412670172895966150788) (lf 9372062994310682837068) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6376087639) (lf 5682227753418909384712) (lf 6376087639) (lf 6376087639))) (node (node (lf 1215997190170869775) (lf 3424567) (lf 135250937036836) (lf 1215997190170869775)) (node (lf 3288719401) (lf 9371729702649489375262) (lf 3288719401) (lf 3288719401)) (node (lf 1053955576194228418) (lf 945844441561317384) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 16577781927) (lf 7748524298456525225992) (lf 16577781927) (lf 16577781927))) (node (node (lf 14429905031) (lf 3260777) (lf 127554758180906) (lf 14429905031)) (node (lf 3825655849) (lf 9371873823335123632168) (lf 3825655849) (lf 3825655849)) (node (lf 63227757764691) (lf 891801247240732698) (lf 63227757764691) (lf 63227757764691)) (node (lf 7986896979) (lf 93467883945996) (lf 7986896979) (lf 7986896979))) (node (node (lf 1319069) (lf 7600761199080276983824) (lf 137452510462026) (lf 1319069)) (node (lf 8523341883) (lf 8855337975369133785142) (lf 8523341883) (lf 8523341883)) (node (lf 8120901705) (lf 909820594022334506) (lf 8120901705) (lf 8120901705)) (node (lf 9445854496202495295672) (lf 9224254820455253835790) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 1188989886728962057) (lf 3490065) (lf 9224416956638909235226) (lf 1188989886728962057)) (node (lf 129205167055019) (lf 6420178592157042720796) (lf 129205167055019) (lf 129205167055019)) (node (lf 8486430125394151096454) (lf 9150566961834990714964) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 17114587343) (lf 7748272096877392019464) (lf 17114587343) (lf 17114587343))) (node (node (lf 1187857) (lf 3293509) (lf 8560172046994641551398) (lf 1187857)) (node (lf 16174686377) (lf 8043699237328807100446) (lf 16174686377) (lf 16174686377)) (node (lf 13758980237) (lf 1157515273583230988) (lf 13758980237) (lf 13758980237)) (node (lf 136905372803273) (lf 127552476479496) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14563877001) (lf 3277175) (lf 8560199085085080240196) (lf 14563877001)) (node (lf 12416524441) (lf 9371846803936382615596) (lf 12416524441) (lf 12416524441)) (node (lf 64327672045651) (lf 1125988427864424474) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905641074869) (lf 9076689873965052117004) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 99517413499013) (lf 9371657637358869921808) (lf 137454523727976) (lf 99517413499013)) (node (lf 516153) (lf 9372080996614564446262) (lf 516153) (lf 516153)) (node (lf 67626341195859) (lf 1157540566109143108) (lf 67626341195859) (lf 67626341195859)) (node (lf 139105067163835) (lf 9224317870850037137422) (lf 139105067163835) (lf 139105067163835)))) (node (node (node (lf 6198790635083801870468) (lf 3408159) (lf 7305676355290286866468) (lf 6198790635083801870468)) (node (lf 95119232770189) (lf 9371765730346996776988) (lf 95119232770189) (lf 95119232770189)) (node (lf 119310502125765) (lf 9372026973210245202010) (lf 119310502125765) (lf 119310502125765)) (node (lf 1810641) (lf 9224065665972369047560) (lf 1810641) (lf 1810641))) (node (node (lf 114910844559501) (lf 3457357) (lf 134151559610406) (lf 114910844559501)) (node (lf 12685058213) (lf 6420241649148895789096) (lf 12685058213) (lf 12685058213)) (node (lf 122609439695047) (lf 10805673996) (lf 122609439695047) (lf 122609439695047)) (node (lf 1925291) (lf 9224011624975863758860) (lf 1925291) (lf 1925291))) (node (node (lf 102265185861787) (lf 3506557) (lf 9076897070334237114436) (lf 102265185861787)) (node (lf 12819325083) (lf 9150485876150976970798) (lf 12819325083) (lf 12819325083)) (node (lf 14832804037) (lf 17248321572) (lf 14832804037) (lf 14832804037)) (node (lf 13798705064518622036022) (lf 137448349712396) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 96218610196615) (lf 7600842263873569800208) (lf 96218610196615) (lf 96218610196615)) (node (lf 1515697) (lf 9371909862027747311674) (lf 1515697) (lf 1515697)) (node (lf 138003676356763) (lf 1126008769299300422) (lf 138003676356763) (lf 138003676356763)) (node (lf 16980599005) (lf 7748371185964799000602) (lf 16980599005) (lf 16980599005))))) (node (node (node (node (lf 9463472261) (lf 2105593) (lf 93468823470106) (lf 9463472261)) (node (lf 101716168335525) (lf 9371864802941729341456) (lf 101716168335525) (lf 101716168335525)) (node (lf 112713432342661) (lf 9371909869724328706120) (lf 112713432342661) (lf 112713432342661)) (node (lf 8389369885) (lf 17248878696) (lf 8389369885) (lf 8389369885))) (node (node (lf 112711552835717) (lf 3244331) (lf 7748542328248197529636) (lf 112711552835717)) (node (lf 97318524510351) (lf 9150341752166807830558) (lf 97318524510351) (lf 97318524510351)) (node (lf 58829174317131) (lf 1157516372826439688) (lf 58829174317131) (lf 58829174317131)) (node (lf 15638241477) (lf 9002776794681489833992) (lf 15638241477) (lf 15638241477))) (node (node (lf 116560313417880) (lf 3473761) (lf 9224263843047671382058) (lf 116560313417880)) (node (lf 16577405111) (lf 7896107275837910876200) (lf 16577405111) (lf 16577405111)) (node (lf 14027448525) (lf 1044923633766301710) (lf 14027448525) (lf 14027448525)) (node (lf 1974385) (lf 7231871351402665394188) (lf 1974385) (lf 1974385))) (node (node (lf 10671579279) (lf 5829855753602429288464) (lf 9076897071433748742214) (lf 10671579279)) (node (lf 12685107373) (lf 9371846808334429126708) (lf 12685107373) (lf 12685107373)) (node (lf 16577650899) (lf 11141390374) (lf 16577650899) (lf 16577650899)) (node (lf 66528440295481) (lf 7305676343195658960910) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 13355835527) (lf 3326217) (lf 9076689881661633511450) (lf 13355835527)) (node (lf 8560118005452542083208) (lf 7600842268271616311320) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 179225630408775) (lf 9150548944137946316878) (lf 179225630408775) (lf 179225630408775)) (node (lf 8523604055) (lf 7305541231908302716936) (lf 8523604055) (lf 8523604055))) (node (node (lf 87420906365063) (lf 3350935) (lf 9224480012531250675748) (lf 87420906365063)) (node (lf 7583703085) (lf 9150404802561591132190) (lf 7583703085) (lf 7583703085)) (node (lf 44535388921925) (lf 10805641224) (lf 44535388921925) (lf 44535388921925)) (node (lf 66528037642313) (lf 9076689871766028861448) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 117659959230598) (lf 3375473) (lf 134151828045866) (lf 117659959230598)) (node (lf 3825639449) (lf 9150548923247225389096) (lf 3825639449) (lf 3825639449)) (node (lf 7718215763) (lf 945844442769276954) (lf 7718215763) (lf 7718215763)) (node (lf 68727597867093) (lf 7453367388276404027404) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 29140078370853) (lf 6420178585559972954128) (lf 127557442535506) (lf 29140078370853)) (node (lf 4228243487) (lf 7822347328837284118582) (lf 4228243487) (lf 4228243487)) (node (lf 14564384969) (lf 1044928582843695146) (lf 14564384969) (lf 14564384969)) (node (lf 69827377979483) (lf 108861181181966) (lf 69827377979483) (lf 69827377979483)))) (node (node (node (lf 92919001325703) (lf 3408153) (lf 9076897047244492931098) (lf 92919001325703)) (node (lf 128655344107691) (lf 9371657643955939688476) (lf 128655344107691) (lf 128655344107691)) (node (lf 44535120453701) (lf 9298276022413756923988) (lf 44535120453701) (lf 44535120453701)) (node (lf 778321) (lf 9076437670186895654920) (lf 778321) (lf 778321))) (node (node (lf 26939175854089) (lf 3227975) (lf 7748524314949199642662) (lf 26939175854089)) (node (lf 12483739828) (lf 9150512888952648220702) (lf 12483739828) (lf 12483739828)) (node (lf 13758931085) (lf 882794047046451212) (lf 13758931085) (lf 13758931085)) (node (lf 9150666052579048063176) (lf 135249057988616) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 50029859676187) (lf 3449251) (lf 9224281871739832057924) (lf 50029859676187)) (node (lf 1531963) (lf 7600869301964008489006) (lf 1531963) (lf 1531963)) (node (lf 12544308438262711230532) (lf 765702107411333156) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1135043461982617780) (lf 111060070252556) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1026919682631073957) (lf 7527028265980833103888) (lf 137455329034356) (lf 1026919682631073957)) (node (lf 466993) (lf 9371846811632964010042) (lf 466993) (lf 466993)) (node (lf 67626072694811) (lf 17248583748) (lf 67626072694811) (lf 67626072694811)) (node (lf 140204578660539) (lf 9224416950041839468558) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 7379454317793767399558) (lf 3178789) (lf 93469494558756) (lf 7379454317793767399558)) (node (lf 11611234445) (lf 7527172387765978988572) (lf 11611234445) (lf 11611234445)) (node (lf 128107668906183) (lf 9372063014101892137072) (lf 128107668906183) (lf 128107668906183)) (node (lf 2105561) (lf 7748371176069194350600) (lf 2105561) (lf 2105561))) (node (node (lf 7674638256168252850312) (lf 3277139) (lf 9224471006431507546150) (lf 7674638256168252850312)) (node (lf 16443154597) (lf 7379481348182792060968) (lf 16443154597) (lf 16443154597)) (node (lf 999913480378728646) (lf 1157560353560641548) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 16175161517) (lf 7305604284502109274124) (lf 16175161517) (lf 16175161517))) (node (node (lf 119859250970779) (lf 3441023) (lf 8560199086184591867974) (lf 119859250970779)) (node (lf 12550758555) (lf 8043708253324154880046) (lf 12550758555) (lf 12550758555)) (node (lf 1761367) (lf 1125990077601628196) (lf 1761367) (lf 1761367)) (node (lf 136905775440055) (lf 6051225688587089690638) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 127005875364007) (lf 9371729694952907980816) (lf 127005875364007) (lf 127005875364007)) (node (lf 2105521) (lf 9150666026733141884986) (lf 2105521) (lf 2105521)) (node (lf 138003407790235) (lf 1157552661139882058) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445872513900345000124) (lf 9076536759274302636058) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 1155205) (lf 3252619) (lf 7305793443383040573466) (lf 1155205)) (node (lf 128104984289447) (lf 9371873810140984098832) (lf 128104984289447) (lf 128104984289447)) (node (lf 125908377247941) (lf 9372026963314640552008) (lf 125908377247941) (lf 125908377247941)) (node (lf 14832853149) (lf 17248977012) (lf 14832853149) (lf 14832853149))) (node (node (lf 918828891648401540) (lf 3457325) (lf 9076707901557701165092) (lf 918828891648401540)) (node (lf 105015105904783) (lf 8043555122140730982430) (lf 105015105904783) (lf 105015105904783)) (node (lf 1486246156383649867) (lf 882780298318979080) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1876133) (lf 7453367386077380771848) (lf 1876133) (lf 1876133))) (node (node (lf 12282224793) (lf 3162467) (lf 9002920928561263624234) (lf 12282224793)) (node (lf 1564855) (lf 9298059825442386935848) (lf 1564855) (lf 1564855)) (node (lf 14027432137) (lf 1157559254183215118) (lf 14027432137) (lf 14027432137)) (node (lf 16175145169) (lf 91268860657676) (lf 16175145169) (lf 16175145169))) (node (node (lf 14966579343) (lf 7600743184681767469072) (lf 115462277578826) (lf 14966579343)) (node (lf 12685058205) (lf 9371909858729212428340) (lf 12685058205) (lf 12685058205)) (node (lf 9076798002144061571270) (lf 1107976778603741222) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 113643749955258445950812216) (lf 9002776797980024717326) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 1122313) (lf 3293453) (lf 8560235090792355086362) (lf 1122313)) (node (lf 32438747504683) (lf 9371864807339775852568) (lf 32438747504683) (lf 32438747504683)) (node (lf 127007486189767) (lf 9298140911126400680014) (lf 127007486189767) (lf 127007486189767)) (node (lf 8523603999) (lf 9002641686692668473352) (lf 8523603999) (lf 8523603999))) (node (node (lf 113811198713999) (lf 3473729) (lf 8560054953404329705510) (lf 113811198713999)) (node (lf 11879702701) (lf 8043618172535514284062) (lf 11879702701) (lf 11879702701)) (node (lf 12249052440094493458444) (lf 1107974028146950152) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1621361844068098088) (lf 111059801817096) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 10330573028833030774792) (lf 3482023) (lf 9224471008630530801706) (lf 10330573028833030774792)) (node (lf 8120639513) (lf 9372026945722454507560) (lf 8120639513) (lf 8120639513)) (node (lf 12470512453668972429395) (lf 1157552657918656538) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 13724936103172250681428) (lf 9002893890470824935436) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 160532187643941) (lf 7379409277394614468624) (lf 134154512400466) (lf 160532187643941)) (node (lf 12819325087) (lf 9371900852629469298742) (lf 12819325087) (lf 12819325087)) (node (lf 16711885013) (lf 17248370730) (lf 16711885013) (lf 16711885013)) (node (lf 68727731871803) (lf 8560199055398266290190) (lf 68727731871803) (lf 68727731871803)))) (node (node (node (lf 92918464454789) (lf 3522841) (lf 7231871364596804927524) (lf 92918464454789)) (node (lf 33538124898341) (lf 9150341751067296202780) (lf 33538124898341) (lf 33538124898341)) (node (lf 57729259986953) (lf 9298140915524447191126) (lf 57729259986953) (lf 57729259986953)) (node (lf 663585) (lf 6272586614173472079880) (lf 663585) (lf 663585))) (node (node (lf 82209907429036952849072140) (lf 3457353) (lf 9224263840848648126502) (lf 82209907429036952849072140)) (node (lf 1482805) (lf 8043744273325080887326) (lf 1482805) (lf 1482805)) (node (lf 44535523139655) (lf 1157533965281181708) (lf 44535523139655) (lf 44535523139655)) (node (lf 9150666052579047833768) (lf 9224479997138087886856) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 3959676955) (lf 3219847) (lf 9076743947946906239044) (lf 3959676955)) (node (lf 11585104751533025091610) (lf 9150404811357684154414) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 121510330785989) (lf 891802896977936420) (lf 121510330785989) (lf 121510330785989)) (node (lf 69827109511283) (lf 9076743917160580661260) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1368103) (lf 7379472327789397770256) (lf 1368103) (lf 1368103)) (node (lf 1564857) (lf 8043708259921224646714) (lf 1564857) (lf 1564857)) (node (lf 121510733439179) (lf 909835987185123398) (lf 121510733439179) (lf 121510733439179)) (node (lf 1144052309766652090) (lf 9076897040647423164430) (lf 1144052309766652090) (lf 1144052309766652090)))) (node (node (node (lf 42333143965709) (lf 3309861) (lf 7305793448880598712356) (lf 42333143965709)) (node (lf 103915460010125) (lf 9371900838335818137628) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912455598217) (lf 141302814277665) (lf 114912455598217) (lf 114912455598217)) (node (lf 9445732885817342951584) (lf 7305658325498614562824) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 10537345157) (lf 3424597) (lf 7748515309948968140842) (lf 10537345157)) (node (lf 12685058213) (lf 7379508369780556333096) (lf 12685058213) (lf 12685058213)) (node (lf 999913480378695822) (lf 738678859104550926) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 16980517037) (lf 84671790792716) (lf 16980517037) (lf 16980517037))) (node (node (lf 85837127663781805736280076) (lf 927848737299611694) (lf 9224281872839343685702) (lf 85837127663781805736280076)) (node (lf 9224227824150619963546) (lf 9371873826633658515502) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 65427317907527) (lf 1157518573862993958) (lf 65427317907527) (lf 65427317907527)) (node (lf 140204310192311) (lf 7748326143371455447054) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1035927981128999046) (lf 9371765723749927010320) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1630403) (lf 9371864833728054919240) (lf 1630403) (lf 1630403)) (node (lf 9224371956933029609626) (lf 1157560357721391178) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14093889002893577273406) (lf 7305658335394219212826) (lf 14093889002893577273406) (lf 14093889002893577273406))))) (node (node (node (node (lf 1613957) (lf 3449251) (lf 9002893898167406329882) (lf 1613957)) (node (lf 97318121808009) (lf 9372080975723843518480) (lf 97318121808009) (lf 97318121808009)) (node (lf 8412670172896167502018) (lf 9371873843126332932172) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16980353229) (lf 1157560360539963508) (lf 16980353229) (lf 16980353229))) (node (node (lf 25840603766799) (lf 3424565) (lf 9076743930354720194596) (lf 25840603766799)) (node (lf 855780697969082510) (lf 8043564129339985739806) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 129207314784459) (lf 891801246032773128) (lf 129207314784459) (lf 129207314784459)) (node (lf 16577798375) (lf 9002893888271801679880) (lf 16577798375) (lf 16577798375))) (node (node (lf 14429905049) (lf 3309923) (lf 115460130095146) (lf 14429905049)) (node (lf 2023607) (lf 7896134297435675148328) (lf 2023607) (lf 2023607)) (node (lf 14027399313) (lf 747686059164614682) (lf 14027399313) (lf 14027399313)) (node (lf 7986913395) (lf 7305676342096147333132) (lf 7986913395) (lf 7986913395))) (node (node (lf 270365) (lf 6198808649475800924176) (lf 127556905664586) (lf 270365)) (node (lf 16980091037) (lf 9372080995515052818484) (lf 16980091037) (lf 16980091037)) (node (lf 5973401625) (lf 882798996258062378) (lf 5973401625) (lf 5973401625)) (node (lf 136905775554777) (lf 8560172033800502018062) (lf 136905775554777) (lf 136905775554777)))) (node (node (node (lf 40134926082057) (lf 3326223) (lf 9224317877447106904090) (lf 40134926082057)) (node (lf 1342130966965354539) (lf 9372026936926361485336) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 127008023109831) (lf 9372062995410194464846) (lf 127008023109831) (lf 127008023109831)) (node (lf 14967070879) (lf 6272532570977943535624) (lf 14967070879) (lf 14967070879))) (node (node (lf 927828394321764486) (lf 3178821) (lf 9224137740059081523238) (lf 927828394321764486)) (node (lf 11879686313) (lf 8043681222930297585694) (lf 11879686313) (lf 11879686313)) (node (lf 121509793849541) (lf 725157614727577612) (lf 121509793849541) (lf 121509793849541)) (node (lf 128108608430249) (lf 115457848393736) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1777817) (lf 3309941) (lf 108864805060676) (lf 1777817)) (node (lf 16711622839) (lf 7527055302971760164908) (lf 16711622839) (lf 16711622839)) (node (lf 119860996235458) (lf 1107970178647597082) (lf 119860996235458) (lf 119860996235458)) (node (lf 139104933028053) (lf 7748524300655548481548) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 125905692598437) (lf 8043492064049366286352) (lf 9224471030620763357266) (lf 125905692598437)) (node (lf 17114325175) (lf 9371927874227233570870) (lf 17114325175) (lf 17114325175)) (node (lf 16711884953) (lf 891820489163980868) (lf 16711884953) (lf 16711884953)) (node (lf 69827243499579) (lf 8560235084195285319694) (lf 69827243499579) (lf 69827243499579)))) (node (node (node (lf 110512261111941) (lf 3473693) (lf 9002758795676143108132) (lf 110512261111941)) (node (lf 97318390292645) (lf 6862972507520915324956) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729259970569) (lf 9298276023513268551766) (lf 57729259970569) (lf 57729259970569)) (node (lf 1827025) (lf 8559982879317617229832) (lf 1827025) (lf 1827025))) (node (node (lf 97316511015053) (lf 3260747) (lf 9224281855247157641254) (lf 97316511015053)) (node (lf 11363716799950966136868) (lf 9371927861033094037534) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 52232104534031) (lf 945832896219463692) (lf 52232104534031) (lf 52232104534031)) (node (lf 8255266859) (lf 8559928838321111941132) (lf 8255266859) (lf 8255266859))) (node (node (lf 102815008792731) (lf 3391869) (lf 9076843027138708570180) (lf 102815008792731)) (node (lf 103916399583387) (lf 9297996778346138517550) (lf 103916399583387) (lf 103916399583387)) (node (lf 14295916741) (lf 945846092506480676) (lf 14295916741) (lf 14295916741)) (node (lf 65428660084791) (lf 9076842996352382992396) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 161631296618535) (lf 6715398548333900709904) (lf 161631296618535) (lf 161631296618535)) (node (lf 1548473) (lf 9298113878533520130106) (lf 1548473) (lf 1548473)) (node (lf 122610245066955) (lf 1157552660871446598) (lf 122610245066955) (lf 122610245066955)) (node (lf 114852675792889672658288700) (lf 6272631660065350516762) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1207006484530069517) (lf 3227943) (lf 9224254832549881741348) (lf 1207006484530069517)) (node (lf 6936768500368374268044) (lf 9298140883638609985564) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8560262142083443769540) (lf 630578723279699976) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1925349) (lf 9076545756577952743432) (lf 1925349) (lf 1925349))) (node (node (lf 14295441541) (lf 3424599) (lf 9076680883258471776298) (lf 14295441541)) (node (lf 65424767508519) (lf 8855256902879259574312) (lf 65424767508519) (lf 65424767508519)) (node (lf 7583965263) (lf 882794047180668942) (lf 7583965263) (lf 7583965263)) (node (lf 15369609389) (lf 6125057699778824273932) (lf 15369609389) (lf 15369609389))) (node (node (lf 14832345243) (lf 981896882039767116) (lf 9076743949046417866822) (lf 14832345243)) (node (lf 8389107771) (lf 9298122879135705120814) (lf 8389107771) (lf 8389107771)) (node (lf 135804250415315) (lf 1157532867514368038) (lf 135804250415315) (lf 135804250415315)) (node (lf 1144050661371592886) (lf 9224065669270903930894) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 31338833174565) (lf 7527172381168909221904) (lf 31338833174565) (lf 31338833174565)) (node (lf 46734412161093) (lf 7896161336625625464904) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241869909) (lf 14094180434) (lf 6241869909) (lf 6241869909)) (node (lf 1153061708849987774) (lf 91269800181786) (lf 1153061708849987774) (lf 1153061708849987774)))))) (node (node (node (node (node (lf 1597573) (lf 1056881) (lf 7305676349792728727578) (lf 1597573)) (node (lf 89464347826477860678582280) (lf 9371846788543219826704) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 178126521466949) (lf 8855401035659521736776) (lf 178126521466949) (lf 178126521466949)) (node (lf 8389369941) (lf 1126015364221583442) (lf 8389369941) (lf 8389369941))) (node (node (lf 112710479126669) (lf 3457321) (lf 9002902910864219226148) (lf 112710479126669)) (node (lf 34637770711055) (lf 6346436652957855711262) (lf 34637770711055) (lf 34637770711055)) (node (lf 8560262142083443753096) (lf 738678858701897736) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128658297356482) (lf 7748398197666958622728) (lf 128658297356482) (lf 128658297356482))) (node (node (lf 14295670917) (lf 3375457) (lf 108863060230186) (lf 14295670917)) (node (lf 1396180759832092710) (lf 9150422822457658785832) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 7583965257) (lf 945844441963970574) (lf 7583965257) (lf 7583965257)) (node (lf 1135039063197843628) (lf 90169349013516) (lf 1135039063197843628) (lf 1135039063197843628))) (node (node (lf 10551960982613844549658) (lf 1144050657881211000) (lf 134153707094086) (lf 10551960982613844549658)) (node (lf 8389107757) (lf 9372062977818008420398) (lf 8389107757) (lf 8389107757)) (node (lf 14967038163) (lf 1157540564095877158) (lf 14967038163) (lf 14967038163)) (node (lf 66528440393817) (lf 91268994875406) (lf 66528440393817) (lf 66528440393817)))) (node (node (node (lf 13355786375) (lf 3178761) (lf 8560181047596826542106) (lf 13355786375)) (node (lf 6789194545579406164104) (lf 8043492068447412797464) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1630279) (lf 9372081008709192351820) (lf 1630279) (lf 1630279)) (node (lf 6376087631) (lf 6124949611188743929864) (lf 6376087631) (lf 6376087631))) (node (node (lf 1216014782356914191) (lf 3506487) (lf 137449960325156) (lf 1216014782356914191)) (node (lf 7583703087) (lf 8043591150937750011934) (lf 7583703087) (lf 7583703087)) (node (lf 1053962173263995074) (lf 1157540562082611208) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 15503777959) (lf 8560181037701221892104) (lf 15503777959) (lf 15503777959))) (node (node (lf 100066162573446) (lf 3309929) (lf 9003056036550084984874) (lf 100066162573446)) (node (lf 3825655833) (lf 9150539916047970631720) (lf 3825655833) (lf 3825655833)) (node (lf 5839167571) (lf 891797397272313882) (lf 5839167571) (lf 5839167571)) (node (lf 8255332435) (lf 9002776796880513089548) (lf 8255332435) (lf 8255332435))) (node (node (lf 1319065) (lf 7895909104260166680592) (lf 9076897073632771997770) (lf 1319065)) (node (lf 4228309039) (lf 9150485880549023481910) (lf 4228309039) (lf 4228309039)) (node (lf 5973286937) (lf 909820591874850858) (lf 5973286937) (lf 5973286937)) (node (lf 2056315) (lf 7453376396575170412558) (lf 2056315) (lf 2056315)))) (node (node (node (lf 84122371432583) (lf 3358995) (lf 134150754304026) (lf 84122371432583)) (node (lf 102266259734699) (lf 6862900449926877265948) (lf 102266259734699) (lf 102266259734699)) (node (lf 8486466154191170060422) (lf 9371927890719907987540) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 14966972575) (lf 8559928836122088685576) (lf 14966972575) (lf 14966972575))) (node (node (lf 9346855575561) (lf 3342661) (lf 107763280150566) (lf 9346855575561)) (node (lf 16174686353) (lf 7896134291938117009438) (lf 16174686353) (lf 16174686353)) (node (lf 14027432133) (lf 747686058225090572) (lf 14027432133) (lf 14027432133)) (node (lf 136905372803241) (lf 9076842994153359736840) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1269787) (lf 3342711) (lf 111063828348996) (lf 1269787)) (node (lf 16711622825) (lf 9372026947921477763116) (lf 16711622825) (lf 16711622825)) (node (lf 64327135158341) (lf 1157562553523453978) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664330421) (lf 9224263826554996965388) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 125906229502117) (lf 6346436645261274316816) (lf 9224471042715391262824) (lf 125906229502117)) (node (lf 516145) (lf 8855337977568157040698) (lf 516145) (lf 516145)) (node (lf 67626341195803) (lf 1044942876494856260) (lf 67626341195803) (lf 67626341195803)) (node (lf 139105067032763) (lf 127552879132686) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 7379382255801213173892) (lf 3440927) (lf 7453250307880231714852) (lf 7379382255801213173892)) (node (lf 11611234469) (lf 7896044218846057807900) (lf 11611234469) (lf 11611234469)) (node (lf 128106595147973) (lf 9372063002007264231514) (lf 128106595147973) (lf 128106595147973)) (node (lf 2105565) (lf 6272631650169745866760) (lf 2105565) (lf 2105565))) (node (node (lf 114910844559497) (lf 3490125) (lf 135251071254566) (lf 114910844559497)) (node (lf 1548469) (lf 7527046293573482151976) (lf 1548469) (lf 1548469)) (node (lf 113813078204559) (lf 17248124940) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846250187) (lf 6051225687487578062860) (lf 16846250187) (lf 16846250187))) (node (node (lf 119857371906203) (lf 3539325) (lf 9224471022924181962820) (lf 119857371906203)) (node (lf 16845889723) (lf 9371846805035894243374) (lf 16845889723) (lf 16845889723)) (node (lf 16443482325) (lf 1157559255659610148) (lf 16443482325) (lf 16443482325)) (node (lf 13798732086116386258998) (lf 9076897039547911536652) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 127005338443943) (lf 7895990169053459496976) (lf 127005338443943) (lf 127005338443943)) (node (lf 1515681) (lf 9150566947541339553850) (lf 1515681) (lf 1515681)) (node (lf 138003407855819) (lf 1157562556476244038) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980598973) (lf 8560027925209495666714) (lf 16980598973) (lf 16980598973))))) (node (node (node (node (lf 1122437) (lf 2105585) (lf 9002776804577094483994) (lf 1122437)) (node (lf 92919941079177) (lf 7896134284241535614992) (lf 92919941079177) (lf 92919941079177)) (node (lf 125908377215173) (lf 8855419050058031251528) (lf 125908377215173) (lf 125908377215173)) (node (lf 14832853205) (lf 1157559260223012968) (lf 14832853205) (lf 14832853205))) (node (node (lf 112711552966797) (lf 3309867) (lf 8560199067492894195748) (lf 112711552966797)) (node (lf 97318524477583) (lf 6420241643651337650206) (lf 97318524477583) (lf 97318524477583)) (node (lf 58829979623499) (lf 765700456466169864) (lf 58829979623499) (lf 58829979623499)) (node (lf 15638241445) (lf 9076563770976462258184) (lf 15638241445) (lf 15638241445))) (node (node (lf 116560313385092) (lf 3490145) (lf 7748542331546732412970) (lf 116560313385092)) (node (lf 12416639143) (lf 8043681228427855724584) (lf 12416639143) (lf 12416639143)) (node (lf 14027448521) (lf 1157552657113350158) (lf 14027448521) (lf 14027448521)) (node (lf 1657395039200477232) (lf 7305658327697637818380) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 14966579355) (lf 6346364587667236257808) (lf 9224471024023693590598) (lf 14966579355)) (node (lf 12685107357) (lf 9371864822732938641460) (lf 12685107357) (lf 12685107357)) (node (lf 14967038151) (lf 17248337958) (lf 14967038151) (lf 14967038151)) (node (lf 66528306077785) (lf 7748398200965493506062) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 1368199) (lf 3178765) (lf 9224263834251578359834) (lf 1368199)) (node (lf 8560118009301034123400) (lf 7379517368183718068248) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 179226167279687) (lf 9298122896727891165262) (lf 179226167279687) (lf 179226167279687)) (node (lf 6376054815) (lf 7748263089678137262088) (lf 6376054815) (lf 6376054815))) (node (node (lf 96216999387271) (lf 3375425) (lf 7231889380094826070054) (lf 96216999387271)) (node (lf 3288670225) (lf 9371765731446508404766) (lf 3288670225) (lf 3288670225)) (node (lf 51132458688581) (lf 17248092168) (lf 51132458688581) (lf 51132458688581)) (node (lf 66528037642281) (lf 9224263824355973709832) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 117659959279750) (lf 3408241) (lf 135251339690026) (lf 117659959279750)) (node (lf 8120639541) (lf 8855419032465845207080) (lf 8120639541) (lf 8120639541)) (node (lf 6107619411) (lf 945840592800858138) (lf 6107619411) (lf 6107619411)) (node (lf 68727597867061) (lf 7748515293456293724172) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1315079681447624741) (lf 6641539514444890226704) (lf 9003056058540317540434) (lf 1315079681447624741)) (node (lf 8523341855) (lf 7896134305132256542774) (lf 8523341855) (lf 8523341855)) (node (lf 16711885015) (lf 1157552658992398378) (lf 16711885015) (lf 16711885015)) (node (lf 69827377979451) (lf 9002902898769591320590) (lf 69827377979451) (lf 69827377979451)))) (node (node (node (lf 110511187370119) (lf 3424537) (lf 9224470999834437779482) (lf 110511187370119)) (node (lf 128655344124075) (lf 6346436651858344083484) (lf 128655344124075) (lf 128655344124075)) (node (lf 48933166964805) (lf 9372062998708729348180) (lf 48933166964805) (lf 48933166964805)) (node (lf 761945) (lf 9224011622776840503304) (lf 761945) (lf 761945))) (node (node (lf 44531361898505) (lf 3260743) (lf 8560181054193896308774) (lf 44531361898505)) (node (lf 1491124) (lf 9371873817837565493278) (lf 1491124) (lf 1491124)) (node (lf 14832738445) (lf 882782501436162060) (lf 14832738445) (lf 14832738445)) (node (lf 9150666052579048063144) (lf 137448081276936) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 3959660571) (lf 3473785) (lf 8560235113882099269700) (lf 3959660571)) (node (lf 34638576050203) (lf 7379517380278345973806) (lf 34638576050203) (lf 34638576050203)) (node (lf 119311307530437) (lf 1157518573728776228) (lf 119311307530437) (lf 119311307530437)) (node (lf 1117027413064843444) (lf 8560235083095773691916) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 1026915284316102788) (lf 8043537100045640073232) (lf 137455463252086) (lf 1026915284316102788)) (node (lf 401441) (lf 8043699252721969889338) (lf 401441) (lf 401441)) (node (lf 67626072629275) (lf 1157559257807093828) (lf 67626072629275) (lf 67626072629275)) (node (lf 1144052860663447770) (lf 134149948997646) (lf 1144052860663447770) (lf 1144052860663447770)))) (node (node (node (lf 7379454317793767399556) (lf 3195173) (lf 9002776810074652622884) (lf 7379454317793767399556)) (node (lf 97318390243469) (lf 9371846795140289593372) (lf 97318390243469) (lf 97318390243469)) (node (lf 119310502125705) (lf 9372081028500401651824) (lf 119310502125705) (lf 119310502125705)) (node (lf 1777825) (lf 90169080578056) (lf 1777825) (lf 1777825))) (node (node (lf 7674638256168252833928) (lf 3293523) (lf 9224480013630762303526) (lf 7674638256168252833928)) (node (lf 2007221) (lf 7600842277067709333544) (lf 2007221) (lf 2007221)) (node (lf 8191291231262545068174) (lf 1125988426924900364) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15772262573) (lf 7453178237092054122508) (lf 15772262573) (lf 15772262573))) (node (node (lf 1286173) (lf 3506559) (lf 111063962566726) (lf 1286173)) (node (lf 16845856939) (lf 8855364992568851546158) (lf 16845856939) (lf 16845856939)) (node (lf 65426915254355) (lf 1125990075454144548) (lf 65426915254355) (lf 65426915254355)) (node (lf 136905775308983) (lf 6125012664882062114830) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 127005338427527) (lf 9371756716550672252944) (lf 127005338427527) (lf 127005338427527)) (node (lf 2105505) (lf 9372026955618059157562) (lf 2105505) (lf 2105505)) (node (lf 9224371956933029675210) (lf 13557309514) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2089087) (lf 9224110711864247484442) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 11074117765) (lf 3318163) (lf 7748515301152875118618) (lf 11074117765)) (node (lf 101716168335497) (lf 9371900831738748370960) (lf 101716168335497) (lf 101716168335497)) (node (lf 117111747289221) (lf 9298276015816687157320) (lf 117111747289221) (lf 117111747289221)) (node (lf 14832804045) (lf 17248993398) (lf 14832804045) (lf 14832804045))) (node (node (lf 918828892453732493) (lf 3506477) (lf 9224281854147646013476) (lf 918828892453732493)) (node (lf 7010555477762724118670) (lf 6715398556030482104350) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1486246157188956235) (lf 882794046778015752) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 16443547845) (lf 7748515291257270468616) (lf 16443547845) (lf 16443547845))) (node (node (lf 14429708441) (lf 3195235) (lf 9076707904856236048426) (lf 14429708441)) (node (lf 16577454263) (lf 9371846801737359360040) (lf 16577454263) (lf 16577454263)) (node (lf 16174948557) (lf 1107974028549603342) (lf 16174948557) (lf 16174948557)) (node (lf 16175145137) (lf 9002758782482003574796) (lf 16175145137) (lf 16175145137))) (node (node (lf 8191210140627843104910) (lf 7895891089861657165840) (lf 9002956974950468698186) (lf 8191210140627843104910)) (node (lf 16980091061) (lf 9371927873127721943092) (lf 16980091061) (lf 16980091061)) (node (lf 5973401685) (lf 1107976776456257574) (lf 5973401685) (lf 5973401685)) (node (lf 113643749955258445145505848) (lf 9076563774274997141518) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 22541666230281) (lf 3211535) (lf 115459056353306) (lf 22541666230281)) (node (lf 58827026571307) (lf 7896134288639582126104) (lf 58827026571307) (lf 58827026571307)) (node (lf 113812943986823) (lf 9371927887421373104206) (lf 113812943986823) (lf 113812943986823)) (node (lf 14967070935) (lf 9076428662987640897544) (lf 14967070935) (lf 14967070935))) (node (node (lf 113810124955783) (lf 3506497) (lf 93469628776486) (lf 113810124955783)) (node (lf 11879702697) (lf 9371783745845017919518) (lf 11879702697) (lf 11879702697)) (node (lf 12249052440094493409292) (lf 1157560353292206088) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1621357445551554600) (lf 9076707886164538376200) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 10330573028833030774792) (lf 3506545) (lf 9224480015829785559082) (lf 10330573028833030774792)) (node (lf 12416639157) (lf 9298275998224501112872) (lf 12416639157) (lf 12416639157)) (node (lf 120410953392339) (lf 10805788698) (lf 120410953392339) (lf 120410953392339)) (node (lf 13724936103172250681396) (lf 9076680866765797359628) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 160532187676709) (lf 7526983229984559317008) (lf 135254024044626) (lf 160532187676709)) (node (lf 17114325179) (lf 9371909859828724056118) (lf 17114325179) (lf 17114325179)) (node (lf 14564368537) (lf 1157559256062263338) (lf 14564368537) (lf 14564368537)) (node (lf 69827243696219) (lf 111060204470286) (lf 69827243696219) (lf 69827243696219)))) (node (node (node (lf 110510650499205) (lf 3375389) (lf 7305658340891777351716) (lf 110510650499205)) (node (lf 24741897609229) (lf 6420241642551826022428) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729796874309) (lf 9371927891819419615318) (lf 57729796874309) (lf 57729796874309)) (node (lf 106390194915959185433296928) (lf 7231817306008113594376) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 82209907429036952849072136) (lf 3162443) (lf 7748542329347709157414) (lf 82209907429036952849072136)) (node (lf 64325255864357) (lf 8855419026968287068190) (lf 64325255864357) (lf 64325255864357)) (node (lf 44535523106831) (lf 909815644810723340) (lf 44535523106831) (lf 44535523106831)) (node (lf 9150666052578913616040) (lf 6272532573176966791180) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 6107160603) (lf 3244411) (lf 9224317900536851087428) (lf 6107160603)) (node (lf 12685107371) (lf 9371765740242601426990) (lf 12685107371) (lf 12685107371)) (node (lf 134705007206611) (lf 1157533966891794468) (lf 134705007206611) (lf 134705007206611)) (node (lf 69827109511255) (lf 9224317869750525509644) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 30239724216359) (lf 7527046280379342618640) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564849) (lf 9298086856935755857978) (lf 1564849) (lf 1564849)) (node (lf 138003542139091) (lf 1157536168196784198) (lf 138003542139091) (lf 138003542139091)) (node (lf 2072701) (lf 9224470993237368012814) (lf 2072701) (lf 2072701)))) (node (node (node (lf 42334217707533) (lf 3326245) (lf 7453367401470543560740) (lf 42334217707533)) (node (lf 12684992677) (lf 9371909845535072895004) (lf 12684992677) (lf 12684992677)) (node (lf 128107668906181) (lf 2105377) (lf 128107668906181) (lf 128107668906181)) (node (lf 942187) (lf 7748380183268449107976) (lf 942187) (lf 942187))) (node (node (lf 12147990681) (lf 3490133) (lf 8560172049193664806954) (lf 12147990681)) (node (lf 16443220149) (lf 9150395800859894513704) (lf 16443220149) (lf 16443220149)) (node (lf 999912930287337614) (lf 1157515273717448718) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16174915757) (lf 9002704739286475030540) (lf 16174915757) (lf 16174915757))) (node (node (lf 10478164998020239958028) (lf 1144021519950659638) (lf 8560235114981610897478) (lf 10478164998020239958028)) (node (lf 4094124085) (lf 9150539919346505515054) (lf 4094124085) (lf 4094124085)) (node (lf 12617996333166656897094) (lf 882796790993436705) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 135805189939383) (lf 8559982882616152113166) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1035927981531652230) (lf 7896044212248988041232) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1663171) (lf 8855365006862502707272) (lf 1663171) (lf 1663171)) (node (lf 9224362949183415074970) (lf 1157562556744679498) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 14093889002893308837950) (lf 7453232287984164061210) (lf 14093889002893308837950) (lf 14093889002893308837950))))) (node (node (node (node (lf 13221798021) (lf 3482023) (lf 9076680874462378754074) (lf 13221798021)) (node (lf 101716168319113) (lf 6198808653873847435288) (lf 101716168319113) (lf 101716168319113)) (node (lf 7822338331541218279556) (lf 9371900864724097204300) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14832738461) (lf 1157562559563251828) (lf 14832738461) (lf 14832738461))) (node (node (lf 43432789811215) (lf 3473717) (lf 9224317882944665042980) (lf 43432789811215)) (node (lf 855780697969049742) (lf 8855220868584682405918) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 129207314800843) (lf 1157533965012746248) (lf 129207314800843) (lf 129207314800843)) (node (lf 15638257863) (lf 9076680864566774104072) (lf 15638257863) (lf 15638257863))) (node (node (lf 12282224775) (lf 3342691) (lf 9002956957358282653738) (lf 12282224775)) (node (lf 12819292327) (lf 8043708250025619996712) (lf 12819292327) (lf 12819292327)) (node (lf 8855378520966094717072) (lf 882794047985975322) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8255348851) (lf 7453250294686092181516) (lf 8255348851) (lf 8255348851))) (node (node (lf 270361) (lf 6420169578360718196752) (lf 9003056054142271029322) (lf 270361)) (node (lf 4228341815) (lf 8855274924974350483510) (lf 4228341815) (lf 4228341815)) (node (lf 5973385289) (lf 1157532867782803498) (lf 5973385289) (lf 5973385289)) (node (lf 9445854497302812360920) (lf 107761669537806) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 1188972293469110281) (lf 3408145) (lf 127553684439066) (lf 1188972293469110281)) (node (lf 1342130966965370923) (lf 9372062965723380514840) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 127007486173319) (lf 9372081009808703979598) (lf 127007486173319) (lf 127007486173319)) (node (lf 14967038159) (lf 7231763262812585050120) (lf 14967038159) (lf 14967038159))) (node (node (lf 927837190414786694) (lf 3195205) (lf 7305793449980110340134) (lf 927837190414786694)) (node (lf 11879686289) (lf 9150485867354883948574) (lf 11879686289) (lf 11879686289)) (node (lf 13758980293) (lf 1157503178955145228) (lf 13758980293) (lf 13758980293)) (node (lf 136904835899593) (lf 9002956938666584981512) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 12416393353) (lf 3342709) (lf 9002902928456405270596) (lf 12416393353)) (node (lf 12416622761) (lf 7895990184446622285868) (lf 12416622761) (lf 12416622761)) (node (lf 119861130453186) (lf 1107974029354909722) (lf 119861130453186) (lf 119861130453186)) (node (lf 139104933028021) (lf 8560181039900245147660) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 99517145063557) (lf 8855148803294062952464) (lf 9224480037820018114642) (lf 99517145063557)) (node (lf 12819226783) (lf 9150666024534118629430) (lf 12819226783) (lf 12819226783)) (node (lf 9150562459341049888920) (lf 1157533969039278148) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 114248065300118170422165562) (lf 115458251046926) (lf 114248065300118170422165562) (lf 114248065300118170422165562)))) (node (node (node (lf 110511187435657) (lf 3490077) (lf 9076545771971115532324) (lf 110511187435657)) (node (lf 97318390292621) (lf 7527055294175667142684) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729796874249) (lf 9372062999808240975958) (lf 57729796874249) (lf 57729796874249)) (node (lf 2105567) (lf 84671522357256) (lf 2105567) (lf 2105567))) (node (node (lf 97316511015049) (lf 3293515) (lf 115459861659686) (lf 97316511015049)) (node (lf 12416622757) (lf 9372026940224896368670) (lf 12416622757) (lf 12416622757)) (node (lf 114912858300615) (lf 1157540562351046668) (lf 114912858300615) (lf 114912858300615)) (node (lf 7181262891) (lf 78074720927756) (lf 7181262891) (lf 7181262891))) (node (node (lf 120407194837147) (lf 3416479) (lf 134153572876356) (lf 120407194837147)) (node (lf 138001394393259) (lf 9371783754641110941742) (lf 138001394393259) (lf 138001394393259)) (node (lf 16443416787) (lf 1044925284308811812) (lf 16443416787) (lf 16443416787)) (node (lf 69826975031351) (lf 9224416948942327840780) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 161631833489447) (lf 6862972500923845558288) (lf 161631833489447) (lf 161631833489447)) (node (lf 1548465) (lf 8043744288718243676218) (lf 1548465) (lf 1548465)) (node (lf 138003676356819) (lf 17248600134) (lf 138003676356819) (lf 138003676356819)) (node (lf 14020102025499227422780) (lf 7231862351899992031258) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 1207006484530167821) (lf 3260711) (lf 7453376408669798318116) (lf 1207006484530167821)) (node (lf 1433647) (lf 9371927859933582409756) (lf 1433647) (lf 1433647)) (node (lf 7969930299079227113608) (lf 1157502079175065608) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1876163) (lf 9224119709167897591816) (lf 1876163) (lf 1876163))) (node (node (lf 14295670937) (lf 3490135) (lf 9224254835848416624682) (lf 14295670937)) (node (lf 65425170161703) (lf 9150404808059149271080) (lf 65425170161703) (lf 65425170161703)) (node (lf 5436465169) (lf 1157532865903755278) (lf 5436465169) (lf 5436465169)) (node (lf 16980222125) (lf 6272631652368769122316) (lf 16980222125) (lf 16980222125))) (node (node (lf 12684861581) (lf 1144026468625399884) (lf 9224317901636362715206) (lf 12684861581)) (node (lf 4094074925) (lf 9371909855430677545006) (lf 4094074925) (lf 4094074925)) (node (lf 14564384979) (lf 891803996489564198) (lf 14564384979) (lf 14564384979)) (node (lf 1117028512710705334) (lf 7748371179367729233934) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 22542605918217) (lf 7600959357463881646096) (lf 22542605918217) (lf 22542605918217)) (node (lf 1459212463857270853) (lf 8855392028460266979400) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6241869901) (lf 14093918290) (lf 6241869901) (lf 6241869901)) (node (lf 2105473) (lf 9002758790178584969242) (lf 2105473) (lf 2105473)))))) (node (node (node (node (node (lf 1597575) (lf 2105599) (lf 7748398207562563272730) (lf 1597575)) (node (lf 89464347826477860678565896) (lf 7600977371862391160848) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 117111747322053) (lf 9150548940839411433544) (lf 117111747322053) (lf 117111747322053)) (node (lf 8389369933) (lf 1157562557281550418) (lf 8389369933) (lf 8389369933))) (node (node (lf 112711552868493) (lf 3162411) (lf 9076689887159191650340) (lf 112711552868493)) (node (lf 11142112670088899641358) (lf 7379454321087469649950) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1663051) (lf 1157515273314795528) (lf 1663051) (lf 1663051)) (node (lf 1908965) (lf 8560054936911655288840) (lf 1908965) (lf 1908965))) (node (node (lf 98966516727940) (lf 3408225) (lf 9002902914162754109482) (lf 98966516727940)) (node (lf 12416639143) (lf 7600959370658021179432) (lf 12416639143) (lf 12416639143)) (node (lf 5436416017) (lf 945833995731091470) (lf 5436416017) (lf 5436416017)) (node (lf 1135035764260307116) (lf 9224110704167666089996) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 86441664369572614550798350) (lf 1144052856904466556) (lf 135253218738246) (lf 86441664369572614550798350)) (node (lf 8389107741) (lf 9372080992216517935150) (lf 8389107741) (lf 8389107741)) (node (lf 135804116164807) (lf 1044926383820439590) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528440393785) (lf 9002758783581515202574) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 1171591) (lf 3211529) (lf 108861986488346) (lf 1171591)) (node (lf 8560118009301034123428) (lf 7379454317788934766616) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 47834058006599) (lf 8043744299713359953998) (lf 47834058006599) (lf 47834058006599)) (node (lf 6376087583) (lf 6272523563778688778248) (lf 6376087583) (lf 6376087583))) (node (node (lf 1216014783430656015) (lf 3522871) (lf 9076897052742051069988) (lf 1216014783430656015)) (node (lf 3288703017) (lf 7379517371482252951582) (lf 3288703017) (lf 3288703017)) (node (lf 1053962173398212802) (lf 1044923633363648520) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1108013067185733798) (lf 108860778528776) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 117658348617862) (lf 3342697) (lf 9076843012845057409066) (lf 117658348617862)) (node (lf 8120639543) (lf 8043744278822639026216) (lf 8120639543) (lf 8120639543)) (node (lf 63228026200147) (lf 1157536165243994138) (lf 63228026200147) (lf 63228026200147)) (node (lf 2007157) (lf 9224137725765430362124) (lf 2007157) (lf 2007157))) (node (node (lf 1319057) (lf 6198817656675055681552) (lf 9224471026222716846154) (lf 1319057)) (node (lf 4228309023) (lf 9371846809433940754486) (lf 4228309023) (lf 4228309023)) (node (lf 8120901657) (lf 1157536166317735978) (lf 8120901657) (lf 8120901657)) (node (lf 69827377979507) (lf 7748524301755060109326) (lf 69827377979507) (lf 69827377979507)))) (node (node (node (lf 92918464454791) (lf 3391763) (lf 135250265948186) (lf 92918464454791)) (node (lf 1053944579064430763) (lf 7600770212876601507868) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 8486466157489704943750) (lf 9298239993616737894484) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 17114587295) (lf 78074452492296) (lf 17114587295) (lf 17114587295))) (node (node (lf 26939175854093) (lf 3162439) (lf 9076680881059448520742) (lf 26939175854093)) (node (lf 8855234388183685070992) (lf 8043708244528061857822) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14027432077) (lf 765700456734605324) (lf 14027432077) (lf 14027432077)) (node (lf 132506789159081) (lf 9224416946743304585224) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 2080612379) (lf 3408249) (lf 9002920942854914785348) (lf 2080612379)) (node (lf 16711622809) (lf 9372062976718496792620) (lf 16711622809) (lf 16711622809)) (node (lf 12544200349672429731908) (lf 747687708901818404) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1135043461982748884) (lf 7748542315054057996300) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 125906229436549) (lf 6420223621556246741008) (lf 9224480049914646020200) (lf 125906229436549)) (node (lf 499769) (lf 9150485882748046737466) (lf 499769) (lf 499769)) (node (lf 67626072694859) (lf 1157552660737228868) (lf 67626072694859) (lf 67626072694859)) (node (lf 140204578791643) (lf 9003056021156922195982) (lf 140204578791643) (lf 140204578791643)))) (node (node (node (lf 7379454313395251101828) (lf 3490079) (lf 7748398213060121411620) (lf 7379454313395251101828)) (node (lf 103915460059277) (lf 8043618171436002656284) (lf 103915460059277) (lf 103915460059277)) (node (lf 110514274869385) (lf 9372081016405773746266) (lf 110514274869385) (lf 110514274869385)) (node (lf 1810593) (lf 7305649318299359805448) (lf 1810593) (lf 1810593))) (node (node (lf 7674566190327676371080) (lf 3162451) (lf 137450094542886) (lf 7674566190327676371080)) (node (lf 16443220149) (lf 8043555127638289121320) (lf 16443220149) (lf 16443220149)) (node (lf 122609439694991) (lf 1098955282677243916) (lf 122609439694991) (lf 122609439694991)) (node (lf 16846250155) (lf 6125012663782550487052) (lf 16846250155) (lf 16846250155))) (node (node (lf 981886983952629915) (lf 3359103) (lf 9224480030123436720196) (lf 981886983952629915)) (node (lf 138001528610987) (lf 9371864819434403758126) (lf 138001528610987) (lf 138001528610987)) (node (lf 16443416773) (lf 1157560355171254308) (lf 16443416773) (lf 16443416773)) (node (lf 140204444672215) (lf 9224470992137856385036) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 127005875314855) (lf 9150368766067990708240) (lf 127005875314855) (lf 127005875314855)) (node (lf 2105529) (lf 9298140900131284402234) (lf 2105529) (lf 2105529)) (node (lf 120410684874907) (lf 1157540566511796298) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980549853) (lf 90170288537626) (lf 16980549853) (lf 16980549853))))) (node (node (node (node (lf 11074084997) (lf 3187075) (lf 9076563780872066908186) (lf 11074084997)) (node (lf 128104447402149) (lf 8855364976076177129488) (lf 128104447402149) (lf 128104447402149)) (node (lf 117111478853765) (lf 9150566955237920948296) (lf 117111478853765) (lf 117111478853765)) (node (lf 14832853197) (lf 1157560359734657128) (lf 14832853197) (lf 14832853197))) (node (node (lf 774704907479523460) (lf 3326251) (lf 111061680865316) (lf 774704907479523460)) (node (lf 105015105904807) (lf 6862963501421172195358) (lf 105015105904807) (lf 105015105904807)) (node (lf 12175328519692063703115) (lf 765686712101060616) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 2007269) (lf 9224137723566407106568) (lf 2007269) (lf 2007269))) (node (node (lf 116560313417860) (lf 3514795) (lf 8560199070791429079082) (lf 116560313417860)) (node (lf 16577405111) (lf 8855337967672552390696) (lf 16577405111) (lf 16577405111)) (node (lf 16174948559) (lf 10805690382) (lf 16174948559) (lf 16174948559)) (node (lf 13577380161131920359472) (lf 7748380185467472363532) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 122606218076303) (lf 6420151563962208682000) (lf 9224480031222948347974) (lf 122606218076303)) (node (lf 16980091067) (lf 9371873829932193398836) (lf 16980091067) (lf 16980091067)) (node (lf 16577716439) (lf 1157559255793827878) (lf 16577716439) (lf 16577716439)) (node (lf 66528306077753) (lf 8560054940210190172174) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1630343) (lf 3195149) (lf 111061009776666) (lf 1630343)) (node (lf 8560118009301034107016) (lf 9371765728147973521432) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 179226167328839) (lf 9371909873022863589454) (lf 179226167328839) (lf 179226167328839)) (node (lf 8523604047) (lf 8559919828922833928200) (lf 8523604047) (lf 8523604047))) (node (node (lf 113809185431687) (lf 3408193) (lf 7305676356389798494246) (lf 113809185431687)) (node (lf 7583703081) (lf 7379535385880762466334) (lf 7583703081) (lf 7583703081)) (node (lf 42336231399437) (lf 1098966828892192776) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129453998121) (lf 7748542312855034740744) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1253401) (lf 3441009) (lf 137450362978346) (lf 1253401)) (node (lf 3825541145) (lf 9150566937645734903848) (lf 3825541145) (lf 3825541145)) (node (lf 7718232147) (lf 1157540563290570778) (lf 7718232147) (lf 7718232147)) (node (lf 66528305913909) (lf 8560172032700990390284) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1315079681447624741) (lf 6715326490739862650896) (lf 9076843034835289964626) (lf 1315079681447624741)) (node (lf 12819325111) (lf 9298086854736732602422) (lf 12819325111) (lf 12819325111)) (node (lf 14564384921) (lf 11408850977) (lf 14564384921) (lf 14564384921)) (node (lf 68727732068443) (lf 9076689875064563744782) (lf 68727732068443) (lf 68727732068443)))) (node (node (node (lf 110512261111943) (lf 3473689) (lf 9224480007033692536858) (lf 110512261111943)) (node (lf 1417261) (lf 7379454319987958022172) (lf 1417261) (lf 1417261)) (node (lf 57729259987013) (lf 9372081013107238862932) (lf 57729259987013) (lf 57729259987013)) (node (lf 761937) (lf 6051225685288554807304) (lf 761937) (lf 761937))) (node (node (lf 44533509398537) (lf 3293511) (lf 108862791794726) (lf 44533509398537)) (node (lf 1523892) (lf 8043735266125826129950) (lf 1523892) (lf 1523892)) (node (lf 8117504253868195217548) (lf 1157532865769537548) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8855486620552901755048) (lf 9076897037348888281096) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 6107144219) (lf 3506553) (lf 115461874925636) (lf 6107144219)) (node (lf 67624193450011) (lf 7600878309163263246382) (lf 67624193450011) (lf 67624193450011)) (node (lf 134704738771155) (lf 882795697723179044) (lf 134704738771155) (lf 134704738771155)) (node (lf 1135041811574325428) (lf 115458116829196) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1026919682362613892) (lf 9150341744470226436112) (lf 9224480056511715786868) (lf 1026919682362613892)) (node (lf 96718788214909369626001440) (lf 9371864826031473524794) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 104575551798932480008470554) (lf 1157560357318737988) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1144052860663447738) (lf 135249460641806) (lf 1144052860663447738) (lf 1144052860663447738)))) (node (node (node (lf 1155085) (lf 3227941) (lf 9076563786369625047076) (lf 1155085)) (node (lf 11879686309) (lf 8043699236229295472668) (lf 11879686309) (lf 11879686309)) (node (lf 128106595147913) (lf 9372081032898448162936) (lf 128106595147913) (lf 128106595147913)) (node (lf 2105553) (lf 6272640657369000624136) (lf 2105553) (lf 2105553))) (node (node (lf 679963) (lf 3342675) (lf 7305793452179133595690) (lf 679963)) (node (lf 12416622757) (lf 8855220874082240544808) (lf 12416622757) (lf 12416622757)) (node (lf 936862535504150670) (lf 1157562552583929868) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16980517093) (lf 7748326142271943819276) (lf 16980517093) (lf 16980517093))) (node (node (lf 10478020867438799962124) (lf 3539327) (lf 9002920943954426413126) (lf 10478020867438799962124)) (node (lf 16845856923) (lf 9150512897748741242926) (lf 16845856923) (lf 16845856923)) (node (lf 65427317907539) (lf 1157562554194542628) (lf 65427317907539) (lf 65427317907539)) (node (lf 140204310323415) (lf 7231817309306648477710) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 819750800968704134) (lf 7379517363785671557136) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 9445588753034933305504) (lf 9372062984415078187066) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8191345281055680184474) (lf 17248632906) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14093889002893577470046) (lf 6272640667264605274138) (lf 14093889002893577470046) (lf 14093889002893577470046))))) (node (node (node (node (lf 13221601413) (lf 3350935) (lf 8560172040397571784730) (lf 13221601413)) (node (lf 128105521160359) (lf 9372026932528314974224) (lf 128105521160359) (lf 128105521160359)) (node (lf 125907840311429) (lf 9372062992111659581512) (lf 125907840311429) (lf 125907840311429)) (node (lf 16980353237) (lf 16778535034) (lf 16980353237) (lf 16980353237))) (node (node (lf 918828892453707908) (lf 3359023) (lf 115459727441956) (lf 918828892453707908)) (node (lf 855780697969082534) (lf 7379481342685233922078) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 1486246157188972619) (lf 882780302412906504) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 16443547813) (lf 8560172030501967134728) (lf 16443547813) (lf 16443547813))) (node (node (lf 12282175623) (lf 3228003) (lf 9224281857446180896810) (lf 12282175623)) (node (lf 1499303) (lf 9150503887250951602216) (lf 1499303) (lf 1499303)) (node (lf 14027432081) (lf 1157560353694859278) (lf 14027432081) (lf 14027432081)) (node (lf 16174948529) (lf 9076545758776975998988) (lf 16174948529) (lf 16174948529))) (node (node (lf 1318945) (lf 8043465042451602014224) (lf 9076743951245441122378) (lf 1318945)) (node (lf 12684992669) (lf 9372026952319524274228) (lf 12684992669) (lf 12684992669)) (node (lf 5973401673) (lf 1125991177113255974) (lf 5973401673) (lf 5973401673)) (node (lf 113643749955257345633878072) (lf 9224137726864941989902) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 40133852274697) (lf 3244303) (lf 9002956948562189631514) (lf 40133852274697)) (node (lf 1342104577880981547) (lf 9371873814539030609944) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 127008023060679) (lf 9150666037728258162766) (lf 127008023060679) (lf 127008023060679)) (node (lf 14967070927) (lf 9224002615577585745928) (lf 14967070927) (lf 14967070927))) (node (node (lf 113811198828687) (lf 3522881) (lf 9002776811174164250662) (lf 113811198828687)) (node (lf 11879702673) (lf 7600959365160463040542) (lf 11879702673) (lf 11879702673)) (node (lf 114912724082885) (lf 1125988426656464904) (lf 114912724082885) (lf 114912724082885)) (node (lf 1621361843598065704) (lf 9224281838754483224584) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 1253513) (lf 3178869) (lf 7748524331441874059332) (lf 1253513)) (node (lf 12416639145) (lf 9372062974519473537064) (lf 12416639145) (lf 12416639145)) (node (lf 981902380739748034) (lf 17248239642) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 13724918087124272185396) (lf 9224254819355742208012) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 99517413531813) (lf 7600770206279531741200) (lf 137453047332946) (lf 99517413531813)) (node (lf 12819292335) (lf 8855419040162426601526) (lf 12819292335) (lf 12819292335)) (node (lf 16711885001) (lf 1157560355573907498) (lf 16711885001) (lf 16711885001)) (node (lf 69827243696187) (lf 9002920913168100835342) (lf 69827243696187) (lf 69827243696187)))) (node (node (node (lf 92919001325701) (lf 3391773) (lf 7748380198661611896868) (lf 92919001325701)) (node (lf 11068316686594672508940) (lf 7379472334386467536924) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 57730333745221) (lf 9150666042126304673878) (lf 57730333745221) (lf 57730333745221)) (node (lf 1827037) (lf 7305604282303086018568) (lf 1827037) (lf 1827037))) (node (node (lf 82209907429036952849055752) (lf 3195211) (lf 8560199068592405823526) (lf 82209907429036952849055752)) (node (lf 64325524299813) (lf 9150566932148176764958) (lf 64325524299813) (lf 64325524299813)) (node (lf 52232104534087) (lf 1157536164304470028) (lf 52232104534087) (lf 52232104534087)) (node (lf 1925227) (lf 7231763265011608305676) (lf 1925227) (lf 1925227))) (node (node (lf 50031738740763) (lf 3277179) (lf 127556503011396) (lf 50031738740763)) (node (lf 12685107355) (lf 7600896323561772761134) (lf 12685107355) (lf 12685107355)) (node (lf 14832804051) (lf 909817295487451172) (lf 14832804051) (lf 14832804051)) (node (lf 69827109511223) (lf 127552744914956) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1324087980348211239) (lf 7600833256674315042832) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1564833) (lf 9371873833230728282170) (lf 1564833) (lf 1564833)) (node (lf 121510733439131) (lf 945864784204152902) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727732084797) (lf 9224480000436622770190) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 42334217805837) (lf 3162407) (lf 107763145932836) (lf 42334217805837)) (node (lf 11611185293) (lf 8855419025868775440412) (lf 11611185293) (lf 11611185293)) (node (lf 128106595131529) (lf 141303619682337) (lf 128106595131529) (lf 128106595131529)) (node (lf 23757471850) (lf 8560036922513145774088) (lf 23757471850) (lf 23757471850))) (node (node (lf 14295474329) (lf 3539285) (lf 107763548586026) (lf 14295474329)) (node (lf 16443154597) (lf 7379517376979811090472) (lf 16443154597) (lf 16443154597)) (node (lf 5436465229) (lf 747686058359308302) (lf 5436465229) (lf 5436465229)) (node (lf 16980418765) (lf 9076491715581447454732) (lf 16980418765) (lf 16980418765))) (node (node (lf 10537361549) (lf 981894683016511560) (lf 115462009143366) (lf 10537361549)) (node (lf 4094124077) (lf 9371900848231422787630) (lf 4094124077) (lf 4094124077)) (node (lf 12618104422856315822162) (lf 882796797234806822) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1144050661371723990) (lf 84671925010446) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 1384489) (lf 9150422809263519252496) (lf 1384489) (lf 1384489)) (node (lf 1728707) (lf 9150512912042392404040) (lf 1728707) (lf 1728707)) (node (lf 9224371956382669815962) (lf 1157552661676752978) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445881521099733975230) (lf 7748380193164053757978) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 9597689991) (lf 3514795) (lf 9224254827052323602458) (lf 9597689991)) (node (lf 128104447385737) (lf 8043483061248158040088) (lf 128104447385737) (lf 128104447385737)) (node (lf 8412634141899923931268) (lf 9371927886321861476428) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16980353181) (lf 1157562559697469558) (lf 16980353181) (lf 16980353181))) (node (node (lf 43433863553039) (lf 3506485) (lf 127554355527716) (lf 43433863553039)) (node (lf 855780147877691534) (lf 9150368773764572102686) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8634058124478226456770) (lf 909815644542287880) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 15638257831) (lf 9224254817156718952456) (lf 15638257831) (lf 15638257831))) (node (node (lf 14429708423) (lf 3178857) (lf 9076743933653255077930) (lf 14429708423)) (node (lf 16577388711) (lf 8855364989270316662824) (lf 16577388711) (lf 16577388711)) (node (lf 1728595) (lf 1157532866709061658) (lf 1728595) (lf 1728595)) (node (lf 7852679251) (lf 7748398199865981878284) (lf 7852679251) (lf 7852679251))) (node (node (lf 270353) (lf 6862891436130552741904) (lf 9076843030437243453514) (lf 270353)) (node (lf 4228341807) (lf 9371783759039157452854) (lf 4228341807) (lf 4228341807)) (node (lf 8120901717) (lf 891806195512819754) (lf 8120901717) (lf 8120901717)) (node (lf 9445854497302812229816) (lf 9002893891570336563214) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 1188989885655154697) (lf 3440913) (lf 9003056027753991962650) (lf 1188989885655154697)) (node (lf 102816082665643) (lf 9372080980121890029592) (lf 102816082665643) (lf 102816082665643)) (node (lf 8486466157489772093634) (lf 9371909876321398472788) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 17114587351) (lf 7305550239107557474312) (lf 17114587351) (lf 17114587351))) (node (node (lf 927837191354318991) (lf 3227973) (lf 7453367402570055188518) (lf 927837191354318991)) (node (lf 16174686381) (lf 9371846796239801221150) (lf 16174686381) (lf 16174686381)) (node (lf 112713566560397) (lf 725164211797442572) (lf 112713566560397) (lf 112713566560397)) (node (lf 136904835899561) (lf 9076743914961557405704) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14563877001) (lf 3211639) (lf 9076689904751377694788) (lf 14563877001)) (node (lf 12416622745) (lf 9371765739143089799212) (lf 12416622745) (lf 12416622745)) (node (lf 1744981) (lf 1107970179386490906) (lf 1744981) (lf 1744981)) (node (lf 136905641205973) (lf 108861046964236) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 125906229469349) (lf 9150296708473952649232) (lf 134155988795496) (lf 125906229469349)) (node (lf 17114325151) (lf 9372026953419035902006) (lf 17114325151) (lf 17114325151)) (node (lf 1794139) (lf 909834885526011972) (lf 1794139) (lf 1794139)) (node (lf 114248139087094465260372026) (lf 9002956941965119864846) (lf 114248139087094465260372026) (lf 114248139087094465260372026)))) (node (node (node (lf 110512261177481) (lf 3522845) (lf 9224119724561060380708) (lf 110512261177481)) (node (lf 11879686315) (lf 7600842270470639566876) (lf 11879686315) (lf 11879686315)) (node (lf 99135754527527676485877768) (lf 9372081014206750490710) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1826977) (lf 9002704737087451774984) (lf 1826977) (lf 1826977))) (node (node (lf 114910844559503) (lf 3342667) (lf 9224317884044176670758) (lf 114910844559503)) (node (lf 1515701) (lf 9372062969021915398174) (lf 1515701) (lf 1515701)) (node (lf 114912858300559) (lf 1044923633632083980) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056427) (lf 9002650696090946486284) (lf 2056427) (lf 2056427))) (node (node (lf 120409073885339) (lf 3441021) (lf 135253084520516) (lf 120409073885339)) (node (lf 138001394393243) (lf 7600959373956556062766) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564368581) (lf 1157552658589745188) (lf 14564368581) (lf 14564368581)) (node (lf 13798732086666477846614) (lf 134149814779916) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 161631833538599) (lf 7379481334988652527632) (lf 161631833538599) (lf 161631833538599)) (node (lf 1548449) (lf 9150548933142830039098) (lf 1548449) (lf 1548449)) (node (lf 122610245066907) (lf 1157559257941311558) (lf 122610245066907) (lf 122610245066907)) (node (lf 14020102025498824769596) (lf 7305649328194964455450) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 95117487743109) (lf 3309863) (lf 7748524313849688014884) (lf 95117487743109)) (node (lf 26941189316623) (lf 9372026939125384740892) (lf 26941189316623) (lf 26941189316623)) (node (lf 8560226109437932765320) (lf 725157614459142152) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1925351) (lf 7231889363602151653384) (lf 1925351) (lf 1925351))) (node (node (lf 12147990661) (lf 3539287) (lf 7453376411968333201450) (lf 12147990661)) (node (lf 1396149973103861798) (lf 9371765736944066543656) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 5436448841) (lf 891801246435426318) (lf 5436448841) (lf 5436448841)) (node (lf 1135039063198040268) (lf 7305649320498383061004) (lf 1135039063198040268) (lf 1135039063198040268))) (node (node (lf 14832345229) (lf 981897981551394894) (lf 127556637229126) (lf 14832345229)) (node (lf 4094074909) (lf 9150666020136072118318) (lf 4094074909) (lf 4094074909)) (node (lf 14564384967) (lf 909818394999078950) (lf 14564384967) (lf 14564384967)) (node (lf 1144050110474928310) (lf 90169483231246) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 57727112241189) (lf 7896107262643771342864) (lf 57727112241189) (lf 57727112241189)) (node (lf 1459212463857270853) (lf 9150539933640156676168) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8389369947) (lf 17248698450) (lf 8389369947) (lf 8389369947)) (node (lf 1056895) (lf 9076545766473557393434) (lf 1056895) (lf 1056895)))))) (node (node (node (node (node (lf 13020217476) (lf 2105597) (lf 8560054946807259938842) (lf 13020217476)) (node (lf 97318121824421) (lf 7896125277042280857616) (lf 97318121824421) (lf 97318121824421)) (node (lf 125907840344261) (lf 9298122893429356281928) (lf 125907840344261) (lf 125907840344261)) (node (lf 6241755165) (lf 15570575464) (lf 6241755165) (lf 6241755165))) (node (node (lf 95118293049477) (lf 3195179) (lf 9224263839749136498724) (lf 95118293049477)) (node (lf 97318524510375) (lf 8043537107742221467678) (lf 97318524510375) (lf 97318524510375)) (node (lf 50033081294923) (lf 747686057956655112) (lf 50033081294923) (lf 50033081294923)) (node (lf 16443580645) (lf 93467615510536) (lf 16443580645) (lf 16443580645))) (node (node (lf 116558702772356) (lf 3440993) (lf 9076689890457726533674) (lf 116558702772356)) (node (lf 1515703) (lf 7822320299542938452008) (lf 1515703) (lf 1515703)) (node (lf 7583965201) (lf 1157540562485264398) (lf 7583965201) (lf 7583965201)) (node (lf 1135039062795190444) (lf 6272640659568023879692) (lf 1135039062795190444) (lf 1135039062795190444))) (node (node (lf 10551960982613844549646) (lf 5756068777307456864272) (lf 137452242026566) (lf 10551960982613844549646)) (node (lf 12685107381) (lf 9371765743541136310324) (lf 12685107381) (lf 12685107381)) (node (lf 14430134471) (lf 1157552658723962918) (lf 14430134471) (lf 14430134471)) (node (lf 66528440295513) (lf 7231889366900686536718) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 11208351879) (lf 3293449) (lf 9002902905366661087258) (lf 11208351879)) (node (lf 8560081976655523119240) (lf 7895981166252251250712) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1468220762757857351) (lf 8855401038958056620110) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 6376054863) (lf 7231754255613330292744) (lf 6376054863) (lf 6376054863))) (node (node (lf 1216014783430770703) (lf 3506491) (lf 9224471005331995918372) (lf 1216014783430770703)) (node (lf 3288702993) (lf 8043600158137004769310) (lf 3288702993) (lf 3288702993)) (node (lf 1679437) (lf 1157552656710696968) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 9002902895471056437256) (lf 1908841) (lf 1908841))) (node (node (lf 117659959279768) (lf 3285391) (lf 9224416965435002257450) (lf 117659959279768)) (node (lf 3825639465) (lf 8855401018067335692328) (lf 3825639465) (lf 3825639465)) (node (lf 6107603027) (lf 945840589646340122) (lf 6107603027) (lf 6107603027)) (node (lf 64329148440629) (lf 7305793435686459179020) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1351717) (lf 6346391609265000529936) (lf 9224480033421971603530) (lf 1351717)) (node (lf 8523341879) (lf 9371864823832450269238) (lf 8523341879) (lf 8523341879)) (node (lf 14564384981) (lf 1157540564364312618) (lf 14564384981) (lf 14564384981)) (node (lf 69827377979499) (lf 8560181040999756775438) (lf 69827377979499) (lf 69827377979499)))) (node (node (node (lf 110510650499207) (lf 3375385) (lf 137449289236506) (lf 110510650499207)) (node (lf 128654538801323) (lf 8043492070646436053020) (lf 128654538801323) (lf 128654538801323)) (node (lf 1646665) (lf 9372026969911710318676) (lf 1646665) (lf 1646665)) (node (lf 778329) (lf 9002650693891923230728) (lf 778329) (lf 778329))) (node (node (lf 44531361898509) (lf 3211591) (lf 9224254833649393369126) (lf 44531361898509)) (node (lf 12550856885) (lf 8855364983772758523934) (lf 12550856885) (lf 12550856885)) (node (lf 14832738501) (lf 882782497342234636) (lf 14832738501) (lf 14832738501)) (node (lf 136904835670185) (lf 134149546344456) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 32437673631771) (lf 3424633) (lf 9076707919149887209540) (lf 32437673631771)) (node (lf 9150418326558640242840) (lf 9372080991117006307372) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 12544308438262711230546) (lf 1157516374705487908) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1135043461982748852) (lf 8560199054298754662412) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 810742502202318980) (lf 7379454313390888255504) (lf 135256305746036) (lf 810742502202318980)) (node (lf 499745) (lf 9298059835337991585850) (lf 499745) (lf 499745)) (node (lf 50033349713947) (lf 13154656324) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204578791611) (lf 9076842997451894620174) (lf 140204578791611) (lf 140204578791611)))) (node (node (node (lf 7379454317793297612932) (lf 3522847) (lf 8560054952304818077732) (lf 7379454317793297612932)) (node (lf 12684992683) (lf 9371783744745506291740) (lf 12684992683) (lf 12684992683)) (node (lf 114912455614601) (lf 9298276037806919712880) (lf 114912455614601) (lf 114912455614601)) (node (lf 1777873) (lf 7453223270889304653832) (lf 1777873) (lf 1777873))) (node (node (lf 7674638256168252850316) (lf 3195219) (lf 9076897053841562697766) (lf 7674638256168252850316)) (node (lf 1482917) (lf 9150359772062875484200) (lf 1482917) (lf 1482917)) (node (lf 122609439662223) (lf 1157559254048997388) (lf 122609439662223) (lf 122609439662223)) (node (lf 15772246187) (lf 7231817308207136849932) (lf 15772246187) (lf 15772246187))) (node (node (lf 119859250954395) (lf 3383707) (lf 7748542346939895201862) (lf 119859250954395)) (node (lf 138001528610971) (lf 7896134300734210031662) (lf 138001528610971) (lf 138001528610971)) (node (lf 9003002018649834406084) (lf 1125990074983677985) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140204444672183) (lf 9224479999337111142412) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 127004935774343) (lf 9297942718657935556624) (lf 127004935774343) (lf 127004935774343)) (node (lf 1450145) (lf 9371927876426256826426) (lf 1450145) (lf 1450145)) (node (lf 138003407855771) (lf 1044946175029739594) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980549821) (lf 9002749782979330211866) (lf 16980549821) (lf 16980549821))))) (node (node (node (node (lf 13221568645) (lf 3219847) (lf 9224137733462011756570) (lf 13221568645)) (node (lf 97318121824393) (lf 9150512881256066826256) (lf 97318121824393) (lf 97318121824393)) (node (lf 125907571875973) (lf 9298239987019668127816) (lf 125907571875973) (lf 125907571875973)) (node (lf 16980353243) (lf 1157562558757945448) (lf 16980353243) (lf 16980353243))) (node (node (lf 918820095555379332) (lf 3391789) (lf 9002920925262728740900) (lf 918820095555379332)) (node (lf 96218744414351) (lf 7527046288075924013086) (lf 96218744414351) (lf 96218744414351)) (node (lf 1486237360290627659) (lf 1157518571849728008) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1876165) (lf 7305793433487435923464) (lf 1876165) (lf 1876165))) (node (node (lf 10671562887) (lf 3539297) (lf 111062083518506) (lf 10671562887)) (node (lf 12819292327) (lf 9150485872852442087464) (lf 12819292327) (lf 12819292327)) (node (lf 14027448465) (lf 17248141326) (lf 14027448465) (lf 14027448465)) (node (lf 13577380161131920359472) (lf 8560036924712169029644) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 12819095695) (lf 6862873421732043227152) (lf 8560235117180634153034) (lf 12819095695)) (node (lf 12685058221) (lf 9371900851529957670964) (lf 12685058221) (lf 12685058221)) (node (lf 16577650887) (lf 1107976775717404705) (lf 16577650887) (lf 16577650887)) (node (lf 66528305946681) (lf 93468018163726) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 13356032135) (lf 3244301) (lf 9002920919765170602010) (lf 13356032135)) (node (lf 1400875) (lf 9371846792941266337816) (lf 1400875) (lf 1400875)) (node (lf 118211393167559) (lf 9150566958536455831630) (lf 118211393167559) (lf 118211393167559)) (node (lf 6375989279) (lf 76974940848136) (lf 6375989279) (lf 6375989279))) (node (node (lf 96217938927759) (lf 3440961) (lf 7748398214159633039398) (lf 96217938927759)) (node (lf 7583703057) (lf 7896044219945569435678) (lf 7583703057) (lf 7583703057)) (node (lf 12249052440094493458500) (lf 1157559253780561928) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 66527500509225) (lf 8560199052099731406856) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1261056277933719577) (lf 3457393) (lf 9076897056040585953322) (lf 1261056277933719577)) (node (lf 8120639529) (lf 9298239969427482083368) (lf 8120639529) (lf 8120639529)) (node (lf 7718264915) (lf 1044923634571608090) (lf 7718264915) (lf 7718264915)) (node (lf 68727329169461) (lf 107761535320076) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 160531650773029) (lf 6862900443329807499280) (lf 9224416987425234813010) (lf 160531650773029)) (node (lf 12819325103) (lf 9371873831031705026614) (lf 12819325103) (lf 12819325103)) (node (lf 14564368585) (lf 11409825834) (lf 14564368585) (lf 14564368585)) (node (lf 68727732002875) (lf 9224263827654508593166) (lf 68727732002875) (lf 68727732002875)))) (node (node (node (lf 84122371432581) (lf 3490073) (lf 6272640672762163413028) (lf 84122371432581)) (node (lf 26941055131685) (lf 8043537106642709839900) (lf 26941055131685) (lf 26941055131685)) (node (lf 40136939708425) (lf 9150566962934502342742) (lf 40136939708425) (lf 40136939708425)) (node (lf 729169) (lf 6125012661583527231496) (lf 729169) (lf 729169))) (node (node (lf 82208726765350394861289480) (lf 3342663) (lf 9076689888258703278118) (lf 82208726765350394861289480)) (node (lf 1523894) (lf 9371900839435329765406) (lf 1523894) (lf 1523894)) (node (lf 1695823) (lf 891801246301208588) (lf 1695823) (lf 1695823)) (node (lf 9150634525732254580904) (lf 9224470989938833129480) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 50031738724379) (lf 3187075) (lf 9002956971651933814852) (lf 50031738724379)) (node (lf 67623924883483) (lf 7896026214343152943150) (lf 67623924883483) (lf 67623924883483)) (node (lf 14564368595) (lf 1157532867380150308) (lf 14564368595) (lf 14564368595)) (node (lf 2023543) (lf 9002956940865608237068) (lf 2023543) (lf 2023543))) (node (node (lf 1026919682631049348) (lf 6420241635954756255760) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1564861) (lf 7896134307331279798330) (lf 1564861) (lf 1564861)) (node (lf 104576584825608357357961242) (lf 1157562556342026308) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1135045110511911098) (lf 137448483930126) (lf 1135045110511911098) (lf 1135045110511911098)))) (node (node (node (lf 24740957921293) (lf 3260709) (lf 9224137738959569895460) (lf 24740957921293)) (node (lf 11879686285) (lf 9371864809538799108124) (lf 11879686285) (lf 11879686285)) (node (lf 128107132035269) (lf 88520082333708) (lf 128107132035269) (lf 128107132035269)) (node (lf 1712289) (lf 7231871349203642138632) (lf 1712289) (lf 1712289))) (node (node (lf 18388500506) (lf 3391829) (lf 7453367404769078444074) (lf 18388500506)) (node (lf 134702591025317) (lf 9150368779262130241576) (lf 134702591025317) (lf 134702591025317)) (node (lf 999913480378728590) (lf 725164211931660302) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 16980517069) (lf 8559982881516640485388) (lf 16980517069) (lf 16980517069))) (node (node (lf 10478164998020239958042) (lf 981891931754414110) (lf 9076707920249398837318) (lf 10478164998020239958042)) (node (lf 138001260044443) (lf 9298086850338686091310) (lf 138001260044443) (lf 138001260044443)) (node (lf 65426781003847) (lf 765703206922960934) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204310323383) (lf 7305604285601620901902) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1035923583082487942) (lf 9150404794865009737744) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1614019) (lf 9372080998813587701818) (lf 1614019) (lf 1614019)) (node (lf 9224371956933029675162) (lf 1157559258209747018) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 115457138711704186634616894) (lf 7231871359099246788634) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 1351813) (lf 3416479) (lf 107762474844186) (lf 1351813)) (node (lf 128104447402121) (lf 9372062961325334003728) (lf 128104447402121) (lf 128104447402121)) (node (lf 125908377182341) (lf 9372081006510169096264) (lf 125908377182341) (lf 125908377182341)) (node (lf 14832803997) (lf 17249026170) (lf 14832803997) (lf 14832803997))) (node (node (lf 1171471) (lf 3391797) (lf 9002956954059747770404) (lf 1171471)) (node (lf 792729753094504590) (lf 7895990176750040891422) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 120410416455883) (lf 1157532865501102088) (lf 120410416455883) (lf 120410416455883)) (node (lf 15369543845) (lf 107761266884616) (lf 15369543845) (lf 15369543845))) (node (node (lf 14429659271) (lf 3260771) (lf 8560235099588448108586) (lf 14429659271)) (node (lf 16577388711) (lf 9371864816135868874792) (lf 16577388711) (lf 16577388711)) (node (lf 16174948553) (lf 738678859909857306) (lf 16174948553) (lf 16174948553)) (node (lf 1153054011328954544) (lf 7231889365801174908940) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 270367) (lf 5829873768000938803216) (lf 9224317903835385970762) (lf 270367)) (node (lf 16980091053) (lf 9372062981116543303732) (lf 16980091053) (lf 16980091053)) (node (lf 8120901719) (lf 1157562554328760358) (lf 8120901719) (lf 8120901719)) (node (lf 136905775554793) (lf 7748515294555805351950) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 40134926016521) (lf 3293455) (lf 9076743924857162055706) (lf 40134926016521)) (node (lf 1342130966160048171) (lf 9371900836136794882072) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 127007083520135) (lf 9372026966613175435342) (lf 127007083520135) (lf 127007083520135)) (node (lf 17114587355) (lf 5682236760618164142088) (lf 17114587355) (lf 17114587355))) (node (node (lf 783713206245908614) (lf 3547567) (lf 9076563787469136674854) (lf 783713206245908614)) (node (lf 16174686383) (lf 7896107270340352737310) (lf 16174686383) (lf 16174686383)) (node (lf 14027432139) (lf 1157562552315494408) (lf 14027432139) (lf 14027432139)) (node (lf 132506789404873) (lf 8560235080896750436360) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1515673) (lf 3277173) (lf 8560181070686570725444) (lf 1515673)) (node (lf 12416639129) (lf 9372080988917983051816) (lf 12416639129) (lf 12416639129)) (node (lf 117661972979906) (lf 1098966830100152346) (lf 117661972979906) (lf 117661972979906)) (node (lf 13724936101522781667380) (lf 7453376395475658784780) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 95119098552453) (lf 7895918111459421437968) (lf 9076897078030818508882) (lf 95119098552453)) (node (lf 12819292319) (lf 9150566945342316298294) (lf 12819292319) (lf 12819292319)) (node (lf 14564270233) (lf 1157562554597195818) (lf 14564270233) (lf 14564270233)) (node (lf 69827243630651) (lf 9076707889463073259534) (lf 69827243630651) (lf 69827243630651)))) (node (node (node (lf 110511187370117) (lf 3440925) (lf 91270471270436) (lf 110511187370117)) (node (lf 11068316686594672459788) (lf 7527046286976412385308) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 48933166948361) (lf 9372026971011221946454) (lf 48933166948361) (lf 48933166948361)) (node (lf 1827033) (lf 7748326140072920563720) (lf 1827033) (lf 1827033))) (node (node (lf 79724190736521) (lf 3244363) (lf 111061815083046) (lf 79724190736521)) (node (lf 1387172460931514421) (lf 9298140884738121613342) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 43435743043599) (lf 945844441829752844) (lf 43435743043599) (lf 43435743043599)) (node (lf 8255266891) (lf 7748272099076415275020) (lf 8255266891) (lf 8255266891))) (node (node (lf 6107389979) (lf 3375485) (lf 9003056050843736145988) (lf 6107389979)) (node (lf 16845873339) (lf 7896044228741662457902) (lf 16845873339) (lf 16845873339)) (node (lf 134704470319301) (lf 1157536165915082788) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528440148023) (lf 9003056020057410568204) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1324087980348211239) (lf 7895981161854204739600) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 2105535) (lf 9150539925943575281722) (lf 2105535) (lf 2105535)) (node (lf 121510733373595) (lf 1044943976006484038) (lf 121510733373595) (lf 121510733373595)) (node (lf 14020102025499227619420) (lf 6125057707475405668378) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 1206988891270283277) (lf 3211559) (lf 9076680879959936892964) (lf 1206988891270283277)) (node (lf 12684992653) (lf 9150566931048665137180) (lf 12684992653) (lf 12684992653)) (node (lf 128107132035209) (lf 725156514947497992) (lf 128107132035209) (lf 128107132035209)) (node (lf 1892581) (lf 91268592222216) (lf 1892581) (lf 1892581))) (node (node (lf 12147957893) (lf 3359063) (lf 9002893906963499352106) (lf 12147957893)) (node (lf 1499191) (lf 8043600163634562908200) (lf 1499191) (lf 1499191)) (node (lf 5436465225) (lf 765700456868823054) (lf 5436465225) (lf 5436465225)) (node (lf 16980418733) (lf 9224065668171392303116) (lf 16980418733) (lf 16980418733))) (node (node (lf 12684861595) (lf 1144024269602144328) (lf 9002956972751445442630) (lf 12684861595)) (node (lf 4094124061) (lf 9150548926545760272430) (lf 4094124061) (lf 4094124061)) (node (lf 119311441748167) (lf 882796795087323174) (lf 119311441748167) (lf 119311441748167)) (node (lf 1144050661371723958) (lf 9002704740385986658318) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 26940786663461) (lf 9371783738148436525072) (lf 26940786663461) (lf 26940786663461)) (node (lf 1613893) (lf 9371873840927309676616) (lf 1613893) (lf 1613893)) (node (lf 1810525) (lf 14093533217) (lf 1810525) (lf 1810525)) (node (lf 1153061709118423230) (lf 8560036932408750424090) (lf 1153061709118423230) (lf 1153061709118423230))))) (node (node (node (node (lf 1122439) (lf 3547567) (lf 7453376403172240179226) (lf 1122439)) (node (lf 128104984289417) (lf 6198817661073102192664) (lf 128104984289417) (lf 128104984289417)) (node (lf 8412670170696942895236) (lf 9372026965513663807564) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1826911) (lf 5239505895649074839560) (lf 1826911) (lf 1826911))) (node (node (lf 43433863667727) (lf 3359031) (lf 134151425392676) (lf 43433863667727)) (node (lf 3288719405) (lf 9297942726354516951070) (lf 3288719405) (lf 3288719405)) (node (lf 981897982156300482) (lf 1157536164036034568) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16577781959) (lf 7453376393276635529224) (lf 16577781959) (lf 16577781959))) (node (node (lf 14429905055) (lf 3211625) (lf 9224317886243199926314) (lf 14429905055)) (node (lf 3825655861) (lf 9150512894450206359592) (lf 3825655861) (lf 3825655861)) (node (lf 50033618231379) (lf 891797393312587802) (lf 50033618231379) (lf 50033618231379)) (node (lf 8255365235) (lf 8560054939110678544396) (lf 8255365235) (lf 8255365235))) (node (node (lf 1319071) (lf 7379400270195359711248) (lf 135253487173706) (lf 1319071)) (node (lf 4228341791) (lf 7822320307239519846454) (lf 4228341791) (lf 4228341791)) (node (lf 5973385241) (lf 1157533967294447658) (lf 5973385241) (lf 5973385241)) (node (lf 9445854497302006923448) (lf 9076680867865308987406) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 1188989886728896521) (lf 3457297) (lf 9076843004048964386842) (lf 1188989886728896521)) (node (lf 129205167038635) (lf 6346391615862070296604) (lf 129205167038635) (lf 129205167038635)) (node (lf 7896134315035445444742) (lf 8855419056655101018196) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 14967038111) (lf 7453124191697502322696) (lf 14967038111) (lf 14967038111))) (node (node (lf 927837191354310790) (lf 3260741) (lf 7748515307749944885286) (lf 927837191354310790)) (node (lf 11879653521) (lf 7600977379558972555294) (lf 11879653521) (lf 11879653521)) (node (lf 14832738507) (lf 738678858970333196) (lf 14832738507) (lf 14832738507)) (node (lf 128108474212521) (lf 9224317867551502254088) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 12416393353) (lf 3252619) (lf 9224263857341322543172) (lf 12416393353)) (node (lf 16711622837) (lf 7527172396562072010796) (lf 16711622837) (lf 16711622837)) (node (lf 64327403610195) (lf 1157560354500165658) (lf 64327403610195) (lf 64327403610195)) (node (lf 136905641205941) (lf 9002902897670079692812) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 125905424130181) (lf 9297870661063897497616) (lf 135255500439656) (lf 125905424130181)) (node (lf 516157) (lf 9372062982216054931510) (lf 516157) (lf 516157)) (node (lf 52232909905995) (lf 1157536168062566468) (lf 52232909905995) (lf 52232909905995)) (node (lf 140204713140459) (lf 9076743918260092289038) (lf 140204713140459) (lf 140204713140459)))) (node (node (node (lf 110512261243017) (lf 3359007) (lf 7231889378995314442276) (lf 110512261243017)) (node (lf 103915460059301) (lf 7895990175650529263644) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912455614661) (lf 9150666044325327929434) (lf 114912455614661) (lf 114912455614661)) (node (lf 1810649) (lf 9076491713382424199176) (lf 1810649) (lf 1810649))) (node (node (lf 97316510998665) (lf 3391821) (lf 127554489745446) (lf 97316510998665)) (node (lf 16443187381) (lf 9372080983420424912926) (lf 16443187381) (lf 16443187381)) (node (lf 114912858267791) (lf 1157552656979132428) (lf 114912858267791) (lf 114912858267791)) (node (lf 1925323) (lf 9076437672385918910476) (lf 1925323) (lf 1925323))) (node (node (lf 120409073901723) (lf 3473789) (lf 137452107808836) (lf 120409073901723)) (node (lf 12819325099) (lf 8855337970971087274030) (lf 12819325099) (lf 12819325099)) (node (lf 16443449557) (lf 11007172644) (lf 16443449557) (lf 16443449557)) (node (lf 13798732086666477846582) (lf 135249326424076) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 100617059377319) (lf 7527055287578597376016) (lf 100617059377319) (lf 100617059377319)) (node (lf 2105533) (lf 9298122885732774887482) (lf 2105533) (lf 2105533)) (node (lf 138003676356811) (lf 1157560357452955718) (lf 138003676356811) (lf 138003676356811)) (node (lf 16980599029) (lf 7453223280784909303834) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 112709673787525) (lf 3326247) (lf 8560181053094384680996) (lf 112709673787525)) (node (lf 34637770743847) (lf 9372062967922403770396) (lf 34637770743847) (lf 34637770743847)) (node (lf 8560262138234951729288) (lf 1157503178686709768) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1892547) (lf 7305676339897124077576) (lf 1892547) (lf 1892547))) (node (node (lf 14295474309) (lf 3539291) (lf 7748524317148222898218) (lf 14295474309)) (node (lf 1396180759832100919) (lf 7379535391378320605224) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 7583965261) (lf 1157533965415399438) (lf 7583965261) (lf 7583965261)) (node (lf 1135039063198040236) (lf 7453223273088327909388) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 8117414157133615939724) (lf 981902379597906006) (lf 9076843028238220197958) (lf 8117414157133615939724)) (node (lf 8389107765) (lf 9372026949020989390894) (lf 8389107765) (lf 8389107765)) (node (lf 122609976631495) (lf 1157536166049300518) (lf 122609976631495) (lf 122609976631495)) (node (lf 2039929) (lf 7748380186566983991310) (lf 2039929) (lf 2039929))) (node (node (lf 57727112241161) (lf 8043681215233716191248) (lf 57727112241161) (lf 57727112241161)) (node (lf 178125984563269) (lf 9371900862525073948744) (lf 178125984563269) (lf 178125984563269)) (node (lf 6241869853) (lf 1157559258746617938) (lf 6241869853) (lf 6241869853)) (node (lf 1056893) (lf 9224119719063502241818) (lf 1056893) (lf 1056893)))))))
set_option maxRecDepth 524288 in
private def p39807 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfa41f28707167a132498ac483045a2e9401c8afc967b4c4c03686a7100a20245df88071782202c3fd8b3d0dfe1c1c1c1867d0daa1b7425384c90d961b243bb8447262a4c743a2874701f604045168a6103360cc42d286090f2a05cc94a8944a63b38646e58e1b0e3e4c6e1ff93198cea22e498bc94f12214c564028809177e201c5e089730cda19a41f583e90e521cac5d88b8702020234003805d01d200a496f5313900a20245df88071782202c336866307d20f7c13c86ff0e0e19f436f86c9099a10143a28bb10e524c3a988c80b100e19b4331869100361bfc38386df09992d4e11e8b52a61f36cc673880507d20f7c6b1827904a62cf2986c36d059d4c2e38f8674a6131a5490f530786321dda982c36d02c14c0e0c48162a60300440485217895a485a97fc66d0cd200540048482a5fb076497dc03f10ea208e4a78822a5f30fd429c80ff02c52bc6403880515e21f2a935c87f24d610aa97bc3e907ae00bc0148292a5eb161c97552f3805a4baa978c36b0f994bbe40588070dc21bf2976c2b9036a088a964c8010b2e188432947938b2e200419283a30eae0f343c992c9115d4bae1f88444a5bf144496f45f98bf205ca974c65b09e14b9e1eb865b03254b963448420a5c706841c583ad07d94b8634581cca5bf101423d52cd87de142c31a92d9259a19c424b85af08414b766648ccd07d94b6e202861309994b66305860d08414b5e45683cca3af19d48eb8236a59b142c9668670a5ab4b5404e809b15294b5655a809916b94b4e111822d0d3a07ca968c3ef083d4b3e0da822ca59b118427552cb87e210cc003490f903e243a964c819128d17e6329885512b6241228fc5f90a3d223e4ad888e8a3f188428f461b8342186c045817e8a3f164c28f86530a8a2414963c95b11dd242e40e890b0ca5238e48688e292cb259c4b252c5a136171c84952c3845600bc24052c19a9e35341f652bf8d12107a95ec6dd0e094aee1b19299861e0b3a363c6c70f41224694c889099831b743804cbf998232fc1f64d6d85720e3c0da82789ad335a46b683eca57305cc16c88571292226295bc6e50d054ad634e8682a5671a1434152b1871e0ae41f652af9ade35c41f652ad805e001a955c2ed04120732947c3ef251d4aa61738104a54f124490ad21504714a961d78370a47b19d491e81d8a52f0e1494b52a3814e21e441ac93f10694a861f986e709494a7e372836b04954a7634d909ca5371a7c895443d87e210f294cc93110b11fce3fe87f2a52f1ffc30483cd02e622b494ac95b10a94a4e40192918e1a0f34497893111614a3e2ac8538a51b24fc4a9528b84c20232944c71b0ce92c0e0e88807100a0fa41f281a703fa089458987a716212c0633683eb07d202140734aff901620245818aff0d522c02931d2630851479e48088cc902320448f3528784f608ea942c28104754a0e0ec9281836249fe9198874a4fb003c2ac927b826a041a62ac81311b6124c25386fc911b202c4048c54902b20544465279911a0ffc93bc815118549d6003800d04f149ce36d9271892a485411d526f902a21fa936c87f085a49ae40a88ce9067254441952698b0e00b40955267801a072a932c80b10121b24365844703ea10a40ec9263919a240443e5261801e001a92fc017000d2eee40588090d5a1abc5dd4c558d5a1abc62a525d801e47c290ed21d0ce9496e49f88d6a4a7201c40286dd24a61f2a92cc81510e5495e1f992558dba1a0a929caf12497492c6fe4bd99016201c5ec525187e6005425e8420a49f06cc926d2331109492e0768d34a4931a6434d8e190ade3772920c80b100e4902923c103000d491600f8006a487240447548e9924e23a2920c2630dfd48fe33a923d90ee25444894bd989761bf25ebc809100e2f5c3958bd8a47707f40d84af18dba201c40285e30f9a0dac5785239802a001a91bc6771016202433686690d3611ec36952358aae1d12919c94f10d148c64a7882aa45f484424951d5a3aa235a916c809100e156c3a25229808e03a2578c3490b7a202c4038af10cee36c491486fca457035c00e80baa45337b436d86771016201c253849311b6204c44592278472489612686fea4471a647094b838eb62e0a910c3190ef1487e404880705d21d1a90ec9192426125290dc91523dd486646988d7101a204443488b9122a06c420187270ce9485e2499203a4060ffa90ac88b2427240446d521191b619d44098918a41f358c0fe8e0a83af21dc0eb4af187ea1a0c2de81d11016201c1f483e51b6237b436d868d0d1e1a443428e111ac2089470481fd15e247fc70987190cea244448a880d102221a446b81af09260934253870295e338246e48809100e201433686691bb611e42268b0f16221e043958e1315e20b1c3bb51fba3f60b3a906c029000d482e24a9209885a481e8f488d4a40b124c201920391a648064a788b8a3ff202440285850ee947f617b82cea3f70bdc0ee480f910e203c43b81d8a3f3009400351f79012201c8fac2eb0e8d47ce004868123e3007400351ef8e3219d28f6d1d1047547ae48991e992a2231a8f3c8890471479633a91d70475478e49f8888a3c334d46f685c71bf9474e8e9823aa3bf20448eec9150ce92d26404880716922db43958b6ea3b7161c29d51d98cea475e44491d5927e24528e9c1dd23a3221c8e7c95110ed) (ReplayFast.packedGroup 6 0x19b433483e907be09e497786850d1a1a3c3698b8b0e56382c35486ab17e22c5c02c84828da720244028c21100e308c4058c1f0ff619b433480f70206002c07e8a311836120c53785a506621ca498a8bf08da31b4c33b86d0a657326c64b844d194d4ca649888d0a62b1aa44a5530f84ea1bfa5dfc045000d2ef61f483e5044a08ac00691f09773202c40481c3036a1b4a5d9c693176300642104ba580222e1e016800695fb1a1c40488070e8929860088006945b20644f8c84b026125ce215857188020b6690088c4835b20144048bbf100e2f044b9866d0cd24c3c0d6868f0d0a1a3470587290e562ec45c3810305b2329c2b88ba508f2170e01180068ae3201c4028bc1035a1a3c334868d0cc620245df8685261e382c3948bb10e562e1c0808a610c120e143fd86770eee38343c1878518e203ec51682d90266212440b89590fb621540b7884d103623444258819120e159c4058bbd0a06117432985710b862ecc2998bb885b320144038bc110122efc0d68685261e1a34705872917621cac5c3868f0cd203ec51686910cda0fa41f28031262906b698782d9100a20245df880b177a201c5e087fb0cd2198c37f86fd035a2bf4325864f0b3a16842d28bb1174a28b420285670e4a03d453083850fba256409a8817110624ac4f8931f855e1c3a57ec1ad1016201c16c86fd100a20245df8bc10ff619a4331865b15fa1c94394872b17622e1c2b380fb020212ec5168a61033618241c2931f102e21544ac816f0fb6050c2f68bb9264f1724991c5cb1bc94c7e4028809177e0cc40cd8849025d2bf6987880510122efc4058bbd100e2f043fd866d07d60fa498f8a61033218241c2894b0fba0f24197833112b2258457e8a2d102e2074495885b0e1e05cc281850700da2e944f8805f01d54c7e405880705b21bf437f930f100a20245df8bbd0ff64c7c3ca8945128e253440b8819103a2564496884f264628b40cd81330062220c4f89325855e141c3875323900e20145e087fb01ea03cc5d88b870c064c861bf87dca63f0cc41958a2d01e62e1a4a5c3850c121e543ee89450ca3256c4ac4205a3b208e20d6c80510122efc0d68afd065e1474405880705b21bf437f930f17821fec9638bb1263e252c99187950e562e1c1028651110627c401980fb1459220e33683eb07d24c82328c80b1012329c2ac92370d950816402880b177a0ab44048bbf065e4c3c3fd8031040a22044418819103624b4426870f0ca2140c2838133174a27c402d8a2ca6471fec4038805178220245df930f0a3a06b457e832f258e4c7c5d8880b177a0ab416c86fd12e619b4334864f0b2e16843878bb3174a24b420288190d06220421a8205006211ea4a5c80510162ef41568809177e0cbc40382d90dfa1bfc98787fb0cda0fac1f489471296206440d892d11061c3c1028507006227c4990c08501d54b1e394859d0c061e542a392c712894c7e0d6880b100e0b6437e84a70dfe0934987880510122efc5e08bb1263e156c2ac8e0b1b8a1cac93bd27708054c7e4028bb110122efc25388071782202c3698447080a4c7c168872b0e8e384298fcdc926270fec93bc8c324b206ca0d6d22d03592d4e93f81da967b21c4439c901118106b64028809177e2cf45d285a110162ef428181f5100e0b6437e84a70dfe09349878bc112e64c7c5c381b50d060b3c70887291762156407d8101145a29845a98d5d1b8a06b4439927708052d4e403880517820e143048809177e0cc40cd82d910161bfc0da930f177a1fec1f2869d25da00c409988491096205c40c8855125a05cc387806d05462d4c989531f900a20245df880717824c763958e10967b0b644028973167a2e9e35c8682967b20144b982d91016201c37f86fd167a4c3c4048bbf1782382c3958ba7170d2cf640488070cda19a43a28683080a1ae459e530f900a202c5de8809177e1aa45d286ab15fa1a9c16c89730cda19a41658ba70d1e2aac2414ba79016201c1f483e50dfe06d4555822c973b25244ae4851903e214259ec4791012201c1f483e50d061d1c35181b504492aae0268059000d226636f867d0cf2202c40488070cda1b2c36481b525b61c1a16cc679100a20245df880717821fec55581a7002e2cf45c381cf0e560dfc19586eb05b22e9c44c8605103225743ee4b3d85ce2aae4028809177e201c5e087fb173a2aac5c3872b06fe0cac59e86eb174e18143ee895d1032226416b4b3d900a20245df880717822e745558b870e5619e43a380110cfa1ddc36e86e10daa202c5de8707167a129c2648e0b0d524c725cec6df0dc219e44058809100e19b433183e907be09e438384cd173a15943a24b9d8dc24c7c9874aab8cf220244038aab0e8a4c7c7084aab80221b7436f86e1100e20145e086630cb60f7c1eb80fb020228b45308aab06e217c45ce8bb9029e1ec46a1531f8dba1b8433c880510122efc4038bc10cda0fac1f483e507be0f5c394872b17622e1c07d810102060b3c5168a6106e2066c19885a50c120e140a1816f10aa205c424813300622aac98980eb045a27c40198afc955720144048bbf0b4a0cc40cd8807178229843048385028605bc42a8817109204cc018890510162ef44b987fb0cda0fac1f48007263e1bac5d3808f09fe03a432980ad01522ebc3178aaaa63f00c437086791016201c402866d0cd2)) (q (ReplayFast.packedGroup 6 0x1516404880518c62014404880b18d21fec336866907d60fa409a8119022603ac24081ad15ba285c35383a50292147e157870f030624a41c1c96710bd0de61e39315097600641fb83ef0c061fec1bc83830a3e1524329451fa62a0fbc1fb801909760f1c1bc853d0992198c1f583df0c9215140bf851e8a8b2024402866d0cb61514631862315ba18bc2748c388c47056c003810f020d151640488050cda196c311862518722b7427580b3000d147e3018809100a1fec331865b0a3e318c2f685f10a3a1e8c2a287db173a23c228fc53d101220143fd851f0c4a316c56e8113020d15263eb80068707180c40488050ff6198c32d8903120a241c41088171032217c42a88ef12b2212c2a485450fb61cbc28e87a3172e17ac63187b10b9217142e08bed02de349453f815901e62b7451d8183078204ba1bcc809100a180c3fd83df077e0e141bc838314fe2fb45a2861b028605740ac800718c62b7431287d70ca6240c410885f03051f5e4028809101631a4336865b09f2141c61c8a17015a13aa1e3c68f262a132425d83f7094e180c3fd87290b3a152447788f1102e2064482895d0fba1f5c1e38385070647dc3fd8ddd1bde339c36b93670922234c406882b00f54d9e26884d50ca54c5629e931526c70fbc9b25315a6ce4d6c04088050cda19a41f483e5262a19ec348868508f24d8c3948dcb1c160fe43558b13044a4dac116536d8016001a9b1c66d0cd211e4404880507d20f949b18c151b7637143568451166a325c112936b80164da60108006a62b4d6c403880b0e06020440488050dfa4bbc33e86811c221ca43978b97262a4d8c6e453159016202433686690d961b246b6847b00124c529b3d35b101620244028c690e5238429b2c68f17614b9600c92e4a6c72024402866d0cd20fdc1fc847918294d862c38536983b04cc60e8172927b254449e5359901220149ac535f85d64d7618a82caa6b70bac36953598b1e1dd29abc13502511c1e1f78706a6874cac22c9342967b2cf420053558d5e2cc29a9c69503994d46015822aa69f1aac589534d9012201c07a80f30e9128be33686690906202c4048805147228ec9a28a2ea69700dc6535349900e20144048c6d101631ac33686690906305c3548035194d4d1e4048807100a31b43ab8c5ca68b1aa49958dc52687113c6ec534190162024334866d08f61b444028c1514762cd401c932aa67f202c40486d1100a31a451c8b3118221abc01c8ca69767202c404866d0cd20fa41f2822308f61a7436447078aca2eca022c66d07d60fa41f280450e0e088a44bc72b06fe0b5c3ca889712b6251299ec02b000d4cee99a83fea67311d420e533788064cd659e81b0a663202c404869d042e1b2a997c0eb23e2039a028c05100a61b42989c1fb1b0d4b0e0198ca6a5730f941168225004247560048006984347ac33a4c1f852a29bc14c4c1b83324ae260cc66d0cd20fa41f2804d25852fc634a82f5002e073a5e6c66d07d60fa402e80ea97171a2c40588090d3a08343654b658dca2c5e403880525e128c633a91d509210206405880707d20f7c381808114621a34977930904f128c65b282d10102201c4058703049a20144048c211846307c33686690cc60fa41ef8a310e52306c58b827925de19dc342868f0ace2e2c3c086a917e211e48ff8dcd262635925c5cd5d24ee371258bc805101230844038c230e52306c5b2808110161c0c60f81b503862c5c37e86ab11323822518cb650102201c4058703100a20246108c1f146206d40e18b170dfa1aac33e86cb1c152d964038805101230846118b8b0da64c72537c027000d28c6403880b0e0609341f483df04f2358c97786850d1e382c6e586a90d5628261ff897b967a06ba369c809100e1a343a3408180da201c4058703183200c45188269100a307c3fd86d30d1a1bf436e86df179a29bc0408a09033a0abc28380d510822074499870a8da701b44058c19006228c45b286d3100a25ec4048c21183e382c35486ab17e22c5c98ac04d000d28c640488051842201c611872b0e522e2c60d810101f629bc51881990c120e140b985a5066204cc60ec85512b6212260cc809100a30844038c231016307c60c872b17164c5499786ab162d3066403880b0e0609d440488051842307c1f483e516ca08b458b86ab1c161a34998874696cb201c405870304d201b44028c1f0ff619b432d83e907ae1a9c34286fd0dba1b7c5e68a6f010228240ce82af0a0e1c3c499881d1082034404b829909de2d9404e8c18979b20144038c230ff6198c32d83df07ae066430483850fba258440e885b02e2050c1b885f1179a053c60e5331900e202c3818809100a30846118c1f0ff60cbc15686ab266202045378609070a252c3ee864f12be1c3c999c81b125d4cc640488051842202c60f86ab055a0cbc36987fb1412023c283870f125a20644a387950b3a040460d532f900e202c03686d3100a25ec4048c211846307c3fd866d07d60fa43948c1b020203ec5378a31033218241c281730b4a0cc442a8817109224ac0999315162e0ab4019870f141213e40748c19265b02b40035315900a201c611880918421ca460d83e510161c0c08086d312f619b41f583e925da001c0478707804e03a2369c80710161c0c00886d28e071c1c33c87028da7005c40488051842201c611880b183e) (q (ReplayFast.packedGroup 6 0x19b433483eb07d201141e5808109924b7c0758c47187a284c0ce8507055e1c3c495892d125e205c40c881b12b2212c4a388b1095e2e3c1e2878f0bfa0cc41928a37023206b22fec8050ff604bc2fe478f900a1fec2d2878f0bfb28dc0798113023229c456781ad070a0e941e643c5900a1fec2578b8f0f261f741e283850f2a29c42d285fc8f2720143fd864b0c121e5453883310bfb03cc51b44af8e560cac2a4864b0f290f2e353868f07ee0fbc9ad880b1012201c33686630cb60fac1f484a70e064b9437e92ef0ab219f436e86df09d21b2c2f58793095e205c4958c73079603ac6b6931d101620143fd89eb263e2e521e5c8071016129c3818605101220143fd86690cb60fa41f2806d04ea12cc11188e1103621644af854906fe0f2c2c885cd863a1dda1e5cb91020229ca1bfc38502e5011602486a70d1e00641fb83ef10162024403866d0cd2198c32d83eb07d2173496f855901021c0c37e92ef0c0a19f436e86df09d21b2c2f58793095e205c482892b06fe03ac13a8045000d0dfe2cb880b100a1fec1bf86270ca606741e5870f14290dfe6198a11033a0dfa257c7930c0a20143fd88df12b215242fe84b3095e01b42438d6d17191e4e405880509fe13d461b45fd901620146308b9309fe35b403684b28b9b15a41f7880b100e20143fd866d0cc6196c1f583e9188e4d9425d84c901d6284c0ce8507055e1c3c495892f102e206c42a890906fe310c29b85eb0bda1b743e6814302ba29c4304838502dd1526395932086ff17f49644379a6864cac6dd84511b89012640488070a7a0de402487290a920dfc2e686690cda11ec405880507d20f946578dcb1bba113c6088793101a2c4c11688138d0a2eca406c80b101207d435586d11c151e4e402897724bd0dfe2a480490e520de498a853d100a19b4334800b06fe11e43248e0b1b9637742268977000d0dfe34291f70d0a002c2538dcb1bba0dfc33f800686ff4cc46c68c750d4e202c40486c90d96111c0fa821d1ac60ffc45c88c1101a204c43a88c510e2076c0ec842b036206bc14f837f0f25152600f80490e520de429e866d0cd20fa41f2847b0a9206143248e0b26a21f5a324c809100e173634687448a9319b41f483eb004a03a41bc866908f601242ce8729262a14f440287fb07ca1be42a4802b022e04540d683250b9a08ac32480f30fae37646e28ca71296113c53547d7901620143eb86a926a91f5e4058805269e3042324c3e507d208ac334866d08f600044048807100a1d240e68caf1c16372c6ee8d8d1ac607ec2268b128b9b1674394853d1016202440287fb07ca1a9c57e86c90da24b1c92492ed112e2e422a4c6690cda11ec000880b1012042c2a486d117722eca2a4c6690cda11ec4028a2f0a3e4cfc9a28a03078e2c4a28fc3e907ca4b3a1e3c6ab258506164058809100e1a14364808b8cfa1bfa024c379262a180c29e880b10122014336866918d2260c28f80491476167c1e38001020e042c2a4818500da1304045808302ea2d1450b82a90c92007401385cd08f64d045de86790cfa1b22324c809100a1fec336865b07d64b9c2758add187218bc04d865301a2012c48441858a92202440289830ff619b433183eb07d20f7c266817f0dbe050c2e6864901ce129461c8a1702b6057456e8bed0c5e026c1cf8653030a0e0c48146498cda4ba22e6c809100a260c405880707ca00740139341177a4bb434286fe8a932014404880b18d219b41f583e909f2141c3eb8c39142e130405680e6878f0f1c00588051012260c00343c7900a202451d880b262a14f4403866d0cd2198c1f583e908f64d0460a8549099a03ac36f8a17006a4cac3428afd0dfe2ecc6578bb9078d15264048805130629822a2c53d020d012628f8809100a260c1bc93150c06152453f83850a8a1cbc5cb80f70092001a025c81b107d0126404880514fe202c63487fb0cda19a40878add009211ec60a81170b36140c62d862b0bf201b402585cc80932014404810f15ba29fc336865b003a012461c84eb092e13040b185cc809719b433184cd101220140c0804b02c6125c61c45cd8cda198c2668485101220140878add009630e424b8c630292189468e816f0a8621742e68623903e23fa025c809100a19b433483eb07d2012423d80eb182a285c08b80250136316c2128cfe80932014404880b18d2010c00e804b0092285c60a8b350da2026c3568d0a8a8b202440283790a92260c29e862301ee001c9ad85448c47202440388050cda19a43a48dcb1bba0434005847b195e113c60a4549901220144c180f1269a03cc5cb872f000e15166ee8dcb0cda19a42a2804b08f515164058809100a3054227844d195e382c02486d08a3f20244028199033629fc51d934d01e631d41e3c72f172d0de698a853d1012201433683eb07d20fbc00c868f0992107c1e383790336067451d8a1700b603aa1bcc809100a0f1c00c83ef0a7a1a3c20f931509920de4323864f0b26167c62d8a3b0a8a050c4028809101631a43fd866d0cd20fac1f481350232044c0758481035a2b7450b86a7074a147a2a2c805078e20241bc859318b6167c51d864f0c8e202c634801907de14f4347841f262a132425d86030ff619b433486630cb60fac1f483df02fe29fc1c285450bda17c43d187db12b2205c495927d01d6120450b86a7263d) (ReplayFast.packedGroup 6 0x40c0b78a390b4a0cc409788471096208440c88f7120e061c5a186eb0df2001c1bf8bd90ace14741e184970a6630dc62b86270ca615cc27d84f708462854608804700890f0e0408807100a202c6358385018a205c4ac86090ff61f6c4048c690a922e543ee8729188e066442a816f06fe040c4c08143030e2d0c00386eb07d63184252814915b602cc973437f82861e8c066880b100a19b4331865b099a17c42ac932718c1061e4038805101631ac3048199018a205c42a87fb101231a44ac8549172a0e143ee837f0e52311c08180cd130219b41f583e900de061a040c081018a205c4ac8855100e20144058c6b070a18240cc80cd1302202463487fb0cda0fac1f485490fba2e543948c4702060dfc0388187a65e2852065c697083d03261c28609018f06640b940c5900a202c0cc880918d221240628a390b4a0cc409740c5819a2014405866d07d60fa40628a15026a03aa062c8051012202c63483c318ae165c4828861100e31ac3048199019a1fec06283c1064a06b4088813515b618ac32981870196031c63d40c5928a201440580c5172a202463483c318ae165c06488ad100e31ac1c281990ff60f3427c87910eae06b40888adb073e0b1c5f540c9901620141e482ab054e2cc45a188051012202c63487fb09f204d406487948787201440580c5172a2514456880718d60e140cc80cd101231a43fd866d07d60fa4089811915b606b419283a5079a13e409a80fb01d6311c50a859d05560a9c3ca8b3116860326353851e818b22b44308849100e20144058c6b070a0664066880918d21fec33683eb07d20cac42e8a3910be191c2cb8c570226046456d81ad074a0f340c3809701ce2854064880b100a0f0c062818702262b6a064c80510162024634885f0b4230442cb8c570c8e212442e8a39065622b4430880718d60e140cc80cd0ff6044c08c8adb035a0e941e6818705560324598805f18f5217e4028809101631a4195880718d61cac3fd89450f2a212442e8a3910be1a9c4028809101631a4168816b019a260433683eb07d20f9409a80eb142a01c404088830fae08ac116802b24bd220e336866909060064202810c90bf1a9c4028809101631a4195880718d61cac1c28609019a0fa41f28c1b026a069c63d822d04022cc242ec32b0332169409740cd900a202c00880cd0f15173640488050d42173241fc19b183920f64048807246920ae1e68131115e207e4a4884a903b22bc1e645058d121b22066c0cd004a19b41f583e9003e03a2066c025005a19b497480cd100a202c50a8c370a0a2dfc40dc09d1a1d14161f483d7019f078414d40cd900a202c50a8001019a28e40cd806d166200cc155801f267e206c40c883d01aa033c27d8097186e4b2c282481b80662014404880b18d20cc42d2819b13e12036623810117291e4e346922c8f1f20744794505900a202c33683e907d603a450a86690cb613ec2828501186e304404084eb097a11ea066c06d100e20144058c6b101231a43fd866d07d60fa43c7810f003e045408b8025030a2b6c0d6877918ae03a453e8197064a0e942cb862b0eae28543048385252e17e40668cb28f1f004440588050f17260400344f9900e20144058c6b101231a4394872b188e03ec5ca43c5903e2292154c967113d06164038805101631ac4048c6901ea4d346238729100a20244058c69022a045c0d6877918ae1d5c70c40ab929a02a6486884e808b202c404866d0cd20f949ad804508f602a434286c90da2061434e92ed0cd219b423d80ab1bb637242278caa8157202440284f9182902a6334866d008a11ec9ad80491016202440283eb07d20de44bb8c11182a2ffc1e28c711c161cac5c4810101f6040c5358a2f06620aa458982ad078e280c07580e900da4a5c00380a901562af41d48b62855301141bc86690cda11ec4028809182a4d6c1e28e0b0e562e24405880707d20f94116851f0d220aa437f43c5808a4d6c33488050cda11ec1bc8809182a25dc405880707d20f943eb822d0456005c34883c505521bf437f88830a3e09d45018b890e56339c0618a6f1a210aa640280490cd219b4022847b17fe202460a935b0dbe0aa427cd31d17110aa60d3880510163044403866d0cc604040da8a6b0e062d040cc8609070a1334154806d04ae22441bf43c59012201460a8caf0e560b9c5c4404590162024402866d0cd20fac1f483e507de006434780450902107426480eb078a31a460a8a1707962cd499e822a87971ab49a543c58d1e00641f7866d0cd20114240841d0976196c274935b008a19b433484810d1e00641f7841f07d20fac20e84c901d60f1425d880b100a38241e58c111406067415788051016304427c87fb1c22376c6f6870b0e561e2c26a892f1712206c080890914d617f630486528797202c40286a9142a0f2c257c45119550f2e40588051bba326c3958035172a03ec51c43c5901620145fb8c3714221aa46538e0b006a1cac51a80fb17190116347801907de4d6c40588090cda19a432d83e5008a107495f86c90da2061425d85590d3a1a6427492ed0b220f146ed88051c2237f4709872b0ade2e421e2c809100a305461c8c5b084a376a022c68f0092202c4048807100a19b433486630cb6011462592df0ab2020437e86dd0dbe13a42f58c3918c6121c6f640458d4e012440588050ff6)))) (q (q (ReplayFast.packedGroup 6 0xfa41f580eb1432141c157819d0a0a016404b880918da1fec334847b182e1aa49928933121a21046e48ddb089e034a282c01900b2201c402898523f113ee93581da883f001c0128058878f1a3c20f40cf851e092a02ec2e726b901664038805101231b402283e907ca01744098059019e056468586a90d56305c59b84650459056640588090d36118c28240cf80b201749ad8807100a202463683eb0cda0fa406783bf1122056450c80e9006211b445643bf8d3e47fa0acc1590c9e14f4409805919e633ec40388050016004407c80ff18fe32ec51e8a81006a00cc037897b08010566067805d100e20144c29360819f016467d935b1a22201c40286690cc6217c683405f84f21334381405980ba033c4038805130a20241f5866d07d2229402c846d01d2286402f8159022604445e08779268e32cc0618a6119d10566409805d114a016423683e507d2056417ec22302db1a1427d4159900e201456f88a500ba19b41f483eb00b211b40748a19013630ec21780cf02670c54095405f90260f941f4805d114a01642368805100e28f433683eb01d22864231805f110600cc59b822303a2030c4048c6d0b4a0cc40ce80cf0cb60f5c18a812f1782048c423884b0326259c4a48143113e215c17e83bf073605b45f781591501017e4038805101231b451e85a506620174452805908da19b41f483eb01d228640ce869b0846033c32d83d70a3a161c97a812f18ba0494423819312ce23dc2b9862118ca1794277405b8022042a02cc8a5100e20144048c6d008a016c3558b37019e204c1f483e5045a0164041405b914a204c403880507d20f946ae805b147a04d4653822d00be4c4c59b405b900e20144048c6d0b4a016a02fc81326b6382c02e80cf100e20144048c6d07d20f9435185cd062a38340f88783045a017c02dc3c70062016c09943c79026201c402880918da01141f5866d07d20f94074822d078d04ce4038805101231b41988c71008a1fec653813310aa213c48689330e1d229602e8423100e20144048c6d008a305c28186a90b42229422e88d1126221344568c71118228f41988132918320144038045101231b460b86a9114a22b409a8ca6915b2024405805d0d361b243448807100a261406784430b0e4db444148a5900e201460b881300ba202440583eb0cda0fa41f2803101d2286401b8b37045a1a6c44bc6850d9122466888d0b0f023452441cc9726b632bc40388050cd2198c651885f8ace150c62648498dc220fe34892409027005c327c0cf01050176402880700ba2014403866d07d20fac42480e91432006400b83cb8cd219b423d880b10120f2c40986d08c9b201c402898514c10cbe25e808e80bb033c02e40858d0a1b2a041c807100a01764c2800680b700c44038805101231b402283eb0cda0fa4327864d0a0e13fc50c8c2301ce017402d8085010601b459b8a3d168e2a041978381107d21560228807100a0ab41578b3700ba2862424c807100a033c40dc98526d9033e00f802d008a201c402880918da212460b86a90cda196c0678d0b1bb221546f484eb09ae30ea067c805100e19b41f483eb01d22864424880b1012196c1eb86d109e2033c40d4855900a201c33683e907d603a450c8045101231b44248c170d5200044c28d0b194e0f2c1bc80c30d2e107425e8cde90932124402880710aa28641f483d700560a6c40dc807100a30ec40d8b8490bb24cc42dc90d108121561f5866d07d248a2424c66d0cb610cc278483d855e141c0684131833604c23bac809100a1a643ba43c794320f1c59b405f80be28f2410c0f7000d20669238744902f1a1c406c6990d050f2e0228807100a19b433483e907ca08b42408b370796305a3eec019000d1e462c381248f170fc4007846508391d26349883c8c5714f43a240ab83360cc42d2812f01561e522a4c90d10b511161f8866d0cd2111421f851f8d36120a27dc80b10121a6c36544f983120a6a0adc68d047e1a0a0aac15b14f6299c0aa8a4882b7056c559814917cd014e02980ea89ef0bac16643c39016201c1bfc68d0dfd061640588070d1a1b8437f415b829e051c56c40cd8d261a0a040c34f04710116022801f100a202c022800b0f15011627b80cd008a056c6734045900a202c0408a7d100e31ac4c08185170e01120c2c809100e03f407f874882b70dfc402880b0cda0fa41f580cd01d6285427b866307be020453e817f130219a465780c31a22061451c803518220f0c0008019099a11ec36f84e3094a056c05c43c3900a202c4c091f8830b2014405808114fa26040c2437f900a202c33683e907d603340758a1509ee020453e898126b632bc1bf8b31006628e40c2c0f1030a001a1bfc0cd100a202c9ad84f719ce201c635837f18220f0c02244f7900a202c0408a7d100e31ac4048c690e521cac40643c3900a202c33683e907d603340758a15010229f44c08caf006a030c51c8d1101e248321bfc805101619b41f483eb019a03ac50a80c507be4d6c4038c6b13022024634866907862e543958caf19ce030c68880450052001c00c801709060dfc13c43c9802e47e21e1c51f1ada0dfe35f92ee830f0034003410384f21bfa062c80b100e1c0a040c807100a202c63583850c1206644c0880918d21fec3348663018a205c42a8959010215243ee87db172a1c943948c4709f2) (q (ReplayFast.packedGroup 6 0x201c50141e3809e28dc68786a30cd2196c51c8591004e1a744048903147a299c53581e903c61f5c50b875b130129ae18a881281ef202c07b48138cfe001c1f483e5059607b40dd881294cf201433e88070f9a0db434e8a499bea03b46984a3d900a19f440387cd06da34fc51c80ed1c0128e6709867f004e28e429b8a3b862a491c1654a39900a19f440387cb0bc637b436d85bd0cee202c40485330e8a38448f78c55123128de402867d100e013c501c7cd1b160db4929404f809e36c2494c7d71016202402887ab15fe2fa43578bc280a3202c40488071251013e027831500a122268f3842c81ef2c9c4468c0280a3013c028867f0596343c01380f7000d1f5e4048805008a1f5c44486ad182926063aa8b29111a301207bc18901ed204e00592d2809f014440983e907ae0a540278d0f0cfe19f4271802913021292027c051009e343c18c8a02946b1aac3568b60945f2df457686af16bd013e1f483d7052a0144409867f07d619b4334865b1a1e062401283cb000e28bc2c8804f024928be2f292f8940706240128a02945b062409540f183120094003816101e20492028c3df07ae0dc43db80509433202c4048be90eaa0c545cd405180a20f7c1eb8371030f0c64167407f844a08ac026818680a30fa41eb829500a21a9c40986a51a1e014e33f867d07d619b4331865b07d2138c01484a5094202ec2f78587000e10fc03f805280a30f7c1eb837100a21ede18a82ce80a3014434c8e0880a30fa41eb82951a1e204c70b8e090d3601446ed8e130db20f7c1eb83710cfe34d40768dfd059a00943db92470a711ede33f84cf0f6e491c29b47b78cee202440385690a6610b43a288c71c22254448991ee80a319fc33e880b10120fac33683e90942009405d800700fe014407547af8f5e1edc02c4917922e19d2027c011009e03aa50bc80b1012285c5dd8ba10d562e8a50bc80b10122be457d86a915e928560079244942748fc0ed4a05801a4912409c8131b61280e33f89f1800e27ae16580f781ee048a409c8131bd921561a482ce90272154336865b07d20f5c40986a10d3e0a5427488f31a1d26ce36d8807100a2dc45b789158f561ea49384891963a2c7c3548b049113202440287d71669204e36d88551a1e204c44888d71c2626cc0f482cf069208ec444893f122a4c2c70b49b3912223ca0d6c809100a06b24c2c80b10122db45b586a916b9235e13d88f290272154687866d0cb60fa41eb829511ae1a6c27488f2835b204c0d687550ea62d3a0d6c8051012204c0d6875716f523ce0128189017d235e35280291c2e384c1f483d7052a1b6c33e86771016201c44f893f1112235c4c288f311ed26162de8981099e12524c1d26d03b9260605f815f128925ee3548b2892ef386470087491b99256662887ab18a5251633f8944929b48fc0ee494b923619d24a3c9130ce92516166892f804a062400380fd02c124b62b4842c9253319c59786af181d240e33f866d0cd211e492e848091ff1ee43d8805891ef06240b448f38692489a478c0130395217e42f8db091b722b461987ab1861217e6f686db0cfa19dc40588070dfa1bfc253824d046e222c48088db10bd23be004924491a3129c24948559b6219f433b880b100e37b436d86fd0dfe129c126885f11b624044458854918319fc33b8015083922b6403880517a22f543d48bd2914b1b6c953489f8e3e4772448c66d0cb61a8c2744883889a0ffa433c20b0395217e36d849310af34d42e58e1690ab08e4427cd35069e385a425c9df140a027c4d948478cea47ac214406ba5aa27ea034c06b000201a2420c2bb01cd206e31b87f890272d445c18b7688ff0c4416783b1024511f623e866708fd1e56288860d0ce11e0e401870c8e1f146407342a385461c2a327c7430c2a1fa2326c807067e1cec3ce462387da0b6c13c45fd870a1f6a2e7c00f0d124ce22cec68f083915ce34784208a0b16a431d850b0ce1107e1fc84fd09650f2e01280b682e7060c2e7862310cd044e00b92e082070674038860702e503160cc87ff0bf9020e1fa855b0a71016602c8083003a201c402881a8107201c402880918da0fac33683e9018a03ac50c819d010628f419885a5083e2524425812e810719b433485050106120c3538059004a201440383e907d603140758a19101231b44c280450ff620845cc8007065603e4626859d0e5a1e544a389490205020e02c8025100a201c33683e907d603140758a19010614149ad880918da2614022880b07ca305c3548573147a20845cc8007002e03e41e58c4d0e5a382c01286d104461a6c1478443022602da2b9c807100a202463685a10cda0fa41f580c501d628640ce8331083e00d4516441f900a201c33683e907d603140758a190a0a4d2435380450ff6040e4969324818b201c40289850022107a041c059004a1934062800b00b2031400e8082818b14144038805101231b4022880b0cda19a41f483df0206308c06282790ae61a4424186fd182e1b7c3548de91b8a12b466f45738d4e20144038103184619b41f483eb01d628640ce850500b2025c022880b0ff61a1499286fd12661b7c4868841107a37242568dec820719b41f483eb01d6141402c8807100a261440586690cc60f7c1eb84cd0dbe15cc01484e301760a54351844109061a145c581028ae7011440288070cda) (ReplayFast.packedGroup 6 0x384a3eac1ad2446078e0f183190d4911160ff81da83c7014c404880503c61a920d6c1ad00a6161c016867d0496013c04b867f07d60da4973844500a619fc21c843b0ea32aa429b41ad835a362a17dc5e5094906b6029867d15e2013c3a882470496025c33f86771016202440383eb0cda198c32d83df06d24b9c59486a70da213c422381ad058e1d1c58d85f10942186c17d8729823214cc08442fb80a619fc33489b70a6d0ab63c28b4c835b06b42b4865b0cda013c04b84f100a619f4578867f0cee2024403880518e6376c70b842b118e23344a8890111aa21f459881dd03b2129417d82f90a661d14708878509a60ab43aa80590e522dd2156c80b1012201c5be8b81055a1f523c2c809100a2dc43aa8b6c8ea3362c1f5804f012e19f4125836925ce014c57e880910161d4436884470d36196c33684f10d4e091c33f8677100e0f7c6398ddb1c2e2c642b4842b118e254446a8b3109421294580861b0a661d147088785058e0464084478584fa0a0c4058809100e27bc3c28b21013a027c26989bf13761f563ea92929643201c4028b21175a1ca45d44b2183a61d545904b319c2e29ec6f688570dae125258cc3eb009e025c973805315fa196c33684f10cfe19f433486630a7614dc2f884a1136f4b7c00f8aa88ea3362c1f5804f012e19f4125836925ce014c59482470cfe38243a8802d0b0e11160928007087e14dc02b840d08891d4602780970cfe2024218843b0ea21f5c0038753136e2c640ff81fd195600346b04b2f80a619f4595c807100a178c3e54b298e9e1a924a0c92712812c763dd8955924e2552554c00701f204924f7cb1903a62aa404c89ee96332a2404c89cc936f0fac33683e900fa039a029c9b700a61a8c34d8a6a95d7202c4048aeb16da1aac5b54b0b901220145b8875316d926de02780530d4626dc58f809707ae0fa414d869b0cfe19b43348e09130210dc003801912892bb62f492529587260470449b780a61a8c5764813844a08ac00685c28ea31a6c218843901ee3822029c7510d4225ec02787510cb6025c33486a10b220fa41eb8053053226dc0f381e5102526de33e867f0cb619b4027809709e22b0c53d84a10d3a382433480f7090226dc9b44ac38d421a744058809100a309c6168c291c2638243aa86ab1756079458c4abb95860264505497b92f6384a4dbc66d0cd2102423c48eb813a027c4db40538ea219f40298afd0cb61d44350866d009e025c278866306d217bc9508a7b0cb6198c2f786690b22202440288eb15762b7c6178c330ea6384a475c8eb1c2d260640489809123202c404889095b72c746da4abb9bc62aec70e4a819bb238342b78df48ee720245854751809e1d4434c8adb163e2a043b982cf0692362c577836d0cfe36c47048e170db247b40ec8a0583fe07f46558a051ac12c6e32d866d009e025c278867f0cfa201c40284a514f62dc45b78b6916921ea470d4aef87be0f5c929837095b7013c04b83d707d21d4414d865b0cda13c434c867d0cc62bf412583690bde4a8453d8a810ee629ac56d8aee95032a043a84a7b94f6376a577c65b0cc617bc405880916d62db45b48aeb15be1aac7074adb8cb6198c2f78d8b0cb619b404b84f11bb638248f08ded15b6135c0e98b1a946b47649424981930228d457786a915d11d463a88e129617280c53fcb2d0d522c2a475c807100a198c32d8c2d185629fc3d585ef06d22f3a3a8c6690cb61644027809707d20f5c5768293163e25ec0d682f70cb619b4027809709e219fc33e86771012201c4028b6716f62de45bb87511b16376c6fe81dd09ae21f46f68901094a23ac2de85310a7a1ca4593c7451c212c7e6c582811b612c766d3856f1b3d29ae33f83e907ca0894502822a81ef202407b8a6a962719f433b880b100e0fa41ef827909821bf2584c2e705992bf633e8b1695f70b9c1654aed87d2013c04b83d705362bb257cc16702d2046c57bc0fd000d2aee2b78e0492f7376c2b78dfc81ef202407b888d12f5280655d8b6101322802576c67d04962b761b4924a94f7135c6f64a6b81ee30143558b08946f06cc434c675262e21a2029c24b03d20b3a027cd0f00a6013c147802714d5014e027867d100e20149788052928b002c24141d785a21d1a029c04f146e2b744a2869b0cfe19f4331865b1a1e362c7048029000e29ec2f884e300a6128413d84a715da0bdc2c38537087e104c2238dc9088a0ffc00688bb1ac225440fe81d695db28dc6878029059619fc2c3812901f614da4a2c67d0cc6196c1f483d70bde0da4125894505352b7651b867f23b62b7256fcadf264634b256fc5c90b8a349256ec04f1a1e492c1b488f695b7202c4048bb7176a1aac57b4abd8d5a303251bc04f1a1e28dc55e8acf86d2061a55ecd0f249628dc2c48a81901220149104a7f900e20146158c2d0f52309253ec807100a302460087a9180d254e403880512a623fc5f087a917bd29ee1b48944946f1a9433f83e907ca00940038019002e002c51b4a73929e21a40d74a719c0a03b46a14a67a39e22ea51ec3690be128e698c8402946f088c91b4a2f83ea1b42516cd311bd2256636b85cb0929254e403880512b22f6a3dec7bd23be254a50bc0fb024d280e40588091816317c3578b2a9303202c4048a2e9207009451641e38b121de2027cdb1009e078c35088050cfa))) (q (ReplayFast.packedGroup 6 0x1e8c27c867b0cf2198c2f792a10946133c0298a4912f606e235cc2d907fd06e62168a7d119e49bc33c81d107d20f9444680f703b2089413d81b9048d039e0738dda8c371ab457f40e789f219ec33c81d107d20f5c073861b059a1ae4125892f05351ae6336865b09d21e8c27c867b03a2198c2f886b90a7229ec70480c50ee5186e3d184f90cf6198c32d85eb0c36492a3c2c6d71bd9039e336865b09d21e8c27c867b03a2198c1b485f1249614e429d80c50ad2039c53d8e090ee7198c32d85f1101237b442b8d0f177a1dcc50186ab1579039e0e8842d118e23344a8890111aa21f451686af03ea039c395c1db0e530bdc16546b9915a23fc35c44f989f21c360268809100a4c1a35cc807100a236a27cc6e109f20fd42d0461b86d20b3c57c82cc89f31b840e8866d0cd216841f7847907e6198c32d83e907ae2c5c2f5861b06d205a427c824a8c37376c331865b07e617ac33684e90cd216445388adf12ea25f4212897e8b43013434144d3849603c414d440b81860292203c40908f50cae22682ad8a86100213ec8a91071079e95181dc83c7240441b41bf801649120dec66d0cd24914240841a835b07f499b40e787d20f940de8224818b19b4334840b08f10216026880b1012021203fc22b037e4912029c66d0cd2101c23c404d835a19fc1f483e5009a1a740f381e5000e0b2c0dd800b0459013e6cf8dab089a366a026c1ad0cfe0fa41f2804d0d36204a026c053009e025c33f867d0cda196c27880c5009a29ec6c58b2f05f62bbc43b404d809e031458f865b0cda025c27883d707d20a6c02981ad0cfe19f41f2804d05f6039c3c286a700fe2612073c67d100e20141b687cc809b201c33e867710161bfc1ef80c507ae013c58f80e706e20b3432d866d012e13c40d6804d0d4e1e140da8b1281cf014c33e8807100a1f343e58af1165e2152062c65b0cda013c04b84f107ae0fa414d867f0cfa0fac1ef8afd048e092c1b492e701ce078c53d84a11602186c062922314d606b2062c809009e025c1eb83e9053609f46c581ad03ea076443f88a9123619f433f865b0cda13c453d84a500a619dc40388050e9e1a9435386b9018a026c4f489e70ea6385c4f187a70a664a2459340c5901209f44058807100a1fec4d48aa115362a7c54a8a410a0e0abc31685a1018a1c34999890884fb2a7404d89e483c7039c02780970cfa0f5c1f4829b048e196c33684f103c6488c026c04f012e0f5c1f4829b035a19fc33b83e5044a08ac90f81b5036e2d240038e0b009a26120f1c0e715fa013c04b83d707d20a6c3a782ad0d4e1a92073c3eb009e025c33e83d707d20a6c125836925ce091c32d866d09e206b433f867710162024403880507ca0f7c0738a7b1b16027404f84a1050609f46398ddb1602186c26989bf132e26ec4e089bd070a078c9118225243e06d4708872b1355078e3a787550d4a26b435382c725260cac4d540e787d6013c04b867d07ae0fa414d824b06d24b9c123865b0cda13c40d6867f101620241f281e31c261a64112822b04c206dc073800710be01347048729013227ec3548a0c8e532b1c3548ab483c70fac02780970cfa0f5c1f4829b04960da4973824715fa196c33684f100a619fc40488050cc60f7c0f185f109422c0430d884f058e217c44887530e522aea448cacb0132284242fcac90132283a427c04f012e0f5c1f4829b0cfa091c33f824b06d20fac97381ad07ca0b2c976801f248a015602a812283c719f4027809707ae0fa414d824700a606b433f83e50a7614e40f18121000e06dc21bc00b0445078e1f5804f012e19f41eb83e90536092c1b492e7048e06b433f83e505964bb400f924501f2048a0d6c1e30d46196c336804f012e13c434e8891035a2cbc53d86af1c1106b60f1889107d206b41eb804f012e0a6434e8ac303c61a7470481e300a62244351865b0cda013c04b84f10d4206b433f867d07d60f7c1eb87d70d5e29ec04f8db105f6213c70992e706e2286457f86ad1559078e0f184370d36382221bc1e3035a014c02780970cfe19f440388050cda196c278843705f61e142f387ca8f0b196c336804f012e13c41f483d705262c7c53d8e090d320ab46f88e1d136636d2156c65b0cda013c04b84f110122db43fd82ad0f0a2c2c42f8b67058e04645a480ab145110de0d683d707be10dc597837110ef0b3c17b804f163e362c0ee887712a2221c70b8db107be0f5c1b8884f163e0fa41eb80970526201c4028b5916b61e9c11d8db090bf201c4028b7116de2d5458587ab1b2e260c6f14437809e06b458f80530cfa201c4028a7b086e1f343e58af110ab0d242de8d7124e635fa21bc04f035a2c7c42f440d85ee21520f1c6a707d20f5c0d6804f012e0a4c029867f0cda19a40f18b1f0819078e35381e2881b260421b8435000e14dc2068944936f20244038c130f5230320f5c36f0f9906b60d6869d1c1206b402988910d46196c336804f012e13c433f867d07d61abc53d82fb25ce26dc0f481eb13e126de1f5804f012e19f433f8053035a1a8c32d866d09e21abc53d82fb25ce1284405824713022c0404e809f137626c435689a491231a8c34e867f0cda19a423c8481004249820d6c04f012e0f5c1f4829b03591f563c087608d5f202c44887d50d5e1aac5f947d59016202461a86ad17e906b60d687d50d3e) (q (ReplayFast.packedGroup 6 0x2c060768fdc95ff479c2154afd8fd61d8a108c21103dd2be63ce86d095df078c445495ba3ba256c17d4adf805607ba56ec0ed20492b6e40a823695970cc441b4ac988be1102563c69b08c61102561c1fb035d2af6007887695431a6c5504abb869247ea514d1dd23c628a411d4ab58b7a1252453c4470a7a21da1a8c351030621944534aad85020772555c01908392a862318442953f30842154a9d8b561e7254dc3ef0d121a0a54ac13514e3002c0334a6b83fe48f2524d1dd0502478c11b4a4183f648f251dc44d085528b61a49284945310344a64a198806149c2494937850208da3f8c9370fe12846228842a941f116472a4a0d8f021cd2502c4d724121242501c447085527c60c483ca93df0d5c16649278d2e249a4f2c51501d127062dc810a85e30bc40e749bf869208e24dec0c300f126ee168874a9367113c21549ad85d624ba498c931088126ae10081ae9303062447980b9051603aa4add1e32466256a4bfc1f303e209ec0fa823712fb49340d74975a40612424b3c3152619256e0d7823703ea09ec0f740cd87de03324a9c78112a3251c49e8760929f03b47fc494985ee2bea49fc0ed1fe124de485896a926b0bdc9864931899e1242497c36d0599249e00d81ce923f124422384a7083924760ba816692370fc45c349198472243e1a4890e922747748f18239146e0d24488c2d10599243e16682d10365243626b842c921305d4008810c92031c2c999865282e7065c0b94623871e188a2fcc1990bf10f1e1f783c682b701340ad40498092016247dc04d24c9013e029804e9003014c56d42a390060a8a055c8010155107e300841e8bfb1ffc2fe47fd86764ac2363c8090d8d05c60cc817082df06640b747ef8ffa1fba3f8c7fd0fe11fb63fe87ec81ab067406a40d1833a0342097c19b025d1f663ff87d88fb71ffc3ed470b90061c2a454c90d11f521964868864905322a44144831920220c2413c901104d238649888e091f3252447c48a192922282422c95b1089237e4ad88de81df259c0774907924e24da417c93f105d24164a8891e904b254441248db929e24d2466c94f123919d648c86748ca7242432948b3920e194a458c9050ca50f3645983cc908722c41e640ef908603ba422c84501dd231e1f792388307065c0c140d3833a034a40dc8051035193e403864e90830694420470f834a1c3a197c015065d032e00d80ca8b3b0fbc2ce457387de15ca41ec19d107922e64019324916f004c98848b587de2ec2457c02d25e922b6026935891570fbc96c48958b5e4b7a446c33b25d9220628892da90ff004c945487787de4afa42bc017255503ae0d280ea81cb069407240e9834a03a220ec3ef083905fe0d0817e89430fcc250471790161c5a20dc3ef083510861f784208a6f0fd429b453587ea14d242ac6db092510661f7841888870fc4221443f87e210fa220c3f1088114e61fa8538893b0fcc24e44a587e6129224fc3f3093d128e1f984a2909f1b7c5ec47a190121e823fcc8050ff11e7e404879e8f3b20243ce479b90121e6a0c9c19f03251fde40287f68feb20143fa47e9900e1fa22e7c3ef0b9d20fe0298d9e9073007c9ab420384060f344578949110120de1e68653121e22d2409c8ab07991fee1e688b711691dce0c480b88ae300a4975453b81ae0242279c1fd03b513b636b856f0b8a482a14ec4f30cb213b214bc29707a60a7220bc53d080102165c5804d1016202436593311765014e3708053009a02141fa92b2880f259c44a41b9803a4db2042cb65010903c621480c5a3d221aa042c70d010a1b9c20b40858e1a06e404283d707d20a6c32d866d09e2198c20b83f3094a03141254085882e0fcc334865b0b22014c026880b1012198c04283f306d203c2042c5ef094600940428007112e19b43348aab080d13e66f8856f1bc9105e331865b0bd619a42c88e1712f62b744a943eb90d206ba17dc9110ce907161b4824a80a71c3402941bd87ea14ea029c05316ca385a099c02b026501fe4048805008a30e43548bf680ab1b84134824880a7014c6c5807f07ea19b432d84170dce01541b482fb04960a3c2784055809a0fd4373868300a6362c1f5865b07d20f941eb802b062a001c0de81f1059607140c980550459134e18a81bc882f01fc0298d8b0f461edc1fa86630cb60da42f88539005628ea207d207092901fe370807e837b0a3c01381f2837319a432d8591009a0fac015831503e604ac14792e701cf0da4167407f8cd2196c2c88e091c2625ec07387811c221a34026807f07e61a0a073c7a31012201c40286630cb6316462d87ab0f522f7462780c586d217ba03fcdfd0f460134331865b0bd637b42e2897f0d05014e02984f90cf22c5c70b40539bb62024402804d260e382427c81b901ce01fc2b4853300a6384c38f80c50cea244c4a888c7085611343478dc8818b19e441f868f1ac237242268b0280a719ec336866908f2014c20781bc80ff074427c807f037219ec29b80c501ee1f5c33d88091c261d4c20b8425140a2c3a20bc53d0cf619b432d86af09e2009400384171b921134208c571085101fe33d83e907ca01fc11240e781ce13e433d86792542128c29c853b099e129c29e84110ad210b4462894f1172100c6e441b989f219ec33c81d10cd2196c1f483d70b2206e41b484d2837319a432d859101ce) (ReplayFast.packedGroup 6 0x2f4a446c6db14611dd65a981ae8c0b251c48286b480b3013430280590d0a29ec60e8b7d14e60fa4404880b009a016434286cb07ca1b243028a7b183a11d41118ddb1b1623ec6878ded00a636c436d81f5088e19b432d84e90dba223445b81cf11322e1c8fe8ddb09f615a43ba853712f52e1e1ef83d711e60dc2446cd8b00a636c40fa824d111a0b341a48239110e0b2c8e78b8694f7181402c86851bb629cc6c588fb1a1e2024405804d0d961b24336865b09d248ac60c488d9ada48ac44648fb80a629ec47d4a738c0a2024405804d00b21a1436586c90cda196c2748a7314f6343c0138c27179a02ea613c60514e629ec68780590d0a2bac0424a7380b22e2c6b08685010a18146f688091016013436581f500a60fa41ef8a7304f200ac4634a7380a636c436d880b100e1c0c25384c90922338c469825314e530966db8db30e36211a611c6dd153523ee58f88fa983b2024405804d0d0a1b2c36480530cda19a423d821d00bd306640588070cda19a41f483e508f6088c26482750e052bae01388c693f7093411b4985858e073a357c4a70e05016635780250002382402c866d0cb6181427480531a1e29ec4fd8021163e261460c8aea93f7343c7048ddb0cda19a41f48481195603a42ce8451099227ec0618ce28d5f382402c83ef0cda196c30284e90cd20fa41f28c1d1a1e29ec003800f0036120411686ae983b0164347866d0cb618142748669183a48ac00a84c90902107260ec66d0cb6181427480bb07de0fa493080ea9837082c5fb4c118d1e0fbc02692548f67202c40386dd0dfa1bfc253824d0f6608da604cde91ba611346df47b3900e2014445921310aa16f43e547ad8d221bf2315cde31b9e113470740598c0a014c6d88dc91bda376c704844d0c56358460483ff0db6201c40288bd10e6496c33a88550b7a016470b86dd0f9501663d687b300b130264058807094e12b4381827519c518ae6e48ddb089a014c6d886051bda1b6c4048807181230447088c0f182e21c4439862b0801305e404880703ae06c2607c04d181d30460268c1110e619d438e871b1bfa385c1fa92549823202c40383ff0802129c29e85430e0637f41268c1698131b6c40588070cf21a347088c09094e1c0c1268c11080214f42a18dfd182f14dc2b48aff10e219d439381b29823201c40288bd10e6478c33a82390e360d243e68e1698131b6c403880507fe22f4439925b0cea215438d85bd0f96385a02fc80b100e19b433183e907be017a302c053009a202c40383e907be213c5f9860518061a4460382790e06129c7048d611812303e0fe820103ea362c5fb8caa981b0fa41f283df07ae3574960844d1aa5302e1f483e507be0f5c66f8cd1089a4b72604c0531b6237246ed8e091ac2338c129844d1411301e36f84c10941300e36f8c0187e616825fbc02103dd2fd602991dd0cea478c43982371b36013c1ff4bf3909e1b7c029804d10162024403866d0cd20fa41ef86850d921bfc37e86cb08f6130410e827897df094c1f546058c0a213e347884e8c0b18142678dc91bb6382435cc44d0d71237e16c84288d731ae4214483d8d221a0a41dccab1c1207fc6c546058cb619b427886df07e6014c40588070cd20fa41ef84a70e061bf4348868f04f211e4302883b17e620f4013801d17dd20f602681ef1ac220f446f4bf3809a035c05681ef17df237c6428d4703fe357246fc8df194e07f464448df83f608046c3460580a6202c40384a70e060fa41ef83f3090a1b7c37e869104f220ec302807d2659181603686690cda11e404b860506f2007441ec00900c920ee1f492b88c0b202c4038b0d1622271c27f8605107a12c446f883a97db382c0d3920f04023634657802f17d7002c5f4c3f1000d2f9e36f84a097c30ce43cf4bdf82fe0e440854bdd8c2e2f6e1c5817e97b3182c2f84bd5803610725e9c02f03e52f4614b8299005e0acc0f84bcf8776064a5e1c5af0b4e10f2358c7810d612f0622386cc977b02fc05c8bbb856a03aa5dcc77f0ec12ede2b7842c976b0c540f64bb3a42612425b4c53d16d12ec62b48bad8a7a14da5d5c5e703792ea6267842c97431f241674b9d87ea001a5cdc38f05620fb25ccccdb19ae0fb25cbcd2d1a520fb25cac7810d692e4e2a187368e671e043994b9185c227ba5c7c0030d052e368ee867524b6479c48f4b8994c23cba5bdc69d16f52e1e17b81da970b093411c4b8389ae12425c0c44f1cb12dfe2b7842a96fb0fbc3414b7b841a07ba5bcc2e905952dde0b5807a96eb111c2b4844295b72b6c46e4b718d36110255ec47515792dbe2c388af0886142c22181bd08d22cda5b6c7cf0f9a0ee440d4b6b86721e725b4c5bd0a712d9e22381f51411247e26b891e902320444364b63862a25fa48fc91f08512aee1408abb25092d768ee867524b621cc24985bd16b92d862ac887696bf15a42154b5d8a722d5629e840282e718940b94b518b0e06f25a7c68908c610725a4c5e70a712d1e2c38442968b155429c4931888e24c25a1c42d164315a45904b41a652194a59bc5d30bb619c259ac01508392cc62a88538965f48cc5614b298ab214da593c5570a6d2c862de81bc9433477433a925b10e6286258dc5270805036606c808c9633111c22042158d3a085258bc6751627135c4444215842a0c2c0f84b0b906201ea581c36d1239))))) (q (q (q (ReplayFast.packedGroup 6 0x16413d82fb0cea252c9009213102a0c046df8def13f6202c40387030c92129c1fdc53d07f50c0636c805904f6202c40382370476093447f88d10e050706709871b00b209ec4048807100a1e046098c150f4e1eac4a588150476013e0298db08093202440388050cda19a442788990382014c5f984790b9a01243d188bf009e1b646d58db50f02304c3d38c14809317343d786690cda213c0e08bf308f2226439286df0cc6196c31580491c1e2cac2b3859115022df45fc40498dbe01245958e16809318ac2e680590382014c53d81d10cd219b44278bf308f22264392880b10122014331865b0ace16440248bf917fe2ff45fd86290f021e3435587ed160e25a40ef88a1173e0e9c18040498cb6173433481c10b22213c44c8bf30f5e18ac02c805314f619b423c88090a8638040248781180a1d6c18a8ba28c5707045f987af1c1211346ed45cd80b2070402985cd14f5013e02786d90c5529ee1f483d7052922fe44c871b109e07045f986df00b209ec4058807117e1a4437e86ff094e09345fa48bf91321c6c3d7884f03822fcc02c827b1016201c45f8703094e130453d82fb24020ffc6058c0d04a62fd253dc04f263522fe44c871b0f46213c0e08bf300a61c9402c83e907be09e460384cf117e20fc0278c24917f0934456c27b23ad211e22688468f5f213c0e0805311321b7c02c827b1016201c6cd88ad0e06093425187af117e373c38d91d68f5f014c6cd86d91b9e2cac2f487ae915b29ec4278d4f03822fcc0298d9b11321b7c02c827b094e1304666825317ae22b46e74bd780a6366c38d86d917e92dd6260827894f71b7c1f9804d1079070642781c11b911d763c0875c917f213c36f88ad915a2cac6e048ad909e1b7c40388050f9617a40768d1c8f5f34740768dc08383016436f8aed113201346138a7b0382110497584a12542111c2b484a70b7a0ffc45f88e9077e37f20e0c663109e19a444c872514f6159c6018691184e1b7c0e0868500b22bb41f98c2b049a1be411e85a1094616f402687af0cea2dd46fe47af809a37f42a18b7510e235840d98bd70f5e22b2615c3e907ae1b7c02c84e30536198c427866911321c9453d85671806309c342880b1012201c3818249092e056c2e683691bfa150c7048e131c2e34d43c085c9188129ee601868500b22bb44278a7a985317945a841c18e32070253dc3f3009a29ea613c89900b21b7c576804d07d20f5c14c84e308824bac25084a5088e15a425385bd07fe22fc47483bf115e37f2456ce0f135622b40034c1da3ce10a2607c1f5180309340d74b73804e497a576c3e907ae00a4017829a9133226470848ad801632da44cc6df0d1a30023c2c4a707fd168602c880b100e2014381823d0f99056e40388050f9501662d080590d1a384202cc05902b622b470941c1900e201438e871b10761f2c2f18aed1c0217346c1415b8382213c6e4871911321684342815b0382213c36f80591016201c6d88e090f0a1e045b9894b24b206bc12682530e0613046714b738e4a01344048807100a19a433186d91c2e1f2c2f185bd15da37f42b38d8b0a8600bc5b98b75046621c40d74899809a01641f881c10dbe22622d0c1c10dbe01641f885a08fab1c643ea4b8787e22e1a5bad24310e6150c1df8b7508010efe38e85430a61056e0e086df00b20fc40268683048e1be425185bd049a1a14125815b1092213c6e48d611c1238443c281af10d621c4482887324860efc6fe871d0a861004298844708b215a46558beb8046110a1dfc3f1077e384c3c086b508b232ac5c3c02326d9070602c83f1009a202c403866d0cc6196c0e086e110921a0c342868f163e1334381824d19c637b46e48d611c1212b43c281af10e221cc1ff844708b232ac011800b170d2c7e3708269048d25f641d8e1a91f700a45f5483b8e321c7470e83bf1c090bf641d8e1d077e381438e82fc90771c6417ed3091c3507060e0883b00b20fc40268807100a37b46d88e171b921b743e687cb069216f417e8899907a358217ec6db0f0a0bf412683c392fa08e217ec80b100e1c0c1e184a71c22486424941c180b20fc4336865b05fa13bc0148a6103811e1602c81f5181e23ea0e0c0590cda196c17e84ef0052133c41d8dc91b6237b41f8880b100e198c67184cd00be12b4381824d114a0d240e0800685fb226441d8785163e343c02c804d005211041f882fd02da001a3c2cdb11bda1e1402c88ad1c261c7c60e880b100e19d44a59213102a2154357c6af046d3076709871f11fe47920e0c1c105991abe12686ae82db202c403866d0cd2198c266805f02da1c0a17ec3f107d20f9400392ff0026002417e4c198a7a2f3698c8400907701640ac883b1c1128b65ba86b4907720240268805179a1ddc02c8bd307e21a3c34186dd0daa37b46d88e171c26362c38f91f71c221e044a58947170a205448284cf1076110401482cf145a343a41dc159088e119441d86b4979b016445682f700b20fc4347804d0d061b7436a81591bda36c47048e171c261c7c8fb8e110f022e1448b84cf12821d842b492f2970b19d4909894b102a202c4038a31092a129c47f8b850e051d7e3af8941122d2e1e22091f109dd2df66fa85431c1529ee0038b470cda19a44a2416d836e00340b6848294e702dc277497b88b22e5247dc16d1c11226602c804d062a) (ReplayFast.packedGroup 6 0x1a3c1bc87ad0012307a027c05904f6013c41f86db00fe1ecc6f1407f809e20fc315871f0e1a377a027c3eb00b20fa41eb80530532009c0ac8085088e01340278e09084a11342288db11b9232ac36d87ed0992003c671807f0dba1bac70b88671ac2094c4ad870d091901fe02c83e907ae014c14c8027010a111c405880707be1bfc13c820b07f6019c08c80f6809f016413d880b100e013c03f86ff0dfa093425381c080ff0fac02c83e907ae014c14c802702b2021422383df0d0201fc37587ed06f247cc93a407f8dba013c36d83eb0c920564042804900b209ec40588070cda198c38184a70382124446e881504761b4c266807f04a6358400d81cb041612bc70446d380b20fa41eb80530532056404284c923e60de203fc159010a111c66f8ced00fe1ed42e64649809219b432d84e887d7014c3c6416d8036001a0acc085088e01344058809112d021602c880b100e0fa41ef83d7010a1a3c4a2815900a605b437f86fd099209e45c5829482db2024026880b010a1a3c4a286cb00b20fa40ac805307ae0a540ef80490cda196c27482990dba1b2423a802700a619b41ef83d7118e26041b882ce810b05b40428e08860301246f486db00b209ec1268275046e337c44584ad176502164db805907d20f5c3428301010a0a52180c3eb094e26dc3c68b8b0d0a202c02688090d9607d4024880706021b5437f824d0c921b4c50486db1aad19266df86db1b350c061f584a71012202c02686850d9601644db878d03be2e2c97b8049100e20141808dbf1b36353c4bf824d0dfe1b743bb8dcf14f6192431543019012202c02686850d9601643c681df171607d40248807100a206412686ff0dba1ddc51e83ff117a230c43991e324b6496460b883b15020c046d9871b0ce92a066f88def14fb1c6433a483b9c3620ec33a4a3d80920fa41f283df07ae352c6ab8d691aca1c7c315481980b209ec3699279046d1b4e5048d4a87d72024405804d0d0a1b2c02c89b70f1a077c5c592f703ea201c40287030dfa093436a86dd0eee1b4c51e88191b6a0fac6a54819809220646f88d5707d71c641f5481980b209ec1f483e507be0f5c11b8885246606bc6b488191ac929ee0248dbf1b3637346e788198e3218aa369c9b700b21a14403880925ee0fc440c86d2947b01346d9897f1ac526de024880b100e19b433186e1128a1a144db86fe830b1b84024880b100e19b4331868d030a26de37e897784d213324a2c16d1c110786424805300920164026866d0cb60fa41f28225045a0a3c0f08465128905b6386816c92d3133c4c1494589de110245fc5431799070636d81c08f2707f40d78785a4fe0762357d26f1249173602c827b1016201c36d894b14622054357416d82da385c3c285cd100a201c36e87cd0692016413d8b651b621b6c8f247859c26201440386dd0f961f3402486630cb61e1438c87931c2117360b68049009a37c46f986dd0b9a1c8438c8de51bde0fd444cc68d0d05173602485cd1b7e05b46f986dd1be2016413d804d1016201c40288991bca0fd457887cd107a35fc1a48d570d061a346f78781117e21cc1ff8401094e14f438185a10a6e09346d28569046a221c442893d24661d840d988ff85ee234616882ca917f1e041fa804912461ad4100936b193d226602486dd100e2014331865b0a3a1f343e5878586da17b20adc6dd009219b4331865b0b42056c26685ed06de01522e6c16d009230446f9416d8f0a17340b6484fa50e01622e6c3f7091a17320e0cadb092105b63c281c1045e19a433686a708f201640b692f717d11e3653d805882db19a4336847900924bfc0b6478583821a9c02c866d0cd236c40298785128a1a3c20492ee8f0b0fc457680068e93008c8ea448d8e3619221fdc04d07d20f5c14c8295004e07c20e0c1c10dc21e320e0c48d07f61c6c02480591016202440388050e9207046df8df11b4a1e046098c150f561e9c5e28675047a21cc3c28702838312346e4848d03820fc402c884f25ee29843d6484f8dae0fec38d87a30092202440388050cc6196c4278781182630543d589b7147a2f12427c80b100e19d443983ff094e12b4381826919d11d263a483fa9003202c4038691261d1eb6024880b100e19b433184cd0f5a017a3c6c1c100b24bdc24683f10092298492f805e891b01241fd868f03821e34026805925ee110c22084cf091a1b6438d8b851bd91fb6347880b100e0fa41ef870317aa167400a8278891b1c6c3d18809100e2014331865b1b4a36d436b878123ba304c60a925b136e1ea424685eb0a66129c20c478d8d1e0fc402684f98dc21a0a1fdc1c10d4e01249ad8def1c321b5c38f862b0f1a36cc4a591dd05f6496492d920107f613e46e5868f11a24bba27cc80b100e0ffc2538bed18021c0a1fdc6e1009237bc02c880b100e16f427c85c5047a37fc38186ff094e1a3c29c83fb1b9513e647f8807100a13e23d7c6e110791e366b188491b6513e65e487a9178d07060298db1038213e43a4c71b0b9b01243158dec89f30fdc02487a30cd2198c32d85cd0c9218ac6f787490bd6164427c8a7c8c931c7c39189768c571b6433a894b2426205418044f989f2374a2e6c0530f4619a4331865b1b661d242f58591100229f20e0c04900a60704709871f0b9a36946cd8db30dae1a34404880718321d122e6c6d90092)) (q (ReplayFast.packedGroup 6 0x12b41ff4c0b84c61a443824c018c7e2f3a02cc01304c201646008c0b039d304e1c383ec981b09ec1234c098002092412381cb039e30241c38c0c98170e1c6054c118dce2cbc1238c0d875e302e15983ec9813073c19d81ca980b003410d81cc980711641ff4c0184c2004c02c833b039d2ffe31f819294af00bc52b4bfd818600fa5fdc5170e2d2fe61c98a5497eb00341058bf497ef184c3384bf583960e3c0e64bf38b1e04a25f6c20d0d3a072c00081f097d300bc9754be5870e073a5ebc05104162f4e33b81f0979714242774bc98eee1df45e3c5ab0f412f1632087f69767113c1ff4ba78d462f4a5d1ca6d0d692e8631a863b03792e7e2f181bc9737092c1c482469717085c5fb4b858b521e525bec60d09992dbe1349300897312e4230867096cb1b9c351802f049607bc1238b47875a2cde19a8b2a966b092c5958246965f1b9c1244b2b85720e241f64b07841a1a743674af183de07b433e8aef875a092a576c42f09d52ace0d281a30042003455943e9833e068c1f44adb833e06841b481609567082c0304a91802e06840d192a8951f0dac2f74a8d894e100a540cb2f10e928ce00c8106944306840d18106932706940cf81a31466264c04d8a208c331bfc38083930c321fa253dc50d056e1c5a53cc44d0d6610a4536d1e71245295e351844094ab19f433b8705147b1bfc4fdc5130e2d27462d389b78c7619c24c0c31917421de24bec00123d220948e7842b0082076c2b4895b825a0bdc09449458bc6128a494d1cf23d210ac3ab81da8fb716ac3cf46c78b1214da328c3430d8d05c63048651252a223c3ed8171069e095248ac4bb17cd23c6478807100ea2742478ca5500e6267a45bc1ff0d6a1abc0ed45b78b5216dc09446bf8d7e2e9a456c17b11470044082489f8b721e8244bc68b0391219e33f867b0d95214e2f18538909f132459a4849848e0ebc124483f8c1a184c29c483b812a023c15d80e890331b749594045808a2e6a405c04516dd20260228b368f2b01143ca4505808a1412311c0450c45201e02292cc8ffb01143fe4805808a4b8a338c0450ce10fb602283ec90031c5c15b87ed84ba091a3ebc02124bd1ed625387b3899e12823d6c865114516862d08ad68f531b9c34147a5902206ca3c6c40310e624e2386d33508011b4e26784288d5b0fcc5d246a989c61292336ca6d1582051c5e543fb87f6295a0a7ca3f1522053c54641c1813602640e0466981ae018a025c04b10b1198e2e2922e8cb707fc0ec46498036072a315c0091739186e1a7823a82db0fbc0b645cd8e3e19d22d0cbe5028e29e229dd1e3113d12be2f88538891b1b5c2e5871b245d0fee0a48a8e87d71c6c90843e9862a048a1f2c0090a750f7e91981b087af12b45184383805e07c21bcc8cd05f50c06439840085fb05d404a41eb87f214c20f0c1fb09f506162f284a282b708ec57780a682b31ea455940f7897a1282042c55b0a6d01fe017844280b30984478405380420034105806680a30034433404f90a60e0c0c1404d805a1102024c8db05f5011640588070cda198c02c8049010a111c0ac804f1bd201fc37080f71be6011437e86ff04d208f426681e10fae014449487ab0c350116027804901ee37cc0ac8de9010a202440388050cd2198c347868d1b7e37bc0268de50ace150c02980450d5231243d48c4a808b202c40380450f523112029c04f00921a3c6df868d1bde01346f285430cc619a42b380f70cb617ac0ac8de9010a202c4048c410d5230fa026c07f00a6013404284470092013c0ac8de90d1e36fc22c8c9f00462d1a07bcb6500ff01240278807100a01fc6f986dd0f9a013c024807f1be61b740ac8085088e01640268807100a198c32d836d0f9617b41fa86830d1e302497b8b4680ff01fc024804f0e3e1c346f8407f8092013c6d286d900b209ec405880723ba478c03f89fb0e0501fe024804f1b4a1b648ee91e300b209ec336866307d20f5c03f815b069208dc07b84cd19aa1a3c1298d5700360b3c14a81df039503de0248159009e37a40428059099230246df83f125ee116407b415b8092013c4278da481ef475464f407f849a01240278da5115a016202fc68f09f1013e02f804f0cda01fc024865b09de0fc400c91f880bf19b4027807f0092196c277805900be1b8414780f70dae385c6c58af102b503de027805f10920614336807f0092196c2778059051e056407b8d61010a0fa41f2822500a2111c3eb84cf03d60c0417e91dd1a3a35e492d9253092a172c6e743018f4a2d944be41eb809e017c3708185010a111c424815907d20f94336807f0092196c2778059051e089407b87d700a207ac13d82fd129635e493781b683d7201c40287a503d625f217ec059009e017c336807f0092196c277828f02b203dc042884907d20f941128051088e1f5c37084cf1016201c8ee925b0922125425384ad0f521c0c2d0826919d906de0fe81d881ef0564704405f809e016457683f1000e012407b801100bd03de027807f099e056400688b705fa06dc36a80f706f236ac1808dc486f3013c03f84cf010a111c02c827b0fae014448a8d9b08b2323a028c4471012201c02886ad0d522cca07bc2fd0dba013c03f84cf01ee36da17ec8010f5903de17e85cc80ff02142238059009a2bb4220404f82b2021402c83e907ae014c02786790cf6) (q (ReplayFast.packedGroup 6 0x181c12a893310b6238c48580d10962136404b848509de2b1212ac1a5033e26e4283896f0cba0f9c1ea87830d562a1c3fb87f903be1dbc95b829481ab141c03782551126223c42d892b01aa1e0c01880330d4e312c54342ab833e25bc0d289b90cba068433783e707aa1bbc37686f11582024c38b87f70ff201c434c92b7198905660d2819f1a86293c0a389b90342200c3ff86c315ae1bbc3788ac1012601c46374103834a067c6a18a4f028e26e432e81a107aa0a9c157814f0d861ba437881030f9e1fda081c1a5033e350c527814713720abc36181a1054e053c3798ac10de2288c2d0837702b217f44b08549020505c60cf8d43149e051c1bb8a1d032a06841ee866502e2191c32585990b3e16942d18ad1159a29dc55c87650ca205543fd89630f461ee439c87e882e3067c6a18a4f028e28740d0817106460cc41948aa714ee2a8c3b381550556168451187b90bfa25844ab8965079a18a4568876b0d82193436143cd834a067c6a18a4f028e26e40ca890b0a0e1fbc361874f0d810aae1ee86650e7633cc3f44171834a067c6a18a4f028e26e41bb8a1d032a210c96b83cd266620ac0b882ab1a86293c0a3819f150e2ae433783e70e161b0c362871682e306940cf8d43149e051c4dc837703421404283866d0d861bbc37985a1029e01bc0b84a4f9a86067c0a28ab093ff0abc28392908d87067c0d08a75028e2b4a360cd430cd60f8c3cf8a1d034a068c36186c100d2293c6548033007227fa527c19f0342293c0a38a8694ef350c53b8be28b43350c0cf81a10b41354e131824494ef067c0d08a769a9f067c0d180010249352e37a86829a8f16240de4d43833e06840b28d329a7f0abc3854901855e141c4804acb8b4a2b2a69ac6df0982128a698c37d009d2b662ab85388a8b151420146c98d0e1e5c36447b198da31ca0acc1590f621eac56c415982b22ac24b6c27b034a067c267896c95ab0f342a4816e92db02f404e8cee815302a4097482b8152168c41546518cd6067c1968329150e2a8c3a0865092c719ac1f1819f12da258c3f7874f0f3a1c9439c8ad48ecb19741ea87650ff11f660cf81a107360e84553876702a90aae19682aa8c9b067c0a381a513720ddc33583e30c9a1e7c5b58a2315ae1a9c39287d912be4ccc45c47678cba0f543b387f895ab1f6456b482b806a04c2155c033055620aa47cc151148d0aa640982a905fd22ce45988f90ae92146428812e94ef29dc0a38ad49447051c3048ad6943b067c0d081a31446051c50e47b9833e06843dc87ab0b4134b61aa82cc9a530d4c1664d2584a606ba613ccfb184d347633f91f09a2b113454f4d118332067403b4d0f8c2205fa685c6e70941341e19f87410f4103ae15d80ea99ff12ec2514cfb8886142c97547a58ce61e92679c6dd0fa133b62518509094933a636e87df0f9d339e482886a99c7143438b4cdf88ca2faa66dc3691611335629e810c99a30da45974ccd8a862832664c5e5037932ee148828907d932de1668333059d147e32b865925d6147c21f4c098dc21a446044b37875a073c59b93529967118496849d18a1220fc0de89d10a7112261ff8489085132be2a7857b0a69032e1f780ca99570d8c18982ce994f00248f84ca3922a18d42514c9f8d322a6a64dc29101ae0fb409f8060992f0bdc0934c8f834a067c1f383d5017a02e401382949913048c093802d0b21321601280b898ff111c0fa86ce98eb31d46ea4c7b834a067c01484e3017131de223806298eb1794690478583f61e145614c7383f62822638c3e307ba0f9c1ea8b990bca32f2636cd21089e32023c8c19f03461e42635c7970e8d31a66ce844f1915319e42a86db2429013e027816e83ab00440ea4c65858e048a630c24d036510de40f812e83ab075400083e883ab0064664800107c606940cf83dd07ce0f540d18cc3086e01a463b8017197e07ec4e38a8518c2319463181d498cb06840d1887d10ea21cc9198401036214f4168810898c300040d2819f18c128ae0d281a315ea28ac01989ec98c70bdc09147c78f8e1fda630c27b013202dc65c443787c60f9c00b843698bf11642268c9898bb0cdc0f84c5b86760ccc0f84c5988b21e042008c430d692f960098275039d044e1738112843719f433b821b07da097c5f2824898af11b40118440908301840338519108131561658387059d314e00282bf056602ea628c3f507e2313e2d48590989b140430088b298970cd415981df0455311e62382cf18930ec40c98c458b063112623c3b7023e064c622c6390379230625e88c084e716bc2d3844284e309cc13683ec84d709ac13883ec8ee30ee431e87710ff1193e1c9864e988721cc4914c4189c6128260cc3f1085e30645ea8613019530fe3ef87cc987b1a743664c3b8b561e6a61cc823007d30de015831b03e530d62878c338c6a13c2618c69d03e130be00984c104ea0242616c20b001a0084345869d16f607340288c2b83e20ed4199804497a71a5c0e6405380420034029833d066e2f4c0e6405380c21c3c0294c278906110a609c50f01d506ee00081bb03dd225e143823d041a1a2c123824917da225c1468333182501661308058984b098c348870080b3091c124884900b1307e31b87c90fe92bbe37383b515dd3066282863b0196169c3384c178dce1284950844125d62e163198b84982b) (ReplayFast.packedGroup 6 0x2dee3458b7a94ef1a7410b8a769c1b423c36d906a819f1b840674d07800600145bd47ef89c600a43f74a6f87e629ba2b8c4e30ae12fd63ef92bc80b31b9402c4ab38db645aa4a2c44d128a479c4398d068e732fd4559820b00a2096439c4d3f8dc634fa578c2d115e1382e29e874c9c1311340fe84fa986308346184e058dc21b7c83147398e720fb2700c7091b9937fe226830112892dee34e8b7a8e8b1e5c3a2494590e221f44a24dfda30e1b648814df5a4de25126f9c5c922e137c636b90469bdf129c3824ded92461ad26f4c50f057e03a22ebc6df0bad2f060fa8bc09bcb34d426087c30e09378e1408fba9bbf1b6c88c43bd877a1fe26eec7df0e99215e12f885707d9376e0fa81da9bb31b8444c4dd5a2321b648da4dd38c1e1bf26e7ceeb0dae3bda2ebc4db09c219c425f85d70945319e256825318cd33fe1688cff0e95373625387009b97171c86c4dc997c21d2a6c5cd8b0e461c848994dc5a09a1c846cb4dc18ff21f2a6dfc87d03b536ee31e87f68fdf11043f792ea9b6f1f4c3dd4db582fe04224ddc77f13750bc637184a484bf097c1784c1b9566306a6d9c7970e951fbe63d84e30fde31026d8c5bd093d36ae13081ce915322a444e4da78b96124a615d1970e3e465260dcbf51836082c02881f1039a0ac41da8c5b07d92dee5bd820d039a30ac0e54da587661fe202cc05904c22d926cfc74d0e8a0cfc3ed4d9b888e10fa6cbd0370e3e40e26c6d0990e3e426a6c5d11d0e3e447a6c3c6770b1e1dea265c4c50995360e3468f4e9aff139c26f86709af321c4498c873242624c41ff494583fa25126b8c0d7011d35a685886872169103e26b840f1219101e4708652850b101c1424d658d221a348354d63a0ce1a1c83546d38da648aa6b0c6910d1e3f6a496c4cf1259080e15082029abb07f46924d578b52019a6a1cd4305f5354e1ca82488e1f018438780669a8748044414d3f8bd2129246fc44f11bd1ece25387b30851341e21487b5110533fe3bf86b4928b06bc4a281b699e7035c0464ca385a206c246fc8df1765216e100885a98df1a3c83a4c57889e10a2626c6851d812d9e0318b6700c130b62278410983f0ad41f64c19816e030401e44cb899619c2606c63517b1034606886b2981307f40fd8e4297db05d408347498cf61d225f4c67906be0b3c1da824a97cb0d4c1c7824897c7129425086330c1a17ba4f2c08d13ca02525ebc33f0f412e4e22c8b9297ab4c641bb4b9384021c325b2c1a1034a023259bc82710e12c1e25086350bdd2bc60fa81b095af0dac12448f983fa2c7c0d8827b11f12b4e18c930c95a3129c99b4acd837e391a565c3b500892b163e9873282fb0044265817d01292b06008817b04ca023255cc67715712ac63e18ab0957315dc139853695630e343f44aa79a2a3f12551cfb315331b6c7c74a878b9648ba4dbc4a519da26da53bc02103e129d6010821303e118ae010862a94cb068c0d08104949f0ad40744a438b121dea511cba109d509de13b826f07d91aee35d877a943b0c5c1654a0d90920a6c00482b5012127fe227840088d300b4234857d088527464778e449373182c30984a292df1b6c24a49658af6153c29b42d988020b645bf4963889e25ca4afc67b11dd25761b582cc92af07ec56181d9128b09346064933837e3922361c5e30d8624ae4e884a4921716c429b49018c1619c2395c94b24de1caa47cc86b239e06da471c011123522e60768f7688db008c2368442913f0da416648978b1e224e016844290bb479c439848890b706c439686b4909f299c200482b86d60152405c44d17991ffe0fe844d0e191fee22781fb0e191fbe5c284a48fb3178c69a47c9899e301a0cdc19b1595086e006821a833b06744ff47b9833a24023d4c69b1015014e10580528f23067462647838d2a2cda3b6c69718311dae12088968973117c25c47678e3a2e4a399c7190e651d9638c8a0c81a30abc068473b8976328a39cc28d15e11c2e5b28ba68cd3002433446f18dc2354a377c5071a7d1b2634c86c884531b7c67f422784520f8411346ed84c6302217ec01105f91b0e37189448d8300845eb46ab8d162fb2336c68b160d19461b4816889231b6c24845fd8c1217f2326c6e709450556348815482630ecc098464b8b62341a323c02d0f2118a63518be88c0f1a6c62b45f58d222f9203fc6a300fd17ce5598c2c8b470d1444f45a18d1e213a277c3b3183d1366373824a879b1a5c5ea4215805608521e0c3f30f510e8649486b486ef1164200434d87e21a8c341434b86a632ea155c6010961034628380d110ba34fa12ac5f50caa17ca0cac319059505c630787e882b30ac41494155802609d40e5414f8cfa19dc25a841d029b142c25041318f9218dc3fb41038cba0f543b687f881ab350c06a815701aa350c0a68d4301aa067c0d08153148503560d080d514ca350c0cf88f881ab350c0cf8a4f143a051c081815902e20f041a687d914ee169406a85a1144617f44ae881f0262350c5278147033e06944dc8a1d020605640b883c1069a035451185a10bfa25844158ab912be4ccc1ce8a9907362a9c0188033150e312c35386c511721b0a06acd43149e28740a3810302b205c43ec8a770b4a067c0d083a102aa0e7454c839b154e0d2c0d289b906ee19740ca866f05561b0c28380d5029e1bec37b8ac100e2)))) (q (q (ReplayFast.packedGroup 6 0x69433780b71dee0f0421382af07f9109e06a83f3248e0bac29c86ea87fb19ac4e383e30f3e0fdc3378483099e068433281a302121d1c29e8567037a15a421c8a0903aa141c1fe88bb117a47a44178427137a33f24e3c65d0cde1a6c27846eb87ee19ac0cf81a10cca068c2b38c65021118262a19336855f1a7c27841b58ede1fe2081c3e707ba022413c80170205066e38c8d4282b319ac1f1866f15f1040e08186650cde0fdc0448ef70999040e01581b50112199433783f7099a0f741f386eb0df21bec61e800104f20f8c0cf81a107aa068c11581cd03360abc0ac849701aa058c1b89257058e1f2c081812682b30fdc335866f090600941ea815900d633d468481ff18f901ae0d2819f00d5141e33583e30f4206940cf8c7d194a32c4656878114010abe0da8c3d055d066e1f380890df20f8c0da8c3d0456199433783f7099a1bec3798c5f0cd61e8424183d50a0e0f8c1f3822b07ee19ac337848307aa31ec50482950335141e0ac819b055f00b4504419d8d3e1a0a0cdc1a5033e06840d18b0d144a2a145268b11161e271c5748803055e0cc430483850a0e0ea40cd819d0c4a18bc53f8497160906d604486650cde0fdc26683dd07ce1bac37c86f3187a317c1f98279036a19ac1f1866f107a2be634d869908f62be262fc00107ce0f7413c81b505ea07320dac001036a299261ec0890cca19bc1fb84cd07ce0f7413c801f001a3bda5e3c3f323e12d9e14081d881132a440444a0998be32942278dd680d74b5403589dd013e26c2035c1a5033e01aa044c0891412129c26086f90de62f1a504c3f7049a129c3378665090a133413a8269011230f46af92a3267a19fc0028b67090a197433783e707aa13a4647829903de07d40d78a0910e221b4634921323c61b6c42a82390b7a0d2406a4c3d8cca19bc1fb8485099a02241348275094e121432e81a5033e19bc1f383d5052a30f405b80bd005213a261ec24d1abe30f46d786db1a1a32a46c48ac3249b493449b4c3d849a4a5a5e3c24d1aaa4a5c5e34b67834a068c5b34bc79aaa2f1c61e92a387e24ab261ecc9d07ee19ac337847b1ba2113c50481f5040230f46f35297834a068c00f8b66978f32746aa83e307ce088c6be8c73088e11642278de7178e3742949c55d0ac219c25f9c02d17e54a461d983708f831f043a342db85b60b2a945c6890d9d27062d889c0a513079416552878aca1a4c3a55283859e00ac1e983af08fe2ed409a92d2a4ff49d40f983bb07d949f62268972a4f312b49024bc78d361b323edc6a1062e49d2174c7db143a192c1748bc70a6d1f6e3cf87db121549d60f882b303e549c61c68370a4d71fe440d863d03792f5e2d685b30a6d16ae2d58bd6a4cb169c30a8670a4a70edc094524b87261fa2924c19324830094094501f803e048a6f9d241203e37cc8b35241a47245ec2e59020a473171c2e2902a88bb109422e52378d22072a91ac1930caa05fa916c2b300c148a633b867d0df9307e1da8c1ea44f1a5c0e54a79856a0a623c1c2e90f05226e09a81048d730b1c0de85390202047c0b245538aa614e227fc115000d0c960fe844d0d7229e4214841109fe23144679233119a49bc0d886b503b607641bd83250e5a0b5c565889a9a5314a44a34acba6660a8a372c3330dca2b2c94f4ce98fbe1b7467487cd0c6e182c2f64be58cf22f94694522386120b74165480585960b3419a8804a443209c4398041080204b490fc53d0215210600f800b026a2102844c1050216185c0bf4fdf8d361a0a5a3c2cb059a07345a381ce88ef07ec94140e381c6087c23b80688b9317247f58fe10b8a3f7a2e4d2c50b9617248445219a1463f942e5908ca42b1b9c1af828d04954376015812297a7006c5e94ff38b0606f26e5cdcb21ba3fd42e590d29b97372c2e485c51fe5372e6e58ffea3ab26e48ea4c0b8dc2302a908c6e7048d483e30685f0a4171a4437f520986321df250bc6c70b120c6450b8194a3ef47dc12a5203860a00ac8ffd1fd059506ee14381ba9aa7354c0b051fd860e0cf409151f78bde183468551ef82c20edc16751eb85c20b320ddc207037547861b991ea84b318740bf41bb84b2478433e8679037547ae1938812976b00ac5da424386d2090a8f0c259050e091a3c1c78305991ba629b80010d262e12355c6e90d55477e2da879aa3b7023c28780ad1075476638086fd072e475e30a87e8925719f449584a2a3ab169c4db51958c16169c3198670970b2e1496850d993821d2a85ac4ad09250ce619983390e8d42660ba8162970b10845c28538a0b318d43384bf7a5a210742d38bf69a0f0a0486d421d84f60712089c21d022502ce05981688d2b1a54345912283c3113c0f0421b8432086a39cc0210e711ee640187b8833b200c0ce4ccd8e3233323d4c02d0f51306e0108c1a8d871b8c361405387c2014a3aec7190eb931ae3458d0695af1a1c63540818db202023a2c6870e89097e00b825e8c371b6430d46e58dca2b5a39dc6df0e7519a600e866888d31a6c234446d8d3611b244bc69f112d0fa601583e880cb002406b801d00c9326e0048c9a9f8b0fcc9064f7782ea0582607cc0f07c93bde1f980069dd70fc49064e1d8fbe1f2a70dca6706ed386622c820117f9385e253849c9c2726ac039803e9c2307f43ba4e0f8d1a41625f8c26317e106ee0e481bb0395) (q (ReplayFast.packedGroup 6 0xfa4049819f034600cc18c8bf3203e3434335866f0932126e23d84810dbe327a24cc3e707aa0a4c3cf81c30d1e107424b849913b2362224cc1a5033e1be2081c6990d12040c20e41c387e6070c504849b09311e7e0d2819f13da2d2c04c8aa4893319ac33288170ace28820e1c06b14121a645f3810387e61264959407587e619ac0d281a10cde0cbc41d8b65011211ec08184970932070c67c806b0d061a64504403387ce0f541f4829301260fcc335865d034a067c0d0866f03463224019832f011e001c9228089092e00b40908d991aea33e4649847b13260a04035803513c500ce1f383dd00662a4413c4033834619ac32e819f19120f9c1ea83e90526024c1f981a5034200cc67a8cc30f3e125c00392450242321c06189a313ae01d4503479f87e60fa40d2819f000e49140908c871322030c4758a0a8067068c335865d033e322404983f30066001a2f6ccd701da32f2118c1a5033e06843cf884b04622ce40378a5a8463026404e8abe80670f9c1ea83e90526024c0d2819f034200b400f8121006633dc6628c8b1322030c47589a313ae282c03a8497140d00ce0d285ed19fa32e463e89910066275c118825313e626146784033834626845138035006613ea4d0c1a10462094c0378cf114c626163488984932306940d08a5f13c601bc59d45ed834a067c0d0828114be2a5c4f18b3b013601bc4c18cce8a8b03b469d40938cba067c0d08665012617b498285ea891f2a446ac409387d2067c0d18647012637446be89a1033e0fa432380931ba235f46d080bd0cde0f9c1ea81a314460a4c6808281091e15a42a2812305ee271c4c14545817a191c049866f14460f9c1ea83e9052635f46d08d010502123c29980011441123e6808dd1034a067c0d18d4f024a007c5b28c9d19a6030c4e389e08127191c05e83e90b7a0f8c0d2819f07ba19bc1f383d5034615146ce92af136a288c1498cf709ae024c2478b1111aa15a48f491cf024e049421482f7003e076c645803700722642049c1a50342129c3cf8093198926d61ea83e307ba0fa41f392af0c8e36740cf81a31343009409281230ad20bdc4164891852a0f2a416c025034a067c1e5882d017115161f4854507ce0f5414a819f10bf00940d280b68a8b1b6c323819f017a0fa42de81a5034219bc1f383d50346288c149885f0a8a22446bd8d1909ae103c2b48d4f024a007c5b28c871986030c4d081451369224636d86470b7a06940d082811122280442a84a70f3e024c6674a0191aa23748e78997902a2aea448c5bd09ae12543d888d48a8b191c1fa80bd0b7a33f45198cf90a8a32e4256885511a606fc9008bb318f915160d281a10346024c253885511a64804008854490bf02f41f383d507d20a4c686865d07aa067c50b8a010fea19bc3238a230db60fd41f485bd0cd60f8c0d281a10cca068c0b08349167e353c093808d248a0bdc5a68b7509ae49cc14088911b22321c6618753132e217c2668b270f392dd66bd896992d24a125a6c6db034a103c6bd8ccf19320a0406189e2967f1b6c323819f034219bc0d18569081e35ec9428281110e222c8e781dd24260bdc42a8123203e129c3cf80011076333a534c68f0e0927e62539204811306940d08b650112023a37dc1a503461bea478c1a5034223c453489f900de2cfa519c1a1034615645194b1189ae2434903848e961b12ec2ce4413882614e2582c1fb1a2d2be60fd81d895d331f42288d0895271b7444c4063801606940d1806100c607d422384fa94ff007c0924a4d996216246504a3f8cba067c0d0866501aa05842f64a25833e068c5264997834a067c3cf80c310951e7e0d2819f0f3e28944cb8075134e027c4e74997834a067c0d0899b013e265a512c19f034201cc04d8071147d1e7e4ea80710f3d27560d281a113aa01d44d04a09944a28246dc4a5d8db608da526c319024529163c088b6944b28246e18451192528061b685e701a927661408dae938f135c6f54977926e25a68e88aac905b09ec4b447b1833e068c8f491cf085a07742b48c968f3f067c0d08a5d0132291237dc01f00c51be65a689d901362a4a05eca9101791bae140879287fb3464157c0ed1b0108fe0768d58817b02f41f383dd04f206940d08011011d02f61f383dd04f202f42648dc682070f741f38b74817b02f41578103036b002c77b4103803e02f608182af04c6129c11f849701121be437981b507d202f46af4159950a051452640bd87ce0f8c11183f309f236241fb824d034a067c63981fb158611643ba887105ee20c416782cb047a02f41fe82eb02b10ff666e89bd1a1106d608183f704c60abc11f849701120f9c37c86f3094e1bec1fe81430dce0fcc32e83e3033e06840d18c83036a47dc27c83e90c8e088c6438c990dd60424083853705d600042b481590246329417b8e088dd70fdc29e855b1bfe05646524427834a067c64243fd87fa2b6c68b43fd87fa1b9c1f98adb197a093432e81a5033e06d48fb84f9084e02f467789bd105a20bc412886d1c322b0c697869d1a31109e126823d059e07a43238426836b19741ea836b256e1f340da82ce8a0f0b4429e9336884f346464087b11a2d0ff656d8c80855f040c1fb866f0cca25da11fc10301aa08fc11e824d0df21bec1578025055e4a841f986830cba19bc21d84f0855f4a840cf84a70cba) (ReplayFast.packedGroup 6 0x8e40fd888515ca2a0c5258ae1246618940a985ff04fe34c40d5404f84622a4405e803307c606940cf81a107ba0f9c1ea83e90526088c03892af191635240fd80c3139626644d289c5138617fc1c081490c4a0a0c027407187ce2a441f1823107d2088c1ea82930386040c03180bd006603541a481a5034601c46a28c8300de0a040618d51138a263401c808908c62772038c6db034a067c0d082530472222c442883124660cb46438281139e2a2c529807103810cb6129865d034a067c33781a301860cb44de89ab134e262c4e1809f0502129c4ea8d85007213ac23188f08463040c54883e3034a0f9c0d1801f001e1bec030847507d208920e1c1031522018c05e81a507ce0f546d08d011aaa0fa412982931afa0a041968793193a379c00784750df5040e0368a9100c602f401980d506920694337866507ce0f5426683e90526040c0e18231099e126c1978da11afa32741fd8d54865f12b4197449b834a36646ba8c931a9a0fee140832c865f0f9c1f18223034a0cbc6a28c831a920a0406189de865f0f8c0d283dd07ce0f5419792af191607ec06189c8865f094c45241c387ce0f8c11186650cde01b426680bd18fa33c467a8cf71a0233e412981fb095a2b8a081c3e707aa0fa414986650cde018c03684cd152202f401980d5069206940cf81a1020633c467b8d0119f2094c63384ad13a62ce41fd88a502c625b2081c1a3033e018c00f812507ce0f541f482930cca19bc03684cd017a197411884eb085e024e00586fa80df1b6c26b8281250a1ec4443406380de00b43378063006603541ea83dd033e06840b183710dc6129432e84f0811307ec0ff8d5a80df00cc06a83d507ba067c0d0816306e21b8c25184a507e6068c0928a2500c6197433784f10ff210e46a587ca80c706940cf83e707aa0f2c1f48294806706940cf83e707aa0fa4448809307d2067c1ee83d50066147450b86470bca178c1b882cf05ee040c0e180630002007c090806e80c70fa404980330a3a191c2f185e507aa0f741b882cf05ee040c0e18089065e12640318c7c89332a445198cf103c233e2197c033038602241f480930a3a191c2f185e507aa0f741b882cf05ee040c19785e507aa0f742f18371059e0bdc24c8c8b152228cc6a481e11b3112661408aad130621f443c84cf23ce478c2158e150c3631b448a8d1a865f070c044803307d2024c28e86470bc617941ea83dd06e20b3c17b80630205070e044803307d2024c2f185e507aa0f741b883e705260fcc67a8d6f1a3236541a781c30a660cbc0df8c86865f28841a781a5033e068419789af028a2672197c0c30022330a0e1c1a5033e2d5c557809913e502261f48093006614740cf8a170c8e178c2f283d507ba0dc416782f702060b340d185691a9e049400f806f01123642081cd9d18ea33f46f0834f038501be2f283d507ba178c1b882cd0a6e193c29e865d0fea0f9c149806f191628cc29b853d05a236643fd8a911a9101be2f283d507ba178c1b882cf05ee0b34168806f18fa01d65488a3319e21fec67c406f8bca0f541ee85e306e206940d08281155a21e48f1807500de040c1978cb51a82030c0a5899a865f06941a78c810186279c3d589e88207178c28e8c710c3633aa037c281034a06845ad8b5913b6296494282350f4e01bc675408987aa0f741b8865d0fea06940d08cf51ade321c68c8d95069e040c661832f011235d2081c66b07c6069406189f70ea60bac3ce89f4806700cc6fc81a3033e15a40938d4f0342040c0b083ab858e29920e1cde10db22dd2081c1a3033e15a4092802d024e0c642a2856f01da348203ac1a10cde130441d40338066002c019801107d2024c01980011b12067c0d1812305ee06846d7807518fa32841408aad01da32042f48161196a0d240e14075833e00cc1f383d507d20a4c04981a503420f7403a834902c2040c0768cef15220a0413c8d17197a0cb60618253139d040e1f181a5033e06841ee83e707aa340c5cc8b970502030c4cd8147135101d60cf81a30002048c51283e3034a06841ee83e707aa01d46818b990502030c4cd89a913b613bc4f48145108a18c41d58861030501d617b85bd033e0684196810301da0b1c1758a910032058465e8d1b1a2e34dc03a83be865b19cc39089691a25040e2de83e307ba0f9c1ea80ed1522040c65f8cb9197a07ec14085e9247a1b6467541c38db247b2081c1a103462a44084853d0a62239c8e78075155a33c203ac8e52466094c561403387d200cc6c4403d84a61e92019c1a3033e00cc17b901f19520fa404981a30cd619740cf803305ee322480f81270b1e065416883e707aa0a4c03a8499034a19bc01e8d9d199e0a04061810309362772081c1a507ce0f5414981a3131a0f8c22381c30072040c11589c4807b0fa404981a30cd619740cf803305ee322480f81270b1e065416883e707aa0a4c03a8499007a10ac22381c308a2040c703403d85ee068c335865d033e322404983e707aa0fa41498195024e163c80f80750e9e0694467926f19c2030c01e8447038611440818da90502076401c898c807b232441a88c5104606940d080c3007a00fc19681d3014202944cd862f074a05140c187ad05fd126667a8cf7197231f467e8499085623149198a9119e2094c37cc1fb0355126663e844715d2113c0818cf88067))) (q (ReplayFast.packedGroup 6 0xcc8ca44eb806649fa265c03318d512e60198856893700cc265449980662dea247c0330bad11860198d7e887300cc3614277806609da1a5c033069509ae019826a843700cc10d4271806609c2218c0330dd910be0198cba884f00cc64d441580661db21fec0330ed50fee0198b3487db00cc60843e980662caa1f3c03309710f8e0198c1687bb00cc3854045806601121eac0330f510f2e0198808875700cc3ca434380661412197c0330c450cb60198806855f00cc3fe4293806619c2141c03307d909062a19204847f00b4019867725d618d467d853715722402118c67700560c740f8877b0d7a0d0c39e85b10f4108ae25a84a083ab00cc25d868f0832118c230845f0e7608a4338860f0dfa1c1415e8bfa83874c341b682f715fa1f420d5c26d0582489a0d2c18d1779068e019800f08ca161c21f84430cee068c9688b51107e14242a59058834719dc218841c83431a5c324419f89761b7c37e41598b8a124a0a4c55b05d61d3203bc5bd00ed051e3468bf482434964651410380162f1a06ac2531022349204cc4d71839024e005810680ef12b442a4075a49e24da037c6df0e0901ae1a487a4809f051403b403984c648da01bc69f1bb100d61b582ce806700cc0278447012632a2019c3e900662b6c01a8d1900d600e401b406b87d200cc56d80351a3200c402783e307ce2a440354039809e0fa43238a331af6113c6ba4035835600c4027806f0c8e00dc01a819f005a191c1f8804f088e0fa40198adb0cba0f8c0d2866f0cca0f9c111822b0d361a2c22092b70bde03541e08683048229ca01bc04f00662b6c32e81a5033e068433281a3006e00e44c389890292051c4ca8a8f131d01be027803315b619740d2819f034219940d1806f013200dc01c8987131205240a38995131e0dac2f780751522354203ac04f089e01d204cc3e707d20f8c01880991522088a04cc035009d01be02781fb07ce0fa41f18031034e01ae1118035833e06840d1806b006a286c0a28a1e80d706940cf81a10241013e019804f002209a45b2404f87ce0fa41f1806f00622a44111806b034a067c0d0804f0132040c6678d7b1aa2030c0fd8121933205144d2410381320f8c1ee83e707aa191c08180ed1731040e027806f0186067c0d1802d02460bdc323809915220fa408182af017b07ec05e41038c8e08fa05ed2fb03b50266037804f152201ac1f4803315b6067c0d18d191a4232f468b802d018607ec091803f05ee209c6df404f80d600cc56d804f1a420264677404f87ce0fa41f1806f00622a44111806b0cd619740cf81a10cde068c0278025144a049404c8d7b1aa216440fd8a3308f6056204cc02507e20262027c06b19fa191c02740998132001a037c06b00de3264335865d003e28940d1819f024a02242c8406f8c8e2e1c03780328133067c0d1802d024a191c1f88033034a19bc3328427079610bc21c81d518f628fc11e824111e21a0c20a84cc80df2b6c64080ed194101ae0e181a300de19ac32e819f00d60bdc64483e90246049c2b4842b118a480491982cb05a200045488a33144214f404c8401038235d204cc4011a9901d65488a331a9901ae03583e91b1101ae0e180bd033e068c04c85691a9e0494012806b1a0614dc29e8a6505a201d2035c06b017a28cc6fc406b83860fa405e80990ad2040c4678429099e068c0cf8125004a00c4211866b0cde0f9c1ea847b053601aa081c1a3033e049c6a7803315b61974332926f03ba076c13d81fb253e123c0de85f10756136204cc1c3006202f4211866b0cde10ac27d88cf03f649bc0ee81210206026423d8a33091d02660d2819f13fa026455b41038206126468141218386040c03784230cd619742c884990cd6108c32e806f0b2210ac467926f03ba09ec0e184fb020600c40d581a5033e06843378231024228cc23d806b14463bdc0ea80c3133e05144d8423183ea070c01884230cd619bc5158a3308f5070e05e806f084608c41fa81c2846319ac32e819f0346164453f8ca08387070c00f8ca88387108c01986e1195228cc005866b034a19bc0d186fb00c21afc23c41ab80662b6c6994103833e068c0128c63105902f6037842307d200cc56d866b0cba067c0d1851d0b22322409282f7003e03b468c8c811a7615bc0d584fa80df00cc56d819f03461d3c18c8127203e01bc64080ed149901be0cf8a1700de02f44629233032a040c1688a911ab207060fd81b08207067c50b803300de02f44629233104628940128001032a0b4456d80ed19de040c65e80c3007e06ae5488b04820700cc56d81a5034221fc5b28d17049a1be205ec3e900662b6c1fe406f833e0c640d18b5f024d018e1f981be809f03b4681403387d2013c03180bd006603541a481a302060c645128bf3000200945b28cb9199e330c669806f1989040e1f4804f00c602f401980d5069219ac32e819f034606ac0818b65199e330c6698cc500de32e40128125000e0fd42c841038356018c0cf803307d2013c06a8349034600046a781230ad20bdc00881028357067c0d0803302c6013c1f88647005a001c00885ec8207333c6618cd3198a01bc4168cb8809f0fa4027408987ea06fa038c6db23a5013e1f383d5052a067c42f8a91017a00cc06a834907c6067c0d083e707aa070c118804f18fa33c467b83e904a61b6c149822319ea) (q (ReplayFast.packedGroup 6 0x473c55ec1db157323fc0d849378dc200e43628c24901f0a044078936956f0acc1da81df05292abe01786a303dd1fd60ba808c882b208c9199201008204b43fa43e789c2136c00c862f082a0f9c21046e588c61b921bfc7df06fd2a96214841123d234a247ad231240201ec201816b19a90f1e00c83c690a30ca42a3885111e91e563ca8124876f0edc14146538c02166c32988e1083d2a5e0fd81fd1d091eae54b87ab1ced2a5e0fd81fd1d812a56832906b0a86417a548c02b062a29ca547c63d14fd137e26f802908be10fa545c68d1bb92a1e0fe89908ef316c43258be105951b2616781310ef1088e3cb86790cfa1b2436782c104452a0e39182fa94ff1b7470e4a738596296e52d82ce94cb1764531c6df114908ae26d822a94bf150c4b9461b82320424299861a94bb1dec3bb83b31b75296e93a81f318b6201a52cc6890ed5295e17189ee914705d44514a538a6605740844551837a14e42bf85510525012638c80490ec9277600c869705ce27741654a4f8d261daa3d2c7c30f492936285851901711cfe33b877b0e7e0b2a4c6c44d131a28ea525c4dd09411b96344844308821b9434486308347008c0d144138d26155c20c841325a1290e09a8668947f15ec09e8128946704d480f4a2b85ce00ca3fec5a90a6d165e2cb84a08cdf1b5c33747db803220e409a87db0ffa18fc62792d0944f00944634a258362288e1688194939f008c66f89cf0881288636b84d70cdd02c628780b0943f0bac0ca4a1b8c2e159a507c2eb0595282e1758a09859a0b2c1a482f712d1281e31985f080df13040374a05875a0edc0b049c193821e6a496c8f3125a240a500c9fd23721c7c8db49fd8e461c848e649f793ee458c391914e93ef1c6c38e915285b70c1416d47dba446008450e86a1062e1f6c167880703e527d634f858513e706f429b87c7a5d633ec31a860b04e60a4a320c69f25d61df432083b30f8d27b61c5815d04b127a6191812e93cf0a0c33b827117f2073a3f6c6e10fd9278e31a8509052516d62da879c8c6318ec318446d8d12003c2368abd0f16181c2d386130c761b9414944cb8d16132c95a49df87e23f7a4eec3ad039e073419a83e893b70a2c0f649d98992173a4ebc4d7085127561b58333859a0ccc16749d395422b1c23189cf8c7610524e5c5390a6e17442bc829293930fbc00c810b138f13fc16540b18162293a302c7190f0218124e2c25314b90cce19984d9165e2bbc02249c3858e2db24dbc6d7150d26d6188835f0591097e00b825f039a073c15c828287071a8c1c140f188a203c44d54975895a25d220ac019083a4b44284862e80ff295c03f85090829169622685a4936300b444986e9024a04e424149af8b122e7a4d4c2f71bb5269e4d3844d1701269e5079022934b007c54a49a383ea268600f800b026a11e603380610a3211e24cfc5e3251d2676021808c9337263c33a499984d20bf24cac459040206c467386b4932719dc521499196a606c24c7d1e710e610ac4c6c569175a10024c5c11d02d126265a485e706de03fc0b3498784a608124c2c44f03f64cea473c45904024cea3dcd1e710e61ed621487b507fd169643e887523ce209c43988cd085210ac01f804107fe100435a86b30c4e169430087b88f67251c6a191e90f651bbe10088232466384a180c445116e21f439683008b2f00044734331840211440d8886b23d22094482842b008200fc35986b50b2e0cc409786ef109b4ccc42649838cea479c5a1921c92db2ec43ea42318b1208c4363423f8b0e08fa495c5d516891cd6024873492032f7c08348f18cea114457f48eb9262220c810409d83b2027401f48e782ea476a11fc23f03791ff609a801f0cee1ff49ae48e580b636d2452c1bd0c3614e237cc6f9188e285a448c315174d03a69868505113d011e28c804701d1223e2e98b30910f0d8c3e883b9059d0a661e783db053121fe2d4829290ef0eb41f44861871a0a0a42fc0050ee5215e3398a048cbb19745bc46c585821b145fd484b88e621da273c47b09ce147a422c02514c120d62c38534905b162c28f48118c26144628882928b7300241f28395011d0d162dc83450f3902a6054889c84af4b5c44782568b0316040de48099efe341c8574807870e0ebc14146638e46198a337c7230cdd1ff662d831505c613ac09147f5800206c420082d1243d10ce219850b09011ec63908c2116fd1eb60ee91d114b9175e2ab85d68f57437c10090568f53062409147a58a661d32259c8e1096518fe31f901e8f3f2cf40d94795a4a6064a3c1c18902c11db681790350b8a412a3b5c0190ab219223a9c5e7261a1ae4497473d81ce227c1b481c505ba09241da80448e1718d428f46298d4618a467d863505251bee012818902491be650b8589030e057c0de46ed84a606ca1eac69b005a22bc5a8858707aa11a431a86c319f61754149435986b2354a374c1350249084e107821305051b96284846f08391b0e29b8c0d03791afe1fa88188d7b37143918d968ce30f6419d90888b23169c2c8466f8b8a4872335c71d121a231446591e9240223a44a3840309160efa332c6e30fdd19263248536806700cc5a3465d80661e0a324c0331709191e0198c1e8c6300cc5fb462f80664a4a311c03324c9186e01991d48bdb00cc4db45d780661ba22a2c0331255141601986e489df) (ReplayFast.packedGroup 6 0x19dc2268a3b0d6a15a43bf89290ef63d7a546c68f1e5d291e17b868f1e4e0b2c168867b0662210e0df8e2689eb1a3c71344078cee210a155c8c3119e1134214842b11061224200862709ea0aac3008593080d286e0058c748faf19ec3eb4843821604141398a1a8b470bdc3ba432998c6233a192cbf30b46361a153c459040248f44a589470cea20a492c926f120a21cc01f8041158611143598c03054e1404194837b15960e8c42140f1864a03c251ac53d12e527ae0fe844d157e1002476c1fd0ec7318c55f85fb919e26322b2c2e513dd1246346868f1e610786175856482a30db449785e901fa059a05fc0bf1eb2078476c81511e3e03a41b48f5b02e60ccc7a340bf830e0db47ad8723017e287c7ab40bf830e0db47ad83691e3e1b641b0819506321c944a5926f102a2aec76c8025031247e48fe867f017e2f145e441e1831200942b787dd1e5a12448fc81e105ee27aa248c7210ade1d3c1f986811e8e1cf478f86db09223d5c2a1891714fa23a48f38873077e10b4243840289230fcc7a386810e7a3c7c36d867b05d624bc16682cb112a3d6c1a487d3122e171458e41e1a4be06fc3ee8f011c5a0784796420f841e276a0adc2e31a5905460ad822f02a23d6c38f86d91849056e11782f7059e0d240ad417389ae13b20adcf1f02a23d6c38f86d9146905463d18f1f05022a347a384d702b623b4167887d0ec60bdc9098a4703ce12444b7856f02a20e7c2fd817282b71b6c1a4836d24e6056c0a98eee951b3c7c63e8a470ec623b41b68eef01da10e47a547639e3e0a0443e887910f6478c4a0823b1e3e1b6c7a386d50ce621cc8f38c7d0ec610b41b684cf1dde24540768a8d1e591d8e63e82cf085a0bdc26787631a7e1fac77787d101da178c7a54a47812e0d24476887d23ce24342168f47099e34fc77780ed02ae05440a58f4b059a311c42985e30202291a476c28123f5122e46188ed077e1c7458d848b129531f62b4856f173e3d2a546cf4b10a62a345744c7b92ca268263ac67b23e11ae616786b9059931ce36b91c098e309ec4e24c6d8db62466129891898d721c443e895698d312b46bc8d2498cb0d2419940a180123bda027c25301862b0c140886b10e220cc418804f0141318e93792591579317e015831518bd2b161688ac51385317e33b8a7290c30ebc4304c5d867a0112394c33506760b2a072c51501c90c0616887290601316e346874d0e0a2a3629e8a8c987b0cdc19e82ca984b48fc5564bfd88b22ff260fc35f24460a0a60ec02501751d7e3c087190ebd272635189c893df27bc16583050505306e52b8283182f0b74608c3070595303667684a3097e0a4a5fcc9b90b5e1396272829297ef087c1414bf5868231725f3c3d104592f6e3489074977f49646fa4ac1876202da213c42701ae2b02576cf9b21ea0a048614a2d8ba20a4a44ac7470e9a16c45f0463b8f0228b43ea43a188a207fc48283a08c6307ec4c846038a1218c431d8aec89cf3b5c1298f7a880b180c20288950052139a314c60b04e618a25b0c01916c12ef610081b08cd7150c33544e78cb2139a5c5cce915152cf61889282954b157c86c44278512109a4a9c71912a528ae2268aa48f57069c3d548518b3e2142331c6d70cc5069632c81a48ae715cc49349cf802e28aa4e4c465139d15962b289c88c5300bc3144ae386c247ba174c2db05d112e600b84b88d2b1a546b142758d2e09d2558c33b167928fe1f98ae293fb007c51f47f580221fd24f4c59913d1278e38e89fc93b7009c4ed49d38d12274a218c4311ded1ba600f86e883ab1b7c0ea419f8d1e067a0d5c01b035521de175928690230d4c8f54059802601623f8c00d18351e9e3438db28d8b0cd443b462d8c1a278a301c5af1021166e3078ab08a071a745c543bd8c8a0ef2213c01d084d12e60dd84b8874f1c643ea87650f021ac4399875d0d6a140c30183a70b3610b417d862d0f4e1fc22fac77b0c7a1dda13ac5a1099209d40aa85f50d8a33042b94ba78862001a2b9c1a1003615cc1e6864f0d8a1c0a5ccc02b062a04a23eec3ef0fb924de00d893707992e5e16580fb02452e164438dc08dcb1a6c3724b818a3203925bdc297056a212414d4b7587760ed40914b65889a07f436d860496a72d4c7224b5f8a8649f25adc3db0529165608888a288bb165422e4b59a00615bc8024b57879606f25a9c1fb1f052d362f08292969748fc2794b478c720ec40af8192968718f46d24b3f875e011259ec2b9259d2cee0768e5896730af438b4b358c1a18cc14940bf800a02fc05c82b5100d2a2e1758a8a96571c4c141443d8d3e161421e4aff95fe173252dc5510bba0a4a098c319030e16240988b2a943b287418b86a114b52cae16581bd0a6e1b243be86990c952c4601a85058a0a2572320c02d07e20c640c3869f0c821a0a1aac02d19f505de18a802b0312480c0b082cf06c20a0c4ed828b057e02da0b0c17706aa0582172c2df05ca0a0a582c0091dd52bf63a98cab0d8e162418c8195142e06f407d86392491294e04282eb0596046402dc2eb059a02142ad80830212016c529861117b52ba637185e309392a6e34784bb122a1cec57247bf8f7e2a6a572c8b51556142c31747b3889a1eca571c01302aa2efc6174ae1850609ac10c81c686cb0d941414adb86d20cca563c36905912afe46192591176)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x251c8f38ba3a39e10ac63f81da96b715ec1a88c1b026a038a062c9b3018a07025a7c2f7141d15fe33b876a8a1316142bf85770d26155c2fe850905252cce70d844488c3118421f49f38b0e00b44f947a58d26155c56c8b270e9a18cc3d2860f0be12cc618a8b7896531a1c4ef4b2385da30122e1c3f10b852c562a1804895ef113468a897314be1b5c29e8fe715163faa579c56f12a52b9e226868d1fce3fac38d86d70cea21cc57382ad1fc12b9e22686d70d1a3f9c38d899a95cb1a347f38d610cea1134572898f1fc12b9633a887306552b262b48afe8aa7174c2a94131826206f255ccfe90e323f9a55bcca71ca5213e0ed844d109d2a867e1919909ae45f243fc63310fd2a3693681da94f703b486d4a698af60a4a329c4250ca614c2533c45124c6196a516c3170d4200ac53949cb84a6203a4dfc02507e2298215ac2b5075e0a524cbc2cf06d64c34507900a92d303ec094496183123dda39ac5430e6915ce13185728c4b18945a743998dbe29a212cc39904b121362868d0a8457117c26d822b0ffa213249cce731d6e07f473448b78e0a22dc381438d871a0eb41b849279396176429c48e7875e2d6c1b843b387661fda470c50d122922de3428a7a86871a4c2ab8b2706861062458c01501290e5e34786df033e08a41cb870090b31a3c272484d8cf21072272c6df23b1137626e84e4907b1c0437e8397872e05c2401c58716511ff600084a10cfa11023eacce312291e262d787fc8f0f174459845718ae231023b9c0250ee51bde014843e8deb008c21f46af8d5215c633e85708c53006408645358ab214d2312c0011541187600f806687db004c77b43e986661ca41a9835f07d20fb230ad215050517f63498d9f0c1e2b62280c6af0a01142622f92d1083200042848ac88bdb17b42fcc6df091e12822f6c6df097e12dc59a85ec89df1b7c0ea822b09de08a22fbc4bb0d1e2b94603414d829a1062238c4c308e2003c2ce45c19882183435445bf894e198a2dcc263124d0e7e347876a86a30a4c1e58ff280b704d402d41e78db60a043d68aad12d2079c1ba887d073e484c4b7862506a109ce351853704e606f22d5d26f132d162e2f285448a93299c60145418bb228b229fc4bf096e0a4a288c721129514060ff86b289eb12fc02692f30b161442205c4cf081512ce1038209050512c606b85b8876b100c93b88bd05a2478c4df82cc84370cd462582b3076a2adc10d822489230d7c141445b8ade243222ac7191401114e1448291008a201c124438f86a60e3c122441f8e522fda203c71b0e3e3d8a1c2c28706a60a0a054c0a90cf619dc33c883d1e050e062d5877684e700bc314412f8db64a12054c0a90d1a291c35383250555048692c926f03fa031e55c84f281531a3452380a903fa04bc52380a903fa08040fa87d510060aac0638c5f1c45031e34780c70a8609cc0908873055a0a8e22389a484e7317c78a41219272002c011868f0d1a1d941688120818f317c78440a9818e02a2097cc5f1e25048609a8406818f2e1c15540a98d1a291c06384911ec638c422c8c5f1e2603243c4878701520bdc16582d10362239c4358825239e241401f8041036e1acc280812f109a0a8a054c459088a1dd44c8887d06f6209c16b80a90081031e523868f070a3ccc3c084f50faa200c34686a70556069c33b8c5f044e3c2413980c9088e224c61d857d018d032645b86b505ee249409082ca818f1a3c2a0853f055600b46658cc70d1a291c33b8441161e116c0638a5101920b4439782cd16660e2c30e87e9125e0962064c67b15ee2bca063c0c710b2152494a88e112c222c420f8b150dea18b45998b2d0b8217f2063c0c9018e2ccc1c086f715cd09ce01687810d4e09cc61d857d1646159c2fb86610c26185c30a8483162a29445998b0f019213f42598858870b1f54401868f0d1a291c35382ab034e19dc2a18c5f005a089c546878118b231e41398c3b0afa2c8c2b385f70cc2184c30586170c2a120c58a8b2d14a22ccc58780c9070a114c22a88590bf223842df84b084e7110c61391df04e62c8a546ca8d1e291f564018a4705561f546c18f510f022e1c715830118be3c3242dc8cd24661164100885b18b1024e09a809286031164180899492431e0449086b4957b0bec4a5923324de2af258ec71f0dae252a57ac20118b12a367998f631c6611641808b9292db136c546432586320c92491c1fd050248f2401c23f05551e865de80c514210b662a182d88557317c155477b840211445d18a1085570aac3bd8a470d1e1a3478988031e1a3c2c784844d0f423c543c0892115ea1ad2490c923124221cc4a0896d08012bd635381f50402264e63d8e228f431a34353922312ca1e844c94a8d896e12824c9c3191325200e33d81bf1e123c2c22685430d4e069c711822708fa080462c8af506323c52155c2ab1e791cb61a987ed05050aae523877b09e621f48f388730556263454642ab948e1dec155872d0fab1a3c795472d948e1dec54382d10faa15bc39647d589e62a1c168849110f625043ea872d8d1e065479942ab89e621d4466923310fa21cc93781fd0d1a113470481b108021acc35a88030e5a33947a782ab0a42252a565c1dd11af133c46b477b8ef6291e3428f548ef73c443bd8a4692530b74141477b85ee0b2c0fe82d1036221ac79e890523d2) (ReplayFast.packedGroup 6 0x1de31d833900ce40b403b85050189122e17b836b059a04861688a86818b1c8417b902d110203147fd8fed10d23fdc2a186db15ea2f344a98e4f088e15a45f540c585ee031409081fd0e421cc4245412183fa1c8417b81210e631b6c509412185ee0482062c72105ee401c81e86db184a150c7b98a39094e12b47778311060e09dc1f28c891cb101de17b8fe3018a01dc2828fd880ef0fc47eb87210db630944a389170cea3da48e7890724261b7454984451fce39342a187810ebe2c1439887eb1dc61f4c03b87ca8c770ce403382f70c763fa47fe9037207e07f40ed887d23ce21cc4c689f3205118ee0338339205a2204282863a8deb12b45ae463b90ce0bdc31d8ff51ff63fb47fb87190db60bec33a895310b6484c2b48e4f037a14dc2de853d12de202c5e684cf1fe2111c37a463b8dba0bdc31d88d112421b6c4a18719207a409c22684f3131e21f2490d0072016400c0fe844d1241250e4a391cf09e640ea31dc995192640c4802903503fa1b6c180c71914250486803900b024207f43c0892512860c0431d80231ca1269e0fe8abc82430484803499587e20fd4468d031200a40845b2903491031f7c549868d112a0fd41638b8a90cf3f847f182f71fae219c5888fd890cf219c7f38ab907ea1b6c61289532436251c7b4856924b6473c2228e4d194e06f403b8ee290cf0fd4549433980ce326c4338fef20360bdc81686dd0d0a0ce480c88810db6141480048818e42251c49e89df202215bc5dc8bc490cf219c7fe82f7205a1a1419c90490e3a150c2828311201a306c36d871314262f045e64867a05a0ce42828c8b10ce21a63908ff11ff63fb42b7854305b226ec36d866b1472111c7278f6b095a290c77248678d0a1c8417b848b0db6251c49e88670d0a1b7439090270a8628e425384ad06220c1c77482770e0a1c043f18b2a891714748018b59201626ec2458a5f1ca249bc22386cf03b5219e2b787bf97722e8a362c4470d9d0d1634286dd13bd0ce634286dd0d7e2a2c3ef8b8b075a0ce41ab82830e260dfc37e86c504ee22043664067a08a325c81680671fae3fbc7f883451fee11343df8ff505b2283c7fd47bf87ea3fc47f78ff7089a00d41658fed05a21b6c5498ffb0f0218144ca81f518f6393a1a2c6bf1fea1c847eb803505960b3c7f682d106c61b6c4a3894b23d2496440c87bf08b606c40d987411c9e3dac0fa82531ff63b9464f82d880cf40b44688067018a1c841a29015202207f42b7803505960b3c80082d106921b6c8f2892317de1e844a3827b1eda3b9c72991e9175248aa1a2c721006a0b2c1688345141e323c36d894b0f62496422389a703621b3e0fa89a4868b408c801923b0db621a2062c7211fb63f8c7ee856f15ed019e4688fe5202e1a1436e8721205a00d416582cf10322e3c168834906c600143a090250ade031403386db128e479410291e904f60a04129842d1de2133c72d922b1ee9019e2b7900b1ca20b64245844724b206c40fa86cf068a019a3a0c6dd15160b7c17287410e260dfc43382771ad923468168c9b11a240547ed901307ea1b74549868320321c6455b803520012ade1fa81fd20221b6c5f78923128e0aac7b683a1156d23468168c9b15ca234465083f505964084818903505a22cfa650c8d10dba00d434182cb059e0b441a48c8f0db632848109031167e40d2650cca10e32409c81e844d2476263c4384ca19296479492c8281247606cc0e08f7304a6396465382aa991f401c801900b167f07f42268b3e91a32a4c54583f50a7a408481888d10ffd2b967f08fe31fba0fd436e8a930d062ae464786db15c9327e223806480d70b2c16782d100d5326e35f9032992f40b41f88c8b192e326c7f48ffd207e00d4165900d05a21b6c91d923305f62a4c38e904899370fc48168c9b1fee3fbc390803505963fb416886db122e241c5498ccd1ff5326e390902d193640547ed81fd07e200d480086db12462fbc7b68ee70052298264dd02d19361c8401a82cb05a2327c8044c9b87e23f8c390803505963f6416886db122e241c5498ccd1fcd325e64b89f3206d325e6458c9699333dcc7778ca71cb1310e62182ca992f0fc436e8c9719263fd264bc3f1152640b464b86dd19321c6401a82cb05a2326c64fc6db193b0bec919923b2075326e4f9900499330fc46499034992f1b741f88fe1192708fc3414c8f806a3f62645c3f1103132260fd8a12990f0b443184c01824630040944c8588a21ec203fc07f0799320e01789d28acb4aec2b24c8192960bec5e69259119a14f467f81b093bb1c2438047f7a3ce1efe2b789b28eef277458445f583f6252c509925905ee23445de42238d320fbc3cb881704464a2c1e88335067617d43bb8ad70f7e1fda192c58f064a19021d3c1b110d621bc91991e9120a24f448383a694db15bc2288a1114da2e5263fc2e704bf26d412f46e5805a1b92229c45304951cb61a5835f0e5931f601689d298f3315400f8135107211fc2b4828314be087c1514c7581be087c0304c4385a248ea613c56f16bd30161568c4317292fde006865c9377113c16c47c583f6251c17d91cf24661df60ed831d91fe0702118c6a107ea1b1c18e8231037a1df434186370f8a2f623bdc77b13761e8259fcb9519ce06c2360c20b00421b0459f81ec97e71a745484ba3a3d22e8a5e2c71914fa)) (q (ReplayFast.packedGroup 6 0x3f942f880670a1203bc0f08031044e07ec28e82550e4240b402687498dae2c742e28c8924b20bdc3a481b0809b00640fd80310e420fbc82590410f0200b43e2920d14c23de40268dcf1702477c06189cc8be303bc3908fe50a12019c8168c7d0be2411c36b85c5122e23a43aa8e550e57006439547558b7e173a395c7210ade2bfc45385308be337c419cc7210f8903be7f280670a1203bc395833907de40b42f89039206240d436b81fd0c0a1d548108451037e395a3aacb870f8a395a2f8c9f3083700642ac928f0a6e15ec2c185f10cc220fc308841b24f61202395c0670a123f94077869307de1a0c36a85fd0d7a269c818441388ea269217cc55708262c9c20c8633241d03be816872b0dae1c7c63e8a5920422c7492c86752426251c8f4868907de03bc72b800f123e47c47b840ef9a56349c0fd8a4119122b0c0d883a305f20a7c1bd80ef10251cae344876b2071187601489d280bf0fbc02f45fd8aae2c9c56c85fd140d048617b81208c073844221c2f700d50136016868f0b3a110c301804c8917122c01a45a38b4601aa2b6c1fb17dd14261fc806689f3142459343f987de1a3c92a431d927a1efa033d01700ce41120f5c51d0d7a3ff482686d7150648043e28e5f0b8a19d490990b51dea245c4aa88e9128e473c34281eb0dc2015458f826910920d2413d87bb03b21f4c0fa86ff084e224a0f5d04d0dae171485a8d3d1a72147435e900d0c3a25bc42a904909aa134432982ac80cf019c7fc40778dae15bc2e6924307f1019e7f2806700ee147435e902d09f207ac18e845d0dae408c0fe8a83246615ae91d82d10e550c76820902b03fa11342b782d909f62d3c82541eba05a411c0bec5c50a3a1af436b891708ba19d490990b512aa2a0c90081eb1dd2171436b86850dc20c741348055204e05f41a982410fd237ba22ec6d7122e23a42e2856f07f31ec429883f90cc50c763708ee909ee0bac13483491b6e316a0f5c51d0d7a1b5c33a9213122e23a454192010b8a1a9c0f5831d08ba15bc1df904288bb348c68f9003204e21544b783bf055a12a4255856d0ad62d0422e41eb8a3a1af436b87c503d6187650784f705d6002c1d683710716226a0f5c6d70cea484c48b88e90b8a3954728856f0f6207ac42a44f99fca019c03b851d0d7a40b427c861d0dae171433a9213216a2a0c90083f10f8a1d540118869088e0ab442e8dd914c23bca42ecb1d102a49bc42e48698c0e110242ec6d70b8a19d490990b5134e1d6e8038eef15762c147b9475587e22e94710474985a20b241a487bd0caf1d543ad8b2d18762c9230ed02d1be20fc43e281bf1cc113e681684f9208d0c7636b8a8324660c7227cc51d0d7a13e2303c4cf0cdd13e636b8a83246619bc26786071cb60c7618e8c88844337c48164077a08a019c816807704423ffc7fa86d70e3e0fd430e8ff7128e47a427c8ff1089a350c4eb84ad1ed6211477244f98e3e3f5c36b82fb07ea13e437a868d1dca3fec3a4885b1c9d18761108ff50a0a01da110c077044240cc0338fe50a0a0bdc81689f30c3a1b5c82088af205621f4226885c8c3b27cc1fa892105ee251c64491cf10ce23ac32f86570be232ba110c07700ce40b4110861d1fc240c443490388c3b18741fa902d13e624846f8888c9243376419c48eb9346076a446c94b24b20fd416582d109f21bd491d81c10556257c72c486789e6396230ed02d1fc60fd427c8ae713e63f72110c07700ce40b443385050d7a40e436b8b1d24b249bc446902104421b8433a9213128e47a47b884d717060f5c62b84a71dda395c1348a0d163d0886370802512ae395c0df8003059e1cb409d82210c3a04a431f8c5091a312b451c488d963a49bc92c86d70d0a1b8433a802d111a24c425384ad1dda09a458f88490e02224e389829a911b0fc44ab8e570c0e329c26783d71dd9220600485c290cf3f84282c3f5054f1a1427c407780ce40b41808077054e3f5c7ff8ff51fda3fdc38f83f5128e252c17d91e9104a49642828ff1089a202c6a189d7095a12ac7b58ee5194e393c42d8bbd0402214402045058e3e14121f2c2d124410a9e15383e505ee1d7c180894287cb0a9c17b83011fc23f8c7f58fd907ea1c7c58e8c2505f649bc7b49201088a3934653801d1dc612b44468d4307fe133c58c8fdc854f0c0443388811126349c69590310d7a07f4491894b05f619d45f78f7124b24804776923b035e0a9c12680251cae0f9425388ea91272204180875f112522be27990409127252c40a9259128e473c1fa82cb15760b4437a923b03823262440d007201e21a658e92591885219e1808fe11fc63fac1fa871f128e0bec90089f31fba211c26b83a11ed239346538ee3106b12b44414077a05a019c03b8ff920660bdc1808fe520121cc6398875f8e3e411a398c3f5184a1bd43e280c480ef3fe48168a0f20660ce47f28301129649641fa868505960b3c16883490dea1a0c0e080772012309431dcf751cb647cc77845058cea484c4578587099e224c4b784470b7a2f3429e883486731c6438f904a86031b5c36d900e818b396c7788ca71ee901de6f89259102a06c40e9823b2011019e03b8fef0672019c2828fdb202a07f480d82f7205a400436d88810602406203bc33900ce18ec03b8fe91ffa40fc245903f03fa0bdc816900d0db62204824871d1425) (q (ReplayFast.packedGroup 6 0x37c433f90470e3e1f14361c1bf1cb517d621e845385be304221ec72d08a60b320f5c149010602143f28a0682fb2c4401b8699208a40b401b81eb1fca05f423285f5201240cc39087b1088e16847788bef0d9e10f22fac72b006d07ae01b857f02fb40b401b869b0d321a742fa86c30d7a3f9480b817d206607ac22e904682fb3fc4814902b02fa4082361cfe5202e1a64822869d1ff2119480490470e621c7c58e82f70f8a16ac5078e5b0d863dd22fac0370bea3f94816869d0e6a3fe434c904508ca40248198f750e421aea39ad02d08ca1a6433f872b2012411481987210f6210f417d8447194e48cc77886cf1a491cae34d90248d6b1c6461245f5a05a00dc2fa901708ca1a6434e86b51ff240248228f75208616ac38c894a8d7716ac4a545f5a05a00dc2fa86bb202e1b0e33f8ca708ca1a6482290431de21c6437a46bba02e40b401b84650d6b154c34c867d15161f7c29e854d06a219643888b85245216f44fc45f5a05a00dc7f285f50d32190432bd0450e32410a320c55b151518ee38892288beb119421ec69d087a3fe2116cbf504590cfe3ce8b6b067e0b2a2e6cb130b9917c63c082010d690846013828b042108c62c482308baf009c53044eb8ba62d1214cc29909d628ca2e4c4d718ad16361a481b105a20b2201bca91006e3fe2026c44d0db610a420888c90a7a496c55a8538806f00dc0268381801e0fbc922405f89924d8a026c04d0702017c01b902d1fca40ec0f083f91be2105c4a391cf0b92398443385c505ee488c167858d1791172620b85f48953175c1f7926087630bdc64343019642243202fc381006e01341fc830100be3f9420b83ef0d121a0c36a8195030e0c641c38371076228cc21ec7c51cb5105e391871d20950c060f0803685a7297416740378602105c01b804d205a0b4c7ed901d202a1b5c0fe8a8324662892169c04d060200dc20b902d087a3f9425486d70b8a1c8c0c382d30b1b0d243f587bc895341048258543032a0c9416887ff205510f650f804c8603105c01b804d205a0c0480e87230dae3f6c21e87c51ca6488c0c3831906be28cc41c858d0e5a064a21ed01d0e461b5c12a90110cde135c7b687c51ca600740ca8187026a0e1c23f83708603105c01b830100990c4e2e28424860312a4180902d0be21a1437089df06261b5c0ca8187070e2a0c91986570e26307a189d02b2096150c9118195063231e416887fb1cc10c0681683010a3a095421e923906261db42a1871d1472163e33a852b090e222221ec3130602163c3918301032a10f4168877f0e6a410a2c7d02b2096161638e84248953147481685c91fd61b5c39182551fba10942f88fe6884b19d44399243055a487421283be806f00dc02680672025120e31d8e5884ab0c642c788970d7619020e9c1fb157e2eca098c1d3036100de20b804d0e9e40b409886c304aa3f846938d2b207240c436b8037204212a4241868d089a07f43708abf11062efc25384ad124a3bb4359826913b900de81883f1006e1612361c505206517c63cb843d830e0c6452e4131882e01347f285f1087a04c481944a99a86202c68a8847095212ac2c984d5116518ee6538f72826304c481d443d887a40ca2c2c483134d10f62c2843c8be3105c7f286850be218ea32bc2d118c2186231dd033205a0c041fa86830c76411c38d90428c77251c8ee87c50dea473c8f19009157618ea2f8c04d082e0c4a241d0390e3640d2189c4f705d6283c56b831324e110f60de85370d862f643e3843d178619640118482882f105c80b4535864a163c18c873f0c81105e20b804d07023f94588902d143e17c4232819505a2327220bc04d07023f94588902d082e119636d9008882f206428e902d08ca105c29a85f18e3a410a29ac6dd0d0a277c3e291dd128e478c8e78abb0a6a396c8218319244631e229ac94b24b219d443990271caa3dbc2a182ad1472111c25384ad1dd214266078064882f1b7434289df2006402c38e841688cb1a143cb87df17161d1c1b18740882f1f1420b8e50883714f42a18a8b2015105e911831918f2265a1c0c25520650b4e0ca831907024822154ca8b157e105a12ac067009904c60fe87632049019e2c48130809b40b403383ef009a3ff415482d30a123ffc12a8dcb163a49640f08019248a3fdc7fe8ffb0f023f5c72782270402204c5de42d38552019c1fc82d4855301347fe8067205a0aa47fa8c231ffe372c36b8c7d1fe21734921872a855301340338ffd205a1afc7ff82a91fe21c7c36b868900322d842ac8421088e129c57f922f0ad216f429a42a980ce118c5b0404da05a1424026904d0dae3fa469e8d3900ce0fbc0f0904905a640fc00c82a9248a397a154c71b129649644a391cf0cb62ef46448ac307460aa216ac80308350b4e8168a59206e0b4c3aa8e5e85a71c6c36b8d3d1a7207ec4a58c89148249641d181b1035e0aa616a82d3053e0aa2077c44710d1013628480ef0a3a09543908fe500ce0fbc81685f103c2013423287490dae2c742e2894724de24f450a82271caa39744338e590ade07f432b875c8e930fbc50a8e6088cb1c8401881fb044e1d24825902b14da4102026cfe50be240b4033850901de147412a804d03c200643df8b1d0b8a496442a8465004621a242ac2271cba39643c081fd0362204e59682d113811efe5c38e60809b) (ReplayFast.packedGroup 6 0x283c812846b208a405c4bd904288371b8c3b6902483af03dc3df86e30f9211ac3b687ef0cee2754800900d200e3f140058e510836075c57a900a81ef1fac07b87bf1de103de3f589d50f7e03dc4098f750dd640ea07bc7bf1eea1efc07b90090032213c72d84751619213e12981fb15022d9a07bc7eb01ee1efc80b86c387e61d2436148138f7e40223ffcc3911891fee01687dc8f93275480140f78f7e1f243f580f68e571cac23b47c98f7e1f243f5c5e907e60544986836d000e046c0b447c993aa402207bc3f3204a3dd477886eb01ee40ea3e3c9d520011efe28e814e88d71a7c3f743ab88d60eaa3dac1ff17f91df622787b88edb1a6c3f741818ad20604374443b8a7a2a2c54a440d881a47920a7c04f01da425207bc69b1031032643e888b1575013e02780c9019b0fcc42240c993aa013c07b80ed08761db43ec80c9019a2a6c7cb40cd95360a048a580631d261f2453340c98fb2004437190f1222e1df425e814f019a07f422885210946446c06485690f021dfc4c0911c818f21c443e80c681ef03b402786e301ee1db43ec914c8f3f1a144064793837e3ae23bec0631d051da64be88ba809f2a6c027843b01da10e48a6810308723ae43a4c6e30ef102f6438887d0ef9013e4ea87490eda013c05e87691daa03b44cf8ed68ed310ec21181d101da1da434792570d4a1be47dd476984a607447cc8aed0f2502f67c380ed133e3e2a027c43b08461da402780ed05561faa027c7690e9202f402780ed0f7e267c3cf4769817a1d243b68f2f0dd6455205ec769017a03b44cf8f1c817b10ec3a4876901da02f437c9118817b1efc21c8a97222e44743cf80c308a2148405e87b5007d1efe1f98a148ed31db487a474981da1d2421c8fba8e9303b43a487bf0f8e1a243b487eb8ed63d323b4c04f0ed11f1e3b687c708723caa3e3c04f1d2d1efe076843922311d2607687bf0eda1d248a647bf8976173a3dec44f0f7231aa3dac8270eae37b23cfceb71c561bac741476d88761b8c3b6877983f6113c63188cf11861ed23b6c06301da1da621c8eb88ec707ec62b844f01391d7e7dc8d5d1dad1d764bb844314911d262f186e3037a2d144438b5a887703b421d432d80223bda07bc015097a03dc2518689065a1072332c6992309196e6278068829f053c33b88c1002a12f407b832d0945053e33b88c124a203dc0a78bf88877199421c87490dc610ec4ea875d0cb631043ad465b83fa0fcc2538f4d22321d6c69282530052138c4358871239e20c403c80c1037e02ec75c827b0cb51d7634d91a888771b8c1f984c1094210ec530475b9e9a44643758fba8eab178c5a8402380460282395c2d114111996332868524ad199639587490cca27cc3aa89d522311d567dd81fd05021bac0db8f4d10fa21d40f192330982301c26780a5035e030412693008e9310e48ba4735837e3a82375c2530dd51cae8be89f3235114860fe84510f4223fc27d40c5828e05f401b80c50e6a40cc3908fe50a42091612290448a431c74290903b2086283c3b4872b10ee405a290c71d0e4240fc82481fd03c2283c80d82f71c1214844274735a0661c8439a9044871f484c4b74285850a47820f4cff90d464092062c1e9018a0dac3db8ff8818b40b42328fe5205a00dc0be814703d20e3c81d91dd128e0bec8f191e92466402448c82450cfe40cc812904508b60344062438f871e07a60be8037205a3f9481d848b207619fc232900905f61f1491981e88e8f1f7c545877923e90dfe4a382fb239e48cc06341e992463574062414780ce41140a3875f205a051c6f881e90aa600dc33b902d06fe1dac80b473f84f62ed2398c27b0aff4d745788bb486ff0dfc81241e983d20e3e398803683d3051c01b85531fca07f433b81e9071e413438d81eb20910e3e0a38fe50aa607f43af81e9a05a37c455e4147806e051c2bf817d03d209163508ff883d31cc4352867d06d600d44ae92bb03d20c14122838f04ba0a0a398c6a31ff115fe2a9857f028d195e2c380848aff2574168803505ee2a1c7f2455382fa40ea241c36b0f6d0f2e2678d9b1799051e0338037028e0f2a238c4710c910f2e2bf901681a31b6c33a91e705f62334411820108a200fc5f789d701a1051e398817d006e40b40a3903b20121b6c32b837f889a19fc33a86f51016479c29e89d70a6e15a450880c4828f3f94398817d006e19f433b902d090611342a987df151614f43bc854d0e8e0b443cf824d028e0dfc28983cb05262a3c5ab472b889a07f415444838f4619dc81f90070db61cac3ef8a8b0a7a1de42a6874705a20b7c1da8eef09063fdc95d926b04ee29fc0a385db0935120e33f87fb0e7e120a1dac6db04a612b41da473f8db6135c2d588cf03ce1d642164731806e1cc439ac69f20491cc681280370d463fe4816803702fa3f9439887350e32411239ac0370cee1cd2172c67d0cee1f7c545853d0ef21d1c16889c3266e0b3c2538363028e48a415e82e48e6b410c3ef814883af1f7c545853d0ef2075c5c9473188ca19dc398876b0e691cc623287308e6b400480a81fd0f8a248c5f78e531eda2c1477347318dea1f148ee894723c6473c4d3875b1cb11cae17d92330fbe2a2c29e877914721d1c25382d118c2051a238c88f08e2092e2a58350808b0114125417d806e1a747fc8fe5006e05f434c9045205a)))) (q (q (ReplayFast.packedGroup 6 0x55c3cf8f4d23660654655922305a2306c13b89850e263732332ca8b0a7a3ae40fd8abf13fd110e3ba84430f89026e1a285f701361d0458886411d4a440c8c186db0f3e199435f4741878e45d20abc6db03f603540ab84128d6b1f2c5a187ce8cd70fd40dc45f788b602622d2c3b516d2104a288c6db0de911c61f7925c88b7009410fc00b026a11fc60d821f01b60182209c6db216a234c46e9233102a24621e3c04f06df03b406243298ad2111c0a241e7899216840ba846f1075070e3b59116825f0dbc1fa85e7025e2eaa0dbca8b220905164d289a9107104be4c48144813306dc097804f01320314497930d0ea60b4417b81c303ce2a1c7dc41e7809e0264062836d030e04bc0db81c3009e0264062892f261a0b4407486dd1546270c3ef8fc303fa06c491984bd05f5070e0278099018a24bc98682f705a21d4c07487a3150e070c88b828103ce45cc0749117261a0bdc3d682531e9622041d88eb68387026402780c506da061c02780c5261a0bdc49782d1150e03a48df872122421b6c61241b7825e1b740278099018a03a4497930d06da1d4c16882f7036e2a1c7d8910d231e2ab443e887b030e479c9218941233a2dfc390856f088e070c27b85bd233614c41df853d078e45020dbd30d05ee24bc16881b7150e3ec20dbd30d05ee24bc1688a8722d20fc4074930d05ee24bc1688a87221a2ab41d888751d5e48cc47781b304a63d1a097c12f036e013c04c80c50ea60ca47dd804f013203141b681b7030e013c04c80c501d22a8c7e6930d05ee24bc16883b113221ec43628e44865304bc0db83451f510c9622d8721184106de3d18099009e031498682f7036e079c3a980e9064a44620f3c4d703cd0c9626b804f018a4c3417b836d0f46079c0c380e9125e4c341b6832509ae0bdc19490f508e22a340fa81fb08263a1a194c0e9065211c62b7912a865319ac89443258dba1f7c192881716d906de0278099018a4c34497875306da03a40db43258dba1d043ef83b90f9906de1a281870dba0bdc4e187df036e377c87f91790d6a45da0dbd1030db62ab49378511230904be0278099018a1d4c09741459316001a097c04f1f66026c0279191009e0264062930d01d20db449782d105ee443c556887d10f6479c4a081870622306c8cf87130e4215bc5bf8761088e26443bf8a2e8137013c1a2916a8133026c04c8325025e19040fd876d00ce3f347e58a990f3d04be04d8099064a013c0fd86410eda3ed40338fb70e322a8c3e240f5888e1812078c00f0d1e11c204fc9eb176228ea04dc0990bee391204cc5f7064a013c07a809b025e07ec3b684d702a603c41cf809909ae054c04f90f28133114404c409f89ae027a078c4d703f61db452c90f5013f07ec1948c568137013c19285f701ea04bc0fd814303a2311c0a282270eda0e7c0fd842308fa027c1408b6710fa21d48f388cd01364504320806708a245145ca91468137113c62b8a8501364bf204fc1fb21de443422785a501e22a1404f81b6828b07ec3b68a590289176e227898e828b07ec887884f16ce21f443a923322863d2422781c100220f92097ceb109ae054c5888e8681eb17dc192804f03a21d6c11380f5025e07ec0a18c4709d625944f9802d16a2161c93483510bb614dc3ca82f7025a03ec0ed82cd10fa1f0c4138041088e10fc5e5850d245104be3ad80f5025e05123cfc7190f891db64ae814f006905168b58143188e08fc2c392690ed614dc17b853d23322ccc8a140f58eb6050c0e88ea51d821eac623806712ca00b42c392691d9214dc042812517c23b1c07a878114a20514544475b8eb61db41ea812f83f61e7c43a88792466478c0e082d1059a25741a4812f22051e7e0ec81db05020bdc01a91028edb0f548b5475b87aa3a923a4c56911a614dc9008b548133026406347478b0e1ba22fbc08906490e3e1c785f68b9f44e42e78ea4864b03b41928fba8e571a343a340c783fa031a192c325009e03b48c88b110e55054e14086db02a51cae26b8ddf22320a040a9c0c903c6484c053815309291b0e347841889171a7c549432581da0c9424588e31f491036140840c864b013c24580ed0d861d24415919122321b6c14080b3064a10360fe872a864b0a048d58325235a1c642068c248e93459c8b981fd105643fc36d82810e5728240db82d125011b0e1a2882b21fe1b0c36d87491d420a043954749801204d400f847f18ea306a361c34522cd17de36d80c8891703b424591748bd307440fd893889170d148d4848b0eb512f6390871d1fa1053e17b82d1132102ce1a283f1141e0bac3468a930fbe1a7c44a404f8872013c059814f0fd63f82027c7eb009e02cc21c903288d72e7c574857b0b0614fa059c7eb0165106e1ff8403088e14f42dd40b38f7e3f94059841b0dc612f425185df0bed106e05980cd01661efc37183f3083611ac2f48f6d0502018c72981fb16ce21f48f38c07099e299c5db90150f3e406a2f4c6c3083511ae3df80b308361f1c03189d50e92394220dc3f3174a4092059c7eb01661efc7f241d78e3a1aea0a8c0250fb902ce54d80b281ef07ec3ba40b381ee075c2f48d3f07e605441b680b3000d0ec649783b12619075e3df8ef101ee1efc0eb83f30372405c3a48e5a83af03dc3df86e303ae106c12983f30372396c0fd903b1aba384443582f7120a) (q (ReplayFast.packedGroup 6 0x27e58888451e2d026e03581fd0ea6019c04c802516220fd403680c723ce209c04f8a570c8213ac0bf809b0ab2006429b862924f615a416885211d1232341d38e8a813743e487b809b037e39f204dc1fd0a421144522856912b60102035c04f0ea6019c1fa809b013202fc07a81c300d621147968a470ed501ae36d806d04a6295c32084eb02fe074c2ac80190a6e041c3a0811900d5074e8ac91570e321d020e1c39f228103d605f806707ea108c04d809907ee070c36d85a50c8221147ab8f590f3e1c647168abd03ea03d20e1c04f07ea026c04c81c3108a3d1a0e1c09b009e019c8ce83f7017e0fd421181d104a619044b2879b037e089c757847d03f602f4227877523ce2c3c3ab842a817f013c3a98099162202fc04d81d321e61a3c0e141d396220fd40e988451e3d074e1fb910d084601b42568a5709d605fc12582a903a63a12154c00b026a49ec2839088849707d463d8a96824303c405f809902420b940fe824b0db60b640fe8df71bf63d34513914d13d6113406391e710e628ec21488830b26135426884ab1166181415491b085cb02fc04d91a885b3094c2d1874082af15a41d340f182ae0b64078809b013214d44f9858716a219f429b853d035a0ce41c881fd07620b944df8f2e85cb026c29a8b5113e619f404c85870a6e06b419c81fd07621b6c1fa808905ca26fc3ad8f5f0f3e3d721d8c6db0b4a094c5f7915d00d60f0c38c83110692456c40d8c3e87231b6c0e891bf22aa0ed47aa8b050f563b04172879f23790ce62c38537035a14f44f98b51047e14d4588929b224243d40fe8339137e3c8219cd1210cfa12b4201933705ca22ec46182d12252241492c82cd0d6206bc2cd8709244903c61fa809900ce0ce436d80f10c0619044228f3f1e821e7c0df8e2881e30ce41fa809b013203c44228f3a81e3026c36d85a504a644dc07884431d450ce6588910285b3055c12582d9017e026c04c91a90c0626fc7a642d9817e45d2125cb11017e44620d6cb510ba6161c26f824a82af013c19c8b11221e048404c804f22d6055c12989bf1e91055e0148e1105ee0b2c2c389690a6d048605f804f232103d609a800b1342269432f85a90b5e1bec48040db9e3e329c74240bf962206b407a8157017e013c09040bf809e026404d80ed018a0ec47608025084624bc986836d196e062416882f7062223dc98289910bc20e440fa800b050602fc8fc80db00ca217c52684e882af013c0ab812181da031449781212619055e0ab809b009e0b6487984130db61f248ac42d9878e026c890415781ea055c19c804f0cd20b6442a8e908cd3031c8f3809b0132013c16c8f29194e19a420991468cd307442b78b7f085a111c267866900ca04ec62982248673026c027919882af013c0ab833905b243ba19cc04f06710b6606391e71476148c4f5415781360264027914102ae104c012919d001604d423f872b1836466c06d8c7705b103d658880f48fbf19cc3ef460383fa1b6c129860317dd1f263908741a3ba0bec8f1923312310ce612980ed1c2224d406240f581ea06b60a8809882af026c02788551d5d03d63a081ad109e02643e486db01ea21a44df815706723cca434c339227903d604c80f507e226fc43481b91c4d21a636d886904a607f41e18bef06921c7439084f722c121a604d809903723a5207ac6db0136026489b913d1d1e07f4390813517de3c9c395866901ea44ea3e4c04f21da2e1c42a8e7c835b06b43a0c04f08272b4c1b743c7895a1d042098873163506b643481ad109d06de0fe8bee835b026c04c81ad078e24bc1b682d105d606dc36d89610f922e1c7198e31162a38b23e4cf3b1e822c5479f41b7836e26fc304cb871c4906de4b08f18835b026c25683c7125e1f2416882eb035a2e1c54b86091d1106b62569101036e06b2427c84f10d3013c42ac3b106dd213e027916b170e3ac22c7c6db21e90d9e1b3829481ff24c433a409b813603a404d80990b1e0fd42f38b4923f203fc981458f813205442c7482b85ee24b22fbc6db18d1163e2fb809b0b1e20ac04d83b1013602640278e7d1d221b6c497930d05d60bdc74c871d068a3a3c4a5852b24de2b2a2c7c5f701360264027858f07623a0c756892f0f92295c16e88691c55163e2c783b10135163e04c809b109e215474386db125e0db43e482eb0fbe21d438e858f084921d64b08e3090ab026c04c88550f9224bc16e8a57068a38a4434c1750022219e571885d84ee03641414855868a39fa427c04f1d6120ae1d88e92902f15a417b89029027002c0ba8d70836f14f42a181b68a57251c90e91e90a5610b23efca190f9714a429792048f93094c1b684ad08261d043e3c5bd10622ddc0b347bfa39e1eb69198956813702640a8809a8edb3d340abc2530885026e588809b02ae013c04c914308b61db2221c1fb08851db61fa86dd0d0a203474b90f522ba190436d879f22b51d06445887118d9026e588809a891313ac1a8409b8e82055c04d809908b612242d283f50cca1d6e4228e2e89130fd436e86851d0e203422780bd225619048f38873225212243cf474182ae026c02785f71d6219962ed80bd83f602f20abcb1102ad051646a84470ad2473c0a241578bee026c1e3914d078e013c062919102ae4462098c2f7059e0b2c1a482d1026247920abc6850dba1b6c3328eb92362) (ReplayFast.packedGroup 6 0x188c83486e7038a09ec53586288c47188c314c3811cd5188e02790a30e4607fc535827b05023df433a8a1323ce20aa280cbbb0ee50e861d0908c888b140422243a1874213a484a43a1874242320f5c64103d50e861d090808c07019c84243a1a12a415c1d087dd0742013c2c38c4720ea4274851844d0c061be43748ac92141180e02790a307e6427483a844d000e39ac0ff806712fa428438f89468bfb1c7c57f85f797622f322c3c6df114a15c62e885d912ca148636f84dd0a7e12821d0c0250742007c73543a1809e1be484e90a321421c7c184c3a1128d0b7e18482de89d3179453144b181da10fa230c4ad143106b625686a30db606b221fc1e9006d101625686628473094c11c43ab8d22383a0d1c94b17de20540fa81a285b349bc49d423f85ee28ca0d6c5f7126207d444581a398e22aba09ec49b0961031e36b91b480af031c01485870a6e015c271857107560b6421f40578b0e14dc063802907e208fc02b89f30d36161c29b81bd035a031c014813c80af161c0de85370c1606b406381a300ae10121d5c587018e00a427186af075615c209ec2d505522f6202bc587018e00a41f891f90df604f402b8460880b2f640c8852084e71b5c8af423f83122aa20d6cb110eaa06b4139806b047e4232139c5870eaa06b413990d6835b08fc0d686570b0e14dc29e81bd0b7a031c1f8840509d201ac42286db24f23c0a274c6db0b0e031c29b853d037a16f4139802913ea0fc427492790bfa1c644228f148bfb161c13980c707e221147894405880a01ac83444058b0e09cc85941ad8b0e031c1398537035a08fc861806b20e90c3e16d830f08090b7e16f82ca8bd31c7c8b145e78f8a389a2a4c549088917560098daa8ba710d48464107820e435a2dac50720c5086610c92668b531b7c3f74577895a26da063c23f018d0eae21f85d90755154638f8550896b12d48d044f980c6391207cc6df0d0a277a063c0c7185203e406343d58bca229207cc02d01f23bda063c0c7211a27cc33e858704e6031c37c83d5233e435c8cc806b03fa468438f8abd096a1cf427c45518e32469207cc9f30a8a176400085870a6e03e43ca4505805a3bda26fc5b50d9512d636c910e88cf49d41c18be717a10f0e1e18fd50e363f42063c23f018d103600d86e104c624dc01c920b058227ea11fc23f139d0f2e8b0871b22c9031e06383cb00d61d4c623840d00d6161c4f992690a6e4a7417b853d16661d1c735440d900641d21e5c6f9081a3df42068fcd096a103426f8419018e12141e191dd0f8a496c2c3802d16a214dc2de853d0c1613e42ee84950796133c21f87890526117c2338e3a89f3311c16a852087871c641e1440d881a12d426f440d896a031c20685510aee174c8e390a10a0a13e22bbc48505a915462068505018e12d42a891c7214213e627c894b0b56269c89245058dae472a206c0c7096a15dc2d484eb081a14122e9c73d0cfa27ca2d4c48513e619f439e82d48aef031c2bb84350aa2141628287190b47252c2d590688aef031c25a855109d6103620682f7059e2d445a3926889d71b6c36b912c881b103438c8c25142607f4890440da25213ac206871f2385154624289f30cfa1cf462385218b0e00b45a8853717b21d1c15445078db61b5c8374505890a429c8358e0d0b562c7227cc71b238a103489944eb984a284c0fe9122896b12141ea445d88ba44c438c913288bb1c7c38d912e8887156c48444358dae428a023c26f008d106636b8fce818f03d406342b9860a0c3c17282830726270a0f7c2b903dd10160dd881105050f0e38f8fd2818f031c1f8858713e600b433e83c3188e1d421e1c5e717560db498687710fa1031e37c83c3090a13ac20284550886117427c8693164e155c2bb8435018e130c20c4405878612142c3802d16a214dc2de853d020e12d416a8404896b2d4427585dd096913ae1e184eb09be1152275c10709d3161c29b853d16a216f401683ca89bf156c04285770d1a283c1758dc8896b041c2c3853716a2182c2de802d243a133c21f87890526117c86143cb8796487222ec4550bfa110a22ac45521ce1c7c87444558e361c648754443a18e1c7c86244138402116464040ff895a03fa202c2fb243a4804267843f088e100486143c78db63a321e1c69b13e50666256819880ef1c8403b43b58e4211721aac35513610ec60d385e883d71a340f542f98d260be21d3c4bb10b10e5e25d839687330d4c60f4391868219c21c2c05d167903c632a80f084371b8421e414d896a05320efc1df04350ce6146838486631b7c60642e5a57627ba16cc5af08090aae36481bc855318cc38542558fae1ce2125c6990a0908ae34d8254844f12ec1cc41d38e9e11520e1c6e71149066636b8da682931a340a4417f896a08aa035c1a700d5055e18a87da8243066456a41078dae439207ac6a3152103c630786230a71031e52d85d50aa102fe074836e813f1c74852409b859a2b1416740999e2e329c73e406b809e048404c80f1084601ac476809b013e031c05f86db00d623b403383f5013219044228f311e661e7c42140c787ea02fc4228f28813f23b40fe806704a60b640638e110db620c417b8d1105960b44198839f05960b448a38dbd1d22190441c81572289026e078812100d623b404c8b1107ea108c6d6809b013e02fe51382ab0ed5))) (q (ReplayFast.packedGroup 6 0x3d4c2278253143a46ec18a8a0f12fe074c33e8628804303d40bb84d303a212c401084d302ee074435e80ed205a00dc2e2807704891af60bb884289a700840bb802714de004400580cf09a6210c07690090e461af41828ee88d7b1b643918a1d060a19d477a87f71c41134e2698b00804303d40678027143a05dc42c885f01da07448169009087e1af480b80211005217e0bb865490b305dc537801910ab03b480b484f83a212c2421c0ed208d1d0688f8f53035a465a182c6d90e8107be0138a61002205d433f8ae314e6056c1828283051607bc06c40c7818e4642415c4d320f912d627584b4831b06342f541a58c6a069240dc0ed201120660768036900705f472d80d120751fbe06b800900c116461f985908fb703b482247c981da1af23cfc7210e4646323cdd1ad0e3e46ba3b8d1210db247023b5cebf0e3e3af237bc1d314021c6c8dd42118d3a084226fc4df0d991abe3908723239518ee7a8871f1ea515c68af86d921e914d633e873c8a030da43db422b845614d2233c6df09450fae01786a3062a119c44842a980521b9c27186a918822f8c8fb86f7055210247e243e98a0223ca153c04d16220a9a08dc3f514c20da4073811b1eed0a9e02687990ae23df415384d7086a121485184d3243207ac24a83eb213d0a9e2b8804d211a134c1f4833303861b9c39e8c490d5e108c16f85d907ea259452985410b3614fc31d82a68d5f1abc0264571a1461dac83a84d307ea06e473585710ba61e6c0f587708f371dac26983f5009a06e483a8e6b214615c42e9836909ee1dc63b8909e8ed7134c1fb8c6f0ed51e66370873c8f031c4437e47718e361d822b8c04d09a615c40e146af976a480c19c44f18dce13c20a9c5bb02a517f637085bb04521cec25d86af0ba214842a584730d8513c6349855715b22c9c3c3814d0bb229a2269d095009a1b8439e8654879f14b4297840e871f113c31443598dce09a42608b1f16f62dba186c2150d3a1b9c61b83fb15bd087e186828283371b9c1b48189038a0d6465b842e819f033c14784d30e5a2ed419d928882a7245439d80e5872e238427840ab8dce0f3c1ed829b1735013607280ab20d217f403387531fca41d40cd8f7d071e423426b8153009a1dc482b419ba14241d41fa8439211a1b6c3c08ca7003a3c0c2568641043e427c0cd909c8f031b6c85090751cd6113c4cd87190c82427a1c7c04f10a62e7c82b853d0ad249f43a8909c860316ac1c788cf06011dc65f9909c8bfb02ac1fa81bf0156019c07290751cd6113c05590a30d6217f48504761889e266a3abca650eab0cc42e885208ea31a7435f474f87ea2112281c0271439127e201842d094e133c24f43858ad228d20daca9100560c549ae858b188e048c07d885302bb0c549ae82cf18aa0b741c2837081c717941fa8a6102ea058c08e8cc88157039483480ab036a4254071871d0e42427c50f90a081c71b6c83a80ed1fca038c850819515a60bac3a790a281c703b47f286db20ea15bc68a909d01c6427c21283b508c216f48518b031e05038e005813501da3f94242801f20ea283c17584f702b611fc183892f0216228c0828283000e428c2b18f0302ba038c2e284cd095a25e20dac0ab003e06d48464217801604d400f8a77042e140c18d8a7900c11b2e39187212151164636f8898815703948349075212a02ac32a8e6b0db6164482b86cb21422b4c0ca90a305d61c8c3a7c5c5084a427a365c6db089e2dfc4dd88cf213e49bc50582eb141e3df449782f72146077446b84ec8157425432a908d20d203943f586b1211a1fac851872320ea39ac22784230d96415c16f86a70e9e42842b78b7f1376231446588cf213e208c4a0926f1416283c7be82f7004a06240ee876104f602ac60c474fa0ea065417588bf213d1b2e51686ca8e8f15a418a81331732063c096804103ea4d744ed833d18aa0a0a39fc69907e61b7c959463f9842315a072c38101c90c2626b898281cb03948348a9b1cd6423436d80672142195c82b8a4f14b2427c84e87190611039684a83810caa39ac8348a9b211a164482b80e5144e3df426b828114ce42740f3c01503cd039654d908d0b22415c735906907ee108c7818151053a3df414b84d70502030c4f08c6f01c916460bb8967145a3df485181732141055e39f91e480430c540108a1d026a055c41c863f0b211ce634e881881cb03945c08aaa8e17137417845598ab24d8a37dc71d0e46429a365c7b121411b2601587dc8caf317c3b545bb89761e1c32b45798b162a4216fc2df210115361b4805485bf0b7c84643a18a962d5a16fc2df07410d0e5eb854f05ba239216fd0570daa013c358834305be1cf423e4343809e4274358834315b611f632a909485bf070c2ec833306a60d7c1f98dd90d1a1a9416f82830fda097415b87010a7e1e242a68bd70f3215e42dd434380ce013c84f86b103861b542e8834307d20fcc83a90a1089a1e044b281bf067e39ac23e81ff161d0d0e25d8d0b06861aba358d0a30db241a2357c39711c22002338c59b116d19a62a789268caf0d0c48a45f7889a17dc68a43a187424232311c0ed20590e8631183a10cab03b47f24623a0ae188c1d046298f7219d2311d09d009e420485187230c4641d42268d1523ba1ec42b491e32142061c18c8adb0692240c83492851ef9188e02790a30e46) (q (ReplayFast.packedGroup 6 0x7c44b3822d0a550a1e516821503e2055c258912a842f28b40f88157233d0856516821503e3055c14381f1042e1af4192421783e215bc143872102ae05cc2ac84b50f6234542279199042e3ac22acc1f106af055c32d41f1850e05cc0ab835707f612d407a802b22d6461c2028f3d03e219fc53043fb82ae259c4274287850e055c258435795221a8c88186a30e42055c29a848306ae0fea19cc94b059e496419c428782ae0a1a1abc3eb230d055e0ab8fbb02ae05cc2c783f315221a748d483571e9a1e4c12985588b1f055c88c81ed8dce2b6c0f6458d81ea45d21fdc94b24b20c54167935d06730ce42bf43c79d7229dc8d441e9945a3f520abc15702e607a41fd8a2d0d5e0f1c8e583570b190f1e1f9856f078e1b6457f844f060a06fc3fb43c7862a163c5078ecb137647220f6c02b062a0ccc9ae8339078e0cec0f643fb945a055c0b983f307f644ac18a936b141e3a1c4dd912887f703b41f9936b15b6411472d83151376283c821422d8e462fcc8e241e9945a055c0b987eb01da411418a8a910ade283c34e904316be40ea0abca2d03d203d43cf822d045e37f40ab4235846a0b3a1e3c501062a00ac90a833907f607b2116c0f52206140456e421581ea46120b9c6c9229a1b247cd8a2d045a1b2410a882b078e01dc28084b502e615948a34173a28605cc8af482b92ce215210ac6c9229a28b4364822d105601dc10a915f21ea00ac1968859860a3cba10ac2150b1e21642b8915d22aa321474b485995b62152415c7eb10a901de391807690071b6c75847f786ae38ba3edcddf23211d1e75f871b1d751d0638d8b8c86730c540158339067a3002399c0ed20121b64823472b8e461c847ea470b8e461c7489846ef92ce12d235ec4b50cb703b44b382448b1b0c147af44b181da140412243c781da0912186c30d0dae0f1a186ceb50db23a020f9c6d903e300ac18a81f103e607d413d872315064794919858c842b0c5410a830c87d71b5c8b5422d845a1b2489c43dd81da3952116c3dd045a320c2588191005e0fc487a83eb04a62e22258d14d0a020a66076817c845b0a641ee822d050e45321c1c27b049a090a143c1d10a0212c2116c02f0d462244280831518be0a1c6008383139208b21eec0f907b90fae01786a316c5085610a862887bb0f7414cc02f0d460fac448831514ea0a621eec02f0d4614041ee83e309c22f3c18a92030c530ce416741d381da44d20cfc19f11c2074a2fdc8c30bf516d628385b50db2424a2f8cf490db63c8220cc4191f6516a67c786d91f9d06462d481908baf2a2c8d8458f87e64daa2b2c4d70a55105622784148abf1b64765436f86de3b822acce19166e26aa29dc4bb0ab1134e22885f0848b07440628037205a051c12290331eea05cc823438589ae25621b7c02b14c10d5e015832c85e7111c37742f182f60a0a172c2f311590ae61ed9088851f12b447a4211870a14e205ac3f50bad02be89480a18db2472204dd3191805008607a809b051e4a7c010409b8136446401080a1013620ac0578027143a46cc0138a910cfe298401085650dba084462f80b4815f4aec3db935d06ae02ba05ad2bb016a1b7418a935d18360b444ed853b15620b0443786ff120e1f4c39991b0816b463c8d586db0169028604d80a122e902d638c81568143008495d809b07e61ce44158a9b0dba1edc9ae80b506ae02bc269409b804e2874050809b0042159417282b922050b96390871d23110ae601081e91566055a0f4c7eb03a22a4407681e8846b4d741a482d10c5106462c790ee814302840108967103502be18a8027143a083c109828303da0cf49018129032202bc32d40b5a6ba0b4454887b70afe06cc1458807049a480c52a80b50f860bc2114c2e50572089e62a89288143026c01080a106dd068e36d919e8143009c50e80210fd6157c3ed86dd0422009c50e87eb14de4aec3db8c5f26ba0d241ab82d1034615bc36e824d04a6089c0508de51eaa309c79740a1a37a3d743d080a11d8d089e11487c3044d068e16881b310da478c11a827b176a084c00c80ed0345055e4a592590f6e4d741a482d102ad08460138a1d0d3a084415c8a728c53252c92c8157836207d40ab436f92ce0dba04dc021054e41843148027143a421483d86dd0db61c842b2908315221a7483f8917120e026c1b6836e8acb009c50e856504221caa314c7eb1601027e390809e8b531b6c8a1456394fa1094439852b090e2c6a2afca8b0abe158c29085df0e1514ee0d982531e962ef471544d390e245343be8eb883a7089c59c819e8347405c8228e5b1376410a03bc72122c900860138177004201dc4df84d30a76033c8199119143a031c0e9834f0b523d340d681a30e3645340f091b08b53031c31441d3818e465c3a091bb1ea6454c0f081d3034514ee010909489a701dc35185a880ef033c2698177004201dc8199119236a009c6ea853b069e28743148f4d0472205458e91b28c5328747a28c2b130d14ee530867f1521134e010882a80ef00840bb882b019e29bc0058019004e0fcc5308dd500ee2874269853b21fe3a0c6c5911d089e252c57f88290e8d14ee8ba8027143a14ec38f871b26be46da29dc027143a0c144a58e2b1ea220a4227874715fd134e80990f11e5645441a7853b047101de6ea8a6f0016006401383f314c245ec88f8ebf22a6) (ReplayFast.packedGroup 6 0x27422081e10032443c34783ef225a44a43a091f91f1d110604e8c7d2205027625a81e1013a079c14cc723031b1c748e4409d813a0dbc220868f00320a6423a84710d9e063214cc3ef23f206340fd8eb1171a39120c6c94b24de2fbc5b38eda813b078404e83752446063420b81e7a3621c6c8da418d8992276434781e7031a0bf41b08276813b0dbc22082990b42111c1f782fb1296251c411926f23d210a442285a1088e276475c81fb013a3eea220c4b509d611042369174888307841b784ef09fa45ec8bb8ea108823ce227ec61d09fa07ec75c44fd9f76272c7a644ef8b42118c8ba44eb87020dbc14c8c7d00323a941f781fb1e7a47e41298d25249a3ea214cca270032011c14c44b18e461c748c544838e16447c38d911a88831c6c2b6443584f624b2212d1970e36464a0c6c019123a3ddc455818c882f03b420b4421884210940fe880f083110968d5871b235d108617d8a4924661d7a20ccfbd0e363f02122c0190489102e261846f0b390d5e25d870706ad0fee38d8723212d097e34b801919b60b9c5e985d50722097a0ebc6d703ad011e1f780468553015c154434387b20d0a007c00f0b850f1e0178b52835b15440d6415f82be0b2a1cdc22f0fb50e2e062904686eb278c37b4339803a1fba190c3f323f103c633080f0862700445f6405380a603d216cc02120a900be0d3802e8043008407a425789fa194a0ebc7230625027e7be809f042e425204fc09f01ea415a05fc68f0715027e1539081017e02cc04f40bf813e02fc27b83690ca902fe04f86b1141641a204fc0bf054e027c12b80e91601011e53085a1099205d4047804705f902fe153809f2106095c027907b20c21b6c0eb409f84ae02fc12b804f013e418c3fd907301da0314115930d05ee24bc168804f211e42441a2908b155a0b64666409f84ae02fc04f82a58db641a204fc22b013e168a13ec22b013d095e13e82a706de095c36b86fb054a41c423080ed1dfa3f742a68338854b09f41b782570dae1bec471907508c23c0a12bc6fb214e095c21a90790a86118433a8f0510e603b47f28403094e266212bd0791ace35ac283906f08c2252c1408a4923ca49bc91e8375155a0a941cd832104ad0e2e263856111690056370801486df1fec0f6427d84fa1bec35885a286731bec84390610db21aea13ec3390df60a9c1b7907b211e09f4076854d1fc909f68398543045e3bfc70285d312962f3413e80ed088e3f940168535038a2e1c220827b0816399a1b7c2a721021b9c07a80ed1fca00b429a8cd1038a0f8c12e829b091e04e45ba435783aa13bc25d83a70c4a1f540cf83db23ad0ce61538a9b0ff641ea180c31910710b5607689ad018902fe02780be802b1a3c00a84c900aa09a421088b10e0a185c1c587e88557135c90e4287877e16f470b8b1a848b18bc425829284770bdc16442358a9e2402116c6d70611085e02b81ec83e31b6c26b830081eb03d401781ed854e42020dac4f7210504ce38d8faa805f00bc37c813282af3e2471c877b1f1904ce01781b50ea607c40ab81ed0af208b47cd8bf326ba04cc1688569046a3f1c7db87a10b4a085a11ac1330ad24d741688bf307ea3f3c7e1871f060a1e844e88eda845b015c7d442179dbe18ac72441ed82ae06d42808f8e83d33eb438f8fae836b00bc1fa8c4700560c549ae882121b906b68d1871b234d057e29b864b0555055e0d6802f02ae1d4c0af822f0df22a44099858b0ad21bbc18a82cf069206d448688c5119248cc8f18731047506d65f99199233e468457f844d0cae450a0afc02f0df200bc0d681570ea615e428084b5026615a4887912b0b9a44b2099c315059e06f40af813282af00bc62381ad02ae09140f681ad02ae06d4117802f188e4aec5f98a91062a317c3db8133240619f462a85690cae0a0c0f485bd0f86085c11a857f05620adc37f4217a286064420741e9805607a20f9c7190611055e0da822f02ad06d60178c47035a06d4122822d03db04cc2b481f3042e04cc2b4831518aa0b3c5f981ed046b21ac92c91e90bf624348cc4217a286457c36b821683db07b4952857e845b120c5f9831526ba04cc89082d10ad21e845198e86842f172c207415380ae054a0d6c02f00ae06b410b41ed862a480c314857e835b07b40d6802f00ae08b4275918722060c5438f8234845b07b40d6802f00ae461c18a935d0a021b5c38f833883db07b401781ad0ea6311c95d80571622440c0158a9118be1edc09992030b4a19f42bd85831e7a09dc24d87050f8607a60f48538842f1be48c241ed805e015c0f641f397e60b520f8c657005d07b632b9138835b00bc02b81ad22d507a618a8b96836b00bc0d6c1ed0369055e0da802f805e3eec0ab802f145a46ca0b9c0df0fe9055e0d6802f02ae05cc0f480c72322135c18a91b50e3e18fc42383c683d306b4017815702e6464426b84831bbe2a4434e91a9089a211c20887190a7a175a0d6c58d005f00bc0f981f102e606b410b81e9145a171436b8723062a10945078fd0842f0ed47e741f386ae00ba0d6c1f102ae3eca017c1f11f5205cc0ab81f107f6085c116802f035a1a8c1f881f306dd08b60ab81f107f610640b9802f143a1cac1f8821703a203b421f850114c21184769421781ea3e8a10ac2eb113d07c6516821502ae085c0b9828701da091426b86db1456))))) (q (q (q (ReplayFast.packedGroup 6 0x4c617d9233026115ae3a387230e3a3b3a276c46d054d13ae008817515c6162a26ac6cb1b1902e605c800f1f361aec05c800f1f361354236809f00d6282c4fb407780ee454438f915289ab11b404f806b14161be41ca43cb8e3e1be47cf42b58df207a20b9c15b02ea2b8c141827702e50ace0fe856a852b1be41e140b989d6003c05c85a28257009462a82cf0256240c0c78370817344e405c83f3052a453442283f300d601dc4a592591e5e094c56181b91d2d0a5605c83f300d608bc0ca8319030e00941c388210b99095e61e8282817302e48a1423f831208fa05cd14d00d60f2c11781d1004a095c15a80d722ba457c27684cf245602e409a83bb052a0acc19c42b580d6457c035822f03a20ad48ae416182c2114c32342b589da03b426790170ee623cc15a817884af453403583cb00ee15b412b87c51d39095e2e2806d0cde198c26a806b00ee19d492187c51d36324464a82570f6115b603580770b3a3cd42b68e9c8b3b01ac03b83050bcd0f2e8a6806b08da0f2c2eb8319030e0d242ce8ca70cfe17522cec06b143e16722ebc72322bd0f2e50f83ca8bab03b44a391e5006e47a421a4065928e284c8f491cf03ea0774032827b088e1b4a2d1c00f0b45173623f87a906e1170e39087231da113f6236865487f70fec37d909a89d7294c00783f5108a168c1e5c06b09f90e561e583950bd1101e272918b0e3e46221d3c3a7080d139e27384ea8b4711b4117846e89fb13f442c915e8b3b13f43e28e9688df0134838422395b22c9c2ab846d03a2088c3a2846f0fca21fa2c7cf610e363d722c6c7c5060a3b2a2c5d22302b605d442e45799a1619342e884dc82b31b5c0ac452f88b21184297921686ab47a41aa8817136502b651f80ac84331a445918b9106c608622b0c54311a115661b482488aa340b42a884ad1c410ede1b480e7196e0eda2a8d02d0cc639820b3c36902cd1536878872321f502b600980ad185e05546038eeb1bd1145638e8fd28a0f00345e345018a862f3451c8447094e1ff227fc71d0e463d9210cc6910431047608e81bc880f101c7b243958e4a0e521d3c71b0e323d9a170c2e11a5906ae00d869707ea1b7c1d38b0d0d0606ac35b8bfa83bf1ebc01c81df0de108661418271043113f68af871b22b513d6792871b1e4513be33e86cc872b1c641e5436386c60e52024c0491f5913ae767871f1d99139e38c871b1da1139638c871b23190e5618882ce86bb0d741ca8782891f47e471e44758fa20ef40b244698d3611a42fc848f09e9084610881bc866b1b7c19a84a087230fa428a877286ab47a48e78acb18ad0cd625b83e885eb113423a42619f421c6c7ce413382663eba11ad0fb0e3643da0a0c1410cbe08d2042c3f5002e156c17a80850216045c003411d823a058a0e3c4d72271046600b82e7038e336c13086770d160b34165835321120464088835484c3005c1738391038f17541308be50cf21a2c0e38849048e0b2c19a8ae118950e4666d8c7f05db005c17683910399132630c871713f619849258c0a893b04dc8444475889e3a12219c2e7059619ec00b83ed89fe228a0d2c5c524f105e647b802503121e0c0bc85eb0c661ba40d240ad88660fb460380ad185d026604c8f8688db1a444e74451895a02a2194c32913ad072e13881ca8867301c6178c351a6910960c480250245003e007806b06df1ddc1b741d580321574659417f82fe1b8c0ea84bb0c5e177c24e44219082072a205d1150e364442007c39f001d0ec67a1871b1e7d003e3bb800e870345ec38d9176801f2a6c007437f81da40aa0cfc0ed1cbd003e0f0800e802b017c212400f801e4644007801500bf1c8c38e91a4802b003c1f7801900be0dbc9228014831b14f42b48093246a1ba200aceb10f8a1b541bf400f801e079c007836f0702031c3e28eb8801f0a641c0800f06de0fbc00c805f23f2005436b87c50ff63a945108e44813b03b472d40159d9607f41f7801923f202742288fcf033e00547b0409d8ff6461a007c3ef003247e404e800f08462a8433791c0801f02741f7801923f20dbc1d8818d001e2a84337918087630dd4391822b2301063663987c51d81027602f86e10032017c1b783ef23f20e041d8818d0e461b5c3448b8d013a39120c6c18d0d12102c36a8b8d0f8a392a205cecb01da02fc0be43b18702006437291870dae1c8c3e28ea486ff02fc311434f8e7a2062122c40b0489067e06187ff13ad02fe0e2836904f609241268784813b252c93787ad05f5017e3bb80bf0d1e00640f0809d033e078402f8483013a0dbc1a7912086f303b41c5434f83fa12d41bf41b786f21aca02fc09d03c202fc347801900be067e25d8b0d26c61394080c19f17f60f6c3f4405f813a07841b7805f096a04040f3834f076206dc7a6410182a2078408087230e3a470c7b286eb1fa504063478101036e248c76d4101803204047e143b19e962fbc23883b0869f108412984e712463d2a080ca490202094c5c68f468203248c1408a49247a094c0fd8f3b001e38b202fc09d03c20dbc00c81d1096a017c023847503ce252c40a8fbb12464a148d7834f2061017e02f855d0992168400c83ef194e231c23684330a32023c0ba8101059a239c60e447583c20dbc00c8047082e12d435d87c5070203b471b446d9dd6329c24044419036446204eca9b096a) (q (ReplayFast.packedGroup 6 0x11b404f817b03e2138c236809f145203b413d88f31fc907c6236804f00ae0fec26a81e38d3e16420bdc46d02f5065e236809f00e2065c4df846d211a078c0f8846d1e0610140fb41f188da423423681e303e23c0c2b0909e83e307c439181f788da02cc85141f188da09f20f1c46d001e41d20cbc46d00e205ee02b9094821b133c5b8407182f601c400e80b9021a1aec00883f300c61f14247418192ca1502086c06b1e7a0c148c34079875a01e205cc0b9003a01c40bd81e30302065c035822f08da252c92c80ed0566283c17584f7075a0d2403c82050a7a093451c84a705fa05f481140798022242403c810c830314740c041e3803a01c40bd81f103c645d20f8c0b9003a01c40f8817a832f07c40cb894b24b207dc8b6916701da150c8168a39002205d42538095049a29245618fa310263a7a0fbc19703e2252c92c806b03ee45dc8c580ed0cc6409c25382fd049a29245618fab10263a9a0fbc19703e219d4439917501da0ab42a184471472129c4a592590d761f14752850902423dba0f8c197030301ac0f881811e6d07c679e8461060a45ea0cbc19703c70fd43e286bb1f52329c752419780d63cf437a8181860a45c20bdc46d03d901e60bd837080e30074038818100f105ce38f8172830301ac05b818122f6287c3cf418180d602dc38f872302e7287c8bc40b789620e0203cc46d20fa1c8438e9085143e420a038c0b9003a01c4529806b00f2101c3a786f880f301ac1d8825300f21d74099407980d60ec42d2858722e21c6c8b64071803a294c23690830e32180a02fc74f013d007605c822f08da00741f9804f09da017c8ee91e300e2282c50782eb09ee1f141a483ad047201e476d832d002206041b883db02f60b941c4817280f347748f184f7069208e41f981b90eb501c617d8071032e0cb403c86bb09f101c61f9884507e606e4038846d009e1f142c380750b1a03b471040718cea0bec05b807103c60cb403c86bb02420cb47208e470a8628e425386df0b2d078e038819788da013c1f987c50d7606fc70f83051c9501c61f9884507e606e4236804f0f8a01c203ace2b060a3afa038c58d1c5d017e276801d017201d4038805e82e726744f2407182e60fcc038405f80ea11b4027805f019a0a0450482d108ee018c2b5405f87e6211402f418180220fb20b9ca0b08da013c064cfbb0e463f3a038c1b9108a11b402780c900ca01c2064c46d009e032475c87231d95033620c87230a29017e236804f07e606e42b581fb00be032636f877c80eb11b4027822f00ea038c0648a0f09ee0e340a440c980ea0334236804f02e6032414a417388da013c1f985db02df019c0a5c1bf09cd01d60a58a5308da013c14a846d009e2824168807504a6163a0a5c46d009e294c0a58065074d052e52983f3037211b402785db00ce139a098cfc10e3e3efa069d1b50e3e46ca05bc87323ce17940de85390ad214f424f40a78c761c8c3908f6680e33d843918f4c80cb222c438891880bf21c4692858e803b02e4276801d00be0bec919867500e2004406986bb02623ac40328fb2810705e471f407180be01ac053405f80d601c402f87230e42287c8d34071810601ac038813d143e30aa041c07109ee0d240a580b70016464427b82eb0292156c04189ed0219052e0fd866501aa3d1205bca531d59029e7a48305234101c603580150097019c0d6401d817213b403583f708da029c5058a0f05d613dc17b834900e209ec346801d0f8a012c50981f5016e03b429584cf02963b6c0088aa5143e05bc09a89a1114605f20b7ce4b076a39220a5c0ed141e0bdc5a587c500d611b40a58065143e05bc479817c82df3b0c1da8ec4829723cc0be8eee816f029c00e8a0f05ee282c02587c5016e052c7dd40b7879e3d340328eb8803b029c035801d143e1aba00ec0a7141601ac00e80b7027a3f0438f8a1f1f7d04f6175844303d502de053801d14163eec2d28eda803b1a3450782f709ee0d24038827b075a0bac035822f14a605cc008816f154a287c3b5801d01ae48ac09080b706e2190c09e417389ee0d2417581731d72002c7a6825304720a3c442417383f603547a6416f83f6113c9108dbe81a707ec22783e50381029e0c080d30296029c008806b08da1aec3e28fbb01da05bc922867f024200da0b7ce4b03ae391a053c947239e47748f186752426078c8f3816f0aca0a0452484d705562c5c4eb80a717062d9c55689c504a2093c310844b0892065c1d284ab03f2336441b416f80d6012c76b8edd03ae3b820a5c1f113362af422381f5134a0f1a090c17305ba04fc45140d383020f3c090407983f61052025c2fb246647748f18675242620c41298bef07ae12b403c807b216a08e456181b303ee1344069814b0bfe0df4025816e8243251c8e7806b0f8a04c40ed81dd03f207dc13f812100ca3ae429584171d8d048609084610a563d7420bc5430b0a121c51c412185f648cc8ee91e30cea484c4188f4d04a612b4182807b216a08e40d98e03029617fc1be8120879f0fd42d2876113362af422381f5108a2694717418180d60604391871d03ce13fc20b83cf1fa5105e03589e309d6105a0f3c4ad0f95060603581e70ada106414084d70b56032446781e30b92243405381810ad515b603581f11f9e1c6c7e541e780d6079c03583f50b4a21141d3c067074d) (ReplayFast.packedGroup 6 0x26f42538d0b099e08740524129810e01440fd846d07f60284126807d046603dc0948469219a097436a8a9b21861df443881b3038a0b444da829a8253014401887aa81ef08cc043807d00a211b41fd80a1049a16a41f58ac310d647a441291cf01ee37f43b18a9b0ae103de028846d07f60fac11985a9010e07ec050824d158621ac8e781d90502209407b82f700fa11a40168771056204b4094857d0bd90ac6028803b0082030c22384591e4216842b84233810e01f423683fb0142093411983eb01ee0bdc2128903056216b42f68dfc8563014404380a1049a2b0c43591e901ee0bdc21a87848467066c03e40f781ee0142043c07d00a200c423680a1013e1fac3588269066a138c0f6407d80a200c423683fb01420fb4119809f0b6a0ff4775808713e201f41f240879dd60d741588279010e0d9c3c143fd88da07b4119c23307da01ac25a43e587ca0aec4f843ed846602fc1eac46d1622174a119c46d07f61054859846d07f603a408340a187da11b402886d507fa1fac35883fb07d607ec20c800f0ae202841198dfc8143014423686b10daa0f546ea83fb07d607ec00785710db211a4282822b0ee200448e584591ec2301412980a1169e1dd220cc46d07da0ff43f583fb07d610640078570883311b41f683fd0fd61ac402883fb07d607ec36a83d51baa10643b8873f08d244ac6fe856f1376113c27d8b4f015d106602881fb0daa116420c80af0d1a0bac16582f7088a38042a4441980a2116460285432256288c38643fd87da12d44b3892f06da0ff40358417a166105636d90d687fb11b40f6809f07e2483407e878287f705dc07a43ed8daa15621f5c3eb2165068e0d1912a87d71b6487243e591e6304c4f843d7819e0bbe0dd881105b6185205fc0510daa02fa119c77d10e221f4561823303b107c602e802082770d4c17182cc812704d4005853903e2024a091c3d1003e0c1c09d812917fe048a104c0cf0376098c3489211165e0ff41eb88610412072417784c887af1a441318a3d18150f3e00b8430871b003c74943818976152c3614127860e049a028c46d00a10d960078e8e80ab0c1c8ff405180aa0f5c1c680510daa033c1b280ab013e0e041e78eb900ae020c7528e97128a3b0462683e4871b03b41c643e5914a29944b28a530a8214fc0b8878087af0144067836500c639da1e7c06306c90e361b280631cb61b5439e805086cb0d94005838100a21b5400f8b9d071a031a1d8c3eb22e10d2e153908680ab014436a805506960e9c1e78e5b01da3ae41d888a4879f066c02843a195b60aa21a5c10300ab014436a836500aa01b409fc00b0e7a10f41ec813e80ab0e041b2805106961b5c02a8f6086973d2402ac00b163e01541348cf305120e841a543c780ae03b406343b194ca17441a18754874f0e943968267085e13621d2d21106962cba1d0c42705ba20121c6c73d01da088209fc2dd027d0d961c08eb10dae3b2a1adc1bf1c450956236804e80b30d6c1b240538fae095402c805287032c44028430186c6306a103c0ed21a50146028820708da013c035908d00a2081c236806b054909b61fa880c844f15a41804219801e39f2103c20700c612d2028c051070211b4010843900a20e04236802101ea1b5410388a50ba21764290831513f9082e7458e851cfe3a247418c271cf9081e2af8e8682ab081c13884b30fc62952028c38100a2082c36b86db02aa44b2105c6db1d0d063e18d827080a30e0402883a082ab08641134051874a0036348838d001a082c2f9805102aa09b459189e70416003421081350636063c86e43a5896a089e07a92bb062a083c11382ca8743200c740438d8d221fc21c4c3a10a6d0ae60fa82d105721c3a1c0d0b31cee1b6c03190d6819f033c07a437d8042413a09fc13f21110c3673d830d00463a321acc00f1d390b960f082ad8e421c74873429981da3fb2147c46d20ee43e403581e322c909fe236907100d644fa13ed1790e3e45ea128c673003a362a127c46d20fe01ac8c0422f88da4184035910883ef43547c081031ce907c63088bde83cf06fc74f41a58dae06920f1c6d9004505ee49f90c882c316fc3c540d3924e19a42aa80d3052503962518c330941034e2a0858081632c1c2514083922a1cec4cf85bb0bfa039203acb1f0982301c5b7835901ae02c2011c17b03e201c403a808301a61aec0b080d3129649640f18023158603b412684c105fa3dd2011c0231c89078e06981e3170e39120f1c1fb17de3b6a0b0c0d30d76238c06981e3170e05820f1c0d30f89058671f84611c3d034e03580d314160a62069c06b04561caa041c07500e2015c0418de31451020e0bd807100d6020a03ac07107e200a453080748107015c069407580e205ec0f888fb00d601d407681e30106138c7e285010f8a01ac2c68e211c620624479877302c2283a041c06b00ea078c07687c51296205404b80570aa238bc23082390692020a0f1c5290e461c840f1806503ce21cc20181f70802129c2718fc5088e1ff20fbc22b234d078e02b822b014d01d6035805703c61f1403a41e3805201ac02b822f0ad61dac0f181f6845f015c3b641f780ae38ac3b58ead095a019434f893083e301c4471807102f6003c0f8825303ee244a0fcd259121d07de0358057032d07c60078f2e832f08ac03b40d38456034a0bdc071032e))) (q (ReplayFast.packedGroup 6 0x15c0428f8308da008c04f8f8900b6014c2548557164e1a4c2b4815680b700040428f8300ae008c7c4846d013e021c7c3866500b638e2043c00100fa02147c1846d013e008c7ca84a9044638e47c9871f0f89021659880f480a70004236809f00463e1c4768f8c803b11b400e80f5001e3e1200ec01d1f5600b400080751f0a11b404f801d1f56015c01c80cd010a19f44a5805324b249bc7c88b8712ae391a042c001003a3eac02b80751f0a00e4066846d013e3e741f8894b24b249bc0298f9114c23b7407f8fb50dce3bdc4ab800b1c8d014e000807500463e1200ec053003a28b47c2401d8002021c7de8f9d0072033433a91e710e6007472389b30a4627fa00ec039003a02147c8401d8002108c00e405380a63e440508f850072078c7e940a1800203d40438fbd1fa215bc25e8f9d0cea479c4d98e470be62a9a029c001010e3ef47e8856f097a3e7405080391f0a03d433a91e71366014c72340a19fa600047e880871f7a3e743d883b5089e3ed40318e46810f02842368086814301f414a4087800203d47c2809f07ea1f1456640859fa63ef445c8369030e3f441da80631f6901c6000805700e211b404f807d1f5e3e847ca88ed1f92092c1e187c513362af43628e4a80ff11b404f407d80ea00e47c14051800217da01cc46d00d6027a01ac69105b61ce40aa81ca805708bc8564001800200ac01a84b5082e01ac23682a5211900d603f808500d6000401c807d205a014401a80ed018e015c1d886652285021600083d4807300041ea807f0dae014401a800100d600e413980ed018e015c332918680ff00ac0008b11020d00ae015805d004201663a780f4805701f462f802b0daa01fc06782ed002e2fc424c81bb04c6016426481ce80ff000425a8001006a01f40c885f100a201fc23286db095a03b46ef80570ea208c432091032242068c89488831176241402e84d320d101fe03e8001205a03b400080350322464402b8751010a46642fd925906c6017460d81ed0afe0a2c07a40358142131c261803500fe07c40434059837612e402c828d0de1021e043800f00fa253a043c00f0142131c261803500fe436c05084c7098600d40f8807f86a215ec1c44035801e00d201cc00100fa088201ac0350002041a01ac001006a033c25a40358056006c24c80350142130c0008051006212d401c840d0b72193c1c980cb0966120418d85b6806b000403e8035078e088201ac00f07de0004043803500fe105c82b801b174d01fe02b807f004100d623180a10812021c34783ef00021b541a684171dd600d41b581df013d021e02b8001034e021a050c001001e028425a81070ae6033a050c39f001e000403e80a1205a02bc0108206815f01f4000902d015e03b41cd40af800224dc03e902d01da442a050c39f001e01f4050893708ca03b46ef40a18002021e03e802114f60312042cab321f901d602e80f48003000407b807d00ea37f402b87331ba901d603a800101ee01f436a8423010a15c434784bb122a03942868661029a0e5c2ab80b0810b108c028800101ee01d403e86d5010e128425180e50a1a18d433085ef010a03d4358877907d5021636a8691010a20f2043c0510daa1df443e844f000203dc03a84a707fe22ec236882523d216a402880f50d621d8c1f54075800203dc02886d5153615c403a80571bfa021c25384b711be133c0c084a4810f000407b805100ea015c6fe8a9b0ae21b5425084a31496133c2a08c2d0af62eb203ac0f700022a6c2b8802500fa014401886d5064201d425384bf01060fac23686b103f6021c6fe86a904d217ba043c051089e1da41ff4083804a05fa03ac0f70002375454d8571004a01f402886d50942128c5258c410162133c6fe860f0efa30b44388543015e1a3438286fd049a2ce403a83eb004202fc618407580a211b456186b080ab11cc08040019536000407b820900ea0fcc03e86d500aa0a0407691f90156021c86d823314ca0ccc4528a53010625940b8823d0a7e0762043c0f700aa01441048075000210c40f6807d07e647e40558233010609ec23b82d1138e4222041c4d90fda124202ac5050003020c02880310002015407b835704d2082403e82a90156021c03a86d5014214fc19882931a1e05c44dc81d904ba08740c9828323fa04dc084421d95de0d7c167408380a200c4000805501ee0d5c134807d0552021c02b86d50d1a2ca4400821d014214fa02ac0f700fa014436a82b101060a04076835d061601548ba877d2299015607b82090156000403e86d500a90d7607b82090156000403e86d521b601565328c4706662294529805512ca0d7c2cd853f050609740ec430b80a21b5418542818412014436a8ff905020c2e2368c6b03d90ac660b83a68503014436a90250efa405a134c4e11059020e25d86d501ca020c33080b084131b54104423385ba0f6424e421d8daa19346e980b083b31b5412388b71a1503de21c80f7005605fe1f980070253005c01040f784aa01f47fc8129099e05fc07690db00ae214c29e80f682ff09544cf8a7a8253095403e8ff908d629ea07bc051218630b486640c38d1e0f9c0bf40bf8616063a050c1390afa1e52043c6d512d901f603e87eb01ee028405f8086814311b4050824d07f601f4043823301ee09a409481af10e221ac419883100a21b547888f830186) (q (ReplayFast.packedGroup 6 0xbac06c80390906004c04f82c3057e24740b182c70316043c530867f0cf61b341d98bc903d2082a15ac15b02ea2b8c16e826f0505044616381111eed08d60ba8011046904f60ba8ae302b6004416588a3066e0a0c09e8235811e0aec17e413d82ea003c08e813702c624bc484860b114616cc2b3853d0046129c50f8d8b02fd04de2ca82ca823b05d4074836902ce3ddc31c85eb0c16183448482fd05c6096c1db41178132003c01190f10026417c03590fb0b8a153400881171f0e098c48d90ec822f003c04c80230026417c035854d019a037e0f48e7c8133003c0118485002601b41fa80570ea6046c09e80df21da417c11a81e9047a026206fc011173a037c18980e3822e14da06fc011173a05d429e854f023a05d4571815b1256121409e80110b7a17740c88293094e023c070806705060cfc16e83070e5204dc1a340b981c6046c0f7801300ae435c05c80de83df004c0f780f481bf015c87e90630cca04847404093a4660522030c01f026a11fc00582dd05c6107c1418a7100c2111c06f82070a7a024a158d0d7095a0ac415a90b70e42198c0aa90b90b8e26b47f642b5a1ae12b415883f10d3e2a4c33190b882b3056407684691fd905660ac8c7d2155056686b84ad0d4e015c857834521721c8c2e281a502b2068c29e88d921c235a44aa84f705d61d341a487d302110ace85782b1852a4382004c7f500860022155c8ab16990aa62a1821c83f3053c0fc81b6854b16f47858b031a6a43442e290d6852b150c146c71d02fd0a0622681aa84e7069c1d589ce84d70fcc1e4400180020aca011c001004502e600080b880cb00040324269800214ba131c0010555026e000809a84c30004535424b800215920f9c00103e50906000838e847b0004184423980022f5211bc0010ac508ce00084128463000411c422f8002266a111c00108c108860008b4a843b000493c420d80020c92104c00112a1081e0008bcc840b000437a41ed80022bca0f5c001191107a600087c483bf000455e41d980022fba0e7c001170507360008a408397000485a41c7800229f20ddc00112e906de00082048363000430241ab80021ec206ac00101a9068e00082408343000440541938002103a0c8c0012409063e0008d428303000468a417f800228e20abc00124390556000922e829f00044a5414d8002245a0a4c00105f504ce00091dc82630004249412380021252084c0010f75041e0008236808b01140df4101800218fa02ac5bb0dbe12ec3c38a4b0e760e5c1498055070103fe0008a3681ef00043b040d781963e0a009c01302ea0b9c21981cd1146073c1a0826b06c2281416440cd808a329a004c009000e011623680448197433426b90d6818f0a5c1f883f3053a3e0c1f790bd15da071c4b840c5854e414a002c00507de0fc46ab8478817f000454f40af8002284a04ac00124790246000894c808b04840228123060e031416540458d02025416782cd06220244022824881230fcc33f8121006e03b40008095030e02bc01183f30cfe048401b83f520ca01ac0484095800202bc01183f30cfe048401b83f507e2025405f906521fe442c035911f0b96024418c819518aa0dc494883d32412031c2b4840f1f15024600083f300460fd4885911f0b96362c91784a701210256002868100120d7c1a9828301be096c1238135245902460028009026a11fc13b8091012a037c17840af87e619fc090803701da0fd405790da818f035c0028387018a201c5608282818b0cf419d8338817f0fcc33f8121103102c62418a1f1b1502be33d867f0fe20082050c72b0261021e0008674810b00040db40718002251a02dc0010f65012637c80890091014e2f980f4809301240298f828093012402b80f505b601c434e820d09961a2c26f805b0cda1e2428b847b0d56063c0d0405b953a242c3ce4053800201f402983c308da016c04f4053800211b404f805300b71f14722405380ae016c236809f00fa07a402981fb0cca02147cf871f1f41021659384f10ad20214168899103620bdc43580e723d2280c17c4085913e1e9416640539c961c7c724404980923e0c0078052809301f407a82e900921a8418b82d2809303d4029801b0d2e00cc16886490a7a01c400e805700920c540424049800201247d34085800203d4029801b0d2e00cc32482cf05b61b0407d853d05a2015c038801d00fa0f0c17d8087010a111c1e68b0d094e3ec45508a30810f000407a805300361a5c019864901f614f4168805700e2007403e83c305f6251c8f4808503562a8421440858002236c3b28e4911e215a45cc405380a63e0c07a8afb00a60c547c1407181ea016c1878b7880a7000403e805708da027c0298fa703fa0ad455e405380a611b404f80871f3207f4042807103d6000402986e7010e3e6403e8fa108da027c5df83cb1295021e236809f00fa23b47e480870e3e1be47e3408780a61e64236809f00e223b40f5800123ba4a3403e8fc900e2014c19981c3069216f43dd87d3029101c603882f7010d014e000802300ae014c7c44087800202844a391cf03b607d404340a180fa098400e846d013e01f402b871b026623b47e44087800211b404f8057128e1f148e784f318f6390a038c00108da027c00e82cb00e21c6c17d923305a20fd40d881bf18110216236809f01ce053c44f405b8002) (ReplayFast.packedGroup 6 0x45609c81151622439438d806921ae04bc7888205028f0544861412f822a2c44872871b019a39dc07b8a272185045603490d71f060454872812f03e6311c50b90e2822b1c6c11e40ab819a3c52034c14707ae436c529816300d20f5c1e7843921ca438438d86e702ca03fc168811504da0f04055825d04ce0ccc1af821f05950456034811500ae0f5c35283c0822b058c1eb843921ca438438d8153079e059407f814d12aa045468592a1094e16f40bf872f18ca042208ac6e7087201a40b4805702ea06140728579022a10f20bac497038505c6373883d0c9905a625b8711107a33b20b2c0570189058e1eb90e102a610e4872871b049a056c25384b702fe14f429b85390af62cd20adc15b0c9902ae37382490a8a056c2cd84b710021bfa034c0ab12ca01a20adcd0b0dce091c3388248815717645d092a080d31a141eb843921ca438438d814f24b20f3c19887550a7e17442a0809f0156342c286850f0a161fa4381824d04ba06bc0fa815b018e01a20adc3d70f55054e1eb853b2185051e0a3851d05de00820a3c33306d2253a0a1c3f31fe206fc1208e4e8283065409ec2d101fd04e652990e0826f1dcc1c883e90a321ff2098c51d04a1049600481788243301c19a405580aa054a08ec71d21c1001600180048237003c17241178016050208ac65f068504460a39032821f11b47f24053819a014a07dc71d046d03ce02b8c7a81df008482940e38dce1ef206cc46d20f903461ef814881971b9c02d404f88da013c373827d0f7a1daa063cbe904ad030686480ed00123fc205cc64f02e214e2052c0ef040d028e02b83f71e2a3c3c22684010a7a2a2c8708719036203dc0fa89928127006c4a7408f804e03d2046c24b1f0500d686581b1219d006e04783ef07f2023495d87530042006c01a408f81d21fac1b68009161226b43a9808f004601ac77d843b20c64194835905f0e3a12b40bf408f8ea60db45848021135a002449782d101d243840479051217e42ac784871d01261bb2047c0a50ea60db45848021135a43843f590d7011e0024497930d05a203a425684511e1a028c3e980b90ecd028e36e87cf0f9a028c37e83b9057a0cba05cc75306da2c2401089ad21c200243f590d7014a12b4786871d120e0532052c75306da2c240108009135a438407487eb21ae24bc16886dd0172008482890ab1e121bb412980a50f8e21c2047c75306da2c2401089ad001224bc16880e90fd61b7425380c721ae438405c905121563c243768253014a21c42de88310fa2221c03d816b011d02e601080e90fd6435c49782d106da02942de87d10f9e221c04787d302d602e416c80c11e19031e011806b08764194835828d20bd030605c90af04a62c2c03240b98a861e343b340a5804204c44699233014a02e43768f0d03463c2205cc02105b2068c82840a5a15e068c85540a38e0a1bfc2898b7c81330fc40ce408f86da059432281870ff102361fc892f261a0db436e808d0fc22b4c00c808f0d4a09142f087d1077a05a2047c0190dba24bc986836d07f21a3c0468ad30fc2075404782ab05261f4423a83bd0c7a03cc0168124811f1a3c22f84c3155502364e1876f0f99011e38f80ae8087435c01190fc8073481c0914013849a1b842ac400983de0024009811b008e435c011800f017243ba009c01306d204747bb8cd109b2096c13283bb196e0a0a009c00903de004c0ba803900860b4416e82e305d6011c86b802315c6048483190ef221644441418e810a8608d40fd8ad0808f1b7c260832d00c6165a021c1750022228c02386df09820cb404780430b2d011e0f780090072435c09e802321dd00e60078a9b21ad00260048039114605d4165815b15c60cdc14140098072228c008800907ea271a004c485023a00e44848235094e0f841e9853d001207bc0ba8011008e298409b90990b7a09dc06c8191018d011e01c82cb022a228a01cc17505ba0b8c5718283046a00e409c804702ea058c0c5849a808f129c2428047007216f431680990c3e18e431b8f77058e03442428047023a07bc00482d1002605d40088143144e246c04f813111aa234c41992330146318404640a39f06121406080cb014602941d48183219a20244318865041a22844b583030fe62eba068c485008e16f41e984a7023a07bc00482eb21c20b740ba801104ee1fd406c891b01823e0c065813111aa20cc0528aed0346202204cc60d0bd604449864047807203ec00880e3173900e617182dd02ea0c4c01c854f15c60a0c11a849b188a17740b140398626011c0228038808f0b740ba861305fa2b8c13b403985c60b740ba801110ce0c4c17580110072011c2b3403983de002417590e10026027c242811d06260b8c16e81750022199c2ae85b10b5e20ec2538ae304ee0a0c3fa82bf05861b4401c90bf215639bc860871d01a2246c85d4039862616c42d3800903de3e0c29e801100da106c0c888bd24b6073c48d82a521910026242801302ea0044011800f0132047408b815b15c604f416882dd05d60a0c11a84a700120c4c29e86130ace16c42d7812104ee1fd406c82bf0586027c3688a97266d002604c8023090a047408b813d05d600440ba815b15c60b7414182b501b200e42418235094e00242de815480130ad4004800f02b605d457182dd05061fd407081390022246c23d8023023a)))) (q (q (ReplayFast.packedGroup 6 0x33e2368075008e013405186651d0e0b3c1b08c5505960b74141871314a613a403a8047014600d41fa841f0372012406b840b019e13d206bc46d00ea011c026868505a200d407f822f049a111c27786188147011c00790f480f300d402384f705d6283c2ad807880eb01d402b80470046440a047c0352496166c166407588da04e402c813926ba04e45f9813900ea0c5462a407582724d7c02380751ada023c07a812704f1023e0238d6d05b609c494c83af176901d603a848501172a4401a80b90cee19f452a86190e0a1c5441f839f099901fe1fd807d80fa00d434882db05c22cc413884b3050607245da8a9101720adc045407d86c24a6203ac03d00ea015c01a91711e6e140c8b7871f00fa11b483d407d80ae011c18290fc807b00f42c3807e807b161c0174035873e11b401a803d00fa1e8c0238057009a008c015407d806a00f40b2403580fa01ac01a803d011e1b1c6a389af0a7a16f410e90d6811f190401e803500fa01ac03686dd00364384047814d040a241c86b85e3173e214c35a853d0fa6096439b82d10c360b2a047c06b21c2011c38c90b70b4a10e486b407d807a01ac8614035811e01ac01e80351e121f64051807d21ae015c85d823d00ce294c862871921c1028e3a78f08811f00d401e8047009500d601a808f013e011c1fa884500463bea047c035013e00f41fa88451df100d601e806b15fa19048708035037a2e7c29b85bd21ae14f404790e300d60fd438c81f301ee06847c188451c46116c787408f80d6435c02b90cf1e161c643a780d702ad00d601e806b006a435c3ec8f10806b00f4035857b09122bf432090e100ae00d47858f15038e1c640f9887301ee3e0c051845b1c4500d61fa88450ad201ac01e805700fa00d429c85bd0326433201ac4c5007a1b7402b80350cee023c38087110d49023e1378300806b14cc262848500d600f4870804700ae1afc180826f0e2a038414e82970a360b1422381f5042200d201ec0f50a064aec04787510dba0fd45488677021e0f6c09781f525120794157821305820b4417582cf19821bfc5308349094e166c29c853d007a38bc0a38f2e807b011c02b813b028e11bc068803d21e9051e0238057266e0134842908318b241fa09dc04700ae3a5c99b804d1cc904be07a810f024f0a2c5da410fa5761b7411441078e364382071c5d90ea9031e94681328113094c083405fa24e1c7c892404ba0a2008c82f4047808e031c034800f14a6456a023c069008e017c063804b07ea02240f4823d040a012452981b9108a38c2044ca530111031e02f80e300d207a406383f5001e06fc74b40e3818e01a402f872500d6019c0c140c7818e1c94044c04700be01a43328088819f12b409740c780d2011c02f804b07ea07a411e8205009219ac3ad408980d2017c03583f502dd018649981b9108a38ca023c06100ce01a4007805700be01a402580e305a20b2c17b80470112031c0f48205019d022607182d105960bdc044805f044201a2023c06900d644dc89e913f03fa011a071c05700be01a404481e9029248cc071923b226d038e02f804b00d2015c102923b019f3a8c0228f3a8113015c02f806900d60222063c24f0e3e45fa030c06900ce0184007806900be01ac02b80890a3a01a4236804b090a031c088805f00d6015c0f580cf04fe3aac02282051e85033e0258057136e129c2e7804b040a033c02b80451d49033e02b8f3c818f01a402f889f05a218c4034805f00d6012c02b83f514a600240ba81bf080e0814714406180ce01a402f806b00ae0184044ca53080d018603482f701ce0b2c02f81e9011201a402b800f018e018475240c79e4e01147474089809601a402b820501120d92048c0e705a20bdc0d983830121017e034846d0096015c588834b054e003c529907121061c6c043921300be3bf40cc81cb021e16f41b486b880bf11b402f404b88da033c15380e300e247a4025896514a60ccc1af86e7114a17642e8813b0e7a01a412a80cf00ae14840a3853f188e342c0ad8171099e097421680c7050615a409340e380ce294c02580cf00d20614071825507ea052a0c2c069009609545298183801e0e52025c0cf08da012c153417b829e4964000404b809601a400791428097012c0bd8069019e077c0fa822f088e2694758404b80d2294c035804a82f7294c034806b009607a20bcc00f00d1034e0668048819f015c067806908da41ec035917114a645b438d81e907ea079a067ca5302f2015c8c180690dce095406786f900ae139406e805707ea06fc75240cf80d2095402b83f50372033c27281e91d49033e1998399019e034a0bcc46d042d037606e806882eb015c1fa81bf1d1d051e0a384b71099051e373806903a2039440086f30e264844597835f0535045673087231cad03760a487bf00e1033e33381c30ba2037414484dd183901a6067805d00d1033e067806980d208544a7811480d30454034894e81d3002478840a58012388a034c0e921c21c74052806921ae43942e281d704c6051c7c1411980123c22052c175005a01a408c80a5087e03b408a40a582ea0fc408a806921ae03a429a90e50e461f748618dd921c2150c0524115822a436a08cc17504be04620bac6e10e7a04540bd4163895a0a520a9c4ad02a9045608a813980ae433201cc039085904be0e7874910ad) (q (ReplayFast.packedGroup 6 0x71c14a91e72486129c21683bf099e36c203fc02f004201a41f980c50266040c8f18e6d23f213dc008835b069208c2023c02f0206011c739406f805e040c738804780420c54023405f80be0fcc0dc8ea480bf00bc02d805f07e606e475c405f87e61c842b7805f0dce06e404391e710e6490c076842d099e342c14388450722397422983a680bf040c2b787210046021c07691e71ca210b4267812080b7016c007805b00be00bc1f981b91d25017e1f9805f037203b40cd8e5280bf008c1f981b91cf9016e1f981b9005e0fcc54d8e6f16e60082027c05f00de09ac081804f00b63a6c0078e7880b7121416f805b004607f41b2802f071a1c8404391e7029e49642b78095085a09ec26781af049a484407688f31ca1016e7388e6f005e39cc390808723ce15bc21684cf1229013e017810300be01bc03f804f1ce20a04739404f805e017c037810300fe008c0278e7f1d060bd40d5404f805e017c0378103090a09ac16f807f0dce0204750804f00b502061408ea480ff00bc7548ebd1cf2008c12a8e8b0b86032a032c87300c901f68678023220d01e62b7818080eb0a3c862406f805e020a02fc02f00be040c7428eb703362cea033c0692161017e0118485012e0c840fb802f0251016644588711a4a1bb41188089064e0dcc1ce820280af435c2e385c5087e006c872405190e6484c20185270395012601790bf01da0122000c05500a6014400489ad0002088c7924001806611b4028800900a6171402b8133029e496c92c81cb1df6000478f405780a6171402a84f70692031c08487d305d61a1c705803300a2014c02a80090b8a11b450782f720d207a4103821d015e1b1471240558066014c028804b8012012c87a846d00aa11b42a181631df601ac79285c50266081c0eb925b088e3c64091802d0219012e23680090096015c8338f1f224601ac15485c5224d015e004846d00ae01568358f2300d612b402a4057810e21cc0048543052a0cac11c84ad0c123c62025c46d03a2012c0bd90f2806700bc01981f1215500ce0298051005e002401980211e0e12b41588057215a26b4175818f21ca42c40d283b50a7a1e9c85b40338012005c173805908a200ca02cc0170cba017402bc02f0565015633182952261014e017911880a300bc220404d805e07c2024c1191fdd011e0138c30807b0b5c2a3878f113900be529802e806b02ac73c402f80ce00d401780530046115401e807d009100f601a8053004600bc22a80f50b0e01d4023804d005e015401e871f006a1c647b28053035a16940284055806a014c011802f00b2115201ec035005e00f4028c39f072900f603a8047009a00d40298023005e115407a8051007a3d9a028c075008e013401a8053004600bc22a80f50e363d8c01ec5a500ca06b436f84e9114a1df4071811709cd00be017803d073e015403f804700a600d401190e500a23c2202ac03d073e014c01190c3009300d4023815c805f00bc029802300ea015413a805721ae08f4513804880af2bac07a4055807a014c01190c3007a00bc02a80b50091015603a823d22850146182846d009500be01e80350b0e01540298023218600bc07a8bdb139d00f603a8051007a015c5f98053004601d401a90e521ae03dc116851100923c440668e7680af1a14029802300ea00d41fa86df0d061a7487280f70266478c02b805f060a273c0b24057806a014c01183f50d0a1b7c341869d21ca13a402b8d35098205a42e8808f01ca01bc066824d0102393a02fc05300463c4201ec05f007a01e47aa80ad00b101e602f8053004601d407b80631ce900f60298023006a00f4872830508da059201ec03d00bf4664029802300ea00d4102805f21ca3c3c07b822d01a639d202fc20508da01647aa405380be011c85980a300a6003407a405382ee028c029831500f227f43ab4079819a00d4023800d062a2a449ae8c55041e04ac13c858314aa022c3a180f1095d014e02f8053008e01e48594053819e1a1405c80a300be011c1fa871f21661a7402986831e421b7c102910e8147028c05cc39f008e43d2051c075008e02e439280a301ee3a1a05cc05f006a011c05c90e51cda035c38f8067216d035e03a804700be0e7c07b90aa81734d7c03a8047073e43dc05180f71d11028e02f8035008e1174516810721c901e6516912a80bf0e7c03c805f00ea014403c805f08da0744023817b009501e601a804714a6028a02fc05f006a011c03c8a5306321172051d12d0e3644a203cc2f7073e02bc0fa8079054601d4023822f21e901e603a846d008e01340f48e8680bf017c036807508da011c1fa80a300f2419c0ef81e9152e036c024823d00c6443203cc07900ea11b4023804d03d200d41658c5501721a1416880ff049a01bc06b80cd1d0d035e03a8047009208f488740cf808e00d489640a380be00d4023807900ce117202fc035008e028c06b80cf00bd035e02380a31e3e035c89280e1008e11b40519067059e31540e8803506e20f441e98225001e077c0798a9681c3011c236906700ea13a48868a53040a448c87981f303d201242388e8481af028c067c58902bd028e03a846d008e013405180cf01ae077c0f4822f03ea111c4d28e8681af00d40238a5308161cfc22e40cf819e011c051900901ae294c023803509ea12b4896848d2251035e02382051e41) (ReplayFast.packedGroup 6 0x1ac01886df0482003401484e30b821aa45f1851f0bdd009e2718120804b0fcc00c81bf01bd0066021894f0086016c0048043004e003401280190e4600ac0a7881521ae28840198d731aee012402c80888067009486b8027001a010c20281d7076a011c78a402ba1ae01a4019401987de009486b8027001a010c0768ff9003200d48fc808c804b00ac01380430dbe015c02e805f0e460094872405f80da00340a1824100c6029202ec0ed0085015e0158a9b00da0122015c02b00ba010a015c043012643940158069060a42ca015c04301da03a477240278056010c013805f21c21c7402b86df02920fc435680a91e12026478a81bf1c46216c0768f0f08d23b9202fc02b01f200ac01380b3141e13dc1d682eb00d21b7c3468099112a1f9c07483708057009c2118043034e03b4074843e804f00ac870806521ca010c013805f00d20564033814900de435c01986630d1e00642538161083a0bcc736406f80d2015c861854304722e1c736402b8086009c02f806902b21a340f08b8700550196021802700d2006c14c405f80d20fc438e87230e424384872848b216d009e021802700bb1c8c02dc09321c901661298149036e0764919839d05420a14376405781860d5a028c22b0019011e50f90e0806b1c7439190e1135a4392015c0692156019c1198e6c804b006c7fc4013895a1f7c111400d805e00ac2368021006a00341a48047004a014400990ad04a6244407f4035805e00341a4846d004200ac8648721030e433a006c02f08da00ac0238021004a014400990ad219208c406a8815006a003486b8e7107e6080486586df0d0a053c39086830d32433a01ac02f08da00840128051002600ac85680470462222c43980352176094c86484ad18ce100c29281b6806b00bc236802b004243240f0811d005e11b40158047004200940288013004e42b2015c023005e00d400990ff08da00840158723004a0144007822321d900960128023005e11b401080c080a300bc0098f1908da00840118f0a808f00bc077403580460034017801308da418473f90ff03a200ac39181e8804b00bc00990ff01da0024801400d80c60034236801321fa41ec03581e322e10036031800d21ad004e034800f005e45d400980ed00124092009c02500263cf401a8adb006a11b4023907b06d212b414a81b4808f00d4034804703d2088c74f805b037d011e034806b159e1e7a01ac02f00d211b401a804700d637cc028872306f10146099925b0396188a023c46d160100d62368b010dce0fcc01a80dd01da06fc72a403580d20954391837e802700bc03480d900d645ec0098035005e459c1f9806901b207a439a4013805e3ce40128013005e01a406c806b22f600d60b980b6802700bc256848500d20364035917b08da15dc0998155022220bc2de816702d6004c03d4025804a1e648084025805e074a002c02f006e01a402f8025004200148678e71215a414c39080cd1e16009e12981f8800b00bc01380250042011c01b90d700be01a40028721216e416c01a805102364312028c065106900160178051004e00940108047006e435c02f8005006a021c439883508e24312002c471005e008403480cd0d4e03b47fc80791e1206248559051026a1ba40ec81b903ea0012028c02f006e0094010802700be39e40a882811cdd0096013805f006e011c02e90d700a200945fb82ad21c2021c439805708e201a4195807480af2fdc870894903d90146023803700ba435c02f8e71019a11c402c4027804e00340138471008e00dc86b8051004e033402f805900de00d402b90c480df2fdc87080fb0226430202ccf0b2176015e5fb816321c101460178027019a017c01b80470042435c02890cf1e161c8423890bb095a015c0aa4051804e11c40178047006e008486b806900be01bc85b905b1b26363c01a90c5095a014402c406f805e008401b805f01da3fe4017802100be011c01b90d7003643941da90c2804f00bc02f8037008e009c0108e7921ae39c40a88e6f076a03ec87282d521c1009e02f8037008e009c86b8e71004b01bc737802502d901be73c80fb04e5009e02f802701da05dc18a8c311cb1017e017803700be0134739405f801a010e01790da801b00bc0068020806f008c01b8053006e010a027c02f0ed5010e0178eb9019a01ba01bc07d008e013c021805f01da00da02fc00f00be3a5a01bc46d03a200dc0be86a480fb011c027807d019a01fc00483dc80ff1c84236856f030203b4004855280fb00bc023804f00861c84236807d00fe3a7c733856f00d60604076855301030da4092407f808601fc7148b11095a198c755407f96220ed4765407d808e013c021806f83721a0409f405f8372016e340873c80871c8401181d100b6017c03780430ade0604038910d1036002c50d8d1d047e0c72037c02300c30fdc390800080bf008c23681d11cfe398c740806b076a0c3202dc0230432008c23890f4809f011c02781b908e2008c23681d100b643e403e906d22260004035813080b71a0433f846d069d013e011846d008e025c7458eb31622170c027867f0d020d3a027c00f1d36088c0304047808e013c011805b02063a2c0cd819e80b700bc1f981b91d79013e1f9804f0a0e2dcc73c404f805e00840dc8e78808f016c027805f00de011c135802f004215bc390807f21c2))) (q (ReplayFast.packedGroup 6 0x2e0008005000e2e1c2368b110742027c668889f049a04f2003c00d000a0fc400080691622000c236800b000e41cc8a4872303d206e47484007805e0014000800d1622000c0cb8001001a00140348b11000611b45c3800f000e002c00289bf00022e1c014800d00d2000c0a780ed24de405c07382f703ba09ec12180eb0c0e02ea007d07903d20d62005c00b001a00140018b871d2d002e000806908da027c0f4802f000200340028b110006065a003c005005a001c0008003001a14d442a4007805e000458886590cc2001400585eb19f600341f8800310aa001c3288167023e03f4563400b89b60f8a002c00100d2003c01780011622000c00f8005002601da002c01f000211b4002809f002e002a00fc02f002b000c8a64013959e002a008c003037e394a006c179000100160008179000a003400086e10bea00bc00080691622000c4fb81e909d9002e0768003202d001600280250001000e0008003002211b4005809f002600142368025013d004e23688fb013d002e008800b170e0032005c0130022108c00580250009002e0178b110016007c00a91971f8200bc26b8069008a3d4c25681bb039e051442b401580d22c44005801f08da1e640888027002a00bc615838509ae172c46a803923d2473c1944015805e002c00f846d0f3204440138b11143e005426b85cb044e00e2013c02f1622032200fc46d0e461c84076838b16222b3c8e5400b829e49bc0a49233010e21cc00b8069008a007c0058135006600d406881f5134a1c3c22383d307b610040c680be8027018c008c02f16220044013872300263ad456d80ed0229004e0088b11004e00bc39180131c6a03b40048114804f00bc0088b11009e287c2b54025a446086a008c02f00223ae200bc1492466005a008c46d0022027c0a49233013a005e0348091113d00460348b1108da00441d0800d006e0a9c91183a5049a0502008c02f162203b40408e5a80070004370801700d22c440088003001a11b4012809f00521b2c01383690ab2071413d8291029e49bc0ee82f7059231743d4402789fa0042012c02f002e2c44008873d0f9207a40344017802e0044001800d08da1a7c1a7401796220044001800d006211b437383a1013e0374391873d108500460178003001a00c4034801100d6005c37380dd18d6209c1d0822b06ea0284594879b1c32238c0534017800600341158017005e01a4008806b06ea07a200bc02f00d200440fd806b0e4a005c01281e9017a30ac3cd882710e611641bb8c03182a0104300885111f2029a012c00300a1005e001800d07e21a6c6ec4011805e11b484a400388da0a9c00b8003089e01a40fd801118ae040446f88c5119e1804411923324de01040e081af03b6167c191872706f600f2008c069002e000c013844f004a0ffc300807110d6070439381fb10a20104413882310fa231457c81db08560e8c18f87590b26189c0084027889e01a40018017004a0ffc0fd91e9104a473c2158763008200fc0ed85690b26189c09682f7004e1e4440f89e8804f00bc9208d04804b07ec22788bb118621cc8f48825239e4964043842b0082076c0e081af0e4e164c31383230eb20dec2ba88a905ad005e001844f00d213b44b181fb040e27fc20888bb0c4e20948e7804115f2076c2cc832307461d64008c57505fe0f1447e4003889e000c1038003089e14b44b940038a52113c29180be800311b4017800300220034029802507ee0004731844f002e2a54835871d040d005e008800d004a000c0008e63089e014c50f81ab20d9000e0018053004a0004236809f019a2f1c77d9063095a018414a906d143e41aa008c46d00060004775809e8007009c353800300a6000400b80110e3a1c8c390906b0d2a41bc836880d0f2e13dc17587c08023005c0058011005e000402980ed1fb20df47318efb013e0094111807120c60d5400e800c804f00bc02980250002005c008800b06fa027c8338efb1cc607fc22c826920c6095483787230472098404d808501da150c13d84a70e123f646b28e0507ca1c02012c001004a11b482f4025805e0004236800f06f9007627181371f890006029802f034e03b4010801900d6009400e9009001e011c6d680010096010c6d18f1b22220a542a18207088e009c74089a503ea077a013c02f029e496441481a7004200640fd81eb039a2b0c0e0845707460a7c1bd8073063e207421b803a800300bc0d38021003201ac0078025003a43d40178a0f05ee0bac0d380210032003c00081e9015e3a040fa81350016269408584470a7a081a012c02f0161007603180251036011c00e802b004e0032012c02f034e008400c800f004900ae0178047034e008400c800f00560074012402b805e069c0108019001e03b402484cf024239440159000809300bc36f81a700420064007814900e2021c012920123d21ee421685230091011e07680092011010e02a90ee803b206c021853d0a46150c023801d1e45011e01781a7004200640f482eb141e1a343a5819505ee1dfc1048e8a803b00bc36f814f1052069c01080191d12007412087b5008e0032021c14d11d205fc253881b08ce16f4298820702924804024800d0086011a024c9ff0ade0bd439f8e8a808f11a4890404384723a1a01ac2d10352042c08281db17ba08ea019c00b03660ae40d7402b805e) (q (ReplayFast.packedGroup 2 0x641b7846d005e008400082d920a2000c00290d70036417439185c50012054c77c400580060004017802107e6027c062800903720072001c02f08f90006011802f001a005400680011622000c00386e7000a03b439e901c800b1c8c0008005000e2e1c006806916220e84236809f07e2002c0f480ed0021) (ReplayFast.packedGroup 0 0x1009a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39807 : (runProg 6 (evenMask 217) (s39807,get4 s39807 0) p39807).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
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
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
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
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 58] [63] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6651 := (m.poolC false [40, 60] [63] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h55 h69 h74 h75 h89 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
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
  have u11 := (R u75 Z512 75)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s39807 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),(R u48 (R u32 Z3283 32) 48),Z7424,(R u65 Z19 65)⟩,⟨Z1005,Z4865,Z1005,Z1005⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5774,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2359 48),Z6648,(R u48 Z2359 48),(R u48 Z2359 48)⟩⟩,⟨⟨Z287,Z3510,(R (R Z7535 u55 55) u119 119),Z287⟩,⟨Z1160,Z5192,Z1160,Z1160⟩,⟨Z1869,Z5970,Z1869,Z1869⟩,⟨(R u113 Z2516 113),Z6821,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u74 Z504 74),Z3756,Z7654,(R u74 Z504 74)⟩,⟨(R Z1385 u11 11),Z5369,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u48 Z2045 48),Z6138,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u118 Z2783 118),Z6953,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨Z724,Z4720,Z7786,Z724⟩,⟨(R u32 Z1533 32),Z5584,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2227,Z6422,Z2227,Z2227⟩,⟨Z3054,Z7101,Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3341,Z7454,(R u65 Z117 65)⟩,⟨Z1035,Z4931,Z1035,Z1035⟩,⟨Z1763,Z5815,Z1763,Z1763⟩,⟨(R u48 Z2402 48),Z6716,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3575,(R (R Z7562 u55 55) u119 119),(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1206 32),Z5234,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z1920 u69 69),Z6002,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u113 Z2616 113),Z6849,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u75 Z558 75),Z3797,(R (R Z7674 u55 55) u119 119),(R u75 Z558 75)⟩,⟨(R u32 Z1418 32),Z5396,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2086,Z6314,Z2086,Z2086⟩,⟨(R u49 Z2907 49),(R (R Z6978 u55 55) u119 119),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4760,(R (R Z7814 u55 55) u119 119),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1576 32),Z5668,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2259 48),Z6462,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3104,Z7136,Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3397,Z7478,(R (R Z165 u2 2) u3 3)⟩,⟨Z1083,Z5059,Z1083,Z1083⟩,⟨Z1814,Z5844,Z1814,Z1814⟩,⟨(R u112 Z2435 112),Z6741,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z353,Z3639,Z7591,Z353⟩,⟨(R u96 Z1245 96),Z5280,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u118 Z1960 118),Z6048,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2671,(R (R Z6870 u55 55) u119 119),Z2671,Z2671⟩⟩,⟨⟨(R u74 Z606 74),Z3855,Z7742,(R u74 Z606 74)⟩,⟨(R u96 Z1456 96),Z5472,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2142,Z6346,Z2142,Z2142⟩,⟨Z2988,Z7007,Z2988,Z2988⟩⟩,⟨⟨Z926,Z4783,(R (R Z7839 u55 55) u119 119),Z926⟩,⟨(R u32 Z1628 32),Z5707,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2307,Z6544,Z2307,Z2307⟩,⟨Z3140,Z7157,Z3140,Z3140⟩⟩⟩,⟨⟨⟨Z188,Z3462,Z7503,Z188⟩,⟨Z1127,Z5137,Z1127,Z1127⟩,⟨Z1846,Z5865,Z1846,Z1846⟩,⟨(R u112 Z2478 112),Z6792,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z395,Z3675,(R (R Z7627 u55 55) u119 119),Z395⟩,⟨(R u89 Z1338 89),Z5313,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2014,(R (R Z6086 u55 55) u119 119),Z2014,Z2014⟩,⟨(R u118 (R u113 Z2714 113) 118),Z6900,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z3878,Z7766,(R (R Z665 u69 69) u73 73)⟩,⟨(R u89 Z1504 89),Z5548,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u74 Z2180 74),(R (R Z6388 u55 55) u119 119),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R Z3023 u51 51),(R (R Z7033 u55 55) u119 119),(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨Z968,Z4818,Z968,Z968⟩,⟨(R u96 Z1652 96),Z5742,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2337,Z6598,Z2337,Z2337⟩,⟨(R u118 Z3192 118),Z7404,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R u112 (R u96 Z3309 96) 112),(R (R Z7430 u55 55) u119 119),(R u65 Z62 65)⟩,⟨Z1017,Z4875,Z1017,Z1017⟩,⟨Z1751,Z5778,Z1751,Z1751⟩,⟨(R u48 Z2364 48),(R (R Z6660 u55 55) u119 119),(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨Z292,Z3521,Z7539,Z292⟩,⟨Z1177,Z5205,Z1177,Z1177⟩,⟨Z1874,Z5980,Z1874,Z1874⟩,⟨(R u113 Z2551 113),Z6826,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z3761,Z7659,(R u74 (R Z508 u73 73) 74)⟩,⟨(R u89 Z1390 89),Z5376,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u112 Z2058 112),Z6146,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2840,Z6961,Z2840,Z2840⟩⟩,⟨⟨(R u75 Z761 75),Z4734,Z7794,(R u75 Z761 75)⟩,⟨(R u96 Z1547 96),Z5616,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u75 Z2231 75),(R (R Z6434 u55 55) u119 119),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3061,Z7109,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3359,Z7459,(R u65 Z127 65)⟩,⟨Z1039,Z4971,Z1039,Z1039⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5825,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2407 48),Z6722,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z331,Z3613,Z7566,Z331⟩,⟨(R u32 Z1216 32),Z5255,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1925,(R (R Z6014 u55 55) u119 119),Z1925,Z1925⟩,⟨Z2645,Z6854,Z2645,Z2645⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z3826,(R (R Z7682 u55 55) u119 119),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u32 Z1425 32),Z5405,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u9 Z2093 9),Z6322,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨Z2958,Z6993,Z2958,Z2958⟩⟩,⟨⟨Z894,Z4770,(R (R Z7819 u55 55) u119 119),Z894⟩,⟨(R u32 Z1580 32),Z5680,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2273 112),Z6470,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3108,(R (R Z7141 u55 55) u119 119),Z3108,Z3108⟩⟩⟩,⟨⟨⟨Z175,Z3433,Z7486,Z175⟩,⟨(R (R Z1093 u69 69) u81 81),Z5072,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1819,Z5850,Z1819,Z1819⟩,⟨(R u48 Z2458 48),Z6746,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z359,Z3645,Z7598,Z359⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5289,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u118 Z1969 118),Z6062,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2675,(R (R Z6879 u55 55) u119 119),Z2675,Z2675⟩⟩,⟨⟨Z622,Z3861,Z7747,Z622⟩,⟨Z1466,Z5513,Z1466,Z1466⟩,⟨(R Z2162 u10 10),Z6354,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R Z2995 u121 121),(R (R Z7012 u55 55) u119 119),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R Z931 u81 81),Z4790,(R (R Z7850 u55 55) u119 119),(R Z931 u81 81)⟩,⟨(R u32 Z1636 32),Z5716,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2314,(R (R Z6556 u55 55) u119 119),Z2314,Z2314⟩,⟨Z3147,Z7162,Z3147,Z3147⟩⟩⟩,⟨⟨⟨Z192,Z3488,(R (R Z7508 u55 55) u119 119),Z192⟩,⟨(R u118 Z1131 118),Z5148,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1852,Z5870,Z1852,Z1852⟩,⟨(R u112 Z2482 112),Z6799,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z404,Z3703,Z7631,Z404⟩,⟨(R u89 Z1342 89),Z5330,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R Z2024 u119 119),Z6096,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u118 Z2764 118),Z6937,(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z3883,Z7770,(R (R Z670 u69 69) u73 73)⟩,⟨(R u89 Z1509 89),Z5561,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨Z2189,Z6398,Z2189,Z2189⟩,⟨Z3034,Z7068,Z3034,Z3034⟩⟩,⟨⟨Z980,Z4825,Z980,Z980⟩,⟨(R u96 Z1656 96),Z5747,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2341,Z6608,Z2341,Z2341⟩,⟨Z3207,Z7409,Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3322,Z7444,(R u74 (R u65 Z66 65) 74)⟩,⟨Z1022,Z4882,Z1022,Z1022⟩,⟨Z1755,Z5785,Z1755,Z1755⟩,⟨(R u112 Z2378 112),(R (R Z6692 u55 55) u119 119),(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨(R Z296 u69 69),Z3531,Z7544,(R Z296 u69 69)⟩,⟨Z1188,Z5217,Z1188,Z1188⟩,⟨(R (R Z1894 u5 5) u33 33),Z5989,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6840,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨(R u75 Z544 75),Z3765,Z7664,(R u75 Z544 75)⟩,⟨(R u89 (R u75 Z1398 75) 89),Z5380,(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨(R u112 Z2067 112),Z6160,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u118 Z2878 118),(R (R Z6967 u55 55) u119 119),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨(R u75 Z768 75),Z4743,(R (R Z7799 u55 55) u119 119),(R u75 Z768 75)⟩,⟨(R u96 Z1557 96),Z5642,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2236,Z6442,Z2236,Z2236⟩,⟨Z3075,Z7115,Z3075,Z3075⟩⟩⟩,⟨⟨⟨Z141,Z3378,Z7468,Z141⟩,⟨Z1044,Z5028,Z1044,Z1044⟩,⟨Z1797,Z5830,Z1797,Z1797⟩,⟨(R u48 Z2411 48),Z6728,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z336,Z3617,Z7572,Z336⟩,⟨(R u96 Z1229 96),Z5263,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z1948 u54 54),Z6022,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z6859 u55 55) u119 119),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨(R Z590 u11 11),Z3830,Z7686,(R Z590 u11 11)⟩,⟨(R u32 Z1432 32),Z5414,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2104 u33 33),Z6328,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R Z2967 u50 50),Z6998,(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4774,(R (R Z7827 u55 55) u119 119),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1601 96),Z5692,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2280 112),(R (R Z6480 u55 55) u119 119),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3115,Z7146,Z3115,Z3115⟩⟩⟩,⟨⟨⟨Z179,Z3439,Z7491,Z179⟩,⟨Z1100,Z5085,Z1100,Z1100⟩,⟨Z1828,Z5855,Z1828,Z1828⟩,⟨(R u48 Z2469 48),Z6781,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z377,Z3656,Z7604,Z377⟩,⟨Z1307,Z5298,Z1307,Z1307⟩,⟨Z1978,Z6068,Z1978,Z1978⟩,⟨Z2679,Z6883,Z2679,Z2679⟩⟩,⟨⟨(R u9 Z630 9),Z3868,Z7752,(R u9 Z630 9)⟩,⟨(R Z1489 u25 25),Z5529,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2167,Z6366,Z2167,Z2167⟩,⟨Z3000,Z7020,Z3000,Z3000⟩⟩,⟨⟨Z936,Z4803,Z936,Z936⟩,⟨(R u96 Z1644 96),Z5727,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2326,Z6570,Z2326,Z2326⟩,⟨(R Z3157 u121 121),Z7170,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩⟩,⟨⟨⟨Z262,Z3495,Z7522,Z262⟩,⟨Z1138,Z5177,Z1138,Z1138⟩,⟨Z1857,Z5930,Z1857,Z1857⟩,⟨(R u112 Z2487 112),Z6809,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R u74 Z496 74),Z3710,Z7645,(R u74 Z496 74)⟩,⟨(R u74 Z1350 74),Z5342,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R Z2028 u119 119),Z6114,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u118 Z2775 118),(R (R Z6942 u55 55) u119 119),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z695,Z4392,Z7775,Z695⟩,⟨Z1516,Z5565,Z1516,Z1516⟩,⟨Z2206,Z6404,Z2206,Z2206⟩,⟨Z3044,Z7075,Z3044,Z3044⟩⟩,⟨⟨(R Z986 u81 81),Z4848,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5760,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2345,Z6624,Z2345,Z2345⟩,⟨(R Z3235 u55 55),Z7414,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3333,Z7450,(R u74 (R u65 Z70 65) 74)⟩,⟨Z1027,Z4903,Z1027,Z1027⟩,⟨Z1759,Z5795,Z1759,Z1759⟩,⟨(R u112 Z2388 112),Z6704,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨Z308,Z3566,Z7550,Z308⟩,⟨(R Z1198 u119 119),Z5230,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨Z1905,Z5994,Z1905,Z1905⟩,⟨(R u113 Z2603 113),Z6845,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u75 Z548 75),Z3773,(R (R Z7669 u55 55) u119 119),(R u75 Z548 75)⟩,⟨(R u89 (R u75 Z1402 75) 89),Z5391,(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,⟨(R u112 Z2074 112),Z6298,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u49 Z2895 49),Z6973,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4752,(R (R Z7804 u55 55) u119 119),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1561 96),Z5652,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2249 48),Z6454,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3081,Z7131,Z3081,Z3081⟩⟩⟩,⟨⟨⟨Z161,Z3390,Z7473,Z161⟩,⟨(R (R Z1067 u5 5) u17 17),Z5053,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1808,Z5836,Z1808,Z1808⟩,⟨(R u112 Z2431 112),Z6736,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨(R Z348 u69 69),Z3632,Z7577,(R Z348 u69 69)⟩,⟨(R u96 Z1238 96),Z5272,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1955,Z6030,Z1955,Z1955⟩,⟨Z2664,(R (R Z6865 u55 55) u119 119),Z2664,Z2664⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z3848,(R (R Z7737 u55 55) u119 119),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u96 Z1446 96),Z5422,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R (R Z2134 u73 73) u121 121),Z6341,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z2984,Z7002,Z2984,Z2984⟩⟩,⟨⟨Z922,Z4779,Z7831,Z922⟩,⟨(R u96 Z1605 96),Z5701,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2287 112),Z6534,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3121,Z7152,Z3121,Z3121⟩⟩⟩,⟨⟨⟨Z183,Z3455,Z7498,Z183⟩,⟨Z1122,Z5104,Z1122,Z1122⟩,⟨Z1834,Z5860,Z1834,Z1834⟩,⟨(R u112 Z2474 112),Z6787,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z382,Z3666,Z7611,Z382⟩,⟨(R Z1333 u10 10),Z5306,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z1992,Z6075,Z1992,Z1992⟩,⟨(R u49 Z2699 49),Z6895,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z647,Z3874,Z7757,Z647⟩,⟨Z1500,Z5540,Z1500,Z1500⟩,⟨(R u74 Z2171 74),Z6374,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3015,Z7025,Z3015,Z3015⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4814,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1648 96),Z5736,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2332,Z6580,Z2332,Z2332⟩,⟨Z3181,Z7399,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3501,Z7530,(R (R Z270 u2 2) u5 5)⟩,⟨Z1142,Z5185,Z1142,Z1142⟩,⟨Z1865,Z5955,Z1865,Z1865⟩,⟨(R u113 Z2507 113),Z6816,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u74 Z500 74),Z3719,Z7650,(R u74 Z500 74)⟩,⟨Z1369,Z5359,Z1369,Z1369⟩,⟨(R u48 Z2038 48),Z6130,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u118 Z2779 118),Z6946,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R u74 Z704 74),Z4604,Z7780,(R u74 Z704 74)⟩,⟨(R u32 Z1523 32),Z5575,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2218,Z6412,Z2218,Z2218⟩,⟨(R Z3048 u121 121),Z7081,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z991,Z4859,Z991,Z991⟩,⟨Z1723,Z5768,Z1723,Z1723⟩,⟨(R u48 Z2349 48),(R (R Z6638 u55 55) u119 119),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R Z3262 u119 119),(R (R Z7419 u55 55) u119 119),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R u48 (R u32 Z3284 32) 48),Z7425,(R u65 Z23 65)⟩,⟨Z1014,Z4867,Z1014,Z1014⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5775,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2360 48),Z6651,(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨Z288,Z3512,Z7536,Z288⟩,⟨Z1165,Z5193,Z1165,Z1165⟩,⟨Z1870,Z5974,Z1870,Z1870⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),Z6822,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩⟩,⟨⟨(R u74 Z505 74),Z3758,(R (R Z7656 u55 55) u119 119),(R u74 Z505 74)⟩,⟨(R (R Z1386 u11 11) u25 25),Z5370,(R (R Z1386 u11 11) u25 25),(R (R Z1386 u11 11) u25 25)⟩,⟨(R u48 Z2047 48),Z6142,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u118 Z2784 118),(R (R Z6955 u55 55) u119 119),(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩,⟨⟨(R Z747 u11 11),Z4728,(R (R Z7791 u55 55) u119 119),(R Z747 u11 11)⟩,⟨(R u32 Z1534 32),Z5585,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u75 Z2228 75),Z6424,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3055,(R (R Z7103 u55 55) u119 119),Z3055,Z3055⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3351,Z7455,(R u65 Z118 65)⟩,⟨Z1036,Z4932,Z1036,Z1036⟩,⟨Z1765,Z5816,Z1765,Z1765⟩,⟨(R u48 Z2403 48),Z6718,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3578,(R (R Z7563 u55 55) u119 119),(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1210 32),Z5242,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z1922 u69 69),Z6004,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u113 Z2617 113),Z6850,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z3799,Z7675,(R u75 (R Z559 u73 73) 75)⟩,⟨(R u32 Z1419 32),Z5400,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u9 Z2087 9),Z6315,(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨(R u49 Z2910 49),Z6979,(R u49 Z2910 49),(R u49 Z2910 49)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4762,Z7815,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1577 32),Z5669,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2260 48),Z6463,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3105,Z7137,Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z172,Z3401,(R (R Z7483 u55 55) u119 119),Z172⟩,⟨(R (R Z1089 u69 69) u81 81),Z5062,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1815,Z5846,Z1815,Z1815⟩,⟨(R u112 Z2436 112),Z6742,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z354,Z3641,(R (R Z7593 u55 55) u119 119),Z354⟩,⟨(R u96 Z1247 96),Z5286,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u118 Z1962 118),Z6050,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2672,Z6872,Z2672,Z2672⟩⟩,⟨⟨Z618,Z3857,(R (R Z7744 u55 55) u119 119),Z618⟩,⟨(R u96 Z1457 96),Z5505,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2144,Z6348,Z2144,Z2144⟩,⟨Z2991,Z7008,Z2991,Z2991⟩⟩,⟨⟨Z927,Z4784,Z7841,Z927⟩,⟨(R u32 Z1629 32),Z5713,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2311,Z6546,Z2311,Z2311⟩,⟨Z3141,(R (R Z7159 u55 55) u119 119),Z3141,Z3141⟩⟩⟩,⟨⟨⟨Z189,Z3463,Z7504,Z189⟩,⟨(R u118 Z1128 118),Z5142,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1847,Z5867,Z1847,Z1847⟩,⟨(R u112 Z2479 112),Z6794,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z398,Z3677,(R (R Z7628 u55 55) u119 119),Z398⟩,⟨(R u89 (R u74 Z1339 74) 89),Z5318,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨Z2016,(R (R Z6088 u55 55) u119 119),Z2016,Z2016⟩,⟨(R u113 Z2724 113),Z6932,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z3879,Z7767,(R (R Z666 u69 69) u73 73)⟩,⟨(R u89 Z1505 89),Z5550,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u74 Z2181 74),Z6392,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨(R Z3025 u51 51),Z7034,(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨Z969,Z4820,Z969,Z969⟩,⟨(R u96 Z1653 96),Z5744,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2338,Z6600,Z2338,Z2338⟩,⟨(R u118 Z3193 118),Z7405,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R u112 (R u96 Z3310 96) 112),Z7431,(R u74 (R u65 Z63 65) 74)⟩,⟨Z1018,Z4877,Z1018,Z1018⟩,⟨Z1752,Z5779,Z1752,Z1752⟩,⟨(R u112 Z2375 112),Z6664,(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨Z293,Z3524,Z7540,Z293⟩,⟨Z1180,Z5208,Z1180,Z1180⟩,⟨Z1879,Z5982,Z1879,Z1879⟩,⟨(R u113 Z2552 113),Z6827,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z3762,Z7660,(R u74 (R Z509 u73 73) 74)⟩,⟨(R u75 Z1394 75),Z5377,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u112 Z2061 112),Z6148,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z2864 u54 54) u55 55),Z6962,(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨(R u75 Z763 75),Z4736,Z7795,(R u75 Z763 75)⟩,⟨(R u96 Z1548 96),Z5624,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u75 Z2233 75),(R (R Z6436 u55 55) u119 119),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3066,Z7111,Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3372,Z7460,(R u75 (R u65 Z128 65) 75)⟩,⟨Z1040,Z4992,Z1040,Z1040⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5826,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2408 48),Z6724,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z332,Z3614,Z7568,Z332⟩,⟨(R u32 Z1218 32),Z5257,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1929,(R (R Z6016 u55 55) u119 119),Z1929,Z1929⟩,⟨Z2646,Z6855,Z2646,Z2646⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z3827,(R (R Z7683 u55 55) u119 119),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u32 Z1426 32),Z5408,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u9 Z2096 9),Z6323,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨Z2959,Z6994,Z2959,Z2959⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4771,Z7820,(R (R Z904 u2 2) u17 17)⟩,⟨(R u32 Z1582 32),Z5681,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2274 112),Z6472,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3109,Z7142,Z3109,Z3109⟩⟩⟩,⟨⟨⟨Z176,Z3434,Z7487,Z176⟩,⟨(R (R Z1094 u69 69) u81 81),Z5073,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1820,Z5851,Z1820,Z1820⟩,⟨(R u48 Z2461 48),Z6747,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z360,Z3647,Z7599,Z360⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5291,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u118 Z1970 118),Z6063,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2676,(R (R Z6880 u55 55) u119 119),Z2676,Z2676⟩⟩,⟨⟨(R u9 Z624 9),Z3862,Z7748,(R u9 Z624 9)⟩,⟨Z1480,Z5522,Z1480,Z1480⟩,⟨Z2164,Z6356,Z2164,Z2164⟩,⟨(R Z2996 u121 121),Z7016,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨(R Z932 u81 81),Z4794,(R (R Z7851 u55 55) u119 119),(R Z932 u81 81)⟩,⟨(R u32 Z1639 32),Z5720,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2315,Z6560,Z2315,Z2315⟩,⟨(R Z3152 u121 121),(R (R Z7167 u55 55) u119 119),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩⟩,⟨⟨⟨Z193,Z3489,Z7509,Z193⟩,⟨Z1133,Z5156,Z1133,Z1133⟩,⟨Z1853,Z5871,Z1853,Z1853⟩,⟨(R u112 Z2483 112),(R (R Z6802 u55 55) u119 119),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z405,Z3704,Z7632,Z405⟩,⟨(R u89 (R u74 Z1343 74) 89),Z5332,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨Z2025,Z6098,Z2025,Z2025⟩,⟨(R u118 Z2770 118),Z6938,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z671,Z3885,(R (R Z7772 u55 55) u119 119),Z671⟩,⟨(R u89 Z1510 89),Z5562,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨Z2192,Z6399,Z2192,Z2192⟩,⟨Z3035,Z7069,Z3035,Z3035⟩⟩,⟨⟨Z981,Z4837,Z981,Z981⟩,⟨(R u96 Z1657 96),Z5749,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2342,(R (R Z6614 u55 55) u119 119),Z2342,Z2342⟩,⟨Z3211,Z7410,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3326,Z7446,(R u65 Z67 65)⟩,⟨Z1023,Z4888,Z1023,Z1023⟩,⟨Z1756,Z5786,Z1756,Z1756⟩,⟨(R u112 Z2385 112),(R (R Z6696 u55 55) u119 119),(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨(R Z297 u69 69),Z3533,Z7545,(R Z297 u69 69)⟩,⟨Z1195,Z5223,Z1195,Z1195⟩,⟨(R (R Z1896 u5 5) u33 33),Z5990,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u113 Z2556 113),Z6841,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u75 Z545 75),Z3767,Z7665,(R u75 Z545 75)⟩,⟨(R u89 Z1399 89),Z5381,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u112 Z2070 112),Z6162,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u118 Z2879 118),Z6968,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z774,Z4745,Z7800,Z774⟩,⟨(R u96 Z1558 96),Z5646,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2243 48),Z6443,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3077,Z7116,Z3077,Z3077⟩⟩⟩,⟨⟨⟨Z158,Z3384,(R (R Z7470 u55 55) u119 119),Z158⟩,⟨Z1046,Z5030,Z1046,Z1046⟩,⟨Z1798,Z5831,Z1798,Z1798⟩,⟨(R u112 Z2428 112),Z6729,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z344,Z3618,(R (R Z7574 u55 55) u119 119),Z344⟩,⟨(R u96 Z1232 96),Z5267,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z1950 u54 54),Z6024,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6861,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R Z591 u10 10),Z3831,Z7687,(R Z591 u10 10)⟩,⟨(R u96 Z1440 96),Z5415,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2110,(R (R Z6334 u55 55) u119 119),Z2110,Z2110⟩,⟨(R Z2968 u50 50),Z6999,(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4775,(R (R Z7828 u55 55) u119 119),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1602 96),Z5697,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2281 112),Z6484,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3117,(R (R Z7148 u55 55) u119 119),Z3117,Z3117⟩⟩⟩,⟨⟨⟨Z180,Z3451,Z7492,Z180⟩,⟨Z1101,Z5088,Z1101,Z1101⟩,⟨Z1830,Z5856,Z1830,Z1830⟩,⟨(R u48 Z2471 48),Z6783,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z378,Z3661,Z7605,Z378⟩,⟨Z1322,Z5303,Z1322,Z1322⟩,⟨Z1984,Z6070,Z1984,Z1984⟩,⟨Z2680,Z6889,Z2680,Z2680⟩⟩,⟨⟨(R u9 Z631 9),Z3869,Z7753,(R u9 Z631 9)⟩,⟨(R u89 Z1497 89),Z5531,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2168,Z6368,Z2168,Z2168⟩,⟨Z3005,Z7021,Z3005,Z3005⟩⟩,⟨⟨Z941,Z4804,Z941,Z941⟩,⟨(R u96 Z1645 96),Z5730,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2327,Z6572,Z2327,Z2327⟩,⟨Z3158,Z7171,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z263,Z3496,Z7523,Z263⟩,⟨(R u118 Z1139 118),Z5182,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1858,(R (R Z5938 u55 55) u119 119),Z1858,Z1858⟩,⟨(R u49 Z2499 49),Z6811,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u74 Z497 74),Z3713,Z7646,(R u74 Z497 74)⟩,⟨(R u74 Z1352 74),Z5349,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R Z2029 u119 119),Z6116,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R u118 Z2776 118),Z6943,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R Z697 u10 10),Z4512,Z7776,(R Z697 u10 10)⟩,⟨(R u32 Z1520 32),Z5569,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2211 u11 11),Z6409,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z3045,Z7076,Z3045,Z3045⟩⟩,⟨⟨(R Z988 u81 81),Z4853,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5764,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2346,Z6628,Z2346,Z2346⟩,⟨(R Z3236 u55 55),Z7415,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3335,Z7451,(R u65 Z71 65)⟩,⟨Z1029,Z4905,Z1029,Z1029⟩,⟨Z1760,Z5801,Z1760,Z1760⟩,⟨(R u112 Z2389 112),Z6708,(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨Z309,Z3568,Z7551,Z309⟩,⟨(R Z1199 u119 119),Z5231,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1911,Z5996,Z1911,Z1911⟩,⟨(R u113 Z2604 113),Z6846,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u75 Z555 75),Z3774,Z7670,(R u75 Z555 75)⟩,⟨(R u75 Z1403 75),Z5392,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2079,Z6310,Z2079,Z2079⟩,⟨(R u49 Z2898 49),Z6974,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4754,Z7805,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1573 32),Z5659,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2253 48),Z6456,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3099,(R (R Z7133 u55 55) u119 119),Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3393,(R (R Z7475 u55 55) u119 119),(R (R Z162 u2 2) u3 3)⟩,⟨(R (R Z1068 u5 5) u17 17),Z5055,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1810,Z5837,Z1810,Z1810⟩,⟨(R u112 Z2432 112),Z6738,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨(R Z349 u69 69),Z3633,Z7588,(R Z349 u69 69)⟩,⟨(R u96 Z1241 96),Z5274,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u118 Z1956 118),Z6032,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2668,Z6866,Z2668,Z2668⟩⟩,⟨⟨(R u75 Z599 75),Z3849,Z7738,(R u75 Z599 75)⟩,⟨(R u96 Z1450 96),Z5425,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R (R Z2135 u73 73) u121 121),Z6342,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z2985,Z7003,Z2985,Z2985⟩⟩,⟨⟨Z923,Z4780,Z7832,Z923⟩,⟨(R u96 Z1606 96),Z5702,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2292,Z6536,Z2292,Z2292⟩,⟨Z3130,(R (R Z7154 u55 55) u119 119),Z3130,Z3130⟩⟩⟩,⟨⟨⟨Z185,Z3456,Z7499,Z185⟩,⟨Z1124,Z5106,Z1124,Z1124⟩,⟨Z1837,Z5861,Z1837,Z1837⟩,⟨(R u112 Z2475 112),(R (R Z6789 u55 55) u119 119),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z385,Z3668,(R (R Z7614 u55 55) u119 119),Z385⟩,⟨(R u89 Z1335 89),Z5309,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2004,Z6076,Z2004,Z2004⟩,⟨(R u49 Z2700 49),(R (R Z6897 u55 55) u119 119),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z648,Z3875,(R (R Z7763 u55 55) u119 119),Z648⟩,⟨Z1501,Z5541,Z1501,Z1501⟩,⟨(R u74 Z2172 74),Z6378,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3018,Z7026,Z3018,Z3018⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4815,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1649 96),Z5738,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2333,(R (R Z6588 u55 55) u119 119),Z2333,Z2333⟩,⟨(R Z3182 u54 54),Z7401,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3503,Z7531,(R (R Z272 u2 2) u5 5)⟩,⟨Z1148,Z5186,Z1148,Z1148⟩,⟨Z1866,Z5956,Z1866,Z1866⟩,⟨(R u113 Z2509 113),Z6817,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u74 Z501 74),Z3722,Z7651,(R u74 Z501 74)⟩,⟨Z1378,Z5360,Z1378,Z1378⟩,⟨(R u48 Z2039 48),Z6132,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u118 Z2780 118),Z6947,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R u74 Z714 74),Z4620,Z7781,(R u74 Z714 74)⟩,⟨(R u32 Z1530 32),Z5576,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u75 Z2219 75),Z6414,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R Z3049 u121 121),Z7088,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z992,Z4860,Z992,Z992⟩,⟨(R (R Z1733 u33 33) u50 50),Z5770,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2350 48),(R (R Z6639 u55 55) u119 119),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3264,Z7420,Z3264,Z3264⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),(R u112 (R u96 Z3300 96) 112),Z7427,(R u65 Z27 65)⟩,⟨Z1015,Z4868,Z1015,Z1015⟩,⟨Z1749,Z5776,Z1749,Z1749⟩,⟨(R u48 Z2362 48),Z6652,(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨Z289,Z3517,Z7537,Z289⟩,⟨(R Z1173 u55 55),Z5198,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1871,Z5976,Z1871,Z1871⟩,⟨(R u118 (R u113 Z2549 113) 118),Z6823,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z3759,Z7657,(R u74 (R Z506 u73 73) 74)⟩,⟨(R u89 Z1388 89),Z5374,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u48 Z2048 48),Z6143,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u118 Z2785 118),Z6958,(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨Z748,Z4732,(R (R Z7792 u55 55) u119 119),Z748⟩,⟨(R u32 Z1535 32),Z5586,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2229,Z6426,Z2229,Z2229⟩,⟨Z3056,Z7104,Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3352,(R (R Z7457 u55 55) u119 119),(R u75 (R u65 Z125 65) 75)⟩,⟨Z1037,Z4942,Z1037,Z1037⟩,⟨Z1770,Z5823,Z1770,Z1770⟩,⟨(R u48 Z2405 48),Z6719,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3579,Z7564,(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1212 32),Z5248,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z1923 u69 69),Z6006,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R Z2626 u119 119),(R (R Z6852 u55 55) u119 119),(R Z2626 u119 119),(R Z2626 u119 119)⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z3800,Z7676,(R u75 (R Z560 u73 73) 75)⟩,⟨(R u32 Z1420 32),Z5403,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2089,Z6320,Z2089,Z2089⟩,⟨Z2946,Z6981,Z2946,Z2946⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4768,Z7816,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1578 32),Z5671,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2261 48),Z6464,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3106,Z7138,Z3106,Z3106⟩⟩⟩,⟨⟨⟨Z173,Z3403,(R (R Z7484 u55 55) u119 119),Z173⟩,⟨(R Z1090 u81 81),Z5065,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1817,Z5848,Z1817,Z1817⟩,⟨(R u112 Z2437 112),(R (R Z6744 u55 55) u119 119),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z356,Z3642,Z7595,Z356⟩,⟨Z1250,Z5287,Z1250,Z1250⟩,⟨(R u118 Z1966 118),Z6054,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2673,Z6873,Z2673,Z2673⟩⟩,⟨⟨(R u9 Z619 9),Z3859,Z7745,(R u9 Z619 9)⟩,⟨(R u96 Z1458 96),Z5507,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2158 u10 10),Z6350,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R Z2993 u121 121),Z7009,(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z929,Z4785,Z7842,Z929⟩,⟨(R u32 Z1632 32),Z5714,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2312,Z6548,Z2312,Z2312⟩,⟨Z3145,Z7160,Z3145,Z3145⟩⟩⟩,⟨⟨⟨Z190,Z3465,Z7505,Z190⟩,⟨Z1129,Z5143,Z1129,Z1129⟩,⟨Z1848,Z5868,Z1848,Z1848⟩,⟨(R u112 Z2480 112),Z6797,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z401,Z3697,(R (R Z7629 u55 55) u119 119),Z401⟩,⟨(R u89 Z1340 89),Z5322,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2018,Z6089,Z2018,Z2018⟩,⟨(R u113 Z2725 113),Z6933,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z667 u73 73),Z3880,Z7768,(R Z667 u73 73)⟩,⟨Z1507,Z5558,Z1507,Z1507⟩,⟨(R u74 Z2182 74),Z6396,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3031,Z7035,Z3031,Z3031⟩⟩,⟨⟨Z971,Z4823,Z971,Z971⟩,⟨(R u96 Z1654 96),Z5745,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2339,Z6604,Z2339,Z2339⟩,⟨(R u118 Z3201 118),(R (R Z7407 u55 55) u119 119),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3318,Z7432,(R u65 Z64 65)⟩,⟨Z1019,Z4879,Z1019,Z1019⟩,⟨Z1753,Z5780,Z1753,Z1753⟩,⟨(R u112 Z2376 112),Z6668,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨(R Z294 u69 69),Z3525,(R (R Z7542 u55 55) u119 119),(R Z294 u69 69)⟩,⟨Z1185,Z5211,Z1185,Z1185⟩,⟨(R Z1892 u33 33),Z5983,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6828,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z3763,Z7661,(R u74 (R Z510 u73 73) 74)⟩,⟨(R u75 Z1396 75),Z5378,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u112 Z2064 112),(R (R Z6154 u55 55) u119 119),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2865 u55 55),Z6964,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z765,Z4737,Z7796,Z765⟩,⟨(R u96 Z1549 96),Z5631,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u75 Z2234 75),Z6440,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3067,Z7112,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3373,(R (R Z7464 u55 55) u119 119),(R u75 (R u65 Z129 65) 75)⟩,⟨Z1041,Z5001,Z1041,Z1041⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5827,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2409 48),Z6725,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z333,Z3615,Z7569,Z333⟩,⟨(R u32 Z1219 32),Z5258,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1931,Z6018,Z1931,Z1931⟩,⟨Z2647,Z6856,Z2647,Z2647⟩⟩,⟨⟨Z565,Z3828,(R (R Z7684 u55 55) u119 119),Z565⟩,⟨(R u32 Z1430 32),Z5409,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u9 Z2099 9),Z6324,(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨Z2962,Z6995,Z2962,Z2962⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4772,Z7821,(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1599 96),Z5685,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2275 112),(R (R Z6477 u55 55) u119 119),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3111,Z7143,Z3111,Z3111⟩⟩⟩,⟨⟨⟨Z177,Z3436,Z7488,Z177⟩,⟨Z1095,Z5078,Z1095,Z1095⟩,⟨Z1821,Z5852,Z1821,Z1821⟩,⟨(R u48 Z2462 48),Z6779,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z372,Z3649,(R (R Z7601 u55 55) u119 119),Z372⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5293,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z1972,Z6064,Z1972,Z1972⟩,⟨Z2677,Z6881,Z2677,Z2677⟩⟩,⟨⟨(R u9 Z625 9),Z3863,(R (R Z7750 u55 55) u119 119),(R u9 Z625 9)⟩,⟨Z1482,Z5524,Z1482,Z1482⟩,⟨Z2165,Z6362,Z2165,Z2165⟩,⟨(R Z2997 u121 121),(R (R Z7018 u55 55) u119 119),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨(R Z933 u81 81),Z4796,Z7852,(R Z933 u81 81)⟩,⟨(R u32 Z1642 32),Z5724,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2317,Z6564,Z2317,Z2317⟩,⟨(R Z3153 u121 121),(R (R Z7168 u55 55) u119 119),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩⟩,⟨⟨⟨Z247,Z3491,Z7510,Z247⟩,⟨(R u118 Z1134 118),Z5160,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1854,Z5872,Z1854,Z1854⟩,⟨(R u112 Z2484 112),Z6806,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z3706,Z7643,(R u9 (R u1 Z424 1) 9)⟩,⟨(R u74 Z1347 74),Z5336,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2026 u119 119),Z6100,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u118 Z2771 118),Z6939,(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨(R Z692 u10 10),Z3886,Z7773,(R Z692 u10 10)⟩,⟨(R u89 Z1511 89),Z5563,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2201,Z6400,Z2201,Z2201⟩,⟨Z3042,Z7072,Z3042,Z3042⟩⟩,⟨⟨(R Z983 u81 81),Z4839,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u96 Z1658 96),Z5751,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2343,(R (R Z6616 u55 55) u119 119),Z2343,Z2343⟩,⟨(R Z3232 u55 55),Z7411,(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3328,Z7447,(R u65 Z68 65)⟩,⟨Z1024,Z4900,Z1024,Z1024⟩,⟨Z1757,Z5787,Z1757,Z1757⟩,⟨(R u112 Z2386 112),(R (R Z6698 u55 55) u119 119),(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨(R Z298 u69 69),Z3536,(R (R Z7548 u55 55) u119 119),(R Z298 u69 69)⟩,⟨(R Z1196 u119 119),Z5225,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨(R (R Z1897 u5 5) u33 33),Z5991,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u113 Z2557 113),Z6842,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u75 Z546 75),Z3769,Z7666,(R u75 Z546 75)⟩,⟨(R u89 (R u75 Z1400 75) 89),Z5387,(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨(R u112 Z2071 112),Z6164,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u118 Z2882 118),Z6969,(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨Z777,Z4746,Z7801,Z777⟩,⟨(R u96 Z1559 96),Z5649,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2247 48),Z6446,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3078,Z7117,Z3078,Z3078⟩⟩⟩,⟨⟨⟨Z159,Z3385,Z7471,Z159⟩,⟨(R (R Z1063 u5 5) u17 17),Z5035,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1799,Z5832,Z1799,Z1799⟩,⟨(R u112 Z2429 112),Z6730,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z346,Z3619,Z7575,Z346⟩,⟨(R u96 Z1235 96),Z5269,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1951,Z6026,Z1951,Z1951⟩,⟨(R (R Z2652 u50 50) u51 51),Z6862,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z3842,Z7734,(R u75 (R u74 Z593 74) 75)⟩,⟨(R u96 Z1444 96),Z5416,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2130 u121 121),(R (R Z6336 u55 55) u119 119),(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R Z2970 u50 50),Z7000,(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z920,Z4776,(R (R Z7829 u55 55) u119 119),Z920⟩,⟨(R u96 Z1603 96),Z5698,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2285 112),Z6488,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3118,Z7149,Z3118,Z3118⟩⟩⟩,⟨⟨⟨Z181,Z3452,Z7494,Z181⟩,⟨(R Z1119 u54 54),Z5092,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1832,Z5857,Z1832,Z1832⟩,⟨(R u112 Z2472 112),Z6784,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z379,Z3663,Z7606,Z379⟩,⟨Z1325,Z5304,Z1325,Z1325⟩,⟨Z1988,Z6072,Z1988,Z1988⟩,⟨Z2681,Z6891,Z2681,Z2681⟩⟩,⟨⟨Z634,Z3870,(R (R Z7755 u55 55) u119 119),Z634⟩,⟨(R u89 Z1498 89),Z5534,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u74 Z2169 74),Z6370,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3006,(R (R Z7023 u55 55) u119 119),Z3006,Z3006⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4805,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u96 Z1646 96),Z5731,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2328,Z6574,Z2328,Z2328⟩,⟨Z3165,Z7172,Z3165,Z3165⟩⟩⟩,⟨⟨⟨Z267,Z3498,(R (R Z7527 u55 55) u119 119),Z267⟩,⟨(R u118 Z1140 118),Z5183,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1860,Z5942,Z1860,Z1860⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z6812,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩⟩,⟨⟨(R u74 Z498 74),Z3715,(R (R Z7648 u55 55) u119 119),(R u74 Z498 74)⟩,⟨(R u74 Z1353 74),Z5353,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u48 Z2032 48),Z6118,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u118 Z2777 118),Z6944,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨(R u74 Z702 74),Z4572,(R (R Z7778 u55 55) u119 119),(R u74 Z702 74)⟩,⟨(R u32 Z1521 32),Z5571,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2212 u11 11),Z6410,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨(R Z3046 u121 121),(R (R Z7078 u55 55) u119 119),(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨Z989,Z4856,Z989,Z989⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5765,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2347,Z6632,Z2347,Z2347⟩,⟨Z3260,Z7416,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3337,Z7452,(R u65 Z115 65)⟩,⟨Z1031,Z4916,Z1031,Z1031⟩,⟨Z1761,Z5810,Z1761,Z1761⟩,⟨(R u112 Z2390 112),Z6712,(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨Z310,Z3569,(R (R Z7553 u55 55) u119 119),Z310⟩,⟨(R Z1200 u119 119),Z5232,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨Z1918,Z5998,Z1918,Z1918⟩,⟨(R u113 Z2605 113),Z6847,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u75 Z556 75),Z3793,Z7671,(R u75 Z556 75)⟩,⟨(R u75 Z1406 75),Z5393,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2083,Z6312,Z2083,Z2083⟩,⟨(R u49 Z2901 49),Z6975,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4757,Z7806,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1574 32),Z5662,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2254 48),Z6458,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3101,Z7134,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3394,Z7476,(R (R Z163 u2 2) u3 3)⟩,⟨Z1070,Z5056,Z1070,Z1070⟩,⟨Z1812,Z5842,Z1812,Z1812⟩,⟨(R u112 Z2433 112),Z6739,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨(R Z350 u69 69),Z3635,Z7589,(R Z350 u69 69)⟩,⟨(R u96 Z1242 96),Z5276,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1957,Z6042,Z1957,Z1957⟩,⟨Z2669,Z6867,Z2669,Z2669⟩⟩,⟨⟨(R u75 Z600 75),Z3852,Z7739,(R u75 Z600 75)⟩,⟨(R u96 Z1451 96),Z5453,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2136,Z6343,Z2136,Z2136⟩,⟨Z2986,(R (R Z7005 u55 55) u119 119),Z2986,Z2986⟩⟩,⟨⟨Z924,Z4781,(R (R Z7837 u55 55) u119 119),Z924⟩,⟨(R u96 Z1608 96),Z5704,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2295,Z6539,Z2295,Z2295⟩,⟨Z3131,Z7155,Z3131,Z3131⟩⟩⟩,⟨⟨⟨Z186,Z3458,Z7500,Z186⟩,⟨(R u118 Z1125 118),Z5107,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1843,Z5862,Z1843,Z1843⟩,⟨(R u112 Z2476 112),Z6790,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z389,Z3670,Z7617,Z389⟩,⟨(R u89 (R u74 Z1336 74) 89),Z5311,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨Z2007,Z6078,Z2007,Z2007⟩,⟨(R u118 (R u113 Z2712 113) 118),Z6898,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z654,Z3876,(R (R Z7764 u55 55) u119 119),Z654⟩,⟨Z1502,Z5543,Z1502,Z1502⟩,⟨(R u74 Z2177 74),Z6380,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R Z3020 u51 51),(R (R Z7031 u55 55) u119 119),(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4816,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1650 96),Z5740,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2334,Z6592,Z2334,Z2334⟩,⟨(R Z3184 u54 54),Z7402,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩⟩,⟨⟨⟨Z285,Z3505,Z7532,Z285⟩,⟨Z1154,Z5189,Z1154,Z1154⟩,⟨Z1867,Z5958,Z1867,Z1867⟩,⟨(R u113 Z2511 113),Z6819,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u74 Z502 74),Z3724,Z7652,(R u74 Z502 74)⟩,⟨(R (R Z1381 u11 11) u25 25),Z5362,(R (R Z1381 u11 11) u25 25),(R (R Z1381 u11 11) u25 25)⟩,⟨(R u48 Z2041 48),Z6134,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u118 Z2781 118),Z6950,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u74 Z715 74),Z4632,(R (R Z7783 u55 55) u119 119),(R u74 Z715 74)⟩,⟨(R u32 Z1531 32),Z5581,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u75 Z2224 75),Z6418,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R Z3051 u121 121),(R (R Z7091 u55 55) u119 119),(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨Z993,Z4862,Z993,Z993⟩,⟨(R (R Z1734 u2 2) u33 33),Z5771,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2351 48),(R (R Z6640 u55 55) u119 119),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7421,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R u112 (R u96 Z3306 96) 112),Z7428,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨Z1016,Z4870,Z1016,Z1016⟩,⟨Z1750,Z5777,Z1750,Z1750⟩,⟨(R u48 Z2363 48),(R (R Z6658 u55 55) u119 119),(R u48 Z2363 48),(R u48 Z2363 48)⟩⟩,⟨⟨Z290,Z3519,Z7538,Z290⟩,⟨Z1175,Z5203,Z1175,Z1175⟩,⟨Z1873,Z5978,Z1873,Z1873⟩,⟨(R u113 Z2550 113),(R (R Z6825 u55 55) u119 119),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z3760,Z7658,(R u74 (R Z507 u73 73) 74)⟩,⟨(R u89 (R u75 Z1389 75) 89),Z5375,(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨(R u48 Z2050 48),Z6144,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u118 Z2786 118),Z6959,(R u118 Z2786 118),(R u118 Z2786 118)⟩⟩,⟨⟨(R Z749 u11 11),Z4733,(R (R Z7793 u55 55) u119 119),(R Z749 u11 11)⟩,⟨(R u96 Z1546 96),Z5597,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u75 Z2230 75),Z6428,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3060,Z7108,Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3357,Z7458,(R u65 Z126 65)⟩,⟨Z1038,Z4960,Z1038,Z1038⟩,⟨(R (R Z1786 u33 33) u51 51),Z5824,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2406 48),Z6721,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3595,Z7565,(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1215 32),Z5253,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1924,Z6008,Z1924,Z1924⟩,⟨Z2628,Z6853,Z2628,Z2628⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z3823,Z7677,(R u75 (R Z561 u73 73) 75)⟩,⟨(R u32 Z1424 32),Z5404,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u9 Z2090 9),Z6321,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨Z2956,Z6992,Z2956,Z2956⟩⟩,⟨⟨Z883,Z4769,Z7817,Z883⟩,⟨(R u32 Z1579 32),Z5679,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2269 112),Z6468,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3107,Z7139,Z3107,Z3107⟩⟩⟩,⟨⟨⟨Z174,Z3432,(R (R Z7485 u55 55) u119 119),Z174⟩,⟨(R (R Z1091 u69 69) u81 81),Z5068,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1818,Z5849,Z1818,Z1818⟩,⟨(R u48 Z2457 48),Z6745,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z357,Z3644,Z7596,Z357⟩,⟨(R u89 Z1281 89),Z5288,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u118 Z1967 118),Z6061,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2674,(R (R Z6878 u55 55) u119 119),Z2674,Z2674⟩⟩,⟨⟨Z621,Z3860,Z7746,Z621⟩,⟨Z1463,Z5508,Z1463,Z1463⟩,⟨(R Z2159 u10 10),Z6352,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R Z2994 u121 121),Z7010,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨(R Z930 u81 81),Z4789,(R (R Z7849 u55 55) u119 119),(R Z930 u81 81)⟩,⟨(R u32 Z1634 32),Z5715,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2313,(R (R Z6554 u55 55) u119 119),Z2313,Z2313⟩,⟨Z3146,Z7161,Z3146,Z3146⟩⟩⟩,⟨⟨⟨Z191,Z3467,Z7506,Z191⟩,⟨(R u118 Z1130 118),Z5147,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z1851,Z5869,Z1851,Z1851⟩,⟨(R u112 Z2481 112),Z6798,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z403,Z3699,Z7630,Z403⟩,⟨(R u89 (R u74 Z1341 74) 89),Z5324,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨Z2021,Z6092,Z2021,Z2021⟩,⟨(R u113 Z2726 113),Z6936,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z3881,Z7769,(R (R Z669 u69 69) u73 73)⟩,⟨Z1508,Z5560,Z1508,Z1508⟩,⟨Z2183,Z6397,Z2183,Z2183⟩,⟨Z3032,Z7036,Z3032,Z3032⟩⟩,⟨⟨Z972,Z4824,Z972,Z972⟩,⟨(R u96 Z1655 96),Z5746,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2340,Z6606,Z2340,Z2340⟩,⟨(R u118 Z3202 118),Z7408,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3320,Z7433,(R u65 Z65 65)⟩,⟨Z1021,Z4880,Z1021,Z1021⟩,⟨Z1754,Z5784,Z1754,Z1754⟩,⟨(R u112 Z2377 112),Z6672,(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨(R Z295 u69 69),Z3528,Z7543,(R Z295 u69 69)⟩,⟨Z1186,Z5213,Z1186,Z1186⟩,⟨(R (R Z1893 u5 5) u33 33),Z5984,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6839,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨(R u75 Z543 75),Z3764,(R (R Z7663 u55 55) u119 119),(R u75 Z543 75)⟩,⟨(R u89 Z1397 89),Z5379,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u112 Z2065 112),(R (R Z6156 u55 55) u119 119),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2866 u54 54),Z6965,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R u75 Z767 75),Z4740,Z7797,(R u75 Z767 75)⟩,⟨(R u96 Z1556 96),Z5637,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u75 Z2235 75),Z6441,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3068,(R (R Z7114 u55 55) u119 119),Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3375,Z7465,(R u65 Z130 65)⟩,⟨Z1042,Z5020,Z1042,Z1042⟩,⟨Z1796,Z5829,Z1796,Z1796⟩,⟨(R u48 Z2410 48),(R (R Z6727 u55 55) u119 119),(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z334,Z3616,Z7571,Z334⟩,⟨(R u32 Z1221 32),Z5262,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z1945 u54 54),Z6020,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2648,Z6857,Z2648,Z2648⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z3829,Z7685,(R (R Z588 u10 10) u11 11)⟩,⟨(R u32 Z1431 32),Z5413,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u9 Z2102 9),Z6326,(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨Z2965,(R (R Z6997 u55 55) u119 119),Z2965,Z2965⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4773,Z7822,(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1600 96),Z5686,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2279 112),(R (R Z6478 u55 55) u119 119),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3114,Z7144,Z3114,Z3114⟩⟩⟩,⟨⟨⟨Z178,Z3437,Z7489,Z178⟩,⟨Z1096,Z5083,Z1096,Z1096⟩,⟨Z1822,Z5854,Z1822,Z1822⟩,⟨(R u48 Z2465 48),Z6780,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z374,Z3651,Z7603,Z374⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5297,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z1977,Z6066,Z1977,Z1977⟩,⟨Z2678,Z6882,Z2678,Z2678⟩⟩,⟨⟨Z628,Z3866,Z7751,Z628⟩,⟨Z1486,Z5526,Z1486,Z1486⟩,⟨(R u74 Z2166 74),Z6364,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2999,Z7019,Z2999,Z2999⟩⟩,⟨⟨(R Z934 u81 81),Z4799,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u96 Z1643 96),Z5726,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2318,Z6568,Z2318,Z2318⟩,⟨(R Z3156 u121 121),(R (R Z7169 u55 55) u119 119),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩⟩,⟨⟨⟨Z261,Z3493,Z7511,Z261⟩,⟨(R u118 Z1137 118),Z5164,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1856,Z5879,Z1856,Z1856⟩,⟨(R u112 Z2485 112),Z6808,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R (R (R (R u9 Z429 9) u10 10) u11 11) u25 25),Z3708,Z7644,(R (R (R (R u9 Z429 9) u10 10) u11 11) u25 25)⟩,⟨Z1348,Z5337,Z1348,Z1348⟩,⟨(R Z2027 u119 119),Z6110,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u118 Z2774 118),Z6940,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R Z694 u10 10),Z4236,Z7774,(R Z694 u10 10)⟩,⟨Z1512,Z5564,Z1512,Z1512⟩,⟨Z2203,Z6402,Z2203,Z2203⟩,⟨Z3043,Z7073,Z3043,Z3043⟩⟩,⟨⟨(R Z985 u81 81),Z4846,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5752,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2344,Z6620,Z2344,Z2344⟩,⟨Z3234,Z7413,Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3331,(R (R Z7449 u55 55) u119 119),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1025,Z4902,Z1025,Z1025⟩,⟨Z1758,Z5788,Z1758,Z1758⟩,⟨(R u112 Z2387 112),(R (R Z6700 u55 55) u119 119),(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨Z300,Z3564,Z7549,Z300⟩,⟨(R Z1197 u119 119),Z5229,(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨Z1899,Z5992,Z1899,Z1899⟩,⟨(R u113 Z2558 113),(R (R Z6844 u55 55) u119 119),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u75 Z547 75),Z3771,Z7667,(R u75 Z547 75)⟩,⟨(R u89 Z1401 89),Z5389,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u112 Z2073 112),Z6294,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2891 u119 119),Z6972,(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4751,Z7802,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1560 96),Z5651,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2248 48),Z6448,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3080,Z7130,Z3080,Z3080⟩⟩⟩,⟨⟨⟨Z160,Z3388,Z7472,Z160⟩,⟨(R (R Z1065 u5 5) u17 17),Z5041,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1801,Z5834,Z1801,Z1801⟩,⟨(R u112 Z2430 112),Z6733,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R Z347 u69 69),Z3620,Z7576,(R Z347 u69 69)⟩,⟨(R u96 Z1236 96),Z5271,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u118 Z1953 118),Z6028,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2660,Z6863,Z2660,Z2660⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z3847,Z7735,(R u75 (R u74 Z594 74) 75)⟩,⟨(R u96 Z1445 96),Z5417,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6338,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R Z2971 u50 50),Z7001,(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨Z921,Z4778,Z7830,Z921⟩,⟨(R u96 Z1604 96),Z5699,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2286 112),Z6492,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3120,Z7150,Z3120,Z3120⟩⟩⟩,⟨⟨⟨Z182,Z3454,(R (R Z7497 u55 55) u119 119),Z182⟩,⟨(R Z1121 u54 54),Z5093,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1833,Z5859,Z1833,Z1833⟩,⟨(R u112 Z2473 112),Z6786,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z380,Z3665,(R (R Z7608 u55 55) u119 119),Z380⟩,⟨(R (R Z1330 u10 10) u25 25),Z5305,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨Z1990,Z6074,Z1990,Z1990⟩,⟨(R u49 Z2698 49),Z6894,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨(R u9 Z637 9),Z3873,Z7756,(R u9 Z637 9)⟩,⟨(R u89 Z1499 89),Z5536,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2170,Z6372,Z2170,Z2170⟩,⟨Z3009,Z7024,Z3009,Z3009⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4807,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1647 96),Z5735,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2330,Z6578,Z2330,Z2330⟩,⟨(R Z3179 u54 54),Z7398,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3500,Z7529,(R (R Z268 u2 2) u5 5)⟩,⟨(R u118 Z1141 118),Z5184,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1863,Z5954,Z1863,Z1863⟩,⟨(R u113 Z2506 113),(R (R Z6814 u55 55) u119 119),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u74 Z499 74),Z3716,Z7649,(R u74 Z499 74)⟩,⟨Z1360,Z5358,Z1360,Z1360⟩,⟨(R u48 Z2035 48),Z6122,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u118 Z2778 118),Z6945,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨(R u74 Z703 74),Z4588,Z7779,(R u74 Z703 74)⟩,⟨(R u32 Z1522 32),Z5574,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2217,Z6411,Z2217,Z2217⟩,⟨(R Z3047 u121 121),Z7079,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨Z990,Z4858,Z990,Z990⟩,⟨Z1712,Z5767,Z1712,Z1712⟩,⟨Z2348,(R (R Z6637 u55 55) u119 119),Z2348,Z2348⟩,⟨(R Z3261 u119 119),Z7417,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3339,Z7453,(R u75 (R u65 Z116 65) 75)⟩,⟨Z1034,Z4921,Z1034,Z1034⟩,⟨Z1762,Z5813,Z1762,Z1762⟩,⟨Z2401,Z6713,Z2401,Z2401⟩⟩,⟨⟨Z320,Z3572,(R (R Z7561 u55 55) u119 119),Z320⟩,⟨(R u32 Z1203 32),Z5233,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z1919 u69 69),Z6000,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u113 Z2615 113),Z6848,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u75 Z557 75),Z3794,Z7672,(R u75 Z557 75)⟩,⟨(R u32 Z1414 32),Z5394,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2084,Z6313,Z2084,Z2084⟩,⟨(R u49 Z2904 49),Z6976,(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4758,(R (R Z7813 u55 55) u119 119),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1575 32),Z5665,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2255 48),Z6460,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3103,Z7135,Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3395,Z7477,(R (R Z164 u2 2) u3 3)⟩,⟨Z1077,Z5058,Z1077,Z1077⟩,⟨Z1813,Z5843,Z1813,Z1813⟩,⟨(R u112 Z2434 112),Z6740,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨(R Z352 u69 69),Z3637,Z7590,(R Z352 u69 69)⟩,⟨(R u96 Z1244 96),Z5277,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u118 Z1958 118),Z6046,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z2670,Z6868,Z2670,Z2670⟩⟩,⟨⟨(R u74 Z605 74),Z3854,Z7740,(R u74 Z605 74)⟩,⟨(R u96 Z1452 96),Z5464,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2139,Z6344,Z2139,Z2139⟩,⟨Z2987,Z7006,Z2987,Z2987⟩⟩,⟨⟨Z925,Z4782,(R (R Z7838 u55 55) u119 119),Z925⟩,⟨(R u32 Z1627 32),Z5706,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2306,Z6540,Z2306,Z2306⟩,⟨Z3133,Z7156,Z3133,Z3133⟩⟩⟩,⟨⟨⟨Z187,Z3460,Z7502,Z187⟩,⟨Z1126,Z5109,Z1126,Z1126⟩,⟨Z1845,Z5863,Z1845,Z1845⟩,⟨(R u112 Z2477 112),Z6791,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z391,Z3672,(R (R Z7619 u55 55) u119 119),Z391⟩,⟨(R u89 Z1337 89),Z5312,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2010,Z6080,Z2010,Z2010⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6899,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z660,Z3877,(R (R Z7765 u55 55) u119 119),Z660⟩,⟨(R u89 Z1503 89),Z5547,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u74 Z2178 74),(R (R Z6386 u55 55) u119 119),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R Z3021 u51 51),(R (R Z7032 u55 55) u119 119),(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨Z967,Z4817,Z967,Z967⟩,⟨(R u96 Z1651 96),Z5741,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2335,Z6596,Z2335,Z2335⟩,⟨(R u118 Z3189 118),Z7403,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩⟩,⟨⟨⟨Z286,Z3506,Z7533,Z286⟩,⟨Z1159,Z5191,Z1159,Z1159⟩,⟨Z1868,Z5960,Z1868,Z1868⟩,⟨(R u113 Z2513 113),Z6820,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u74 Z503 74),Z3741,Z7653,(R u74 Z503 74)⟩,⟨(R (R Z1383 u11 11) u25 25),Z5363,(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,⟨(R u48 Z2044 48),Z6136,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u118 Z2782 118),Z6951,(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨Z721,Z4676,Z7785,Z721⟩,⟨(R u32 Z1532 32),Z5583,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2226,Z6420,Z2226,Z2226⟩,⟨Z3052,Z7100,Z3052,Z3052⟩⟩,⟨⟨Z999,Z4863,Z999,Z999⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5773,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2352 48),Z6644,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7422,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39807 ok39807)
