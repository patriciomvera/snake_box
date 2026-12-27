import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s31690 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 5829873768000938803216) (lf 15838576690) (lf 57349)) (node (lf 11879702695) (lf 7822239234749645635624) (lf 11879702695) (lf 11879702695)) (node (lf 122609439695047) (lf 2105394) (lf 122609439695047) (lf 122609439695047)) (node (lf 135805995245751) (lf 891790798927478798) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 112160656195725) (lf 7527046284777389129752) (lf 9076861044835752968266) (lf 112160656195725)) (node (lf 8120639541) (lf 9371909859828724056118) (lf 8120639541) (lf 8120639541)) (node (lf 5973286937) (lf 1157562559563251828) (lf 5973286937) (lf 5973286937)) (node (lf 1056889) (lf 1107993268392067094) (lf 1056889) (lf 1056889))) (node (node (lf 972878685320454280) (lf 7822131141761518780444) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 17114325167) (lf 10805641224) (lf 17114325167) (lf 17114325167)) (node (lf 14967038111) (lf 134149546344456) (lf 14967038111) (lf 14967038111)) (node (lf 3227941) (lf 16375513114) (lf 3227941) (lf 3227941))) (node (node (lf 125356406538405) (lf 6862972508620426952734) (lf 125356406538405) (lf 125356406538405)) (node (lf 114912455614601) (lf 1056790) (lf 114912455614601) (lf 114912455614601)) (node (lf 139104396091565) (lf 111060070252556) (lf 139104396091565) (lf 139104396091565)) (node (lf 3359055) (lf 909818389160411174) (lf 3359055) (lf 3359055)))) (node (node (node (lf 2617434119) (lf 8043618164838932889616) (lf 111063828348996) (lf 2617434119)) (node (lf 7583703057) (lf 9298059825442386935848) (lf 7583703057) (lf 7583703057)) (node (lf 7583965201) (lf 13288874054) (lf 7583965201) (lf 7583965201)) (node (lf 69827377979483) (lf 9530359822) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 113261375783055) (lf 7379508360984463310872) (lf 135247849963602) (lf 113261375783055)) (node (lf 33539064487963) (lf 9298239979323086733370) (lf 33539064487963) (lf 33539064487963)) (node (lf 52232909905995) (lf 7453124191697502322696) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326211) (lf 129749754937366) (lf 3326211) (lf 3326211))) (node (node (lf 51129237069837) (lf 6862972507520915324956) (lf 51129237069837) (lf 51129237069837)) (node (lf 2105535) (lf 141296639819788) (lf 2105535) (lf 2105535)) (node (lf 1826977) (lf 639588120282644492) (lf 1826977) (lf 1826977)) (node (lf 3326257) (lf 9076545771971115532324) (lf 3326257) (lf 3326257))) (node (node (lf 10920724715757726105608) (lf 9150404802561591132190) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 128656686547147) (lf 108862456250394) (lf 128656686547147) (lf 128656686547147)) (node (lf 69826572574767) (lf 747675606019391502) (lf 69826572574767) (lf 69826572574767)) (node (lf 3490145) (lf 909818389697478694) (lf 3490145) (lf 3490145)))) (node (node (node (lf 79791760533807327459983364) (lf 6346391613663047041048) (lf 909835983762571334) (lf 79791760533807327459983364)) (node (lf 31339638579237) (lf 9298239971626505338924) (lf 31339638579237) (lf 31339638579237)) (node (lf 48933972369477) (lf 1107996569813041226) (lf 48933972369477) (lf 48933972369477)) (node (lf 9372081034555501002938) (lf 111055640674326) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 7674566190327676371080) (lf 7896044216647034552344) (lf 1126034055449444462) (lf 7674566190327676371080)) (node (lf 4094009373) (lf 9372081008709192351820) (lf 4094009373) (lf 4094009373)) (node (lf 6241869909) (lf 9127018504) (lf 6241869909) (lf 6241869909)) (node (lf 3293455) (lf 1098968476816801818) (lf 3293455) (lf 3293455))) (node (node (lf 34636696838159) (lf 8043681221830785957916) (lf 34636696838159) (lf 34636696838159)) (node (lf 1459212463857270853) (lf 88520215707662) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 15906676933) (lf 1098955282677186572) (lf 15906676933) (lf 15906676933)) (node (lf 3408193) (lf 7453376408669798318116) (lf 3408193) (lf 3408193))) (node (node (lf 15772115117) (lf 9150485867354883948574) (lf 15772115117) (lf 15772115117)) (node (lf 114912724082885) (lf 90170758414372) (lf 114912724082885) (lf 114912724082885)) (node (lf 68727597867061) (lf 7231862345302922264590) (lf 68727597867061) (lf 68727597867061)) (node (lf 3309941) (lf 135251071254566) (lf 3309941) (lf 3309941)))) (node (node (node (lf 5033385995) (lf 6420223625954293252120) (lf 1126008766681956422) (lf 5033385995)) (node (lf 30239992635415) (lf 7896026217641687826484) (lf 30239992635415) (lf 30239992635415)) (node (lf 47834326425623) (lf 16375881844) (lf 47834326425623) (lf 47834326425623)) (node (lf 139105067245757) (lf 91264968343574) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 30238650343447) (lf 9298086838244058185752) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228341791) (lf 88520082333708) (lf 4228341791) (lf 4228341791)) (node (lf 14832803997) (lf 9127215112) (lf 14832803997) (lf 14832803997)) (node (lf 3473689) (lf 107757643005978) (lf 3473689) (lf 3473689))) (node (node (lf 1319069) (lf 6862945487022662680606) (lf 1319069) (lf 1319069)) (node (lf 5839118407) (lf 141296774529038) (lf 5839118407) (lf 5839118407)) (node (lf 2056427) (lf 91268860657676) (lf 2056427) (lf 2056427)) (node (lf 3408201) (lf 1107975676206137380) (lf 3408201) (lf 3408201))) (node (node (lf 11611185293) (lf 7379472340983537303592) (lf 11611185293) (lf 11611185293)) (node (lf 8707854109071898132620) (lf 141298384912422) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298276040563618382004) (lf 9076545759876487626766) (lf 9298276040563618382004) (lf 9298276040563618382004)) (node (lf 3391869) (lf 108857154650162) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 2483101701) (lf 6641539514444890226704) (lf 16778215474) (lf 2483101701)) (node (lf 11745419407) (lf 9371765736944066543656) (lf 11745419407) (lf 11745419407)) (node (lf 999913480378728646) (lf 135250735710258) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 1117028513516011702) (lf 111060204470286) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1171471) (lf 6715398552731947221016) (lf 1126010965705211978) (lf 1171471)) (node (lf 12416639157) (lf 9372080996614564446262) (lf 12416639157) (lf 12416639157)) (node (lf 16711885015) (lf 630578716367486984) (lf 16711885015) (lf 16711885015)) (node (lf 2105593) (lf 1107994367903711254) (lf 2105593) (lf 2105593))) (node (node (lf 50029725442059) (lf 9150296715071022415900) (lf 50029725442059) (lf 50029725442059)) (node (lf 516153) (lf 1098966828892192776) (lf 516153) (lf 516153)) (node (lf 778329) (lf 9224434961141814099976) (lf 778329) (lf 778329)) (node (lf 3211559) (lf 1099008059235991578) (lf 3211559) (lf 3211559))) (node (node (lf 3691323431) (lf 6862999530218191224862) (lf 3691323431) (lf 3691323431)) (node (lf 7969930299079227113608) (lf 141303753916438) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 130307497500845) (lf 9224281840953506480140) (lf 130307497500845) (lf 130307497500845)) (node (lf 3277139) (lf 1098969576328544294) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13745036271623) (lf 9372080975723843518480) (lf 107759522168900) (lf 13745036271623)) (node (lf 11879702673) (lf 7896161319033439420456) (lf 11879702673) (lf 11879702673)) (node (lf 14027448465) (lf 108860309094470) (lf 14027448465) (lf 14027448465)) (node (lf 1702429936701104218) (lf 1062927584767868942) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 26939175854089) (lf 7379517368183718068248) (lf 134156257230956) (lf 26939175854089)) (node (lf 67623924949019) (lf 9298140907827865796680) (lf 67623924949019) (lf 67623924949019)) (node (lf 50033349713947) (lf 639585921259388936) (lf 50033349713947) (lf 50033349713947)) (node (lf 3482023) (lf 135247849963542) (lf 3482023) (lf 3482023))) (node (node (lf 85837127663781805736280076) (lf 7896026204447548293148) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105533) (lf 909815644810723340) (lf 2105533) (lf 2105533)) (node (lf 1810593) (lf 882782497342144524) (lf 1810593) (lf 1810593)) (node (lf 3277107) (lf 909817289648783396) (lf 3277107) (lf 3277107))) (node (node (lf 101716168335525) (lf 7600896314765679738910) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535388921925) (lf 17247649818) (lf 44535388921925) (lf 44535388921925)) (node (lf 111225898279995991998988336) (lf 78072707727374) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3244397) (lf 9002920926362240368678) (lf 3244397) (lf 3244397)))) (node (node (node (lf 110512261177481) (lf 6862900447727854010392) (lf 1062958370959016006) (lf 110512261177481)) (node (lf 64324987412517) (lf 7822230230848925761582) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135158341) (lf 141303082745938) (lf 64327135158341) (lf 64327135158341)) (node (lf 2072701) (lf 137447140966422) (lf 2072701) (lf 2072701))) (node (node (lf 1286297) (lf 7822320290746845429784) (lf 1286297) (lf 1286297)) (node (lf 12685107373) (lf 9372026969911710318676) (lf 12685107373) (lf 12685107373)) (node (lf 6241820749) (lf 90169080578056) (lf 6241820749) (lf 6241820749)) (node (lf 3440913) (lf 909818389160312858) (lf 3440913) (lf 3440913))) (node (node (lf 122608365592719) (lf 8043735265026314502172) (lf 122608365592719) (lf 122608365592719)) (node (lf 117111747322053) (lf 141296774037518) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369543845) (lf 7305649320498383061004) (lf 15369543845) (lf 15369543845)) (node (lf 3522881) (lf 9002902910864219226148) (lf 3522881) (lf 3522881))) (node (node (lf 15704998062) (lf 7896134291938117009438) (lf 15704998062) (lf 15704998062)) (node (lf 112713566560397) (lf 90170758676516) (lf 112713566560397) (lf 112713566560397)) (node (lf 1675407238955171892) (lf 90169483231246) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3424633) (lf 9076861025044543668262) (lf 3424633) (lf 3424633)))) (node (node (node (lf 24740957921293) (lf 7379454317788934766616) (lf 1062960569982271562) (lf 24740957921293)) (node (lf 65424633159703) (lf 8855355988668131672116) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415303) (lf 16778535034) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445872510601273245884) (lf 1098969576328445974) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 47832447049751) (lf 9150548914451132366872) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341879) (lf 725156514947497992) (lf 8523341879) (lf 8523341879)) (node (lf 1826911) (lf 108860778528776) (lf 1826911) (lf 1826911)) (node (lf 3244315) (lf 13288128538) (lf 3244315) (lf 3244315))) (node (node (lf 24741763391493) (lf 7822176178857304195102) (lf 24741763391493) (lf 24741763391493)) (node (lf 13826064583) (lf 141298250317846) (lf 13826064583) (lf 13826064583)) (node (lf 68727060930605) (lf 9076545758776975998988) (lf 68727060930605) (lf 68727060930605)) (node (lf 3162443) (lf 134151425392676) (lf 3162443) (lf 3162443))) (node (node (lf 15906218125) (lf 7379481348182792060968) (lf 15906218125) (lf 15906218125)) (node (lf 44535523106831) (lf 91270270533670) (lf 44535523106831) (lf 44535523106831)) (node (lf 2023543) (lf 78070828908558) (lf 2023543) (lf 2023543)) (node (lf 3506557) (lf 1098987168514752562) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 4630814725) (lf 7895918111459421437968) (lf 1108019656671526962) (lf 4630814725)) (node (lf 3288719405) (lf 7896044225443127574568) (lf 3288719405) (lf 3288719405)) (node (lf 5436465229) (lf 17248583748) (lf 5436465229) (lf 5436465229)) (node (lf 13872528070710259286072) (lf 9076707889463073259534) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 43433863553039) (lf 7600842268271616311320) (lf 15838576722) (lf 43433863553039)) (node (lf 12416622761) (lf 8043699252721969889338) (lf 12416622761) (lf 12416622761)) (node (lf 14564368537) (lf 8707493781512778776584) (lf 14564368537) (lf 14564368537)) (node (lf 3195139) (lf 1107996566926999574) (lf 3195139) (lf 3195139))) (node (node (lf 50031738740763) (lf 6862945485923151052828) (lf 50031738740763) (lf 50031738740763)) (node (lf 1056829) (lf 88520081457164) (lf 1056829) (lf 1056829)) (node (lf 1056857) (lf 6051171644292049518604) (lf 1056857) (lf 1056857)) (node (lf 3522857) (lf 1126034055449444378) (lf 3522857) (lf 3522857))) (node (node (lf 100067236446375) (lf 8043591150937750011934) (lf 100067236446375) (lf 100067236446375)) (node (lf 50032947060747) (lf 141298250317850) (lf 50032947060747) (lf 50032947060747)) (node (lf 8855504637150434525356) (lf 134149814779916) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3424597) (lf 107763280150566) (lf 3424597) (lf 3424597)))) (node (node (node (lf 40133315338245) (lf 6715317487938654404632) (lf 134153572876356) (lf 40133315338245)) (node (lf 16174686381) (lf 9372026945722454507560) (lf 16174686381) (lf 16174686381)) (node (lf 16174948553) (lf 141300800831562) (lf 16174948553) (lf 16174948553)) (node (lf 140204713140467) (lf 1098956382189502478) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 82209907356971112272592904) (lf 7896026202248525037592) (lf 16778215534) (lf 82209907356971112272592904)) (node (lf 1548349) (lf 9372081006510169096264) (lf 1548349) (lf 1548349)) (node (lf 138003542139083) (lf 747672307484508168) (lf 138003542139083) (lf 138003542139083)) (node (lf 3211529) (lf 747687700647411738) (lf 3211529) (lf 3211529))) (node (node (lf 990895282853224588) (lf 7527109337371195686940) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1450145) (lf 17248124940) (lf 1450145) (lf 1450145)) (node (lf 2105553) (lf 747674506507796492) (lf 2105553) (lf 2105553)) (node (lf 3391797) (lf 90167335862308) (lf 3391797) (lf 3391797))) (node (node (lf 6789194545579406164104) (lf 8855274911780210950174) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 42336231399437) (lf 10805428250) (lf 42336231399437) (lf 42336231399437)) (node (lf 140753663525040) (lf 78070828711950) (lf 140753663525040) (lf 140753663525040)) (node (lf 3408241) (lf 1062940778772971558) (lf 3408241) (lf 3408241)))) (node (node (node (lf 109962438246537) (lf 7822131139562495524888) (lf 13288456262) (lf 109962438246537)) (node (lf 12416622757) (lf 7896026214343152943150) (lf 12416622757) (lf 12416622757)) (node (lf 12544308438262711230532) (lf 134149076582482) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 68727732019261) (lf 90165456699414) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1745053) (lf 9150485864056349065240) (lf 1745053) (lf 1745053)) (node (lf 12685058205) (lf 9298239996915272777818) (lf 12685058205) (lf 12685058205)) (node (lf 6241755165) (lf 9076536749378697986056) (lf 6241755165) (lf 6241755165)) (node (lf 3162391) (lf 91266847391770) (lf 3162391) (lf 3162391))) (node (node (lf 999903581619609742) (lf 9298140883638609985564) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 116561924391109) (lf 88520216166414) (lf 116561924391109) (lf 116561924391109)) (node (lf 909351) (lf 738667312084975628) (lf 909351) (lf 909351)) (node (lf 3260741) (lf 8707773020082839044132) (lf 3260741) (lf 3260741))) (node (node (lf 11068316686594672459788) (lf 8855401012569777553438) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 114912724033677) (lf 90170758905892) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104933028021) (lf 9076536752677232869390) (lf 139104933028021) (lf 139104933028021)) (node (lf 3539321) (lf 1125991174495911974) (lf 3539321) (lf 3539321)))) (node (node (node (lf 42334217805837) (lf 7895963151853741735960) (lf 1126010965704982602) (lf 42334217805837)) (node (lf 135802505322663) (lf 9372080995515052818484) (lf 135802505322663) (lf 135802505322663)) (node (lf 135254830153943) (lf 1157560360003092588) (lf 135254830153943) (lf 135254830153943)) (node (lf 115457138711704186097745982) (lf 5503336470) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 10256777044238889312262) (lf 6198817663272125448220) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12819325111) (lf 88519813054472) (lf 12819325111) (lf 12819325111)) (node (lf 8523604055) (lf 909801898902110216) (lf 8523604055) (lf 8523604055)) (node (lf 3375389) (lf 111056177938458) (lf 3375389) (lf 3375389))) (node (node (lf 1315079681179164676) (lf 6641602572536254922782) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 44535120453701) (lf 17247387670) (lf 44535120453701) (lf 44535120453701)) (node (lf 1639371844329504812) (lf 1107962482066341900) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3293515) (lf 9076861023945032040484) (lf 3293515) (lf 3293515))) (node (node (lf 130303739076749) (lf 6715425583125804515368) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232104534031) (lf 1157560355305472038) (lf 52232104534031) (lf 52232104534031)) (node (lf 66528440148023) (lf 1125977980355887118) (lf 66528440148023) (lf 66528440148023)) (node (lf 3408255) (lf 111058056986674) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 4764803079) (lf 6715425569931664982032) (lf 891820485741428804) (lf 4764803079)) (node (lf 3288702993) (lf 7822320299542938452008) (lf 3288702993) (lf 3288702993)) (node (lf 7583965261) (lf 1126007669787672644) (lf 7583965261) (lf 7583965261)) (node (lf 9445854497302812229816) (lf 1098956382189273102) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 81605370723245044522893318) (lf 9150368770466037219352) (lf 16778215506) (lf 81605370723245044522893318)) (node (lf 16711622825) (lf 8855419042361449857082) (lf 16711622825) (lf 16711622825)) (node (lf 1794139) (lf 639585915353808904) (lf 1794139) (lf 1794139)) (node (lf 3260675) (lf 901142) (lf 3260675) (lf 3260675))) (node (node (lf 10404369013426366930954) (lf 6862963500321660567580) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1564861) (lf 738678858970333196) (lf 1564861) (lf 1564861)) (node (lf 1827037) (lf 7453124193896525578252) (lf 1827037) (lf 1827037)) (node (lf 3457325) (lf 91270471270436) (lf 3457325) (lf 3457325))) (node (node (lf 1384489) (lf 7600878300367170224158) (lf 1384489) (lf 1384489)) (node (lf 1486237360290619402) (lf 17247387674) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 8523751535) (lf 9076861010750892507148) (lf 8523751535) (lf 8523751535)) (node (lf 3375457) (lf 8707755006783841157158) (lf 3375457) (lf 3375457)))) (node (node (node (lf 40133852274697) (lf 7600761203478323494936) (lf 1107993268392411204) (lf 40133852274697)) (node (lf 168228903354419) (lf 9371783753541599313964) (lf 168228903354419) (lf 168228903354419)) (node (lf 185823237144659) (lf 1062960573539254346) (lf 185823237144659) (lf 185823237144659)) (node (lf 139105067032763) (lf 9224470993237368012814) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 79724190736521) (lf 9297978751853001097240) (lf 1099008059236008044) (lf 79724190736521)) (node (lf 8389107771) (lf 9150666036628746534988) (lf 8389107771) (lf 8389107771)) (node (lf 137453853442267) (lf 1098953083653898248) (lf 137453853442267) (lf 137453853442267)) (node (lf 3162383) (lf 90165456699418) (lf 3162383) (lf 3162383))) (node (node (lf 52228882915351) (lf 8855274910680699322396) (lf 52228882915351) (lf 52228882915351)) (node (lf 1613893) (lf 1098966829160628236) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 76971317084172) (lf 1990885) (lf 1990885)) (node (lf 3424567) (lf 7453367401470543560740) (lf 3424567) (lf 3424567))) (node (node (lf 828759099802173576) (lf 7527172388865490616350) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 59929625468941) (lf 141303753916442) (lf 59929625468941) (lf 59929625468941)) (node (lf 16846332147) (lf 1098956382188814350) (lf 16846332147) (lf 16846332147)) (node (lf 3506545) (lf 1125991174495682598) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1812045835) (lf 9150296712871999160344) (lf 1062958371093446726) (lf 1812045835)) (node (lf 1098981675520925860) (lf 9298113871936450363438) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16443416773) (lf 15839010924) (lf 16443416773) (lf 16443416773)) (node (lf 114852675792889672121417788) (lf 1107975676205760534) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14295670937) (lf 7822347312344609701912) (lf 14295670937) (lf 14295670937)) (node (lf 16980091037) (lf 9298276037806919712880) (lf 16980091037) (lf 16980091037)) (node (lf 16980353243) (lf 91268592222216) (lf 16980353243) (lf 16980353243)) (node (lf 3293463) (lf 111055640870938) (lf 3293463) (lf 3293463))) (node (node (lf 270365) (lf 6346436652957855711262) (lf 270365) (lf 270365)) (node (lf 1630279) (lf 9530515470) (lf 1630279) (lf 1630279)) (node (lf 16846266603) (lf 7231871351402665394188) (lf 16846266603) (lf 16846266603)) (node (lf 3227975) (lf 9224281854147646013476) (lf 3227975) (lf 3227975))) (node (node (lf 11879686309) (lf 9298140884738121613342) (lf 11879686309) (lf 11879686309)) (node (lf 130305886822541) (lf 91270270042150) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104664461493) (lf 91268994875406) (lf 139104664461493) (lf 139104664461493)) (node (lf 3277179) (lf 107757643006002) (lf 3277179) (lf 3277179)))) (node (node (node (lf 95118293082253) (lf 9297915701458217795608) (lf 135253487173706) (lf 95118293082253)) (node (lf 1515577) (lf 9371864823832450269238) (lf 1515577) (lf 1515577)) (node (lf 5973401625) (lf 141304022384750) (lf 5973401625) (lf 5973401625)) (node (lf 1153061708849987774) (lf 135247849472022) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 84628054252200188107210760) (lf 6862900449926877265948) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819292335) (lf 1157532865501102088) (lf 12819292335) (lf 12819292335)) (node (lf 14967070935) (lf 1062924286098554888) (lf 14967070935) (lf 14967070935)) (node (lf 3490077) (lf 1107996566926999578) (lf 3490077) (lf 3490077))) (node (node (lf 125906229469349) (lf 8043555122140730982430) (lf 125906229469349) (lf 125906229469349)) (node (lf 12101460473106039078920) (lf 10805198870) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 139104127639757) (lf 108861046964236) (lf 139104127639757) (lf 139104127639757)) (node (lf 3440973) (lf 1125990074984284196) (lf 3440973) (lf 3440973))) (node (node (lf 61026049777679) (lf 7896017203845363302440) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929432590) (lf 111061479538738) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140204444672215) (lf 882783599672721422) (lf 140204444672215) (lf 140204444672215)) (node (lf 5829855753602429288464) (lf 129749620506674) (lf 5829855753602429288464) (lf 5829855753602429288464)))))) (node (node (node (node (node (lf 90117) (lf 6862891436130552741904) (lf 901170) (lf 90117)) (node (lf 11879702671) (lf 7896026211044618059816) (lf 11879702671) (lf 11879702671)) (node (lf 113813078204559) (lf 141303082745906) (lf 113813078204559) (lf 113813078204559)) (node (lf 140204310192311) (lf 9002902898769591320590) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 112161729937549) (lf 7600833261072361553944) (lf 9224434997425697816650) (lf 112161729937549)) (node (lf 3825541145) (lf 9371927874227233570870) (lf 3825541145) (lf 3825541145)) (node (lf 8120901657) (lf 1157562559697469558) (lf 8120901657) (lf 8120901657)) (node (lf 1056881) (lf 13288128534) (lf 1056881) (lf 1056881))) (node (node (lf 32437673631771) (lf 7895918118056491204636) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114325151) (lf 17248092168) (lf 17114325151) (lf 17114325151)) (node (lf 17114587343) (lf 135249057988616) (lf 17114587343) (lf 17114587343)) (node (lf 3260709) (lf 16509747226) (lf 3260709) (lf 3260709))) (node (node (lf 125356406571173) (lf 7379481342685233922078) (lf 125356406571173) (lf 125356406571173)) (node (lf 119310502125705) (lf 2105366) (lf 119310502125705) (lf 119310502125705)) (node (lf 132507057627309) (lf 8707773006888699510796) (lf 132507057627309) (lf 132507057627309)) (node (lf 3162451) (lf 91264968441894) (lf 3162451) (lf 3162451)))) (node (node (node (lf 4764917767) (lf 9371864802941729341456) (lf 909834884250943556) (lf 4764917767)) (node (lf 91882494582086001678942224) (lf 9371864816135868874792) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14027448525) (lf 17248600134) (lf 14027448525) (lf 14027448525)) (node (lf 69827377979451) (lf 134149948997646) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 113261375897743) (lf 7600869289869380583448) (lf 137447141654610) (lf 113261375897743)) (node (lf 67624059232283) (lf 9372026955618059157562) (lf 67624059232283) (lf 67624059232283)) (node (lf 52232909905947) (lf 639585919380340744) (lf 52232909905947) (lf 52232909905947)) (node (lf 3350935) (lf 1108015258624950294) (lf 3350935) (lf 3350935))) (node (node (lf 10478020867438799962124) (lf 8043564128240474112028) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1548473) (lf 882794047046451212) (lf 1548473) (lf 1548473)) (node (lf 1810649) (lf 9002650696090946486284) (lf 1810649) (lf 1810649)) (node (lf 3162419) (lf 9224119724561060380708) (lf 3162419) (lf 3162419))) (node (node (lf 10920724719606218145800) (lf 9371765731446508404766) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 128657491853515) (lf 111061479538714) (lf 128657491853515) (lf 128657491853515)) (node (lf 8523735119) (lf 78068681195534) (lf 8523735119) (lf 8523735119)) (node (lf 3514795) (lf 111061815083046) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79791760605864921497911300) (lf 6420178589958019465240) (lf 9002920943954426413126) (lf 79791760605864921497911300)) (node (lf 64325255864371) (lf 9372026947921477763116) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327403610195) (lf 1157560357721391178) (lf 64327403610195) (lf 64327403610195)) (node (lf 9372081034554964132026) (lf 213014) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 7674638256168252850316) (lf 8043618169236979400728) (lf 1126035154961088622) (lf 7674638256168252850316)) (node (lf 8389107757) (lf 9298239990318203011150) (lf 8389107757) (lf 8389107757)) (node (lf 6241869901) (lf 1098953083653931016) (lf 6241869901) (lf 6241869901)) (node (lf 3326223) (lf 1107975676205760538) (lf 3326223) (lf 3326223))) (node (node (lf 52228882882575) (lf 8043699236229295472668) (lf 52228882882575) (lf 52228882882575)) (node (lf 1459208065542299652) (lf 738678859104550926) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 15906676901) (lf 6125057699778824273932) (lf 15906676901) (lf 15906676901)) (node (lf 3440961) (lf 108862657576996) (lf 3440961) (lf 3440961))) (node (node (lf 12483674284) (lf 9298059819944828796958) (lf 12483674284) (lf 12483674284)) (node (lf 114912724082829) (lf 90168610930724) (lf 114912724082829) (lf 114912724082829)) (node (lf 66528305913909) (lf 7305649321597894688782) (lf 66528305913909) (lf 66528305913909)) (node (lf 3252619) (lf 137450094542886) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1155085) (lf 6641584554839210524696) (lf 9076897071433748742214) (lf 1155085)) (node (lf 65424633258023) (lf 9371765743541136310324) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426781003799) (lf 17248977012) (lf 65426781003799) (lf 65426781003799)) (node (lf 9445872513900345131196) (lf 11140382742) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 47830836387863) (lf 9371873814539030609944) (lf 47830836387863) (lf 47830836387863)) (node (lf 8523341883) (lf 2105377) (lf 8523341883) (lf 8523341883)) (node (lf 16980353229) (lf 74774173073416) (lf 16980353229) (lf 16980353229)) (node (lf 3490073) (lf 13153894426) (lf 3490073) (lf 3490073))) (node (node (lf 1319065) (lf 7379454321087469649950) (lf 1319065) (lf 1319065)) (node (lf 5839052807) (lf 1098966829294845966) (lf 5839052807) (lf 5839052807)) (node (lf 1925323) (lf 8707610877302113878028) (lf 1925323) (lf 1925323)) (node (lf 3424585) (lf 1125990074984054820) (lf 3424585) (lf 3424585))) (node (node (lf 15906218149) (lf 7600833269868454576168) (lf 15906218149) (lf 15906218149)) (node (lf 8707854109071898083468) (lf 11141390374) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9150688575524852891828) (lf 9224119712466432475150) (lf 9150688575524852891828) (lf 9150688575524852891828)) (node (lf 3416479) (lf 13288128562) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 4630585349) (lf 6862900443329807499280) (lf 134148204118066) (lf 4630585349)) (node (lf 12819226767) (lf 7379535391378320605224) (lf 12819226767) (lf 12819226767)) (node (lf 8191291231262545068174) (lf 141303753916466) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1144050661371592886) (lf 8707773007988211138574) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 17043571204107) (lf 6862972505321892069400) (lf 9076897073632771997770) (lf 17043571204107)) (node (lf 12416639145) (lf 8043681238323460374586) (lf 12416639145) (lf 12416639145)) (node (lf 14564384921) (lf 7305541231908302716936) (lf 14564384921) (lf 14564384921)) (node (lf 2105585) (lf 13556596758) (lf 2105585) (lf 2105585))) (node (node (lf 50031738724379) (lf 9297870667660967264284) (lf 50031738724379) (lf 50031738724379)) (node (lf 516145) (lf 1157559253780561928) (lf 516145) (lf 516145)) (node (lf 761945) (lf 1125974681821495304) (lf 761945) (lf 761945)) (node (lf 3260711) (lf 134148204118042) (lf 3260711) (lf 3260711))) (node (node (lf 3691372583) (lf 7379508364282998194206) (lf 3691372583) (lf 3691372583)) (node (lf 972891882211819656) (lf 137449758998550) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 139104127393965) (lf 9395912716) (lf 139104127393965) (lf 139104127393965)) (node (lf 3293523) (lf 1107976775717503014) (lf 3293523) (lf 3293523)))) (node (node (node (lf 22541129293831) (lf 5829873772398985314328) (lf 1126007667170099268) (lf 22541129293831)) (node (lf 16174686383) (lf 8043744278822639026216) (lf 16174686383) (lf 16174686383)) (node (lf 14027432137) (lf 1098987171535028294) (lf 14027432137) (lf 14027432137)) (node (lf 1702429936701104186) (lf 9003074035555431710734) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 44531361898505) (lf 7527091320773662916632) (lf 135255768875116) (lf 44531361898505)) (node (lf 16845873339) (lf 9371927884122838220872) (lf 16845873339) (lf 16845873339)) (node (lf 67626072694811) (lf 9002650693891923230728) (lf 67626072694811) (lf 67626072694811)) (node (lf 3514795) (lf 137447141654550) (lf 3514795) (lf 3514795))) (node (node (lf 10478164998020239958028) (lf 8043600157037493141532) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1515697) (lf 88520081948684) (lf 1515697) (lf 1515697)) (node (lf 1777873) (lf 9395421196) (lf 1777873) (lf 1777873)) (node (lf 3309875) (lf 90165456814116) (lf 3309875) (lf 3309875))) (node (node (lf 92919941079177) (lf 7822257243650597011486) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928820162635) (lf 1318938) (lf 59928820162635) (lf 59928820162635)) (node (lf 13577380161132323012656) (lf 738668406630465550) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3309933) (lf 9076707902657212792870) (lf 3309933) (lf 3309933)))) (node (node (node (lf 110512261243017) (lf 7379409281792660979736) (lf 108859033796678) (lf 110512261243017)) (node (lf 11363464596172608782372) (lf 8855247898978539700270) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 12544200349672429731908) (lf 7382646817) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 68727732084845) (lf 90163309215766) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1482905) (lf 7896107267041817853976) (lf 1482905) (lf 1482905)) (node (lf 12685107357) (lf 9372081013107238862932) (lf 12685107357) (lf 12685107357)) (node (lf 8389369941) (lf 8707601867903835865096) (lf 8389369941) (lf 8389369941)) (node (lf 3457297) (lf 91264968343578) (lf 3457297) (lf 3457297))) (node (node (lf 104464343359630) (lf 8043744272225569259548) (lf 104464343359630) (lf 104464343359630)) (node (lf 125907840344261) (lf 882794047180668942) (lf 125907840344261) (lf 125907840344261)) (node (lf 1099008066820014244) (lf 7453223273088327909388) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3547567) (lf 9076689887159191650340) (lf 3547567) (lf 3547567))) (node (node (lf 1417261) (lf 8043708244528061857822) (lf 1417261) (lf 1417261)) (node (lf 130306960629963) (lf 11007172644) (lf 130306960629963) (lf 130306960629963)) (node (lf 139104664576213) (lf 8707601871202370748430) (lf 139104664576213) (lf 139104664576213)) (node (lf 3449251) (lf 9224434977634488516646) (lf 3449251) (lf 3449251)))) (node (node (node (lf 42333143965709) (lf 7527028270378879615000) (lf 111058057052234) (lf 42333143965709)) (node (lf 93694038668630720082395158) (lf 9371864822732938641460) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804653068487) (lf 17249026170) (lf 135804653068487) (lf 135804653068487)) (node (lf 2089087) (lf 1107976775717404694) (lf 2089087) (lf 2089087))) (node (node (lf 47832446984199) (lf 9371909843336049639448) (lf 47832446984199) (lf 47832446984199)) (node (lf 4228243487) (lf 1157502079175065608) (lf 4228243487) (lf 4228243487)) (node (lf 6376087639) (lf 891787500392595464) (lf 6376087639) (lf 6376087639)) (node (lf 3277083) (lf 1062958370958917658) (lf 3277083) (lf 3277083))) (node (node (lf 10773132750418941878276) (lf 7895963155152276619294) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 14362935495) (lf 91270269943830) (lf 14362935495) (lf 14362935495)) (node (lf 62129722466349) (lf 891789696731332620) (lf 62129722466349) (lf 62129722466349)) (node (lf 3195211) (lf 135250937036836) (lf 3195211) (lf 3195211))) (node (node (lf 97318390243469) (lf 7600842277067709333544) (lf 97318390243469) (lf 97318390243469)) (node (lf 61028331806735) (lf 1098969579348983846) (lf 61028331806735) (lf 61028331806735)) (node (lf 8523817079) (lf 9529868302) (lf 8523817079) (lf 8523817079)) (node (lf 3539325) (lf 1107994367903711282) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1006706695) (lf 8043492064049366286352) (lf 7453376426261984362564) (lf 1006706695)) (node (lf 3288719377) (lf 8043618178033072422952) (lf 3288719377) (lf 3288719377)) (node (lf 5436465225) (lf 1157554859760517188) (lf 5436465225) (lf 5436465225)) (node (lf 13872528070710125068344) (lf 9530130446) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 81604190059559036492267526) (lf 7822203197156533583896) (lf 901202) (lf 81604190059559036492267526)) (node (lf 12416622745) (lf 8043708259921224646714) (lf 12416622745) (lf 12416622745)) (node (lf 16711885001) (lf 630578722004631560) (lf 16711885001) (lf 16711885001)) (node (lf 3219847) (lf 1126010965704917014) (lf 3219847) (lf 3219847))) (node (node (lf 10404224882845128286218) (lf 7379454319987958022172) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 466993) (lf 88520081489932) (lf 466993) (lf 466993)) (node (lf 729121) (lf 6124958620587021942796) (lf 729121) (lf 729121)) (node (lf 3375405) (lf 7305658340891777351716) (lf 3375405) (lf 3375405))) (node (node (lf 11678318759) (lf 8855247890182446678046) (lf 11678318759) (lf 11678318759)) (node (lf 1486237360290627659) (lf 91270269943834) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 9298240007368015970476) (lf 135249326424076) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3539285) (lf 9002893904764476096550) (lf 3539285) (lf 3539285)))) (node (node (node (lf 22541666164741) (lf 6862891440528599253016) (lf 135253084520516) (lf 22541666164741)) (node (lf 11879653521) (lf 9372080988917983051816) (lf 11879653521) (lf 11879653521)) (node (lf 14027399313) (lf 13557309514) (lf 14027399313) (lf 14027399313)) (node (lf 140204713140459) (lf 1107963581578461198) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 82209907429036952849072140) (lf 8043600154838469885976) (lf 135256305746036) (lf 82209907429036952849072140)) (node (lf 4094124085) (lf 8855392030659290234956) (lf 4094124085) (lf 4094124085)) (node (lf 138003676356811) (lf 74770146312200) (lf 138003676356811) (lf 138003676356811)) (node (lf 3178765) (lf 882795691481792538) (lf 3178765) (lf 3178765))) (node (node (lf 1302559) (lf 7600896313666168111132) (lf 1302559) (lf 1302559)) (node (lf 2105521) (lf 1157554856002420748) (lf 2105521) (lf 2105521)) (node (lf 1712289) (lf 76969169600524) (lf 1712289) (lf 1712289)) (node (lf 3424565) (lf 1098968476816916516) (lf 3424565) (lf 3424565))) (node (node (lf 828759099802173604) (lf 9150422816960100646942) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 59928551710733) (lf 17247879194) (lf 59928551710733) (lf 59928551710733)) (node (lf 140753663295664) (lf 9529671694) (lf 140753663295664) (lf 140753663295664)) (node (lf 3441009) (lf 91266847752230) (lf 3441009) (lf 3441009)))) (node (node (node (lf 109962438312073) (lf 7895918115857467949080) (lf 134153707094086) (lf 109962438312073)) (node (lf 16443187381) (lf 8043618181331607306286) (lf 16443187381) (lf 16443187381)) (node (lf 14564368581) (lf 141303619682386) (lf 14564368581) (lf 14564368581)) (node (lf 114852675792889672658419804) (lf 11006148630) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1745077) (lf 9298059816646293913624) (lf 1745077) (lf 1745077)) (node (lf 16980091061) (lf 9372026973210245202010) (lf 16980091061) (lf 16980091061)) (node (lf 8389369885) (lf 9224110701968642834440) (lf 8389369885) (lf 8389369885)) (node (lf 3211543) (lf 1098969576328445978) (lf 3211543) (lf 3211543))) (node (node (lf 999903581619609742) (lf 9371927859933582409756) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 125358017413317) (lf 141296774299662) (lf 125358017413317) (lf 125358017413317)) (node (lf 974919) (lf 9002749775282748817420) (lf 974919) (lf 974919)) (node (lf 3293509) (lf 909817292064899108) (lf 3293509) (lf 3293509))) (node (node (lf 11068532865974057410572) (lf 9371909846634584522782) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 130306155323533) (lf 1098968479837356068) (lf 130306155323533) (lf 130306155323533)) (node (lf 136905641205941) (lf 9224110705267177717774) (lf 136905641205941) (lf 136905641205941)) (node (lf 3187075) (lf 9224471006431507546150) (lf 3187075) (lf 3187075)))) (node (node (node (lf 80999653353768227677749252) (lf 8043537104443686584344) (lf 129755928952906) (lf 80999653353768227677749252)) (node (lf 104465954168998) (lf 8043618185729653817398) (lf 104465954168998) (lf 104465954168998)) (node (lf 1777753) (lf 134151224066158) (lf 1777753) (lf 1777753)) (node (lf 115457138711701987074490430) (lf 409622) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 10256777044239291965446) (lf 6346391615862070296604) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12819325103) (lf 747686057956655112) (lf 12819325103) (lf 12819325103)) (node (lf 8523604047) (lf 9002920909869565952008) (lf 8523604047) (lf 8523604047)) (node (lf 3391773) (lf 13556596762) (lf 3391773) (lf 3391773))) (node (node (lf 1315079681447600132) (lf 6862963501421172195358) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 48933166964805) (lf 107762944606230) (lf 48933166964805) (lf 48933166964805)) (node (lf 1639378441399271468) (lf 882782498282045452) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3342667) (lf 9224434976534976888868) (lf 3342667) (lf 3342667))) (node (node (lf 130304812884109) (lf 7379508369780556333096) (lf 130304812884109) (lf 130304812884109)) (node (lf 61028197556239) (lf 107762944606258) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826975031351) (lf 7453367389375915655182) (lf 69826975031351) (lf 69826975031351)) (node (lf 3441023) (lf 1098989367538040882) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1543626759) (lf 7379517363785671557136) (lf 9076689904751377694788) (lf 1543626759)) (node (lf 7583703085) (lf 7896107275837910876200) (lf 7583703085) (lf 7583703085)) (node (lf 5436448785) (lf 1157562556342026308) (lf 5436448785) (lf 5436448785)) (node (lf 1153058410315055288) (lf 1107963581578231822) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 113811198713999) (lf 9297942723055982067736) (lf 129749754937426) (lf 113811198713999)) (node (lf 16711622809) (lf 9150566947541339553850) (lf 16711622809) (lf 16711622809)) (node (lf 51133398278171) (lf 6051171642093026263048) (lf 51133398278171) (lf 51133398278171)) (node (lf 3285391) (lf 16375513110) (lf 3285391) (lf 3285391))) (node (node (lf 10404369013426501148682) (lf 8043555121041219354652) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1564857) (lf 1157515273583230988) (lf 1564857) (lf 1564857)) (node (lf 1827033) (lf 639588118403596300) (lf 1827033) (lf 1827033)) (node (lf 3506477) (lf 8707610890496253411364) (lf 3506477) (lf 3506477))) (node (node (lf 22542605918217) (lf 7896026205547059920926) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410416455883) (lf 107762944606234) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584211023) (lf 1098955282677874700) (lf 7584211023) (lf 7584211023)) (node (lf 3408225) (lf 891803993067012134) (lf 3408225) (lf 3408225)))) (node (node (node (lf 40134926016521) (lf 7895909108658213191704) (lf 1126007667170328644) (lf 40134926016521)) (node (lf 168229171789875) (lf 9371864818334892130348) (lf 168229171789875) (lf 168229171789875)) (node (lf 185823505580115) (lf 111061479833674) (lf 185823505580115) (lf 185823505580115)) (node (lf 138005018534075) (lf 9224480000436622770190) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 114908697059465) (lf 9371765728147973521432) (lf 1126029657402884204) (lf 114908697059465)) (node (lf 4094074925) (lf 9298239989218691383372) (lf 4094074925) (lf 4094074925)) (node (lf 137453719216330) (lf 1125974681820774408) (lf 137453719216330) (lf 137453719216330)) (node (lf 3211535) (lf 11006148634) (lf 3211535) (lf 3211535))) (node (node (lf 34636696870927) (lf 9150422815860589019164) (lf 34636696870927) (lf 34636696870927)) (node (lf 46734412161093) (lf 1157559254048997388) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990891) (lf 9395453964) (lf 1990891) (lf 1990891)) (node (lf 3506487) (lf 882795692421578788) (lf 3506487) (lf 3506487))) (node (node (lf 828759099802157192) (lf 7822320294045380313118) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 100344237589254090412032012) (lf 141304022384666) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846348531) (lf 1125977980355690510) (lf 16846348531) (lf 16846348531)) (node (lf 3539313) (lf 129753513033766) (lf 3539313) (lf 3539313)))) (node (node (node (lf 5033271307) (lf 9297870665461944008728) (lf 9003074066341757288518) (lf 5033271307)) (node (lf 1499191) (lf 9298239972726016966702) (lf 1499191) (lf 1499191)) (node (lf 1098999269854716100) (lf 17248911468) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 114852675792886373586534460) (lf 1125990074983677974) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14295670941) (lf 7896134288639582126104) (lf 14295670941) (lf 14295670941)) (node (lf 1564735) (lf 9372063014101892137072) (lf 1564735) (lf 1564735)) (node (lf 14832853149) (lf 8707610875103090622472) (lf 14832853149) (lf 14832853149)) (node (lf 3326231) (lf 409626) (lf 3326231) (lf 3326231))) (node (node (lf 270361) (lf 6420223629252828135454) (lf 270361) (lf 270361)) (node (lf 5302198343) (lf 17248141326) (lf 5302198343) (lf 5302198343)) (node (lf 15906726091) (lf 7305658327697637818380) (lf 15906726091) (lf 15906726091)) (node (lf 3260743) (lf 11006525476) (lf 3260743) (lf 3260743))) (node (node (lf 11879686285) (lf 9371927861033094037534) (lf 11879686285) (lf 11879686285)) (node (lf 130306960629901) (lf 891803996489564198) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104664330421) (lf 8707610878401625505806) (lf 139104664330421) (lf 139104664330421)) (node (lf 3309947) (lf 13153894450) (lf 3309947) (lf 3309947)))) (node (node (node (lf 112711552868493) (lf 9371702677753190219800) (lf 137452510462026) (lf 112711552868493)) (node (lf 3825655861) (lf 7896134305132256542774) (lf 3825655861) (lf 3825655861)) (node (lf 8120901717) (lf 1108019659557224564) (lf 8120901717) (lf 8120901717)) (node (lf 2105473) (lf 137447141163030) (lf 2105473) (lf 2105473))) (node (node (lf 10330573028833030774792) (lf 7379409283991684235292) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12819292319) (lf 909815644542287880) (lf 12819292319) (lf 12819292319)) (node (lf 14967070927) (lf 74774173335560) (lf 14967070927) (lf 14967070927)) (node (lf 3490079) (lf 671770) (lf 3490079) (lf 3490079))) (node (node (lf 125906229502117) (lf 9371720695450234617886) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912455614661) (lf 17247649814) (lf 114912455614661) (lf 114912455614661)) (node (lf 139104127639725) (lf 891789699415851020) (lf 139104127639725) (lf 139104127639725)) (node (lf 3457357) (lf 9076897052742051069988) (lf 3457357) (lf 3457357))) (node (node (lf 11142112670088899641358) (lf 8043591156435308150824) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 114912858300615) (lf 141300800766002) (lf 114912858300615) (lf 114912858300615)) (node (lf 140204444672183) (lf 891790797048430606) (lf 140204444672183) (lf 140204444672183)) (node (lf 6715299469142098378768) (lf 7382646834) (lf 6715299469142098378768) (lf 6715299469142098378768)))))) (node (node (node (node (node (lf 141837671120900) (lf 8043483056850111528976) (lf 16375513138) (lf 141837671120900)) (node (lf 97318524477583) (lf 8043600163634562908200) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609439694991) (lf 10805428274) (lf 122609439694991) (lf 122609439694991)) (node (lf 1144050661371822294) (lf 9076689875064563744782) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 112161730035853) (lf 7895981166252251250712) (lf 1098989367538335818) (lf 112161730035853)) (node (lf 8120639529) (lf 9372026953419035902006) (lf 8120639529) (lf 8120639529)) (node (lf 14564384981) (lf 5239505895649074839560) (lf 14564384981) (lf 14564384981)) (node (lf 2105599) (lf 108859033698326) (lf 2105599) (lf 2105599))) (node (node (lf 50029859676187) (lf 8043492070646436053020) (lf 50029859676187) (lf 50029859676187)) (node (lf 9371806279240076607646) (lf 1062938031873163272) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14966972575) (lf 137448081276936) (lf 14966972575) (lf 14966972575)) (node (lf 3309861) (lf 16778215450) (lf 3309861) (lf 3309861))) (node (node (lf 1368103) (lf 8043564129339985739806) (lf 1368103) (lf 1368103)) (node (lf 119310502109321) (lf 17247879190) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104127590605) (lf 909804097925365772) (lf 139104127590605) (lf 139104127590605)) (node (lf 3195219) (lf 11140481062) (lf 3195219) (lf 3195219)))) (node (node (node (lf 4765048839) (lf 9372026932528314974224) (lf 9224281871739832057924) (lf 4765048839)) (node (lf 11879702701) (lf 7822347321140702724136) (lf 11879702701) (lf 11879702701)) (node (lf 14027448521) (lf 108859033698337) (lf 14027448521) (lf 14027448521)) (node (lf 68727731871803) (lf 135249460641806) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1187857) (lf 7896017195049270280216) (lf 1126034055449444434) (lf 1187857)) (node (lf 34638576115739) (lf 9372080998813587701818) (lf 34638576115739) (lf 34638576115739)) (node (lf 52232909840411) (lf 78074452492296) (lf 52232909840411) (lf 52232909840411)) (node (lf 3416479) (lf 1126029657402867734) (lf 3416479) (lf 3416479))) (node (node (lf 10478164982626875817996) (lf 8043591149838238384156) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1548465) (lf 1157532865769537548) (lf 1548465) (lf 1548465)) (node (lf 1810641) (lf 738667307118805004) (lf 1810641) (lf 1810641)) (node (lf 3195187) (lf 882795691481907236) (lf 3195187) (lf 3195187))) (node (node (lf 10920724719606218129416) (lf 7379535385880762466334) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 128657491869899) (lf 10805198874) (lf 128657491869899) (lf 128657491869899)) (node (lf 8523735087) (lf 78070828679182) (lf 8523735087) (lf 8523735087)) (node (lf 3539297) (lf 8707773021182350671910) (lf 3539297) (lf 3539297)))) (node (node (node (lf 92919001391241) (lf 6641539518842936737816) (lf 9076707920249398837318) (lf 92919001391241)) (node (lf 33538661834789) (lf 9372062976718496792620) (lf 33538661834789) (lf 33538661834789)) (node (lf 51132995625029) (lf 1318994) (lf 51132995625029) (lf 51132995625029)) (node (lf 9298289549712696230074) (lf 7382188054) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 7674638256168252850312) (lf 7527172385566955733016) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8389107741) (lf 9372026966613175435342) (lf 8389107741) (lf 8389107741)) (node (lf 8389369947) (lf 7453223270889304653832) (lf 8389369947) (lf 8389369947)) (node (lf 3375377) (lf 1125990074983677978) (lf 3375377) (lf 3375377))) (node (node (lf 52231030431767) (lf 9371864809538799108124) (lf 52231030431767) (lf 52231030431767)) (node (lf 1459212463588810756) (lf 747686058359308302) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 16443547845) (lf 738667308058443788) (lf 16443547845) (lf 16443547845)) (node (lf 3473729) (lf 8707755005684329529380) (lf 3473729) (lf 3473729))) (node (node (lf 15704899756) (lf 8043699237328807100446) (lf 15704899756) (lf 15704899756)) (node (lf 121509793849541) (lf 141298250432548) (lf 121509793849541) (lf 121509793849541)) (node (lf 68727329169461) (lf 7453223274187839537166) (lf 68727329169461) (lf 68727329169461)) (node (lf 3375481) (lf 1062940778907402278) (lf 3375481) (lf 3375481)))) (node (node (node (lf 15944059559941) (lf 6715371531134182948888) (lf 9224480031222948347974) (lf 15944059559941)) (node (lf 65424633258007) (lf 8043618184630142189620) (lf 65424633258007) (lf 65424633258007)) (node (lf 65427317907479) (lf 16510099574) (lf 65427317907479) (lf 65427317907479)) (node (lf 9445872513900345000124) (lf 1062940778772611094) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 47832447000599) (lf 7896161310237346398232) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228309039) (lf 141303619682337) (lf 4228309039) (lf 4228309039)) (node (lf 14832738461) (lf 107761266884616) (lf 14832738461) (lf 14832738461)) (node (lf 3522841) (lf 1107993268392067098) (lf 3522841) (lf 3522841))) (node (node (lf 1319057) (lf 7527028273677414498334) (lf 1319057) (lf 1319057)) (node (lf 12027664488512367419398) (lf 1157560353694859278) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1941613) (lf 747674511339733004) (lf 1941613) (lf 1941613)) (node (lf 3457353) (lf 129753378816036) (lf 3457353) (lf 3457353))) (node (node (lf 12684992653) (lf 6641611585233067819048) (lf 12684992653) (lf 12684992653)) (node (lf 1695823) (lf 17248337958) (lf 1695823) (lf 1695823)) (node (lf 9298262528114529304756) (lf 891790796242960398) (lf 9298262528114529304756) (lf 9298262528114529304756)) (node (lf 3441021) (lf 1062958370958917682) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 2483134469) (lf 7379409277394614468624) (lf 135247849963570) (lf 2483134469)) (node (lf 105015105872015) (lf 7600896320263237877800) (lf 105015105872015) (lf 105015105872015)) (node (lf 999913480378728590) (lf 137449758998578) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1144050111280234678) (lf 909805197436993550) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 25840603766799) (lf 7379481339386699038744) (lf 9224471026222716846154) (lf 25840603766799)) (node (lf 12416639129) (lf 9298059835337991585850) (lf 12416639129) (lf 12416639129)) (node (lf 14564368585) (lf 7453115184498247565320) (lf 14564368585) (lf 14564368585)) (node (lf 3162371) (lf 111058056986646) (lf 3162371) (lf 3162371))) (node (node (lf 32437673615371) (lf 9371657643955939688476) (lf 32437673615371) (lf 32437673615371)) (node (lf 499769) (lf 1107974028146950152) (lf 499769) (lf 499769)) (node (lf 761937) (lf 639588114377064460) (lf 761937) (lf 761937)) (node (lf 3424553) (lf 135247849963546) (lf 3424553) (lf 3424553))) (node (node (lf 10846928735012546469894) (lf 7600869293167915466782) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 972891882211803272) (lf 90170758299674) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 9298240007368016167116) (lf 129751768203276) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3342675) (lf 1125991174495420454) (lf 3342675) (lf 3342675)))) (node (node (node (lf 13745036271621) (lf 6198808653873847435288) (lf 129755526299716) (lf 13745036271621)) (node (lf 11879686313) (lf 9150548923247225389096) (lf 11879686313) (lf 11879686313)) (node (lf 16174948557) (lf 1107994370789785670) (lf 16174948557) (lf 16174948557)) (node (lf 1702428837122097210) (lf 9076861011850404134926) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 44531361882121) (lf 7600878297068635340824) (lf 16375513198) (lf 44531361882121)) (node (lf 16845889723) (lf 9298239987019668127816) (lf 16845889723) (lf 16845889723)) (node (lf 67626072629275) (lf 74768535699464) (lf 67626072629275) (lf 67626072629275)) (node (lf 3547567) (lf 1108019656671526934) (lf 3547567) (lf 3547567))) (node (node (lf 12684861581) (lf 9371765730346996776988) (lf 12684861581) (lf 12684861581)) (node (lf 1515681) (lf 141296640081932) (lf 1515681) (lf 1515681)) (node (lf 2105561) (lf 76973196099596) (lf 2105561) (lf 2105561)) (node (lf 3326259) (lf 11006263332) (lf 3326259) (lf 3326259))) (node (node (lf 101716168335497) (lf 7896044219945569435678) (lf 101716168335497) (lf 101716168335497)) (node (lf 51132458688581) (lf 2105370) (lf 51132458688581) (lf 51132458688581)) (node (lf 13577380161132188794928) (lf 78068681228302) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3342701) (lf 9224281855247157641254) (lf 3342701) (lf 3342701)))) (node (node (node (lf 92369178460297) (lf 7526983234382605828120) (lf 1126008766681727046) (lf 92369178460297)) (node (lf 11363716799950966136882) (lf 9371756733043346669614) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12544308438262711230546) (lf 10805428306) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 68727732084829) (lf 882795691481792534) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1745049) (lf 8043681219631762702360) (lf 1745049) (lf 1745049)) (node (lf 16980091067) (lf 9372026971011221946454) (lf 16980091067) (lf 16980091067)) (node (lf 6241820701) (lf 738665113061720072) (lf 6241820701) (lf 6241820701)) (node (lf 3490065) (lf 11140382746) (lf 3490065) (lf 3490065))) (node (node (lf 122056529404046) (lf 8855419025868775440412) (lf 122056529404046) (lf 122056529404046)) (node (lf 125908377215173) (lf 891801246435426318) (lf 125908377215173) (lf 125908377215173)) (node (lf 974959) (lf 738667310205927436) (lf 974959) (lf 974959)) (node (lf 3178821) (lf 909817290185850916) (lf 3178821) (lf 3178821))) (node (node (lf 59926672416805) (lf 8043735266125826129950) (lf 59926672416805) (lf 59926672416805)) (node (lf 121509793849485) (lf 17248321572) (lf 121509793849485) (lf 121509793849485)) (node (lf 134706483601589) (lf 738668411596603406) (lf 134706483601589) (lf 134706483601589)) (node (lf 3473785) (lf 1098969576329035814) (lf 3473785) (lf 3473785)))) (node (node (node (lf 42334217707533) (lf 7600815246673852039192) (lf 1098989367538106442) (lf 42334217707533)) (node (lf 93696104730989123407757334) (lf 9298239976024551850036) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108007568621101254) (lf 141303082762348) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 69827243729007) (lf 1125991174495322134) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 10256632915856673923078) (lf 9372026936926361485336) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 8523341871) (lf 725157614459142152) (lf 8523341871) (lf 8523341871)) (node (lf 8523604059) (lf 111059801817096) (lf 8523604059) (lf 8523604059)) (node (lf 3293467) (lf 108859033698330) (lf 3293467) (lf 3293467))) (node (node (lf 1315079681447624741) (lf 8043537107742221467678) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 14362984647) (lf 141298384551958) (lf 14362984647) (lf 14362984647)) (node (lf 68726792233005) (lf 909804095509250060) (lf 68726792233005) (lf 68726792233005)) (node (lf 3244363) (lf 137449960325156) (lf 3244363) (lf 3244363))) (node (node (lf 130304007577741) (lf 7895990182247599030312) (lf 130304007577741) (lf 130304007577741)) (node (lf 61028197556295) (lf 1157559255793827878) (lf 61028197556295) (lf 61028197556295)) (node (lf 69827109511255) (lf 78072707956750) (lf 69827109511255) (lf 69827109511255)) (node (lf 3359103) (lf 111056177938482) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1543577607) (lf 6715371526736136437776) (lf 891820483862380612) (lf 1543577607)) (node (lf 7583703087) (lf 7527172394363048755240) (lf 7583703087) (lf 7583703087)) (node (lf 5436465169) (lf 141300398407748) (lf 5436465169) (lf 5436465169)) (node (lf 136905775554777) (lf 1062927584633438222) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 81605370651179753903570950) (lf 7895990173451506008088) (lf 16375513170) (lf 81605370651179753903570950)) (node (lf 16711622837) (lf 8043735281518988918842) (lf 16711622837) (lf 16711622837)) (node (lf 14564270233) (lf 9002641686692668473352) (lf 14564270233) (lf 14564270233)) (node (lf 3227907) (lf 671766) (lf 3227907) (lf 3227907))) (node (node (lf 10404368998033204142090) (lf 7600815248872875294748) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1056825) (lf 76974471200780) (lf 1056825) (lf 1056825)) (node (lf 1056849) (lf 639588116256112652) (lf 1056849) (lf 1056849)) (node (lf 3391789) (lf 7453232293481722200100) (lf 3391789) (lf 3391789))) (node (node (lf 12215189671) (lf 6863008537417445982238) (lf 12215189671) (lf 12215189671)) (node (lf 1486230763086635018) (lf 141298384551962) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 9298226494919463764140) (lf 137448349712396) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3359067) (lf 9224254833649393369126) (lf 3359067) (lf 3359067)))) (node (node (node (lf 40133852209157) (lf 7379400274593406222360) (lf 137452107808836) (lf 40133852209157)) (node (lf 16174686377) (lf 9371765739143089799212) (lf 16174686377) (lf 16174686377)) (node (lf 50033618231379) (lf 13557047370) (lf 50033618231379) (lf 50033618231379)) (node (lf 140204713140443) (lf 1125977980356378638) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 82209907429036952849072136) (lf 8855256894083166552088) (lf 137455329034356) (lf 82209907429036952849072136)) (node (lf 4094124077) (lf 9371900864724097204300) (lf 4094124077) (lf 4094124077)) (node (lf 1126021967399051466) (lf 9126985736) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3244301) (lf 891802890870751258) (lf 3244301) (lf 3244301))) (node (node (lf 17044242358287) (lf 7822257242551085383708) (lf 17044242358287) (lf 17044242358287)) (node (lf 2105505) (lf 88520082178060) (lf 2105505) (lf 2105505)) (node (lf 9445732885817342951584) (lf 882782497342177292) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3506485) (lf 1107975676205875236) (lf 3506485) (lf 3506485))) (node (node (lf 792726454291169416) (lf 9297996769550045495326) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 44535388872717) (lf 134151224066074) (lf 44535388872717) (lf 44535388872717)) (node (lf 1153054011597390000) (lf 1062927584632979470) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 3457393) (lf 1098969576328806438) (lf 3457393) (lf 3457393)))) (node (node (node (lf 900812294652559497) (lf 8043492068447412797464) (lf 135253218738246) (lf 900812294652559497)) (node (lf 12685058213) (lf 9371864819434403758126) (lf 12685058213) (lf 12685058213)) (node (lf 14832804037) (lf 135250735710290) (lf 14832804037) (lf 14832804037)) (node (lf 114852675792889672658419772) (lf 90167335747606) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12147990681) (lf 9371846792941266337816) (lf 12147990681) (lf 12147990681)) (node (lf 12684992669) (lf 9298276025712291807322) (lf 12684992669) (lf 12684992669)) (node (lf 14832853205) (lf 7453232278088559411208) (lf 14832853205) (lf 14832853205)) (node (lf 3227927) (lf 1125991174495322138) (lf 3227927) (lf 3227927))) (node (node (lf 1318945) (lf 9372026939125384740892) (lf 1318945) (lf 1318945)) (node (lf 125358554284229) (lf 9529729038) (lf 125358554284229) (lf 125358554284229)) (node (lf 974887) (lf 9076536751577721241612) (lf 974887) (lf 974887)) (node (lf 3342661) (lf 9002920925262728740900) (lf 3342661) (lf 3342661))) (node (node (lf 11068532865973856010252) (lf 8855419026968287068190) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 130306960629957) (lf 1107975679092113444) (lf 130306960629957) (lf 130306960629957)) (node (lf 136905641074869) (lf 747675606824828942) (lf 136905641074869) (lf 136905641074869)) (node (lf 3219847) (lf 9224480013630762303526) (lf 3219847) (lf 3219847)))) (node (node (node (lf 81000834017446539126980612) (lf 8855193843688383250456) (lf 13556891722) (lf 81000834017446539126980612)) (node (lf 1107989974287311014) (lf 7896107283534492270646) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 5973401685) (lf 141303619682414) (lf 5973401685) (lf 5973401685)) (node (lf 1153061709118619838) (lf 7382384662) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1253401) (lf 6641539521041959993372) (lf 1253401) (lf 1253401)) (node (lf 12819325087) (lf 88519813251080) (lf 12819325087) (lf 12819325087)) (node (lf 6375989279) (lf 9076707886164538376200) (lf 6375989279) (lf 6375989279)) (node (lf 3440925) (lf 1062960569982205978) (lf 3440925) (lf 3440925))) (node (node (lf 99517413531813) (lf 7379472335485979164702) (lf 99517413531813) (lf 99517413531813)) (node (lf 40136939708425) (lf 141300398063638) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507057873101) (lf 107761535320076) (lf 132507057873101) (lf 132507057873101)) (node (lf 3375437) (lf 1098968476817408036) (lf 3375437) (lf 3375437))) (node (node (lf 8707709976289488437388) (lf 7600869298665473605672) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 61028197523471) (lf 141300398063666) (lf 61028197523471) (lf 61028197523471)) (node (lf 140204444672243) (lf 882783597793673230) (lf 140204444672243) (lf 140204444672243)) (node (lf 3506559) (lf 1126010965704917042) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 2617368583) (lf 7896026197850478526480) (lf 9224263857341322543172) (lf 2617368583)) (node (lf 3288670225) (lf 8043681228427855724584) (lf 3288670225) (lf 3288670225)) (node (lf 7583965257) (lf 909835987185123398) (lf 7583965257) (lf 7583965257)) (node (lf 1153058410180837560) (lf 1125977980356149262) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 95668115996815) (lf 9371729699350954491928) (lf 1108015258624950354) (lf 95668115996815)) (node (lf 9150418326558640242840) (lf 9298140900131284402234) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 51133398212635) (lf 6124958618387998687240) (lf 51133398212635) (lf 51133398212635)) (node (lf 3293443) (lf 16509747222) (lf 3293443) (lf 3293443))) (node (node (lf 1286173) (lf 9297933718055750565916) (lf 1286173) (lf 1286173)) (node (lf 1564849) (lf 747686058225090572) (lf 1564849) (lf 1564849)) (node (lf 1827025) (lf 78074720927756) (lf 1827025) (lf 1827025)) (node (lf 3522861) (lf 747687705479266340) (lf 3522861) (lf 3522861))) (node (node (lf 26940786647049) (lf 8043600158137004769310) (lf 26940786647049) (lf 26940786647049)) (node (lf 129207314800843) (lf 107760797122586) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584210991) (lf 1125976880844750860) (lf 7584210991) (lf 7584210991)) (node (lf 3440993) (lf 9002902911963730853926) (lf 3440993) (lf 3440993)))) (node (node (node (lf 40134926082057) (lf 8043483061248158040088) (lf 909835981883523142) (lf 40134926082057)) (node (lf 168229171806259) (lf 9298140892434703007788) (lf 168229171806259) (lf 168229171806259)) (node (lf 185823505596499) (lf 111059332350026) (lf 185823505596499) (lf 185823505596499)) (node (lf 9372081034555501134042) (lf 90162369609750) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 114908697043081) (lf 7379535382582227583000) (lf 9224471044914414518380) (lf 114908697043081)) (node (lf 4094074909) (lf 9372026965513663807564) (lf 4094074909) (lf 4094074909)) (node (lf 137453853434058) (lf 738665108095582216) (lf 137453853434058) (lf 137453853434058)) (node (lf 3244303) (lf 1062939679260966938) (lf 3244303) (lf 3244303))) (node (node (lf 52228882915343) (lf 9297996768450533867548) (lf 52228882915343) (lf 52228882915343)) (node (lf 42336097181701) (lf 1157560353560641548) (lf 42336097181701) (lf 42336097181701)) (node (lf 16242262244) (lf 1062926485121351692) (lf 16242262244) (lf 16242262244)) (node (lf 3350935) (lf 107763145932836) (lf 3350935) (lf 3350935))) (node (node (lf 12550791341) (lf 7896107270340352737310) (lf 12550791341) (lf 12550791341)) (node (lf 100344827939109294114947084) (lf 747687708901818404) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2007157) (lf 6125057700878335901710) (lf 2007157) (lf 2007157)) (node (lf 3178869) (lf 11140972582) (lf 3178869) (lf 3178869)))) (node (node (node (lf 1812062219) (lf 9371657641756916432920) (lf 1098987168515080262) (lf 1812062219)) (node (lf 31339772796951) (lf 9372026949020989390894) (lf 31339772796951) (lf 31339772796951)) (node (lf 1761367) (lf 1319022) (lf 1761367) (lf 1761367)) (node (lf 139105067245805) (lf 91262820859926) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 116560313417880) (lf 8043708241229526974488) (lf 116560313417880) (lf 116560313417880)) (node (lf 4228341815) (lf 9372081028500401651824) (lf 4228341815) (lf 4228341815)) (node (lf 14832804045) (lf 9002758780282980319240) (lf 14832804045) (lf 14832804045)) (node (lf 3408153) (lf 7382384666) (lf 3408153) (lf 3408153))) (node (node (lf 270353) (lf 6641584558137745408030) (lf 270353) (lf 270353)) (node (lf 5839069255) (lf 1062938032275816462) (lf 5839069255) (lf 5839069255)) (node (lf 1941739) (lf 7453232280287582666764) (lf 1941739) (lf 1941739)) (node (lf 3293511) (lf 1062939679261343780) (lf 3293511) (lf 3293511))) (node (node (lf 15906250925) (lf 9372026940224896368670) (lf 15906250925) (lf 15906250925)) (node (lf 8707854109071898132676) (lf 909818394999078950) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9298276040563618513108) (lf 747675610851360782) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 3342715) (lf 107759522054194) (lf 3342715) (lf 3342715)))) (node (node (node (lf 112711552966797) (lf 6420241640352802766872) (lf 1062960570116702282) (lf 112711552966797)) (node (lf 3825655833) (lf 9371900852629469298742) (lf 3825655833) (lf 3825655833)) (node (lf 5973385241) (lf 1157560360539963508) (lf 5973385241) (lf 5973385241)) (node (lf 1056895) (lf 107757643005974) (lf 1056895) (lf 1056895))) (node (node (lf 12416393353) (lf 7526983236581629083676) (lf 12416393353) (lf 12416393353)) (node (lf 17114325175) (lf 88519813513224) (lf 17114325175) (lf 17114325175)) (node (lf 14967070879) (lf 129751499767816) (lf 14967070879) (lf 14967070879)) (node (lf 3178789) (lf 15838576666) (lf 3178789) (lf 3178789))) (node (node (lf 98967590600869) (lf 6641611579735509680158) (lf 98967590600869) (lf 98967590600869)) (node (lf 119310502125765) (lf 270358) (lf 119310502125765) (lf 119310502125765)) (node (lf 139104396091621) (lf 9002902897670079692812) (lf 139104396091621) (lf 139104396091621)) (node (lf 3490125) (lf 9224480012531250675748) (lf 3490125) (lf 3490125))) (node (node (lf 11142328850567662002190) (lf 7379517376979811090472) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 114912858300559) (lf 10805198898) (lf 114912858300559) (lf 114912858300559)) (node (lf 136905775308983) (lf 108861181181966) (lf 136905775308983) (lf 136905775308983)) (node (lf 7526956208386795044880) (lf 134148203888690) (lf 7526956208386795044880) (lf 7526956208386795044880)))))) (node (node (node (node (node (lf 872488965) (lf 6346391609265000529936) (lf 16509747250) (lf 872488965)) (node (lf 12819226791) (lf 9150404808059149271080) (lf 12819226791) (lf 12819226791)) (node (lf 122609439662223) (lf 141303619682354) (lf 122609439662223) (lf 122609439662223)) (node (lf 1144050661371822262) (lf 909805195557945358) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 918828892453732493) (lf 6641611576436974796824) (lf 1107996566927294538) (lf 918828892453732493)) (node (lf 8120639513) (lf 9372062982216054931510) (lf 8120639513) (lf 8120639513)) (node (lf 14564384969) (lf 630578716099051528) (lf 14564384969) (lf 14564384969)) (node (lf 2105597) (lf 1098987168514752534) (lf 2105597) (lf 2105597))) (node (node (lf 32437539397643) (lf 8855148809891132719132) (lf 32437539397643) (lf 32437539397643)) (node (lf 516157) (lf 88519813742600) (lf 516157) (lf 516157)) (node (lf 778333) (lf 9003074032256896827400) (lf 778333) (lf 778333)) (node (lf 3326245) (lf 129749754937370) (lf 3326245) (lf 3326245))) (node (node (lf 3154452519) (lf 6715425577628246376478) (lf 3154452519) (lf 3154452519)) (node (lf 972891882211819716) (lf 141303619682326) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 139104127590573) (lf 9076707888363561631756) (lf 139104127590573) (lf 139104127590573)) (node (lf 3227987) (lf 91266847490086) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1122313) (lf 9298275985030361579536) (lf 13154009156) (lf 1122313)) (node (lf 11879702697) (lf 9150512894450206359592) (lf 11879702697) (lf 11879702697)) (node (lf 16174948559) (lf 108862456578118) (lf 16174948559) (lf 16174948559)) (node (lf 69827243499579) (lf 137448483930126) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 9346855575561) (lf 6863008534118911098904) (lf 15838593132) (lf 9346855575561)) (node (lf 67624193450011) (lf 9371864833728054919240) (lf 67624193450011) (lf 67624193450011)) (node (lf 67626072694859) (lf 8707502788712033533960) (lf 67626072694859) (lf 67626072694859)) (node (lf 3449251) (lf 134148204118038) (lf 3449251) (lf 3449251))) (node (node (lf 10478164998020239958042) (lf 6863008536317934354460) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1548449) (lf 891801246301208588) (lf 1548449) (lf 1548449)) (node (lf 2105565) (lf 747674506507763724) (lf 2105565) (lf 2105565)) (node (lf 3227955) (lf 891802890870865956) (lf 3227955) (lf 3227955))) (node (node (lf 97318121824421) (lf 7527109338470707314718) (lf 97318121824421) (lf 97318121824421)) (node (lf 1679437) (lf 8657715226) (lf 1679437) (lf 1679437)) (node (lf 13577380161132323242064) (lf 9529638926) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3178861) (lf 909818391576526886) (lf 3178861) (lf 3178861)))) (node (node (node (lf 110511187435657) (lf 6715326495137909162008) (lf 13288226886) (lf 110511187435657)) (node (lf 64325524299827) (lf 9372080991117006307372) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327672045651) (lf 2105426) (lf 64327672045651) (lf 64327672045651)) (node (lf 9372076526007534436538) (lf 134148203429910) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 7674638256168252833928) (lf 7600959361861928157208) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12685107381) (lf 9298239993616737894484) (lf 12685107381) (lf 12685107381)) (node (lf 6241869853) (lf 738665111182671880) (lf 6241869853) (lf 6241869853)) (node (lf 3408145) (lf 91262820859930) (lf 3408145) (lf 3408145))) (node (node (lf 86441664369572614550765582) (lf 8043708243428550230044) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1459212463857246212) (lf 88520215904270) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 16443547813) (lf 7231862344203410636812) (lf 16443547813) (lf 16443547813)) (node (lf 3506497) (lf 891802893555384356) (lf 3506497) (lf 3506497))) (node (node (lf 15704998060) (lf 9371864810638310735902) (lf 15704998060) (lf 15704998060)) (node (lf 130305886871749) (lf 909817295487451172) (lf 130305886871749) (lf 130305886871749)) (node (lf 1675407239156768820) (lf 738668409717555214) (lf 1675407239156768820) (lf 1675407239156768820)) (node (lf 3408249) (lf 9003074048749571244070) (lf 3408249) (lf 3408249)))) (node (node (node (lf 42332338626565) (lf 6862945483724127797272) (lf 13556662346) (lf 42332338626565)) (node (lf 65425170161687) (lf 7822320306140008218676) (lf 65425170161687) (lf 65425170161687)) (node (lf 65426780905495) (lf 17248993398) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445872513899808129212) (lf 91266847391766) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 47830836371463) (lf 8855401009271242670104) (lf 47830836371463) (lf 47830836371463)) (node (lf 4228309023) (lf 137449759055994) (lf 4228309023) (lf 4228309023)) (node (lf 16980353181) (lf 882780301137838088) (lf 16980353181) (lf 16980353181)) (node (lf 3195163) (lf 1126007667169984538) (lf 3195163) (lf 3195163))) (node (node (lf 1351717) (lf 7600815249972386922526) (lf 1351717) (lf 1351717)) (node (lf 118211393167559) (lf 10804740118) (lf 118211393167559) (lf 118211393167559)) (node (lf 68727060930637) (lf 9002758782482003574796) (lf 68727060930637) (lf 68727060930637)) (node (lf 3539273) (lf 11006754852) (lf 3539273) (lf 3539273))) (node (node (lf 15906349229) (lf 6715398561528040243240) (lf 15906349229) (lf 15906349229)) (node (lf 44535523139599) (lf 1157554857747251238) (lf 44535523139599) (lf 44535523139599)) (node (lf 9298276040562678857908) (lf 909805195020877838) (lf 9298276040562678857908) (lf 9298276040562678857908)) (node (lf 3473789) (lf 108859033698354) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 4630618117) (lf 7526983229984559317008) (lf 137447141654578) (lf 4630618117)) (node (lf 855780697969049742) (lf 7822257249148155150376) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 999913480378695822) (lf 13154656324) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 113643749955258445950812216) (lf 9002920913168100835342) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 43432789811215) (lf 7527055291976643887128) (lf 9224480033421971603530) (lf 43432789811215)) (node (lf 16711622839) (lf 9371846811632964010042) (lf 16711622839) (lf 16711622839)) (node (lf 16711885013) (lf 76974940848136) (lf 16711885013) (lf 16711885013)) (node (lf 3187075) (lf 1098989367538040854) (lf 3187075) (lf 3187075))) (node (node (lf 50029859659787) (lf 6420223628153316507676) (lf 50029859659787) (lf 50029859659787)) (node (lf 499761) (lf 725157614727577612) (lf 499761) (lf 499761)) (node (lf 1056861) (lf 639588114645499916) (lf 1056861) (lf 1056861)) (node (lf 3457321) (lf 137447141654554) (lf 3457321) (lf 3457321))) (node (node (lf 100617059377319) (lf 7896017198347805163550) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663051) (lf 90168610816026) (lf 1663051) (lf 1663051)) (node (lf 9298240007368016167084) (lf 9396142092) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3391829) (lf 7453367402570055188518) (lf 3391829) (lf 3391829)))) (node (node (node (lf 22541129293829) (lf 6420169582758764707864) (lf 13154238532) (lf 22541129293829)) (node (lf 11879686289) (lf 9298239969427482083368) (lf 11879686289) (lf 11879686289)) (node (lf 14027432081) (lf 111061479604298) (lf 14027432081) (lf 14027432081)) (node (lf 1702429936633724986) (lf 9224434964440348983310) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 44533509398537) (lf 7822239225953552613400) (lf 16509747310) (lf 44533509398537)) (node (lf 137451705696443) (lf 9372026963314640552008) (lf 137451705696443) (lf 137451705696443)) (node (lf 104576584825608357357895706) (lf 738665108095549448) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3383707) (lf 1126034055449444374) (lf 3383707) (lf 3383707))) (node (node (lf 14832345229) (lf 7379535384781250838556) (lf 14832345229) (lf 14832345229)) (node (lf 2105529) (lf 10805673996) (lf 2105529) (lf 2105529)) (node (lf 1777825) (lf 738667307118837772) (lf 1777825) (lf 1777825)) (node (lf 3375413) (lf 1062939679261081636) (lf 3375413) (lf 3375413))) (node (node (lf 101716168319113) (lf 8043618172535514284062) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928551710789) (lf 141303082745882) (lf 59928551710789) (lf 59928551710789)) (node (lf 140753663525072) (lf 909805195020681230) (lf 140753663525072) (lf 140753663525072)) (node (lf 3285391) (lf 11140743206) (lf 3285391) (lf 3285391)))) (node (node (node (lf 109961364504713) (lf 7600770210677578252312) (lf 129755660517446) (lf 109961364504713)) (node (lf 11363716799950966136868) (lf 7600878309163263246382) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 12544308438262509879364) (lf 8657944658) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 68727732019293) (lf 909817289648668694) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1482909) (lf 8855337958876459368472) (lf 1482909) (lf 1482909)) (node (lf 12685058221) (lf 9372081014206750490710) (lf 12685058221) (lf 12685058221)) (node (lf 8389369933) (lf 9002749773083725561864) (lf 8389369933) (lf 8389369933)) (node (lf 3522833) (lf 1062940778772611098) (lf 3522833) (lf 3522833))) (node (node (lf 122058542678175) (lf 9150566931048665137180) (lf 122058542678175) (lf 122058542678175)) (node (lf 125908377247941) (lf 909815644944941070) (lf 125908377247941) (lf 125908377247941)) (node (lf 909383) (lf 90169349013516) (lf 909383) (lf 909383)) (node (lf 3227973) (lf 111061680865316) (lf 3227973) (lf 3227973))) (node (node (lf 59926403915789) (lf 8043744273325080887326) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886871693) (lf 1062939682818326564) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104933028053) (lf 9002749776382260445198) (lf 139104933028053) (lf 139104933028053)) (node (lf 3506553) (lf 1107976775717994534) (lf 3506553) (lf 3506553)))) (node (node (node (lf 42333143932933) (lf 7822176175558769311768) (lf 1107996566927065162) (lf 42333143932933)) (node (lf 135802102669479) (lf 9372026952319524274228) (lf 135802102669479) (lf 135802102669479)) (node (lf 122060287959238) (lf 1157559260491448428) (lf 122060287959238) (lf 122060287959238)) (node (lf 115457138711704186634616894) (lf 111055640870934) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10256777031044749778950) (lf 9372080980121890029592) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 8523341855) (lf 88519813021704) (lf 8523341855) (lf 8523341855)) (node (lf 6376087583) (lf 8707773004689676255240) (lf 6376087583) (lf 6376087583)) (node (lf 3326235) (lf 1098987168514752538) (lf 3326235) (lf 3326235))) (node (node (lf 1315075283132653572) (lf 9150341752166807830558) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1646665) (lf 10804936726) (lf 1646665) (lf 1646665)) (node (lf 1639378441600868396) (lf 9395650572) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3260747) (lf 1062939679395774500) (lf 3260747) (lf 3260747))) (node (node (lf 103915460010125) (lf 9150368779262130241576) (lf 103915460010125) (lf 103915460010125)) (node (lf 43435743043599) (lf 1107976778603741222) (lf 43435743043599) (lf 43435743043599)) (node (lf 69827109511223) (lf 1098956382189010958) (lf 69827109511223) (lf 69827109511223)) (node (lf 3383707) (lf 13556596786) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 2617319431) (lf 6715398548333900709904) (lf 108864805060676) (lf 2617319431)) (node (lf 3288703017) (lf 7600959370658021179432) (lf 3288703017) (lf 3288703017)) (node (lf 5436448841) (lf 1157560357318737988) (lf 5436448841) (lf 5436448841)) (node (lf 136905775554745) (lf 78072708218894) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 81605370723237347941498886) (lf 8043564126041450856472) (lf 16509747282) (lf 81605370723237347941498886)) (node (lf 12416524441) (lf 8043744288718243676218) (lf 12416524441) (lf 12416524441)) (node (lf 16711884953) (lf 9224002615577585745928) (lf 16711884953) (lf 16711884953)) (node (lf 3252619) (lf 15838576662) (lf 3252619) (lf 3252619))) (node (node (lf 10404369013426501156891) (lf 8043537106642709839900) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 96718788214909369626001440) (lf 141296639623180) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 106390194915959185433296928) (lf 7305550241306580729868) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3440941) (lf 747687703600218148) (lf 3440941) (lf 3440941))) (node (node (lf 12215238823) (lf 7379517371482252951582) (lf 12215238823) (lf 12215238823)) (node (lf 1486237360156401674) (lf 10804936730) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 9298240007367613317292) (lf 1062926485256241164) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3318163) (lf 108862791794726) (lf 3318163) (lf 3318163)))) (node (node (node (lf 22541666230281) (lf 7526974227183351070744) (lf 1098986069003452484) (lf 22541666230281)) (node (lf 32439284441139) (lf 8043618180232095678508) (lf 32439284441139) (lf 32439284441139)) (node (lf 1522266157846528083) (lf 17248632906) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 139105067229371) (lf 9076897040647423164430) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 82209907429036952849055752) (lf 9150404799263056248856) (lf 137455463252086) (lf 82209907429036952849055752)) (node (lf 4094124061) (lf 8855419052257054507084) (lf 4094124061) (lf 4094124061)) (node (lf 122060556427466) (lf 74774172844040) (lf 122060556427466) (lf 122060556427466)) (node (lf 3293453) (lf 909817289648668698) (lf 3293453) (lf 3293453))) (node (node (lf 34636696870935) (lf 8043618171436002656284) (lf 34636696870935) (lf 34636696870935)) (node (lf 9445588753034933305504) (lf 141296640311308) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1925349) (lf 909804095509053452) (lf 1925349) (lf 1925349)) (node (lf 3359031) (lf 1125990074983792676) (lf 3359031) (lf 3359031))) (node (node (lf 828755251310133384) (lf 9371783745845017919518) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 59928551661581) (lf 141303619682330) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577896691) (lf 78072707760142) (lf 16577896691) (lf 16577896691)) (node (lf 3482023) (lf 1107976775717765158) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1006739467) (lf 8855148807692109463576) (lf 137452242026566) (lf 1006739467)) (node (lf 16443154597) (lf 9150539919346505515054) (lf 16443154597) (lf 16443154597)) (node (lf 16443482325) (lf 137449758998610) (lf 16443482325) (lf 16443482325)) (node (lf 114852675792889672658288700) (lf 1098968476816801814) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14295474329) (lf 9371864807339775852568) (lf 14295474329) (lf 14295474329)) (node (lf 16980091053) (lf 9372081016405773746266) (lf 16980091053) (lf 16980091053)) (node (lf 14832853197) (lf 747672310437429256) (lf 14832853197) (lf 14832853197)) (node (lf 3277079) (lf 108856349179930) (lf 3277079) (lf 3277079))) (node (node (lf 270367) (lf 9372080982320913285148) (lf 270367) (lf 270367)) (node (lf 125358554316997) (lf 10805690382) (lf 125358554316997) (lf 125358554316997)) (node (lf 581671) (lf 9224110704167666089996) (lf 581671) (lf 581671)) (node (lf 3211591) (lf 9076707901557701165092) (lf 3211591) (lf 3211591))) (node (node (lf 90673421238059478307602444) (lf 9150566932148176764958) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121509793800333) (lf 1125990077601628196) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104664461525) (lf 747675608972312590) (lf 139104664461525) (lf 139104664461525)) (node (lf 3244411) (lf 891820483057057842) (lf 3244411) (lf 3244411)))) (node (node (node (lf 81000834017453136196747268) (lf 9150341748868272947224) (lf 134153975529546) (lf 81000834017453136196747268)) (node (lf 135252682408119) (lf 9371846809433940754486) (lf 135252682408119) (lf 135252682408119)) (node (lf 8120901719) (lf 135250735710318) (lf 8120901719) (lf 8120901719)) (node (lf 1153061709118423230) (lf 134148203626518) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 10330573028833030774806) (lf 6715326497336932417564) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 17114325179) (lf 882794046778015752) (lf 17114325179) (lf 17114325179)) (node (lf 8523603999) (lf 9127477256) (lf 8523603999) (lf 8523603999)) (node (lf 3473693) (lf 1098989367538040858) (lf 3473693) (lf 3473693))) (node (node (lf 125905692598437) (lf 7527046288075924013086) (lf 125905692598437) (lf 125905692598437)) (node (lf 12101460473106039095364) (lf 141300800765974) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 132507057873069) (lf 9224254819355742208012) (lf 132507057873069) (lf 132507057873069)) (node (lf 3391821) (lf 1107975676206366756) (lf 3391821) (lf 3391821))) (node (node (lf 1433647) (lf 7822230227550390878248) (lf 1433647) (lf 1433647)) (node (lf 61029271330831) (lf 108862456250418) (lf 61029271330831) (lf 61029271330831)) (node (lf 136905775538359) (lf 107761669537806) (lf 136905775538359) (lf 136905775538359)) (node (lf 3539327) (lf 671794) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 4764852231) (lf 9371765723749927010320) (lf 909834882371895364) (lf 4764852231)) (node (lf 7583703081) (lf 9150485872852442087464) (lf 7583703081) (lf 7583703081)) (node (lf 5436416017) (lf 108862456348742) (lf 5436416017) (lf 5436416017)) (node (lf 2056315) (lf 129751902421006) (lf 2056315) (lf 2056315))) (node (node (lf 113260302041231) (lf 6715425574329711493144) (lf 134148204118098) (lf 113260302041231)) (node (lf 1531963) (lf 9371927876426256826426) (lf 1531963) (lf 1531963)) (node (lf 67626206978075) (lf 639585917232857096) (lf 67626206978075) (lf 67626206978075)) (node (lf 3318163) (lf 16778215446) (lf 3318163) (lf 3318163))) (node (node (lf 33537051025421) (lf 9371720694350722990108) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564833) (lf 88520081686540) (lf 1564833) (lf 1564833)) (node (lf 2105567) (lf 8707502790911056789516) (lf 2105567) (lf 2105567)) (node (lf 3359023) (lf 9002758795676143108132) (lf 3359023) (lf 3359023))) (node (node (lf 89462576903014139050622984) (lf 8855256897381701435422) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 119860593524939) (lf 141300398063642) (lf 119860593524939) (lf 119860593524939)) (node (lf 69826572574799) (lf 738668406630432782) (lf 69826572574799) (lf 69826572574799)) (node (lf 3473761) (lf 9076689888258703278118) (lf 3473761) (lf 3473761)))) (node (node (node (lf 79790579942186610048679940) (lf 6198817661073102192664) (lf 111063962566726) (lf 79790579942186610048679940)) (node (lf 1482805) (lf 9371927868729675431980) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 1098989370558283850) (lf 1744981) (lf 1744981)) (node (lf 9372081034555501134010) (lf 91262015455254) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 6493974569610265067656) (lf 7600896311467144855576) (lf 1108019656671527022) (lf 6493974569610265067656)) (node (lf 8389107765) (lf 9372062994310682837068) (lf 8389107765) (lf 8389107765)) (node (lf 1810525) (lf 909801896485797896) (lf 1810525) (lf 1810525)) (node (lf 3260687) (lf 90167335747610) (lf 3260687) (lf 3260687))) (node (node (lf 52231030431771) (lf 9371783744745506291740) (lf 52231030431771) (lf 52231030431771)) (node (lf 46734143692805) (lf 88520215674894) (lf 46734143692805) (lf 46734143692805)) (node (lf 16443613413) (lf 76973196132364) (lf 16443613413) (lf 16443613413)) (node (lf 3375425) (lf 9076680879959936892964) (lf 3375425) (lf 3375425))) (node (node (lf 15772016813) (lf 8043681222930297585694) (lf 15772016813) (lf 15772016813)) (node (lf 100344827939109294114897932) (lf 1157516374705487908) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727597867093) (lf 738668407570071566) (lf 68727597867093) (lf 68727597867093)) (node (lf 3277173) (lf 134151559610406) (lf 3277173) (lf 3277173)))) (node (node (node (lf 5033287691) (lf 6346436649659320827928) (lf 1107994367904038982) (lf 5033287691)) (node (lf 34638307680279) (lf 9372080992216517935150) (lf 34638307680279) (lf 34638307680279)) (node (lf 52232641470535) (lf 2105454) (lf 52232641470535) (lf 52232641470535)) (node (lf 139105067245789) (lf 891803990382395414) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 17044108140551) (lf 9150512885654113337368) (lf 17044108140551) (lf 17044108140551)) (node (lf 4228341807) (lf 9372081032898448162936) (lf 4228341807) (lf 4228341807)) (node (lf 16980353237) (lf 891787497708077064) (lf 16980353237) (lf 16980353237)) (node (lf 3424537) (lf 909834881834975258) (lf 3424537) (lf 3424537))) (node (node (lf 1319071) (lf 6715371534432717832222) (lf 1319071) (lf 1319071)) (node (lf 4899528711) (lf 88520216395790) (lf 4899528711) (lf 4899528711)) (node (lf 16846250187) (lf 747674509460684812) (lf 16846250187) (lf 16846250187)) (node (lf 3342663) (lf 90167336124452) (lf 3342663) (lf 3342663))) (node (node (lf 12684992677) (lf 9372080983420424912926) (lf 12684992677) (lf 12684992677)) (node (lf 8117504253868195217548) (lf 91270270304294) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298276040563618513076) (lf 9002758783581515202574) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3375485) (lf 1107993268392067122) (lf 3375485) (lf 3375485)))) (node (node (node (lf 94568470151309) (lf 7379472332187444281368) (lf 9003074068540780544074) (lf 94568470151309)) (node (lf 3825639449) (lf 8855401025763917086774) (lf 3825639449) (lf 3825639449)) (node (lf 8120901705) (lf 1126034058066739316) (lf 8120901705) (lf 8120901705)) (node (lf 1056893) (lf 13153894422) (lf 1056893) (lf 1056893))) (node (node (lf 14563877001) (lf 7600770212876601507868) (lf 14563877001) (lf 14563877001)) (node (lf 12819226783) (lf 141296371646472) (lf 12819226783) (lf 12819226783)) (node (lf 14967038159) (lf 9127706632) (lf 14967038159) (lf 14967038159)) (node (lf 3195173) (lf 901146) (lf 3195173) (lf 3195173))) (node (node (lf 125355869667493) (lf 6715398556030482104350) (lf 125355869667493) (lf 125355869667493)) (node (lf 110514274869385) (lf 1318934) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104396091597) (lf 909804096046317580) (lf 139104396091597) (lf 139104396091597)) (node (lf 3539277) (lf 891803990382493734) (lf 3539277) (lf 3539277))) (node (node (lf 11142328850567594819598) (lf 7600878305864728363048) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 114912858267791) (lf 1318962) (lf 114912858267791) (lf 114912858267791)) (node (lf 140204310421719) (lf 8707754993589701623822) (lf 140204310421719) (lf 140204310421719)) (node (lf 7895891089861657165840) (lf 137447141425202) (lf 7895891089861657165840) (lf 7895891089861657165840)))))))
set_option maxRecDepth 524288 in
private def p31690 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x453e255914b8876448608d87870dd31f0c3744d7783be448259cc11d16722c8e5918840964b009c01688dd026a00c4004800702ba45245924d5986420c7418c845508b2455c33282c510b5351e8a58080964b009c01688dd005e20fc0528b25023a06ec116807e964b0474889450f8316047409a8031005a00bc05480ab02ba022400580070012143c592831b06460cac19791371aee20fc4258291108a0af46ac81a9229e351a6acc845057a04746ac914fa2ae03726bbc293052e0a348a089611aee05f40ca8d429aef453c6bb8d42a29f06042a48d591aef06f40c84b258a1e062c08e8135006200b401780a90156057400580070012009c46e8b2506320c741909149107e212c6bb8841229e288616080d310a2133409586f70d521c643bd81d7144206ea8acc47b08a128862b2817904ae28844268357077615b46b984a910b6215426c8668944315942158a210b6a215c2b4885a9aef35dc0ba8d571a8615848ac4d77826a45246bb884aa2b30ab410381c89aef211415e8321063a0c6408e80dd091a455c6bb85611a8e05dc1c685250a7a16e422d515788aa0d2422c884d09a204ac37b86a90ef60efc2b2866910b6159c42b84310b6945562ac8594a2a7116412c4b25823a04d48a4883f10962c9442082c116460c948a782d310b6134c09586f70d521c640e8514f837644860c185490a8e0374246838d0a4a116a591c2c11096074438c86a90dee04ac26684d109a62144426885b06921a1c6a38b2322423562592d1491096047458d8845057a2c9459c82d710b619fc269812b0df21aac3f486570b7a17142e0885110b2123430e4b3996362c94422822d066e14a42978b191646078c06e84590cd22ce430e885b0b822162592c8450d0e1a24592885b10b203742e08459167544a62a48182963708b4167817516362c6419b450f823a04d4018802d005e02a40ae80a50112001c004802700fe0204894827906360c8c1979137229e20fc148828b108a211c15e913f225a06f40f4884305ca442c287885b049e16f4510513f857a44fa8a7c27905260a5c146829b228225844b7895f12ba06f415e895b05ca033428789690b86093a894c0a5023a020403f815d011223748949149107e212c18e811d229d452688e91490196125415e898aa253076c0f281e1037644a28a8c163223a14b419b514fa29645360ba81baa29710ac06e848d2265452688e80cb019a125424b898b1376270414084cd0b86451e095824f0dea1f2c39951458b7614f246ec08902be052c897810b11b9450e0ba82cf04b1450615b827905260a5c146895d12be44fe11b82dd0a1e092a89ec2cf045a0cda89dc543030544e62a1854907b9237618f8089029a0bfc28d84fd0a0a447444b809111b944de0af814aa26b1234215913386920e32898c5590a7944be18f8089029a0bd417f851b0a0a447445f8091111544b64b08297109144ae37c83170d561d1a510c4e30cd121e643c911f144144a6893814b066e20fc296911ca24f057c0b1883ea24b09440d481809307260c88f8842a20310f488086d2a2473d5c2a68f52a243069c19b511f82c61254080511d82c6040235dc6bb0faa1daa88dc397222f1db43c351158ac214f2888c5630a79442e16287a69edf1f0c35e418b831615440038d8e8ce7158c1d244f38cfa13cc3394f258cfa19ca3d3c67f09a60c5c09587410e171f8c37946d1862e1ed43db87448317047409a802d015202ac0ae80a50016001c00480030002444438581f90122062c13080ed0da21b4c34786930f4e1c943b5823d0542042c1cc8f2500fe07840f48f6e9e4b446c5e1c67f0d0615ba0c5c11d005a0574052818b058a002400580a5222a2f0c0018081074e0e5488587688d37000c08d86eb0d361dbc1cc4bc380fe02040f08f2507923ca20c5c0090016047488a8bc3000e000c000818b01da1b44369868f0d261e9c3b5911b222e0e5288dd11b09a604ac37986f70d4a1aa43d8877b0b560eec2b8511b8ae615bc26883bb0b561ddc3f187b0a2331e1c3ebc7c30fad1c2e09a811d0e15445603f81e103d23cba385c0a5005e00b438582612229445e1d38080a22b002403f81e11e592f0e5e1911383c201fa888c11d014a072c03f510f8a8e14f23c0c7ef0f011e2e21d869f8f16172434f87c0a21b1f4c3d3510b8d1e1e9c2b9510984ae060a287c7310e661a9435387410dea0c5c287812a8e1700040c680ed0e161b5e3d786d694ab1a2c343868514be29742b38a548ebb1e5c3ae50dda1ba0e6234ac6950009441e86d86e88d3b001434f869ca20b04d408d80990dce440e3ea86ba8eaf1d5c880c7d50f091db63e1876c8e0f1d343e987228d471a8c38350ff8aa2317a877c68b0d0e43ba87ec3c906ad43ee8698782a1e31a2c34390f0a19b00148668172a1f317042df90f7847643ac21d50f58f2e1e2a879c7af0f1143c60f1858ea1df0f1c2c650ed887a08f4875c78b0f2e1caa874c7d50e49439e1308b88a1cb1c8c871c7d30df94386124823a8d671f4c35947298f5e1ca286fc39721bb00143b690db8f861a5286cc01102dd435686a83428ee31e5c3b850d7875e0e5a86ac76921a71f4c3a650d181720282867c171000a433637e87d30d19432e3ea87568e131f5438450c9883a087c2d550c786660cbc0c781b2a18b14c42968367070d) (ReplayFast.packedGroup 6 0x34d26acc07f1a5e44a469a47199a5e34d40bc8354829b022438c814c941f19bc225cd59062d0536225815f005a00bc0448a0f05fe44ac4308091029a21b2897d14d10fd44ae50782ff05f6009c18e819703710536282814c92b3256446a50e982be0532508c37d0815283e044913693f72c9437849f78b7618124b2c6ad0f49256633e87a08fcf063c13947a1915222841dd88bc88970224013844b0e330c6c89b47159422284c0c58a0e8da727ec4fb818b13f11a4e87486d28ce31a9c3e4450f824a113e28b86f30fc61e6a225c15f223a146c0a6418b8982062a188d12b0245074618b81d10e820b6e3f18714831713ac225414b82ba02ac054802f005a04d40c5814b01120c6c89b82db107e0a6442c80010006002414888450516211c34083bb02261b9c34986d301de11dc41582790622099c2e180d110a10eee16e89b88623057405580a9005e00b409a818b0296022418d913705b620fc14c885905222114415832304f2002c001800105760acc4208113060a1b9c42686930da603bc23b80d110a2170c264871685b70c8c13c800b0012000c0008293052e0a3414d88f112be25744b780d712d2170c23d826705760acc4ac8113060a1b9c4b2869309921b4c38b80ee84cf1a0412787310d4a1d043e3831704ce183a0a5c135005a009c00480070016057405580a9005e00c40c5850f029620ac06782da860b0584272807d02610b6e0138009000e002c0ae80ab015200bc0168031026a062c287814b10961c6442285f313060244427842506420c7418c882b02c220fc05282db10820aec18288570ce21c4c09884e109ca21440eb884c860b06ec89d85b485b71c6418c8135005a009c00480070016057405580a9005e00c40c5850f029620ac0b0912f10a20b6c09884bf09b613942738855109a216c188867f0b8a1e8431286570fca1f9c35386a90f221dec22784a907750b6e09a802d0296009c00480070016057405580a9005e00c40c5850f225e214442587190be6260c048884f084a0c84415816100060004097807d109a132418887a1053e0b6c42e83050cfa096c07686d30d261b9c08a84ed0896214c24384ff0a69112e23a84350a2e112c89fc79b1aef1f8c3c742db884a0c8416d82fd0a06211c29a89b909261a0442c47a185b6000c000884902260bc417b86e7108e2174349827b0cfa1b4c18b80ef0e8e11d427887778d561e8428b45f385e635dc424431189921c6416d814b004e0024003800b02ba02ac054802f005a00c409a818b0a1e000c00083110566212408982f105ee0bcc373884710ba260c34980910da603bc23a84f10be6145c3cc879b0d5e1a943f687770cde0eec256869aa25f04d401680270012001c005815d015602a401780310316143c0a580d1105535de16d82f90602211c42e8d738cfa26e238cc135005a009c00480070016057405580a9005e00c40c5850f029620ac067871883af13242b581d68e3304d401680270012001c005815d015602a401780310316143c0a58845109620fc415871905620c9416a82d91082216c4e1884d085628841c6834b030606ea510c473090e124c246885310b2214414085c309961c5a4e1c4cf0ada075e0eb83bf0e361df63d1877c8e330574054802d026a062c0138009000e002c055802f0062143c0a58845138620ac0b0884b107e029419b822d046a089c420885713060aec3418091109e19c43898131097e138427284e710a2213442d85c50ada075c32d87190f6e1f9a389c161025e2882338c6830576001c0048003000213a427d850309fe215442e885305da16846b980ed0da61a4c37381130c4e07443388b250e2535ce13d85f3062e3c946acc73f164b1fbc3f64a21884a211429a8473090e124c246885310b2214414085c30e2e020c2608855073612da4e1c0090006000433d86850d0e1a2442e885b10b20afc2e08281049e1cc43528741062e0b8c174811301da25d637388fb8faa1b4a41cc67b0d0a1a1c344885d10b62164176882f857e0a04181c5c11649052e0138009000e002c0ae80ab015200bc0168031026a062c287808902be052c0a682fb05fe0c0c89782db0a0a20bc47d89750cfa26e406788389383065c0d849bb9ec612a47ac49b9856609ec11b83171442092a4c5c7e30e6125d644e809111c523ee4448091115920e64438091114520be41780911071143e0448163223a11cc28d85230a5a124424a8497091605344b189bd1376270447d868101aa262c2e182810a1e1c5c26484cb1372270c16c833702620b6c03e897505762c96127831714431cc43f187408e2f1a04228878f0d4a1e6c3e3851708ca183a287c22d12ea0aec12787330d4e1c5c0e8418b826a00b401780a902ba022400380090a1e187c0c5827906360c8c89b8a21107e0a441458845108e44fc157912c964706f44204a2186460c6c14b9141055e258246ec1bd12b1062e287818b026a00c4016802f015202ac0ae80070012009c46e9149107e2c945104b1b8926186a510c84b0016001c004802716360c740dd8b2306420c7418c81751442210259cc2f105e6065a591c61f023a03742468d591ae612ac1c688550a3a149425c4b1b8016001c0048b3916360b1c12a88490552351258dcb1b16452ce6425811d0016001c00480270006037421f8b391aee35146a691578552)) (q (ReplayFast.packedGroup 6 0x3240a5815d011204940a08143011e0b9418184730a5a121c249848d105a182c38c822702c21d0445888e911ca09ec34085c30776099c46082b1162d1d0607488b7115e1a0414085c303161c5c45984c9228222aa305c8db0e324522181c227106a0c0c21287ed08961c640b08741116223a434083bb11820b2c17983370d0a182c47585ef17711d0607488b70e82210c34288bb0c1617b45dc484382c20cdc18082f31176229c2f6850f116620e626d91648e830a0434082b105b20c5c45c87410b821a94389c731049d0c0e11381610e3222b413d88390e26237c34083bb117e0b2c19b86870606238241cc30105e6238c6b988be906b228c225882d914a03a444f871985f21c623f6c2270d12187438983110c3616dc18082f90c190b96046816102ba02248948887084a0b94239851b0a4614b42438493091a225444c88930d020a042e1818b0e2e225c26584c91136223c1cd8a1107be0f7403e858503063aca172c425011a050c0a0815d01120b9444c86810502112c44a80e9111220b43f6868711360c0e15f83028fdb05843f68534905b136c27088970316224a3f6c47705021a0427d8503112e22742f6850f11160c6c116887d05761a5e18b87430be71a9c3e486108a1f0a04340850e8897109427f8367081d0b96212808d028605040b0815d01121a2430e83110c360e342de88950bd2151407491631112225c2fd889d0cfa062c44985cf05ca226a092c0270012002c05580a9005a00c40a681230192052c0ae8089108a04940fb82270be61c64423844b10b2124c389444b824605840a6802d01520574004800300021a0414083bb0896212404c82cb0d7a0cdc34b86870daa216c07782bf0b8211dc1334719844e13ce0c7820e88970a0434081610776212416583370d0a1a1c345885d10b6215c17485ef057e167c22584f28e270584344861d066e06ec2a382d5030504960ae80a5011244a4092898285cb0afc26286210cde195c3f687ef0fbd0496422883902c2049442c828105ca11cc28d8523090e1234510885310a2216c2e182d902621c5c38986d389920c1442642e586220b92287c2b30c4e283a18dc16105960bc419b4311884a459a172c84502c220e409288590d020a04212885308ee034442885c30e2e062c25f916510a9049621284930c3a0e341c5854508b20d9c8b1885110a6215421a8ba70315048e0a6814b006200b401780a902ba001c092827902460b94434896312260a4c14d814113e6143c50f42e584f20a4414b82991142212c41a871911a1048e0928279029a052c016802f015202ac0ae800b000e0024013831b024620fc416808d0282023c430886d04960c4415b82c110ce06f442f424b884a0cbc19586830b6621d2091c27902ba0294044849505260a3414d82e502460504047824b0da634bc69a87158a920602369c32f065a210c0408425071a10941a5834907ae06048b18535171e140c27f8eb90c161c543698ec31372118c5014843837a3562125c9f5144e143c48a412391e225744b7895f057a1a0409186f30dea1a9435387410e660c5c12f824a85cb0574172808d02822794487850f13dd0b96478895d12de257c4ad82bd0d020b9418847198282143e15e868106211246048808f10850c6e092829705160a44195831b029a052c01680a50112001c004802701ba44d40408d2f1a66351c0d4820e824b05340a58031005a00bc055815d000e009c38c812510d2258c489911d028611cc24884971432287c26686810a1d049638c814d029600b4017815d014a022400580070012009c88f883f011a05040a1808f10c204944364b1785e60cda58ac5b90a79049688f882d107e2e7c5898b171a5e34d458a8549030205fc8b18255044a21cc19b8d33098e0c0417982f9024a21ec43388650de2189c13286af0fda19ba5cfd11f173e109417c886501d221c4243916786ce0e2a5cfc425223e459c03f8081044a2e7c16783c922c210328b3c0dd1ab202041128349173d459627d8534a25344a44485163884a13ec5c88a110a6a0e6c2468356a2c3147c2908336a2bf16ec13b515d869213741ef514189f6109489d45b58d1616d289ec4fb22770e6c20651298122023c4c14b9189aa135c1ab4719a25205340a58031005a02a40ae80a50016001c00480271722212c0468141111a089c89d80d30e3206ea89dcd5912b2228441a913b01b9256618082f305f2256289dc2bd02461bcc3528741044e2e7c3f3845508b222a413d910b062e234c33d868305ae19a42c088ce9a8f44f44444b919a8e2e440a58007004e44ec69d513d84c2065c698513b863a02948a6807e9123213c0468890a2571d0418b4d478296001c69d9129014a009c6a34b91a25205340a5802d014a001c004913b172244f403f8d2f162634cc12a9141066d2e465c8912b162d44ee00480070016052c0528d59045a2e7c89480dd069202045898b171a5e077c19b4b9f973e3acc69a8b9b2275456e000846106c9452607488ac942310945088534a283089c0d38d3104e60984444c847011a222289ec175171a44f289dc1ef066d44a60a5800b000e0024013911d09221254894831d0376029438c8d5902ee0d548898d34a253009c0a5800b000e002405291288e331c64895c17500fd44a688e84950922032c6ac822d22a206ec0f7817706aa) (ReplayFast.packedGroup 6 0x207a38cc0d50d0a1a2c542868715120d2438bca790ace316a372c421016d03563428689150e1a1c54480d50a7e318c287c5bf0b8229f40698a6281ab15743428689150e1a2c343852d0a4e147c2c680d508ee11ec23f8483150229f453b88bb0692116c06c85df08cf16dc23840d58d161a1c2ae858d0aca1a143448a87151219ec29685270a3e03542de85bf0b8229f4531845b01b2036c19c83c7069222ec4968a7702b6134c16284670d4a1bcc3f081270cb212dc54184ab095a30c2233c6850d162a1420e8689150e0a1c0ad867b0a5a147c36e87610f8e03dc1bb861108ce17a42388a8081ab15943428689150e1a2c5428687151219ec298833506660354496815909a60b14273865b06260a1414387e10fd2282445d86a50d561ec437c85ad02561074210806314ee207c02580c681ab1a2c343855d0b1a163c2b286850d122a1c542867b0a1e184c3e387c90f9e1a9435386ab0fc21ecc37180d51176056c07d80270912207c369c221084216b206ac6870d0a2a2433d80d701aa29f453184cb0d2f0afc32d450f850e0a0445d80d514c5139e16284d30c26196c24ac7c709231f8c3f044898a620cd4199807b018d11ce2268d770f8d112e2258346889f0d04008844b8eaa1a8c0b943bb8e0a0c463cb875286071ab437242d998d630dc2538c4685a3319c2a68c5e859718945dd42bb89a604aa158c54d18e90a4e02f839484f310f4133c0050f121ebc34c424b894e10ea0ebc68b0d0e15742c6418b845a05d40d8414d829a0ae415a891c829b2464161893c8297113c09541258642147c0a84123806200b401780a901560574044800b0012009c0a5814d024605840928279065e075c133883f10d2023c436824b084a034443782d108e6146c2918487092621c443b80e903162194439828910c6170c38b84c910d60e6c50883df00fa05f4759426783ae0c8c13c815d014a0224148828b05320a4c16c81410286023c16588a9118e228446880e90d02232c3d08303119211ec2e1826705760afc43f88d3060a139c158430389fe0cbc0b084e1090a0ac4211853485630c8c0b082b102610b2e14c828b052209e416583030622112c3f688b1114a23a423d85c304ce0aec44282b3037a2302188c29905160a4413c88a3115a237c46c868108f6170c1dd8267117e0aec0de88828607117407487ed115a227c45b847b0b861c5c212868109921d0489e88aa85970a64145829106060c4422588b1114a23a434083bb05962302188c29905160a4445188ad11be1a041dd82cb117d0c0e24684e105320a2c148832f02c203a4456889f116e109417285351166140c45d85ed0a1e0b2c45342d985320a2c148827902ba212c422884710b21a041dd912d05b2214423d85c304ce0aec59142d9814a0b2e270832302c204c489a82b1837a020a149c28b03ae0224248888911220a4c04680e9111a112c44a429383ae1244448828b11120a64148832f064609e40ae884b108a216434080d110a211ec2e1826705762104149848710a61b4c38b4293884a0c441728853031621520ebc32f04f205741498297051a0a6c0eb82b10286023c16589f313fa287c34083bb1416035c50c847b0b86099c15d81bd13c10b2e14d828d052e0a4c1978279092a035c165842505ca0b6418889f9145a28a4515868108f6170c260860a85b303a450289f11402281c260847b0b861c5a165c279144e27d44ff8a250d0211ec2e183bb04ce283415d81bd13c50ac614d828d052e0a4c13c895d12be25bc34083bb01ae44b44b4847b0b86099c15d88dc83af075c4b1808d13d1075e0eb815d092a035c158808d13ce03a418889ec85631094172896f12d225b41888681031625aa0ebc1d7011a023c4f541d792b602444b34125824605340a58031005a00bc05480ab02ba022400580070012009c09281d7107e02340a0808f10c221b40678863056219ec343868910f220bc43b42b190c621a421282cb056221bc16884730a36121c249887110ee062c14085c310e61c5c264913b10d50b46437842505ca0c44439818b10e10ac6434848d05610b2e212868310ea08ac2d942b190c621a4212816109c214d428184ff10f621c433e80e910ca0be41588337044a05f442f82bb059621dc14085ed08ee1a5a165ceb308b21872158c86905620b5416c817d10be21e44e1886b06923aca0ebc15d0112447488f80d501ae11cc28d852b092e122c4b189f31432287c50d808f0b861a04140818b142e1c5c50e84c922762852092c12302c205340a58031005a02a4055815d0112002c0038009004e0324092884b011a05040a1808f111a231c11382cb05a20c0c19b81d706020be446a88a901d2232c24488d10bde1214295851b044e06ec0bc83551dca11a420743038cf61a1c34488d311a2036c38c88c883af0b441138161066e0c0417982f911aa22f4454882d11a217bc06d88c908f60c0c46682e5084e108c46788c5225e0ad40eb482d8376095c30e42cb844e0584450895905960cdc33d86870d12234c41788d08597256411382cb05b2234c33f84f30f41049609180cf02491c6623d87188fdb22bc07488e48be7145c2f9879c8e8303a4457818b11651c662df84cb0c17145c89f8450860719f426086270a2e19bc592879885cb058441c4125804e002400580ab015200b4018814d0246))) (q (q (ReplayFast.packedGroup 6 0xdd461147198d161a144768a31155e1c4e01e8b028d9f302c8738bf08d5b159c2b68a4288971a2434380d1019e051220ec4590e310eee197832922a50aee1a3821f877605c20bdc26101a9050e35686ce80f31a243428abf0d162af40a18a2315c6087c142844b06520ccc0bd876703ea018c3438ac10a3e0cd41908bad1706053c4e381372216251403c80c91046013446b80371605050e3448685157e1a2c55e876702f60ccc19781bb0f122a9c571841d08fe112c19481f500c61a1c560867b0a3e0cd419082bb0196034c067804f156a25145c1814f01721334162814b138e050c5ad42bb82f6112c19483330ece07d4031832f0376009c38986890d0a2afc3c48aa718c62b8c23f8687158219ec5358145057e0a0430987c701a21a944a286f305751e262258329066605ec0fa868500c6009c3448abf0d162af4024804b1046235c0ae8221084202dc24182870e811d9e22586850d0e2b043458767157905ee22586850d0e2b043458abd02f61d9e3d08a3a82f707840bd474d82b2451a328c5472211098e29883350666012406341bf97ce09d413180d482f7112c3448685157e1a1c560868b157a316c2b48a3b037e151c0bd8c630b8229aa0dfc44b0d0a1a1c5608c5b037e318c3258c6b08ef44542dd82d0837f06fc29e85bd0d0a1a1c560844b18b62cc40b38689157e16e463582570ca229ac0a28459087e0a04623867b1822003c1a3824f0e9a1cc434786a50f061f1c21c84770c2506fe342868b157a1a1c560844b18b615a451d81bf14aa167462f444b8896179e29f81d688971d9c11f85e70d0e1a2c2c981cb0d0a1a2455f8ac118c616fc3c481d70a822cc45e68c11001a112a3c4c6870d16078c2c947678d0e1a143448abf158229ac38b85c118c51d961a18761877605ba38bc68b0d121a1c29f85df0a761632389c6890d0a2afc3438ac10b8216fc5358ab501b603644a288d702b2134c162812b09060a1c07d86e58de61f8c36e45e78d0e1a2c0f485928b2f1aa43da45938b2e14dc2c9450f8d161a24343868515be2b6c522856700f62afa273c1bb0329122634486850c0d086e3db8764828b179c29c85e081af147c19a8321029d0356342868b150a143c53b841d0d122a1c3438a89091228d42b4867b043616b43da86a90f3e1d143d986a70dbe1e2406a8c6f0b82298c06b88bb050e056c3b0847f01b603dc0a2892c89131a143458a8501aa1a1c54487170d0a1a2454380d711760a1c0ad850f14ee11fc3458a85083a1224273807d00f624b440f82210dca1b2436586a70d521b7c3a2879f028a03e2273c4890d0a1a2454386871512139c2e08a6301ae22ec143868b150a143c53b847f083a0354298852706660ca41f181f50672059c0ba837914121d9c10f81a50e231ab438844e78d0a1a2454380d711760a1c3c4868b150a143c53b847f083a03543438a890cf614c42938c6f0c26159c3e68a790d521d9424483790f620ce41f144898d0a035c45d850f14ee009c01c8489103d035e3b086850d122a1c2878a7708fe03543438a890cf60ccc19487ed105e036406b8a63125a0afc140861309ce1f1c0fa86a502ce1c4a417c7610d0a1a2454386871512170441747ed8d0a1a2c54280d50d0e1fb454447b180c61a143458a850d122a1c2878a7708fe107433d82870c261f2435384e702b61b244968079103e088405b44e780c61a143458a850d122a1c2878a7708fe1a1c544867b09ce1ec42b3881f00f629e23c4c5bd0ec21a143458a850d122a1c2878a7708fe03543438a890a62149c62d85690ace28d453c878907c6018c03d807d103e24b43d88287050222ec417c0d914c51e2622c87618d0a1a24543850f0d0e2a2453e85bf0f121d823f6ca350f4315a462d478986aa151463147618d0a29f4293853101aa1a143438a890d162a142878a770ec229e41f180630d122a1c62d8569146a01ec03e881f125a1fb414382811176032c53147618ace0cec60947198a8a0d5a287c0d50d0a1a2c542868715121c5c342868b150a143c5048719004e1a1c544852d065e1d842b48a350912207c01b87888a1f1c6401380d50d121a1c298852d06660cbc3d0850f18de0e340dd83490696095c2f3482d80160d0a287c6850d122a1c343850f15111e8638c80270a6214b43d0838c8f631a1c3428a89058a134c3458a85084208840ae8689150e19ec19a87b08fdb1a1c3428a89058a134c3458a85084208840ae8689150e19ec19a85bf08f61ec630987c70f921a9435386f30d921e7409480b30a2e04f4044812513451e86343868515120d2453e8689150e16fc1a5868b150a1c640138569146a0ccc19781bb02ea179c6314753816e1d0636486a70dbe03ea0a2c6870d0a2a2433d851f066a0c8426982c50a2e0c5c0a2814f13451c6606a86850d162a143438a890a62149c3b085690ace28d453c87530e821c641f1806300f601f440f892d02ba088426982c50dca1b1c35286f302551d4e3428689150e14b419782870ea61e2688e88ba8e832c0c3428689150e29f423d8687151216fc33d86130f9a1aa438787c90d4e1b243458a850ec2159c53c8569146a0354298852706660ca43a086e507c607d41a5816718c606942f3817514111b96031807b103e0574372476181aa316a3a9c285050e282402588ba8e83087c1108a090092) (ReplayFast.packedGroup 6 0x2b6c03187ed11da056c241828703a2211c0e886870d0a1a2c56e868915b6036c53785c108962e1a0e8c6870d0a1a2c56e868915b6036c53785c101ae27743f688ed050e120c031867b065e0c8407080d504ee17a430787c70d4a1bcc10881d112a908460ad84d30d59074634286890d162b6c3f688ed050e120c33d868715ba036c53785c101ae277407080d5065e0c8413b85e90c1e1f1c35287e10e620afc194824d089603445db8ac90996195c30f82a91081067e08282ca81b7036c19783290422067c12c85490d1d067e417868b0d0a036c29881d10a5a067c1c581950422035c4ee868915b61fb447682870906056c3438add0cf60cbc19085bd0a8a09dc2f485b70c0a183c2ee83670f920d2456286a700f213d4208879d10450b0e3db870e833f0844013819f0586151406d868f83c205fa108c0db03a220bc298852d071a009c0ca819f0b7a084210bc15b0d9d084634286890d162b6c3f688ed0906056c33d832f064221643d9419f8d0a1a2c06d8a31105e06143448adb0fda23b4143848302b60cbc194825902ce03ec37081e10d52290c3878217033d07463f680530e31036e342868b065e08448a18a43065209640b380d713ba1fb4476868715ba034c56484cb01b6074441c4211833208fc342868b01ae27743448adb0fda23b4241815b0cf60ccc19783210b7a095c161821101c2035413b85e90f66009c0dd42118d0a1a243458adb050e120c0ad867b01ee2dc45b48b750dc6004435581710f9e1bf4307868f0bd21c8c108823885871a1434580d713ba1fb447686890d0e0cbc1908545077617742db827701aa0384108c6850d121a2c56d852d0a3e2e2423887a083a31a1c342868b15ba0b0c06b89dd105e1a2456d87ed11da0a1c0ad80630cf6063c52e82eb0422074242cc5e904ed214618b80f90e861b7e3e586de908f255426986ad0dca03da421c743062d21061578aa2907f0aa4551482f8d0a1a2c3f688ed17061a2c342851f066a0cbc190814f105d20e607080d4906b0cbc1948258905f2774070827301a9208e26785168ea7056c3a946c98dbe1f2c364414182b61f243e786a70d561b243a186e301660c5c0a080f681b71a14344868b15b61fb447682870906056c031868715ba2e1c07b85bf0b821b745648a6f0d4a036c37986ad12a9207e34386850d162b743448adb0b7e170456480d914dd1cde3f787368fdb018c19a86870d0a1a2c56e868915b619ec293851f0642033406580c9029e2b24537814512aa277426585bf057e2b943568bb70df204143558ad30fd21f8e25c861f0cad1ece143860f01f61d9e3e786cb8f461b8a356c2c502551a5e2e0869682f7301c5f6832f06422e1c139817a8a1f0ccc197914c883b145c1c4c6df0f961e7216cc6a90d9509d62a08356837f09d429f8c5b04ea14fc0df86870d12051412b841d05b2009c2de80790a3e0cd41998329064215ac0e581f50896032c0318081029e143c1c481570d5a1a2c343868515ba2b244aa88ed099e11ec16282870d9f03ec372812a8d5b055c03c86870d0a19ec2b388ef159611f414380fb0b9b1b8c35587cf0c250e2634586870d0a277c2b389dc84eb06fc34386890d16177429d858d18b61a1c0df86890bba14ec2dc85b7083a01e419783210d5906fe2f38275037e10fc20e82d900f21a24343868506660ca462d856b07121ecc0fa844b01a6033404085df017214dc2e686050c0e11743678053218a0e8461b83af18211b3e12d80790ad6072c298851f065e0c840cc80490fce0da40e4840d053e0e8c24c8c47086e43b43c18bc50d1e1bf486c8bf48b9b14b428f832f064209dc238819500920daa1c4c079083a0b6413a81bf18b615ac298852d0a3e0ccc194853b0b6e16e42e686cf03ea112c1c4808108e20e3c05c87e28d9f06ac3894489a1d608e20dfc0790d161a1c3c480d5091214e429d85b70b1a06fc296851f08e21d9c36744898f12035403c852d0a3e122423886cf0ece179c0df47e3881a0db23d9c6890d0e095c2a385de8f130cbc190827284eb1074298852d070e09d2236c3330652119e04081f484eb107416c80790d121a1c296851f065e0c842f380d308ce151c38985df035616dc13a846d037e035463387678d161a24342878888cf01e42f384670ad6316a233c41d05b2179c03c80d30ece14e429b86890d0e1a14296851f06660cbc19080cd08de014c30281b304ee03540cb81bd0c7e0e2423383af18b51d9e20e80790d121a1c19783210bbe14ec2db85b918b61ab613b80d507120ebc233cbf50d5a305a1c4c5270a3e12e41d187b317f50b6603c868b0d0e1a14298852d0a4e147c233838918221d9c3f1853f0b1a15642ad84b505b22aaa3f1c52d0a620e243f18c5a8ecf1d9c58147e38d161a1c3428ab10ace2aba356c26516e915ae34586870d0a1ab42b58adc8f6b12ac5d747b38a4e147c1978321097209dc1d180d5188609945bb41bf980631c41978321037d119e03c8333065e0ca419085e722a2119a389c5470301119e298852d071a1a24343851f06660cbc38981bb04ae151c2ef846706d51c4e298852d071a1a1c342871918b6159c55888ef0e2628ca3d8c6870d0a14c4296838d156200e458147898f12159c56d87a18be22b323c4c6890d0e1a1456f85f1159d15ae2b58a468d5b1a2c34286ac8ecf)) (q (ReplayFast.packedGroup 6 0x84636885ac83a3042c08189da81b70aa487640ad8d161a1429383350652036c056813112a904a61bf804e81b3156432140ad81b61a1c342868b15ba1a2456d8531066a0ccc1978329064203640639151104a23b4056807900d62bac01b8a31037e2cec2e08a6f0a1e164c2b58b32815b1a14344868b15b60ccc1908329065e03648a888ed050e120c298833501b6031c41281d10d0e2b7416284d3015a16fc564841322ba2abc01c8210815b02b429880db03a21a14345833306420ca419780d922a223b419a80c7104a04745858b3b007200dc0348aaf1462290c8ae850f01b902b629880db03a2149c1f085650d0a1a243458adb06660c84194832f025203648a888ed050e120c19a80c7104a1a1c56e82c509a6056433d852d0a3e16f432d87e10d4a1e6c3e3860f0bd211c4566846308ca2cb457f80ad0a2d0366342868b004e0eec56480d911da1a1c56e84d3058a104c3448adb0906098a108c1590421036620981d10d0e1a143458add058a134c0ac80db0d122b6c33d85310a4e0ccc194881f01b229bc09386f50df21a9c35587330fd21b3c32d81670aca07d438c441383a21a2c34285270a3e0cd4190841287770744342868b0a4e147c19a83210776104e0a789dd020a12dc56943b58d4e0ed21ddc6850d121a2c56d847b0d0e2b742df81d1058a134c0ac80db0cf614c429381270dea1be435386ab0f221fa4228865b06720f7c03c81bf076e2cea131c159050e084607d86e5024d07461c7868b0d0a074456986850d160c8428f8335029e277427781050d0e2b7416284d302b20ca409386f10d5e1e54257861f0c4a21020e8c6870d0a1a2c56e82c509a60564108826311da207c0938bb70df21aac3f481d084c71a1434583210a3e04a419a814f13ba1a1c296852701c6038456680d504c612e4238855f0c0218fa131c1290d0a1a2c190851f066a053c4ee80e101c61a2456d8483042212643438add058a134c0ac829f0ac6098c56485bf024e1bd45cc86a721da0ed63c8844c84c71a1434583210a3e04a419a814f13ba1a1c56e868915b619ec296852709060a1c07180e1159a035423884b90bd2180430f853d04c616f42e0845b14de15241dd4263858a134c32b84950c1d0846342868b0642147c0948335029e27740818aa302721a1c56e82c509a61a2456d867b0a5a0ca4157861f04222b2406980cd14de23b42e082810906038c32b8acd0fc211c435285e90f8e183a108c6870d0a1a2c56e82c509a6056406d868915b619ec2988335066616fc23d86570fc21f943f486a50d4e1aac36e879b0f221be428b84510d5a0ed403c839b158a10542098825155e031c1318047004e28c4476828501f5074616284d30cf6149c28f85bd0fc504a634386850d162b7416284d30d122b6c33d81d10d4a1f8409482110aca1732108c1d10d4a1bcc27a85e70d0a1a2c06d8329066604a40fa8a430a4e14c410883e1066a01a40e788250186158c0e2820921fe2efa2f3c6850d1604a40e886a50fc21a1c56e82c509a61a2456d867b0b9b1a5c32d8a6f0b7a20d2108c12901b61a2c3428333065201e410881f5148615ac0388b32842304a40e886a50fc21a1c342868b15ba134c3448adb0cf615942f38697106a29ba094c68b0d0a1a1c56e868915b60b140e886a50fc2134c33d81290aca196c2df8ac90d2e1bf2094c70f03a21a943c786870d0a1a2c56e84d301b61a2456d85310a4e04a41f1833906922b242df915882530744352852d0a4e1e8409481bf08b504a6342868b0d0e2b743448adb0252170453781d10d4a034c3d041298d521c3c0e886a50f420d343f086f30d0e1a143458add058a134c3448adb0cf6195c094821111da120c2e641298c3e1a1c342868b15ba0b14269815901b60ca41908129055e20fc59045cd8d0a1a2c33d870f069a1aa401381590d122b6c10888ed050e173407c47a180f21f8434386850d162b7416284d30d122b6c33d8ac90b7e11ec32d878f0de6134c0ac86ad076e1142387c1d10d4a1f843c786870d0a1a2c56e82c509a6036c3448adb0cf614c42938aaf08fe1c3c56485bf0cb6159439883e300f20cec22847318a920d5238cc3e10ad601e2387c16703a21a9439886870d0a1a2c56e82c50d122b6c36786fd81a629ba367c5c10502093a354c1d10d4a1bcc34386850d162b74269815901b61a2456d8531066a0ccc06388250d522b2436785c114de1ab40348a4302ea1bf406c87188dfb036c342868b0a620ccc19a80c7104a1a1c56e84d302b2074435286f30d5a01ac03c86a9159214b489946cf8d161a140e886a50d522b243f086f30d0e2b7416284d30cf6195c32d85650c3e1a14345853106660cd406d80c7104a1a1c56e82c509a60564293851f0d5a049c035807907c6116425c8c5309562b4a354c6850d1614c4199833501b6031c41287e10f1e1bcc3438add058a134c0ac868915b619ec29385bf08f6196c2b286ad08a201ac19c83e300f113d6342868b0d0e2b74208c2c509a60b2e0ac812a83a31a1434581590d122b6c36e81d111da120c14380f683a31a1434581d1019629ba0e8c6dd0d0a1a2c3448adb03a223b4165847b019a2b22165c6850d121a2c56d82810d0e2b742e0867b0f8e184a108c6850d1601e41a9806b008e20920e8c28102b2120c07b40db8d0e1a143458add0d12) (ReplayFast.packedGroup 6 0x1efe006816e889b16e422647bd8eee1fd23dbc54906ad1ebe21c90fb068d1ea62dc910e8f4f006c6ec47a5847a1cb43b947a3895210f23cbc5970f31135e26b84b8829705640a546a7883e1a9a022c15b008915ae0ac856a8e9b0af43a6474b82b21e9a23dc47d08f51cf60ac910a8d9b11f436641fb8cfe07ea34bc6810d2d19be14587e68c271a0430946118d021842093c159024d057633e866e81630574058460f8d02183a32ac67f0ca902de0ae80b68167057405945a78d06169a2d6c6830b5903ee0ad80fa81ef056c07b40f982b603e232bc67f0cad196e33f865a8ca719fc32946598cfe19622d4c6830b511c763a5871c8df71e8c37d42238e7a088a350c73d0d411cb639e872c8ddf1cf437746db8e7a1b6a376c7970dd91b663cb86d88d6f1e5c35b477b8f6e1dea3b1c7cb0ec51ce63e587388f3f1ebc3df46eb8f5e1baa3cec7c30f511ad63e186b48d631f54358479b8fa61ef228bc7a50a2d1e663cf85168e8f1e7428b47458f36145a390c7990a2d0c5e3a383168d1b1d1418b42238e42088a002c68d00091a8635080048d231a4400240b582ba02d20a3c157028d1f263448b1a8cf7059433d438982ca0e2206ac2bf01a906fe0ae81be8da71a0c369418b8522062a3a1c2912285031e0b280c68183059406040bf82ca02fa062c1650189030e0b280c2829f057c0a745b38d1616ca2d8c68b0b6116be34585ae8cf31a0c86446698d0e19a230ec6890c3919de34286788c371a2430d46198d1218620a8c15f02a119d634286768ccf1a1433a46658d0e199a331c6870cc90c16343866285ab0b54182470d83460c5c3a187cb0e191d2618b851712ca1d2239fc73f062d1f1618b874b0e911ece05c80828f6302e404e47a1839615ba35ec05d0d791c7e3f7871e8f2b096c11e47919846153c62f478f8aba07a40e346998d3200123c4c209032d1abe34386850d5d1d863258c628e83029c04b4733849205b2361c73d0d851b063cb86c08e331ebc3ec470f89562a7a37ec68b0d0e02b4568862315311be60de858e8de7159c03c46e580c212b41cc46e38c5e446421e46d18c4e189401e46cf946e188c51e46bd826a006c04c800521b61af2366c159050603ea353c039043201a43a945cb8b96175c29e467b845e030a2f8c42b09ae14d22d5c6830b550e2621980c2866b1a1c14a85d10c3107ee162865882f715041a94153890e13fc21285348257057403584d1025504060ac82c100d204aa06ac67f0996171432d407b800a441c0894045850e120c28b838901ed00f6342868701aa23bc0a9803d00f61a2456f83350a3e0c840658a71019a2b2c0a785c302f608240c980450139035601e80270d0e1a143448adf0cf60cd428f832102b60a1c24180fb0dc61e8c3e7814f13be03542f48610807b1a9c3438685066a14c4296851f065e0c84080814f0be223bc4ef80d50bd200f41c68ab0807b1a1c342868915be120c143815b02a60224056867b065e0c8401e861114661f143e787ef0f461c7c37180f701c22a243f3827314be061410a82eb03f51abe2dd863e8d5b057414384830e8202d2353c6a70a92054c197832906421ab487f82af17ca1584104853d22be065a356cbad1802054c3438685154a0aa463590ff0ac22f94355c20903911aa63b083448d4f01ec6318bcd0d0e1a14197832904b230041248a708be32be403d8b0b0d0e1a14296852715fe116c2248aca8bc315742f045e78ac643ba2f0c54321e1069614281a4892b0f240404125866a049223dc4cd042d054e34386850a3e0c8419a815313be2d6c5c1813517590a063d186cc837f088421080b2833f0abc0e3407b80f6067a03ec45906a901ee03d84950d0e1a1434483350a3e0c842f885b700f9050615781c880fb03540a789de80f706fc2de86870d0a1a2456f80ad066a147c190806300f601f44148957044210842f383c9029e277c06a85b702822b2c2f0847b019623bc14387b1004e1d4a0a0c0d50bd202b421082210d0e1a143448adf0cf6034c0668a7111de0a0415e84830282183a2f8c5df01a617722f3c6850d0e06fc03e89570d0e1a1419a85270a3e0c8425b814f15ae277c0828bac833f16f406b80630d0e1a1433d85270a3e0cd419483210896053c13185e7148e247c162815909a604ac37c86ab0fd2195c30f82af0972067a2f3c3210a3e0cd40a780ad0d0e1a1462d856912ae277c06a85b70bcd035634386850d122b7c296851f065e0c842388277159e03542f880e91711179e34386850642147c19a814f015a15a44ef8689037e149c303860504b61e2422e86a90bce2ea45bd8105026a2b5c3538b528d531a1c34283210a3e0cd40a780ad0ad2277c2938b9916e2041409a8ad716921a9e25b839b0d4b082405145e7975a041408190ec8ad7134c356856b0cb517361bf83528ad71fa4287c7a30df113d62db853c895f0dfc02940d786520c8406b82af01ae16e40df85310a4e04c413183e107c611962b1844d8a8a14f2098c495038214f206bc52706520cd4098868508ca113406b8bad03a307444a9893f022224320e8c1d1136e041454f449586660ca42a3853f03e9119634386850b72158431f444d8a4e147c25c441386920f8a06cc6870d0a03620cfc6870d0a291c4bd8a3f033e28e21ddc68b0d0e14fc2c742638d161a1c29f855d0b1d)))) (q (q (q (ReplayFast.packedGroup 6 0xcbc1948273128a256c4b790ed16a62554466496f973225545a4495b88061a924aac1350036017408d897501e525165bd90ed16e124fe0158c5a8dfb2a7c2cc86fc922b017400d9104912326b44ca80e51091208e31089b68fab0174447476587920e822f0c0611045177e12d8788891317a40ae43d98b7611c21ddc5310a3e082420642bb8356014a131cad10da22a820ebc45d087905ae310862300561a243438915047631bc11f85b70bbd035e008834680571e44298802b01ae147c20683bb128900ae448802a81b306ac0bf402b81b21d9462380d7186e15043c8855d0bc2075c131844d179a0e9c1ec81cb18d62cc415d84a700b600341bf8489072e2c0c11f87690ee61acc87186a100ea00ac0b5476598c61e4406b8c3701b215044a2868b0d0e15740eb858f074e0f640e58b3100b61d941b4837f16061f541dd8b5a8ecb17845e680d90a82075c1ec8b31001a035c61b805b0d161a1c2ae858f03960e9c1f2893f0ed2438c3b2493f81ae0e5461b476582e60924600471780221d9206cc0d90aba035c34586870a62149c29f82630b1a07a41ef40d9982217845e6801101ae30dc623895901b20d146358751094e43cc21d46f98a4e147c25b4601881a0da22f3c01121a903662ac80d70a4e147c25b80d889131a24343871706920512227c6890d0e2b543118a9a8577187c06b89450d0e1a14293851f04c606f425a844f0da20aea227c6870d0a2a2c555862315510aee54786211519035e3c885e701ae3042098c1350131035e4a2855b01ae1a2c3438333064204c41b7836906d6100c10785e1089e163429e83a705a218040ca81990b7a25646008bcd0492004415d444f82620dbc2f0836b08ba035c2de86890d0a14e4168860704b6311c4ac8c01179a10e412484888263035c2ad85bd0bce1a2c34486870d0a14b429381310b1e14e42a182d10c0a181c22d845d04b6071c14f85890932113c3394589988e43b460041318d121a1409885390ab60b4429385e70a5a035c2de845b0c0a16242a183a1089f0d9c19785bd065209644ac8c01179a092453341318396156c343868b0b1a035c2f08130877708244ab4131874e16f45e68c0112b2092422740d78262035c63142b18396436206bc0d70c3e156c343868b0a7e163428f84d70ce5035e2ad86870d1614fc2c683cf0df216dc2f3894503ee0f943c8840301ae0ac41dd866d12b62d940078bb90d7a2e221ddcc1516c2003c5d986bd17090ac659b866d167904c62ad868b0d0e0ac429f83bb0b1a0f3c09886f90b6e24fc63c46f98ab61abe29f853c82631a1c34285b9026218fa158c55b0d121a1c3428c81056231f42dd86070d5e18f4302825b053e1264629845d21da301a06cc9450d161a1c342863d01b214e437c487f90fe1d424a2c5e1179a25bc2ad8955038a07244b3813118c625bc2f389451821267e02e869c928b317c4b7855b0f22255429e81c50b120e8c0e489670262179c296852708b6004424c81c50396311c22489830e0a05cc11f895d0d121a1c4a24983a1ea0c44224834512f722e421b496f92aa15744b781c892d3149c28f896892df1a1c34285270a3e0ca419082af12d312dc31e49678aba07a40e249658a8614f24b1c4910e89255e4ab8c5e92bb16942ce80ac92b716e42db8c1b0cda305a45ac8b501c6267a4accc470892318a4aacc5f12aa065c4abc55117c925564aa83290a76072419082ae92ab0c84197915e92a7015c3ea494594ae29642e08a48927f1534641492d98d619b4633491f868e1d543a8872d21e608f4368843a923b0f941c949158c4643e2489c1ab0325243e2ad83cf0741179e2a085e6921b0ccc19781bb11e302e402788ef81920202476c55b074123a6147861a82a30bfc0a848e58146027c471c229018d20fe0fb883e91c30dbc1b548df97062dfc19b48dd8cae2366248912a91af096c0ca48419082060a46ac01b11451f2614c87c891a7053c05148d1859e089419b48cf965a2cac19b48cd97522e9419b48bf88921722449c8bf0e9e1db41ca83e511260db2118c2310b69232626e83e0918f109c1b448c5852206e2460c499087522fe1a0836f06d6224e22e8892917b10e445cc36f08ba0daa459c423081922be1d38356832327040c848ab8016005434a48a7802a228e34a888f0eda1f82450c23d113b1ca434c489b8c8e18f416686689133099411e489786fe0daa43ac875068d1f863f08394910b15544424895a1a60d0a449c4390f0e1e0c3b690d3072a1f841a0489186de0da2447c875068522361cc888ba22e10ea444c01304cd207e254881e910f099443b464386f60da2320c6430a761902442c55311091f9e00487e6910b15347cd48838a9a3ef243fd0f3087921f637d831690f7126421e4879a1e61e8a43bc249047121d6869800490e708fc0c1486f835602e4028486d84b621a60cc819490cf06ac0be486380261a72430c69d0e5608e242fc6a10ee60e5242ec42f0189216e12a818290b318c429e4847834e064a1ebc3d706ad20b61d7882c908308fc11d483f84b6065a41cc7a3105f0e64414c45d104b0f941b6482389520da41b583e508ba207e1cc91170f451fbe1a583688fdb0f943b683988fcf005434e47e386de0d0a3f0c36f0fb30f941b447d58026029c00386950d6a01d23e9c2490f9708e43e1d0e502e5) (ReplayFast.packedGroup 6 0x7124aac1c7038a05fc0c18943058e25524a2c2c71289255e2b186fd038a25561798945844e0c824a1c183052205fa49fc1e10d1e0a440c1462b8c9618aa218c4310b6524360d5890c925b1374194490d82fe0b3c0c045038a0619d247bc375068523b628186768df71bec35542c983920b240e248e9840208d40c948dd826a03cc04c8f6f0da90cde243833691b70fcc1cc45f787be1642147c28f11d218742fb86ae91a3079c41dc2ab038d20d63b68292906307a404147cd878a0df419447b58ac61e460e486fb83260714178828b0df51d860e486fb03891aee1f983990d760262387c1f701311bf62b181c68df708b416483208df305940b181ab00991b460b2815f0d53082404e468b8ca2116a344d0fb08751a1e5ec855118091a1686989588cdb05940af816311b61ffc047885285a7163c2c882d309c6198a300c427045616ca2f8c0110d51170e147861c8a27142c28885130c460b8c46e45bf8532187216dc2db03a508be2b181c9038a0b2411781f48b5f0f1c476453585ae162c332452d892e1872293c0ff070a013a28fc1c505e6071a23bc085010208bc062444f8036440c47d8099105203ca1ddc26f032900ae01588d0866f00ac2f841538056054a197c02b22c50b9601582e4863700ac18d4329805614d2190c02b066d0b462d985af045607760ee81c480f300ac0e28193032e07741458336805700ac03c847684c71bec39d402b8056255a0a0c29f0391049624c867280570cbc29d8329064200ac0a0403d815a2762015c2d100560cbc2db803d0ec231aa01ec03d188e08240928c6b0d0e149c28f832906420abc25c82630b322d845c283bb1765098e345868704c50eee09a84ab13b105ae082893c805700ac624832906420abc0158c0318da14b42df843b0f1a1cb4635807900561a1c293851f175e12e41dd82a9089e2a74336816b18e116fe0158c03065e31ac34385270a3e2ebc25c83bb0552113c54e866d0b7e31c42db8c6e8a5b31ac01587b4877731ac0158baf05520eea197c32f00f244421ddc02b175e31ac34285270a3e312425c870e86ef438c0b7434d8e5a08ea10fc011043e0d12197c34d06ee1e44197832121fe14b45b6836d0b8609dc1dd45c38d121a144fb452d80f214b428f83d987b244522cfc4490f5d162627b82ef0e91159e48180e1107514c647b80e310610dde03c8377069a12d62dd9114869b0d346354377865e0c8413b87910a3e14b4238836d07761e4428f852d08e20db41f28c3721fe2e545f08bf100c20dda1ddc3bb032d11fe4a189c502062a42236c8f312f2042c4b9444b8172013a1bbc463103d0d366238c5f186e129c293861f0a3e12d4342832906422eb41578c0105521bf20ebc39907ca075c1b6433392be280c0718864833f098411c40ad953a040c4a840798a6214b40568079033e15241c681ab12ad067e03c832f015a0ccc0dd879106fe067c29c85370d0e1a141948321038e1be431e82ae833f02b403c802b0a960cbc19981bb00920d34225846c80f3067c61b819f015a00ac298852706660cbc03c85450a8e0f740d98377015a067c298851f08fe18043c8447f80560ca4199890d03e901e6056819f005614c4293847f0a9244e40bc8c5f18b6318c60883af00f2166434586890d0e2aec55c85c114d111fe056832f0a721a24342832905a2181c8638259179a317c345868512ba318c6008249149a16645254377833e14dc3c8836907760712142c4a9087502b662f80ad007a1664142434d833e00ac298852706960f72142c0ad069a1e441ac893f0b12067c29c802b0d161a2434386850a62149c56c8ac3145e0a142cf85e90c0a0d9c556847f186e18443e6821b06ee2aec1ee85450acd0dde20b83af06ed167e0568c5f007a14e429b86870d0a24b437c863c8acf067c015868b0d0e14c429383dd069e170a056c531033e149c015859f07ba24fc62f80ad0ace166403c40ad833e14e429b86870d0a25a4368859f127e02b4298819f0a4e00ac1ee868b0a3e12d46088c6b075e188455b47ef8eda1bce03083988b3f151449f819f0a7214dc343868518c6192c4b48c6a869b1e4449f8c5f07ca25541a689450fde1bca1a6c9550a8a317c1f287910b121a2c343803d0b3e0da41a685c38b862b1a37cc19f0df1170e34386890d162b6463185c3106a29b24acc01106852556298819f0a4e00ac1ee893f18be25544ac495b8ce21d1a4acc5a3007925564a286f38b3e1bca4a2cc5f0b4602b248fc729047116260158c5b0b121b460cf8c368b13152462f8c11075e14c40cf8527227201e42a48c110a8e1a2c296845b12b21664559419f98be25142c481cb0c3e14dc1948321033d16264a2893f0a721a24343868505a2181c12d858912de311c4aa85450a8e30445e68c010022247c4ad87ca81b712ac06d4589988e0b444ba8945127e1a2c34385890da218842cc8a41154206f44ae8a5a8b1314e434286890c0a117421e87870f3a16242b94975928a14e4342868905a2181422e893f0a6e0e9c1d18499087a1e1c3ce85890b3215ba2c4c6890d0a14e4303825b0c0a1174311858892df02b42b3803c92b708fc21f814492ab1d8401e49458d0a1a1c29c8537128a18f4635494585a231ac34486850a72181c302845d093214dc343852d0a3e18fc14f846f0a3e0c840a7825b0666)) (q (ReplayFast.packedGroup 6 0x41e32381031552057c15b86cf0a5e05543e287eb12a2264408389d70b7e16f42e888550ad3195c4ec41078c8e040c0af895113221ef40b2881302aa2aa415b88430dbe0c5c5558a8713aa143c3e287930fd6041c19385290ad219a42de85db139a13342e0495182aa191c0818aa9056e210c36f87bd12a203ea2e0c0fb02561144014802d111d15a632382b702061b3c0af816110aa27640fd86570b8215a42de89910e8611b2555c03901f52aa60af8683154f2a1c4ea495182be191c0818533066225443418a8f8b6a27524a8c64702be040c3de8165102600e44df8027047e0adc297815502c214cc18b850f025611fc4a89133139925460b08163087e0372323c161064e14a40b18a8f12a219a43238a1d8ba2173c06e494f806e087450e80fa8c8f14a41938161151e254433286690b72057c48282e10f7a14cc198894f0b6a25343238633154e0acc49285d90a792a9e0b08165100a088424182870d0216f40aa8aa58f8a1f443094aa38f5206ca323c161151e254429483270cca19a42dc85610c8d2a862f5815c951f057c0b0890505c21ef415c8a8f129e192414384831542190433f816102ca201429081550a660cc418f85b5129a08843e287d10c2217a433b4aa18d9e31a2547c6490d9e2a3c54fc64118d12a5e2ea8948951f148418f86770c92057c0b089050f7a1b3c2fa85fb125603845c58a898ac21912367c521063e187c33a86ce927705940af880b044226c2424c15f02c226cc082893a82d7057c0b0816a9067057c0b08163106604144244a85929e040c4eb48558206134c4ec47bd82be05840b18855020620f22f9c681050e120c2f946cf8a520c9c30f866502ca057c0b0853303a22a0c3108821150a1ef410c82210d9e08c454c47bd82c224dc29483270c3e199454e84d3058a057c4d784f705de19f40aa853306621ef43e287f71e4a17a45448a8d8b6a2a62544c15502c6230c0b288210a5e0cb421087490906186c54d47bd82be26bc27b82ef02c6230c0b288210cfa14bc196815504fa0a1c13f8a73153629945438a990842186c53585e90bfa2a547928a9708ea1ef2543c533066216d2542c15f02c2074429483270c3e199454186210a660cc42da8599153121f6070827d10fa051a541c15f02c2189c311803c8c43057c0b0862102d705ac4da446782ca0584193833108cd2a061e48765074627cc197835294ff28141944a7d8a9e3d9a53cc22503e929de1b4836d06de11744fc47ef8fde1e1a538c5510aae41424f4ca6313d1055e0ad815708c203ba537c209032529b62b183a094d70a542ea861c94d301743504a67878e0e8a40fc061103d298e1b5842506d9297e000813501d91abe2db86ae94bb16ec2ac864694b7283c255912094b30e8c21183a494af15642dc865d0c8923de00588f694ab004c1f990dc949b1dcc1cc4a4b8416080c1904a4987920e7a523c173148b08ec521c1cb053e071a44dc55f113529061be8354947f10ec88c862c947b16bc27d83a2947703f40264a398b7214fc88a4a358a9e2cd2513ca3500ae289a51acb0f00b22d024e9c29f047527460b28163009d239e0af816314fe274407088e691d7057c0b18a8113a603844754a3188c643b2427c15f02c6213c07289c89443118413090ec942b28845188a33142928c6518805900ae2d02518ca31161e289e02e8b12942b28c40b2815f144e017402c8a15161d289e518816502be2c4c5d0805716821aa45134a158d522852519c16502be100c04f4a3194622eac02e8b56946328945104a2f8aae153c5f44a2d82ca05840404a2b984e15445ed4a1994322bca514cc1f06ea066c38b4a2582ca057c0b08a24944f155c5c94a2581020e6c04f4a21944228945a7805d17452896510806100be2d02511c55116bd28863688a2100c22e4c2a88bb094432f742a88c3a943f09845ed4a15942a2c7250ec6df108520c60b283cf1061286e1628656943315445834a17839605ca4fecb1d0aa22cd240dc16502c627f44548037103528562ab8b2693c30f3c2c9863907450a4621489e085130a441448194942307c40c14a0f895610f23ffc81101c21ffa41ac01f07de20d434a448780a601342438433065116ae11084210b551b26143848301f21b2405a4a0d8516089c0c781b894170a1c3074a09867e10e2503c4ab08752816246848506d5280628c8525081907be1d183fb080211dc26d84b883d707ac0f7832093f310e44fbd0fb068927d6106809d05f6065a4f9c403074127061b389c106a6137439848c78862231c2d949f186d20db4243838c845708ac300843106d127be2af914493db118421c49eb85760a361468194871307840e342bb809a0e2415d49e9871a0daa4f3c1c70392077c0ec89e5840e0c824a2c1e11289109e2138601038a07640f185b493c7078c2a18590928b07140e3851f12892786114809b01850c060f081e307c50bde2b1830105ee0722247c493091e1cc24efc56305f20bc40e449c7860223b24abc6410c8e16e433449438a92158c4a1818302fe071c16389569387158c4dcc9b9074127060a984ff0e62121419449b98a921edc1d18353091a13ec26a8425065126de2b18979874219cc4bac36906da0cde27c8336928b0784347893f128a060a4b9c2c7064125be253888c911712a444586f292d3258c32b495d83ee) (ReplayFast.packedGroup 6 0x1b340568a570b7a15940af816102c611cc0e88a1d02be058447c82ef09de14bc196816b0c42131434f86528d9b02b452b85bd17561594297832d02be0584085811108e6074431384ed05c6199448582b90caa1a7e3ef8b250cd305742f4861a8ccb058c0b08a1c849b057c0b08bab015a295c23981d1120a0b843de85bd02aa0a8c54182a90ba2249413f912b13160932319c15f02c2253408189d48c1f14cc19885b28bb32eac2ec8a9a807b2eac0af8161007917660af81611509175e5d5815f02c229cc4ca8105124d1706124869f087116162ac858510b116ae32286410b7623b2289c01b21b912762ad83cf074511ce290831f0ce9104e0e581c6850719d4083c1070c4a188c4ed4107904626ba056cbab0d9e0c9c29480ad0cd22a7c29483270cd2176a056c28302c202b4083811102ca057c0858801150e241c21082210d06058c41586cf02aa16f4209890b098a0ae432b87e90eee11f423c84831202240c48485d5058623d40e8827f0a25104e19385290cca16e44a88529064e1994209856112ad104e0b08529064e19940b186330b960372141c0ad020e04440b0815f0216058c29083270a520c7c27584ed094a128c48181d10cee19d42ff8c2f0abe14f432286690bae176406e410782ca057c2998331020e202c2e08533066216d4056883305062124241815502be058408388f9098e127420981d109da1ddc3dc8165101626c42cc85aa882702b441982831092057c0b0810711f2131c2908155063e104c33b85e90be50c0e18180fa882702b4141884902be058408388f9098e20cc27584a5094626b4241815f0a420c9c294831f0cee19d42f485ff185e157c322853d0cd216f42eb8a0b08e626aa141c49d02be041c05681610c1e104c14184eb09da26b416181d0893b057c083853306621a0c24e441382be041c0b088f9015a20cc297832d08fa11e424089ab135a269416181d1150e24ec209861b0c3a29ac2fe85cf131226540b582bf04fe0ba43a5441382be0594405816111f214cc294806300d6104c4d3460f82be0594405853306621706210849c850702b40af8161020e23e426381550eee1d1428b87e90e1635dc1818282893b16d44d84283815a057c0b0810711f2042426388330d9e14bc19682830b7a1872141c15f02ca202c0b088f9064e14a450d89b50cd2173c2e889ab131209fc15e8aab0b81041e0568161064e14a40b182830cd2041c50e8848820f05840568105150e24e4277815f020e074433e8165100610842948327050619a42de866512ae157c4198287090605546198613093a256a141c1070d9e2a7a083c161015a04142998331020e16d449c4107815a04142908161063e19dc33a85e90b760a0c424860f098a24f431981068c1f02b44198483050e05940b081051006108434184ef02aa0c9c29487770f9e183c2de866915110a0e18f8161020a20cc19683270662063c49380e111bd041e0b083270a521314260893d126a172c33440ad820e14cc1988a8d02c6041c46182831536120c14386cd02c224dc0b2882102be26bc0aa83270a5208842108647015a199433485b90fee04fc15e8a6512a3176488a47f782c6230c0b2882102be26bc09d813705d60b9c3648a5314e61e4e0138037141a284a09fc13f084208843a4831702420a0436581bf026a03da09fc221027d191e1108483050e0b14323813f827e04e418b86cb01ed191e16284d30842088424182870e9204dc02242838d9a041c0b188c302c20594410815f135e1b3c29787930c8e0a0c13e827f142629cc5328a87031e2a640e8842109ee16fc0b188c302c224dc0af89af02aa16f42ea85d1152a02b4266847d12d11b36083853306621a0c5464647820e275c3c9864702c6230c0b0893702ca20840af89af0d9e14bc1968155062e44ac365849112a2284c01b86cd152a1fdc30e4951820e275c3c9864702ca20843678a8712a2108454c49d782be26bc0b082ef05ce07440c78a728f270584083893702be26bc1938529057a0b145328793015925460b188c302c224dc0af89af0a5e055418b912b0d9612442df87f7152a133423e8749027203da4a7c6cb09022aaa3fbc5bd0b9e02b426986568c8f05944108221150e2a62083c6cf02ca057c0aa81610f7a191c08182b71026041c28485110a1611f423c8483139a273c4eb81a5058607442b487f50f8a088455347f58a5e057c141827f12da26442ea85be8ad314bc196815f0fee1fac0ae85e90c3216f42e785688587148418f85f90ced06960af816105ba0b8c4ce818f03a1041e0af86470206059440982b70f7a05540b0810712da00dc10e82830fea074454389d50d0610844a782dd133a063c4eb87530506087401b815f02c20c9c198806300d211b407d81f50dc2059c16181a4929f0a0c4a747f58f7a0a0c0b2815f0206204c15b81550cfa0b8c4a7410782be191c081816510261ef4367815502c20c9c2948aa9020e0c2413e828704fe26744eb8991150e2754210818f03a217ec2f485fd139e13c40ae87f50eee21543c9c5d10cd117ee297832d0c35063e290831f0bf619da083c6470206057c0b0810705be0b741718985133a07440c785db8a420c7c2ed418f831e0cb419385290662199433486331545176e33b86750b762a22083c647020605940af88130a660cc40838221151d))) (q (q (ReplayFast.packedGroup 6 0x2b9c1598316827f05840b280b3100a04040af890502c620f4196831f0d92038409bc2771255041e0b081650166201408080b50d8a2c94140893702be24141708163107a2eac2f481070bb21b2407080e3027224ac4a5815d0c060742083c03d02c202cc49b815f120a0b840568155016e041c18b82b50566246c492857b0b0e047c2fa853c820f05840598937175602b40af86830cfa2b9c31981d10ab218c42be853c816f058c0b080b3107a09f413f892b124a063c08f403d8202058405989371756057c482810d05c20594402803d020e141c26784cb08fe252405b85db03a2190409b81bf016a1b1409f8b25091106fe0b18161107a05944028039005a00a44a0888f034b0d2460c413f816e05840598937007a0ae433f815f120a0b840b1883d015a1594297832d02aa1b1c1408491062e195414385bd0c32176209bc5db0c82057c0b08bab016e02cc4828135171504ae279892a820f00f408380b78c3e148418f815f02c22eac01e80b3016e24da083c161016624dc15c867f0202057c48282e102c620f45d580ad0aca14bc19681550cb21f7c3f487eb164a1f1413e828704fe24ac2ec8925031e074427b815d0eee17a423e8a970c3104060b080b3126e057c48282e102c620f40b28805175602b42b2852f02aa1454286841b084211fc31985830aea15fc01e814d020219643f587c504fa0a1c495828f0bb104065d5852102be058418f861f016f188c33a81d081672eac056856502be04043de8103020e04ac0598309054e06942ec8483016e00f442a81fb0fca1b7c07d8bab0202040c0af816510261ef4083812b01660b7c4c282dd037e267205bcbab02021ef40818107025602cc0af816105c6074416f898505ba26740b28813056e02b42b2813f0c6602dc23685870a420c7c09b40b7884201a40e9871b050202dc0dfc027006e28344b6413f8a420c7c2be81378cea12d433b412b82ca057c5d581010206204c05681610d0619fc31989d90afe16044e2808700d62b82083c16502be2eac0808103102602b42908161063e0864110846d0c6615dc2c081070cea19dc090c5bb0c89041e0b2815f175604040818813044218cc0568161043211b42c189c50b02215401e82b70aca041c0fd87e90a1e04aa059c15f1756040408182b70f7a05540b083270a5202cc284850b08f211f424189cf139a176416187f503a21f142b4861f1506173c33140b382be2eac08081030f7a02b42b28161016609f4143827f133a17644c8818f03a2047c01e8855150607ec3ef8b25024213c44e785fd0bf504860ae85e90bf5047e056852f064e14a419a85d114ba198a059c16502be2eac080810310260adc3de852f02aa0584299868d22560c5c3bd85970d96253c4df81210166047c3a484d1099a11fc07d83131399047e5d581010206057c4df80ad0aca14cc198811f0b5216cc319411f8a0e02240af8bab0202040c0b28813015a159429081610a660c7c1fb89cb081a103c1c7855b06ce273c27881d10cea19dc2dd86450b0a271403583bc8167055408082b7225604843e287eb0d1a0b640b2815f1756040c40980ad0aca14840b0831f023e02cc283806900d611b423f858b007a196430f8282824305940af8bab0202040c40982b7015a15940b0841b084211fc319858308da01a416d411f8d1a1d2416c8121016504060b188c3020217642418681037e047c0b2882102be26bc5d581550c1e2a641108421027e04ec09b82eb05ce1b2452987930bad0406297832d0c3a2eac4eb81bf0202047c0b2882102c6230c0af89af015a15940aa816114ae11cc0e8867d0c1e2a64110813f0f8a142c23e87eb152a196c2e78a9c837f040408f81651042058c461815f135e2eac056856502aa058418a827d050e09fc2eb85d914ca063c0e884f7037e17442ea803d152a134c23e865b0ad61fa4034806b0eee28dc23f84210b062a620dfc16311860a1c2ec827d0bae14bc2e1410182c6230c29785bd020209f414385d70b861762080c165104206fc51b8219023e058c4618bab02aa0af4288850b090604042ec850f13ae0c5a15ec165104206fc51b80690432058c4618bab0a5e057c0b085330d4e2a2c15e850d09a213343a9847f152a0c4e0139132857b05944108163118606fc51b8069043216f408f815f135e2eac29781550202085c37a850f006e1b7c50980f70b7e04dc2ec8681062d06fe2de811f02ca20840b188c302be26bc5d580ad0a5e0cb40df803d0cfe134c15e831304422a6430e85830bb22a44241841b00d60b2c0a586f502721b7c07b42bd837e00f426981651042057c4d780ad0aca148429986471532160c548841b00d61bdc16c877b01660ef4044808f05791bde0b28821015a06fc01e86471532160c548811f0dee04aa323c67f02ca20840b188c302be26bc5d5852f065a0554323861d0bb106fe08f8165104202b42c0858b15322a4403584d1037e1bdc16541bf82ca20842108221015a1594290853305b21dec2cb81bf077a16a404483f3057b0e3c2068a92823f2eac056830d061e0b0408f82bd058a28dc5328a9d0b022a643858165104210840b188c30a5e1d4c23e8483152a29ac2ec470b946e29940b2882102c6230c1968331004e00dc8a68a128d9f196c20d89628423088421082108d9b15fc310469f88421e5c36946539756) (ReplayFast.packedGroup 6 0x5940af88010836108447e857f120d00a60598681007a2eac056816502be05540b0883309060a1c0228a57006e0414263880b08e60744276811f007a057c0b08bab015a011452b8037020a11cc0e884ed02ca202c26385bd016620cc241868102aa00a420d87770f9e02ba014c03d175600dc082815f02c202b40228a5708e6074427681651016042426385bd016620cc14384830d02269c01480b702be0594405815513621084083408d81f611446bb86dc8053057c4d389a502ca202c241852f0a66009c0168029111e02d41c687c7069235dc22889aa806f02b40228a57175600f4419816502be058440188f9021e023401c802d005224bc01b84c30982127c498888f034a24d201bc03d1756057c0b088f902ca200c41980ad008a295c23981d105de13bc2de80b3050e120c3408155006e02d43e787d10eee1f1420d8421126224e42c1857f029902d624180af8bd6282a01bc16102ca200c5d5803d1066023401b891102be23e4056804514ae11cc0e882ef09de02cc24186810aca05541108219042602bc49c891912421c843bb85810e6e1fa40b58697016902360af8161175602b40228a5708e6074401e88f909de059440185bd016620cc14384830d0215940aa80f9025624e4046830f043224642c1858112621b3c0b5408d82c2055441981651006057c47c84ef025624e4177808d08360404366893082570884210808c81f32eac056804514ae00f424f849b18ad01160b0803d1756011408288330256130c2608935026e02b45d5803d025613140b58045020a05840b288030c1e24e42108221016620cc14384830aca057c0ae8089026a023c07c89330dc204fc2cb81d10b3216a209bc161026e24c20aec16502c2200c21082210d5904de0b28161100614bc2998027007244cc497412b82ca058401e8bab008a0414401860f127213bc059883309061a04056856502aa1a7a05ac161007a2eac08281651006043c0598833050e0cb41988027005a00a40dc8a0d0d3a06142eb872b01c208ec135408d811a145c0a180b4820305940b088030aca0554286841b1262160c2bf814d02d61f143f58658816f160c23682c100d2085a022c15f008a2584059803d175602b4419815f02ca202c01b82870906159418187bb0da6183c4d840458a660cc4080803d02be058447c84c702ca202c0598bab10660a1c34080ad0aca055405b81d10256011420d8421082a269c4d889a90b0615fc300846d02d62604160865905da2362022cbab007a057c0b081d1025613b447c84c7016620cc2418681015a15942978521065a05541938529063e058c3bb87e903f605ac3318a5d008a09dc238889082570c9c294861f0cc6188208fc039083e041e1818516816f00f40af816111f2131c0598bab10660a1c2418681015a02dc0af8165101614cc19881070b6626c2083c521065a0554198831f0842145c18186770cea009c2ac85bb037d02de0af8bab007a02b4290831f094a128c27589ad0cee19d461785ff0ab204ac32240b3807a2eac297832d02be02cc082810b1366187401e8bab016604140858533066202dc080c5b3127502de2de80b3175600f4085810502be26cc332816b058a131c05685650cb61f7c592816114ae11cc0e8862109da14bc19680b7061219a205bc5bd01662eac01e810b020a057c4d9866502d60b1426380ad0aca196c3f5816114ae11cc0e8867d02aa1f1405b82e90bad02de297855d051d02ce01e8bab0a5e0cb405986530c3902ce0af816110920444484403d816600f45d58161126e059440282210c1e18ca046c135027a107407c403d82be0584059890502c620f40b28805126e2eac056832d066200f40838089026a023c4a3813f011a0c3415a82b31236249408f85d9090602dc07c8027006e453448b40b7815a0584059803d126e02345d582b51236160431981010aca1b842cb85ac811b057c0b08bab015a02cc01e8107011224140b28805011e251c09f81d10cfa04dc09e8135126e0b840b1883d0a5e0cb40aa808d0316176405b873f10862c9436f815d01f217a423e86190b9e25220c5c483050e214209fc5210a660c7c33a840d025716142ac83a2811b04dc0b080b302be24140b28805020e02344918bab027a022401e893705c2058c41e80ad065a05541988027006e245c09f85d90d020a1c39f8843164a19c40c7855902560a040e8412b82c20cc418f815d0bde04aa09bc1610166057c4828bab007a24dc1708163107a05541938529026d041e01e8161016624dc5d5815f120a0b840b1883d02aa0c9c2948107026f187c15186630b7a11cc0e8867d049a176424182871549041e01e8161016624dc5d5815f120a04340b1883d02ca20140568107004e00dc0168029122e1a743828137056a0acc48d816f124a15ec0c581750d562d0a09bc16302c202cc41e803d02ca20140838037122e04fc2ec82870d0224dc0af8905004e0b84056832d02aa0cc44218671031e156409b82818c6206fe4b281ba826f02b40b080b3126e057c48282e102c620f45d5832d02aa0c7c0e88a5d09ee21f409b418f82c60584059883d122e04fc2ec828709060c9c29486630b7a184a09fc16302c214bc50e85be820f00f40808161016624dc0af890505c2059440280ad0a5e0cb40aa80b50502041c09f85d90c3202dc19a8a57124a)) (q (ReplayFast.packedGroup 6 0xc2e1ba844906160d120dfc4a900c206fa2e1c06109520b0452645c18aae3c622dfc461103d16b62a690968b57153c84945a98a9e428a2cbc3c9079e152a0fdc5370eca07ea2c5c54f206d162605783208b0f02e4868809f0b0b0bfc0a7458394fa3d0a133c02304ce27b22c0c32122c214bc237457f8fda0db22bec3110ee21f844ac457b917a0d12167c5370a1a0b3c16381c68af311247114577819e11da2bac26b06520fec1d0456b875e228a2b4c5511c51135e1d283a109f2135a29acddf0892375a296c40104d5146603f885d0109145e14a861c8a2b05840b2807e8a23008c34e450d85120962285c2cf058e1bf2284c64b0c59141e0b985730f3a1c020c4c72d031113be8758438883b033c04243d389de1072041c3d3017a020a279c3db09e304bc04244ef9c46112470944ed904a1bca273c46100461332269c12d03ca01fa268c375111d13361d183a109320f94263c43d0eae0d92262c3af0565130e70a84491c5512f670184491bf50f0e6f484491bdd09ae1e1826a89770c64192832304ee139a252c38306d5127e190826f035a0652244ca61130e038c44f447f88fe263c07088a488ff03a4072884488f338942a68e2088e708a4062446d9ba215346e6445182e2247c38144379bca153c6f641f384020c820f6c1f303da0c8220ec2db066a1074709442183960a7c37e43038d461cb4181441d9c4610746e483390a7214dc2a584370eaa1d4439690f30f3e108412490e10876172414f8625093219243228e268843108421d44378022035c1a283a706de0dac1b4845d08a2092421b44519bce17846d64437886e1e0c21c4437a1c61e6c0b881730b9206640e58649032618042c944219bce12a46d6441d9c46372400883390a96127424c89830e0a1cac6f5841b84920c0a20ac68906890e4614f878e866b0c246fe431589520e5a189c29f21c10c3e382830d8e560c0e181817086171d4487989ec8613153c71043078492004421c85c10f06438c86981730ada035a181c19911ae08e2176c64b055228fa175c64b147d0b8e3c6875508720d741a242df9b9e11246e342dd8672152a16dcdd905b3154471042cd89aa13741d142c385821e343d142c180c21a8215ec4a90de50ae615c843685770f9443d83a485731e0c86980d6856b072c4ae42a78eaa0a9a159c4a900c2437a153c8e106890a8e1c8843a8313062411c419f8492067a147c0610d390a0e44e90e085030a7c0fb81c884ff08f4317825b0cd61832092c3e5024902be0f280ae84d70f34194424d8dfa079419091610a52086625c8028842f0924108c2a9095643da0fdc90f0a95074624c81d083a725d41d241d1874e0e8a0dfc267087501e62ae8078836f19f42c441b583560aea0d3c05f1069056e0ad85f2834b06ac4f5418f8ab227820c5c549138105ae1bd87cc82bb1e440cb4157858a15aa0aac02302ad05361e38a3c827f081c0c941378f6a065a095c201108d00de24180368243156c533407d8a8a01f208fc1b7065606d2087c56111a1042e17c866e8213158c1d141078a862842082c4930b7d040614d852c81f3138c29a40b78ac6072205ac54906a502ce0ca81970352069c4f240af8ac220ea056c31d065609ca043c4bd0a3212ea022c2cd0c6e198a01ec15b04fe44aa01bc2870c2100a6290815f02c20c7c0568bab008a074401486750cee1564090402982be05845d5804503a200f40148111021602b40578037094a059440084730ab218c42c2853d11fa161c236808700da1bf459440af8c3e11ca01bc15f02c22eac02281d1016600f4014810b02c60444415848302ca200434080ad0aca14840aa831f015e0c1c0808037121619643f487770836108420a88fd120e23fc2ba85ab0ce900de05680b30d022eac01e8029021604440af816302c220ac24180af060e01140e8810101f21c741858165100215942908155063e00dc3cc8597016a23f408280b708d9041603681d2816b15940af81610afe02d4483410182be05841938529098a130c260890b11fa24042bc85850b96198a05ac16102ca057c3698800815f057c0b08bab008a0744059803d0052042c0b181111056120c34080ad0a420c7c05780b508da0ad407c84c50986242c47e85850ce903e63f5856502be05540b085170cb200dc48540b582c205940af880102aa02d428b841b084223f42c18906816b057c0b080f8815f02cc5d5803d0052042c0af816302c20444415828702ca200434080ad02aa02d423680af01f31314261890b0b1623f2057cbab02c2057c01e802902220554059868102160594400816310560a1c05a846d008a07440568521063e02bc48580b78af6161c42c8674816b0ad410c87c4815f02cc5d5803d0052042c0af816302c204444158287090605944008681015a15940aa82b90cb21f143f4822104321ddc483846d0836160c47e404581662eac01e80290216057c0b18161022220ac143848302ca200434080ad0aca055431384ed05c6011448584c5057219643f487eb0eee1f1420d8421043223f4483858308d9011601482e3007a02cc5d5810b02be058c0b0811110560a1c0b288010d0202b42b28155008a130c47e857f0b16241c23682b5042101160568bab007a00a40858111006e0b8c27686270166057c0b181611056120c34081550e422c94550403782c2) (ReplayFast.packedGroup 6 0x39da33fc44913d9032606486548cf33b1c2f98dac86bf0d7c6f54671876e016443a465980b21a8232ac54f20050d7e2f98f8485770d8c1af89f8836b152429b8d2916220aec693800b011204ac64380cb834a06d448989e7019606f443346539d6217cc6d545db876e016444744fd80ae19ba0d1cd110be6350a064c1a30192153c6c784fd001e196227ec0c90346194c2a78d8f0a6e19542ed860f0cd20164230802309fa074413c45db8bb6150c2a4902c8cdf14dc43a86a10cd70e9c3c688c1074519a674b85431ca51956064854f0caa363a332cdc90a9237da27ec54f08c213f232ac6530caa19660a9854914f919562a783b70c1e016485684490f5e0d8c43a46538a8e29f2323c1c502ee064a322c5471a9d068e0d1800d019218e2320c239053e096c0e381950396066439946398a9e363a19ece970a7e3a6a0d1c1a30c1d0946124830e8347068c2a280c90aae153c128833d0bad068e0d180c90a9e155c19ec33d1b1e0164288847b9cc617cc6d342bb9a1a17cc69341a38bae153c85681530192153c6c783cd04821eac38281a30a9e139c2f98e20834714fc02c854f0aae14dc00f82b7000a1a443af878d0eaa1acc0d18e9708c204d415d835b08f63eea0d1c1cf076e05bc2b8895911ee01d410e867903461c443dd463380b21a72318c11b0dda1caa313c0a500fd188e1d2861383ee0f9435e44818a6e120402e813507ca1a5486683a50dd2072c24c81c7053e046a308c5571f7d18060fc86bc8bff03d4076418f8a6e243c24e81e90f1e259c27d8601067e063c25c41af83c214540d780b902fb134c52540cf819e17ec10740cf83c208a41139113019e05f22fdc1e10a2a04ac12a8519019e04b40be81a9064109560d7886704aa0c822ebc249079917062a78ffa8903017429b8480899b009426645978a72185430244e78aae153c7de4481a19a0ad435e40c9819216aa1e6c7050e5617521b9c28104790cfe1e683a309b6021219ec01f133d0cd6818853f205909f6130823c83f7065c1458192819309f4064854902a503260fd835901920f2419a41fb83f6152419ac27d02a5084e1548a5a83f70cd42de85570a9e07ec2cb83e51d3214dc1d18499003e018c230843d0f0a432c88188fb06ca3bfc02e81350c2211ec04c809501e603bc7c28123083e084c12e84810ea50cd613e83350a8e15248184335867a10fc00f8557066a3a6c23089ed0f0a07ec7df8f0107ca017409a847a867b0cd474d801f04fa118429b90310b2e175a19ac27d05ff15140a942b7803e29a2128c54f215906be0d7825102f909f6310827d08c20cd429b854f056e112421c878521960cf4005833f074a33fc17f8e20867f153c2ab83e522b60dbc67f8fbd10de388219ec3350a9e0adc22484610f5e0e9c2738e2103c21eca15bc547215909f60118461066a018c29b85570b820cfc3c290cb04fa0e9c19e83a107ca0d9213ec557067e1e0c8698785219614dc30986ef0db61b0c0058003004611842fd813501e603bc13e837307ca0d6c1d2834109320ada1b9c00b0006008c8ad8099012a0dcc1b885fe8bf7002c2ab85470bf60d6c1a0861988923c022fdc0030046456c1b78ecd198206ac489805103ee029404b433f800611842a38537087a10e424c8449067e0e947df83e50bf604d47804613804611843af878d14120aea2e0c3350a6e17041d383a30932184a2e0c54f08c2151c27ec7af089242b2263ca690f190cd630c86030c3214dc27e83a107ca0e8c24c8359066a118400f85c1098d186630c86218a9e3a6230cc359066a14dc27e83a309320044309c60f0c23118400f805d04f1183e2a78efe8c07153c72a45ff84261d4a2fac26f032d17061ae835b003e170475d8e5300ba04d423d878514121a4223dd10311f617d215bc11502360adc23d42bb85760d922fdc01f06ca1d643ad8f6f0dae17d604c883f01e513f61d38359066a007c2ab854f14fa3ef400884fd06b60d7474c8eff00ba04d435e869903ee1b5c0cb825b01e513f6008888f00ba3bfa19ac5f506690bfe05c90d1013e0bfc27e814e8be71b442f945f58aae153c7de8c5d0be714dc2f8c2090df61e222f7c6a30e5a17522f5c193032e0a2c0dd44cd80463982064c5ab099a151406481538a9e40ba064c4cd066a139c29b83a107fa0e8c27d8a250a7202e404080cf019204bc06882e5089612e40a98493028a18e431a86ab0c0a154c2c5c5571f81133619a858b09ce153c67f85eb0032153c29b84cd1d3117ae2a7853707420ff41d18a2506de40bc29b83a1074613ec1a882cd08a60ca22edcf3d0a823d92273c5370a9e33fc1ba84e71d310c1e2248306882b112420a45d9809e01341b781990e2d043608680f2899b118426645d786a20dbc26645d58a6e291a05ec0bd11de17522c5c537066a02e42cb83a307421ecc040858b144a13ec1fe81cb019204bc194844b009a149c1b78199208e3d0c82985d7202d162e05c853707460e843d98081144a0ff40e580c9025e0b94225804d0a4e0dbc2498153033216ac29b83a3093229f42ec85db21b2162a2edc70521ea10f42308e9a8bb314e42eb8fdb04921ccc382870321ea1ca42a9843d0472118412d86091d01175e22485f0870b114c1c245d5817a109402745d19e8e154478945cf87a637d21c2c38506a1172601184610585))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6640b787170e0a1c0435b90f50f3a01dc03a843d0ae215cc162841f094608843a440478a6e05741008207136e14e402383a3094214b2252c5370be62d5c0ae8201040e26dc20083fb0a72072c0e78d1d067e0ca4250c4690c2a165c304850304de1622240c0251f2e17cc6fe4447802214dc00d805d0c4604d4240866f0d221a5408e823f087e23ec37480dd01ea03bc0768435046e046a126c02520a2111c7de824d1c42317422bc403136d111e01290510be63884008853700360174311813509021a44337811d047e23ec21f80dd01ea058c07780ed136e057421a823707ca07dc48a424d84c20084008853700ba188c09a84810cde1a4408e823f087e23ec2ff80dc808f14dc1cd83a107f610041df81d302ba081c100824d008d0efe29b83be849b14dc1d0840107f6126422e8469087a0ca4172878d08ae12c419f84770bde06f411f824d01fa0372221c60905fb0bf428141db8e16076c779439b873625d21f4c46906d507ce0e7895283b7159419c854b0a6e00947748bab1dfe004419c85510a9a3b3478181d31b66006c0f983a7076e0e8c1d08d3b07f610040ed815d040e011c1dfc2cd14fd011e1b58537074210041fd83a30a720efc2ba89e905ca12c40408675008e18142e980dc877f0dac1c1857707d1076e20083fb093214dc22e8469087a15d417290f508ae136419f830f03b607940ae823f040e03740a2829b064107ce29b80251dd22eac0e98db3002207cc24c83bf1a76015c20bc88f117209e21dfc499004a3ba40088339077e0db41b58a6308020e6c1b783430ea20c44879830f087608fc21f83e913d20b94040804701b90fa629186150b2e12e431a8144877f126429b80251dd22eac008845d08d611a421e87af0aea43d421f84d9067e0c3c0ed81e502ba08fc10381450c2e0c820f9c537004a3ba45d581d31b6600442b28339074629640f98d3b07c6073c02b845709c64334002888f047e438c1b781450f7e0dac2fe886883e700947748537074a10041d18bab0a7209ac23486150b2e182417e826f0cea057405781f2872b11a425241d393e6100c0e9437980c212a486b431580c20c521b1d0051fde0ebc3658eda866b0ebc36542ff80c20fbc15b8a4c85eb02e4868809d0392086e28282f5029d00960128654819311842cf4025804a15240648a7c804b00940a940fb8d3a175a064c0c901f63a52064c60f04360324254800305fe03ec19a85571cc50cd607d81850c8211ec3b883ef0731086e30782ff049217bc2eb878d019201843d183630d39032607d80c91d1503ee07d821b004a409c18dc541212103ee273833508c203ec10d80250c8243d42a789ed0636111c22183790be636da1bcc7710eba008c02f83ef0fce14441b28395001a105c1df83790ec61de219ac21b004a0cd41d5c5450a8242a207dc21b004a032407d90690a82407a07dc0c9004a086c07d85571f4a15047c740fb89421184064802504360eac01186410d821b6487a815513da10f4223844309461b7402e81350fce03cc077825b04ba03ec0cb86df03ee02641f483f50e891b762f981850dea15046f944a18192086c1ad43ab9dbe150477a431b88c21e8a10dc55704363ebc10d8efb05fe1b742b281670be6190436087711c260184011853707de04d41ca809501320e9c05281f7038a07241648197032608b40fa828b0636020210dc2ff0dba118410d87a321ea1904273421b8aae3b3423086dd05fe00942f9864121ea153c4f6843d087e111c22184a11c421b640aa87710eba017c1f785110fce456c1ca836f074e0eac1a8837904362e743cc4745987a1d1a320c2490a6e1c14395864121c116c647485b085ff00942a782ff21591cfe39f85430a8e41fa39fcf510a7e3d5237dc6fb0a8614fc7b447379ca6151c74d47219e9e1c6e2a390768e173aec2a38f0085773eec29f8fbe804b0aec01280110a8629f215dc2bb0a9e429a37dc4cd1ec91b2687a830e899b151c854428fa0e6150c7a74025857600940649067099a180c84885431eb63bec14785d68c07424429f9094804b0aec30186c908921bec72181bf003e009423d46fb8892008c0df860e8d931a243648061095209e4230833c8deb3e942f98e0a8d8f3bd429f8ef68c07180c064835b08923a2c4f690f50bae3d3a301c0c90a8641ca1add0730a7e41da15dc60f0dba0ebc15d85470b56018425486cb072e3a6c3b7846110f10aee15d80110dba0ebc307860306b61b1c365c0610952446c142435b80c20ebc1ad86c509520e5c3b7836110f1180e1d783ef0526153c3b790f306b63d7c142c44905090d6e362881f08c2180a15dc6dd075e183c1ad81670d9616ac22482bb05651b2e36286c905650d6e30786dd075e1bdc37a86cb00c20ebc1ad82b30d8f155c36346f7803e29a41f7877305251bd603083af0d920d6c15986c48ddb00440078d4a8dc317cc7d046dd81921b4e2a790748d9f159419c86cd8b7a152a365c4cd08920aea364c01f004a008c23d435b80221a843aa8773075e0e541ad89588c4704d434c807b0dd60a7c08a81c90932188a266c02309991b1e78b85f31b8d1b1684a85471eb51ab6800853f2009133600f8da50be61332353c505029d1a7e0e790cc8d2f35d42a28d90819303242d5468da12a151481346899e0214fc77e46839b6217cc76546818892) (ReplayFast.packedGroup 6 0x3f403b85d30e7e112422380cb1d6d174e2e980fd088e01dc1bb80cb0d461cb476c85d504921b1a2e9c0fd050301dc224835a81fb111c2e98645031e03f400d828106ee1a8402b8d2e8c8b01dc7b240fd80ee1124335853f17a626dc7998ec107ca03f435e86451e3d19ae75e8bcf136e3cbc1f280fd0d7a191478d45d38036111c03b85d3050219bc0c78537053a0ddc33586a100ae35ba337c28100ee3bf2335c5d70d1119160fb81368ba7112403b86450d11111e03b80250d0a111c81f8679004a174c012866b0a7e063c3568eb51a92370c02c85f30cde008478946ad804a14dc14e85d720a519ae03b866a8cf3112403b80250cd614fc829466b804a413a223c0770d0a009481f80250a6e19ac03b80250cf218f429f8fe9088e3d22342c0250022003c7a08f45031e352233cc077004a3d147f284470c7919ae22482811d6a3b5c14e85d68c8b01dc37d84470d5918f6775853f1ddd189e1e98d0e893f081c24f45f9802a326a1b1c62720050a0629b801b00ba04d434c88750dd60e9c1d183a109320f9408d82810d79032e129837680ef032c03b85470bf20d8a313c5511f0917e62fc863500ee37ac29b80cb0bf218d40678077003618f476d8627001e35ba31ec0cb0a8e01dc2249004868325ec1a046358a6e074a313c05d0a6e094c33588748c2f04743134615875e12022ffc40d017b108c05e44e389c612cc25885748bf726dc1afc61302b90ac615881c4819701dc2fd83af01963cb400883f70bfe0acc010835e8bff19e42a88edc8bf701dc2fd85f88bfb006c3ea45fb8a6e3b6c7f78f2d17fe26dc201801120060f946f586bd03ee07e40ae8f848bf301dc06545d39bca17cc7f382558aa23dfa065c0251fc501de03b83af01960952296c11b01d208f20d7c6eb0235032e2a380250a6e14b4065859f0d961204711800f0016364468081af05e9167e6d985f30b2f3b342c4c5511dfd032e2a385370112017c1fb8893001e002c2248d9101963c040f08fbf062a04d40e282610ed615de0fb844e8a5b414c3658ee889030c542f0876906de225212ac077075e09542968577002212042bdc5511ecd15de24080210aa20acc77f44819d9a120478c452d804a14b40088f428a5b095403b83af004a3e5c01082b31dd1095612a85f30672159403b83af0d9a14dc296805f00360fdc008870b09520c5409a876b0ede440c37590f302361e8c14f845d03920db40fb83e5013114b66e48db309030c542f0876906de1a121fbc05f11a9095603b8185075e00948288f4309020fcc008805f0036217a03bc3f704aa01dc007800b0a0614462f98537019501de03b82550a073e8c27ec55120e901de12a80770892140c1bb85f309f9140e012903e89fb3bcc1298e0889c70e9429683a2894b0054652430f94e23e5a12ac3f70a6e129425f8255061e003c0678d610aa2363a187c2550a6e0fdc25284bf00ee112406784e3061e12fc16d42558a6e0fdc25284bf04aa139e007800b01970fac0958b2f0196323a12ac3f70a6e129425f83eb09ce138a0d2c255034a06f44f344e780ee112418783f7025614dc5ab8d1d076e01641a387af0cde1d5400a80eb0e5a329411e81a5053e279a271c077089236cc69d801b09f912962528a71004a3e5a252c3f7004a14dc2f98457094a003c1f58d78894b01dc2248025061e37f222bc0251dd10fde367807780ee0fdc38d41d39466074a1fbc5470a6e0fdc22b84bf094a003c2718551019e359a271cd9b019f078428f80cf038912fe2018a33136d129625285511f7d12967e68e3101fa3c2a251c5290a6605840b2911307c5115e1fb854702ce17cc22b800f18c2364409b84a1840e17ea22bc5f31c461c2c630841f936e184c09b441798e638c44db813707ca07dc35e8f0a87ef00942a3905287d7078428f85fa86ef1e343aa857a844308847b34373804a3d0a187c01b00ba19ba162c54d1d850a7618890f503b7035c0e8843a80ef01dc0ed4253803629a20a5cdcd17a2115a089cddd17d2115a029c1ad00a501de01280770e4240fc83a85511f4630cc61a80110a6e17cc0ae8e0903ee006c02e81350d7a1a74348869507ca0fdc1f5830f089e1ba41b48a77048a08dc089836f088211142ed814a81fb0984010853700ba04d434e86910e560dcc22740778aca01dc07e82dc849b002c35e40fd9ece00947a18bcb136e0f942018dc901fa08862a88f1881fb2f2c29b815d03ee081c10086bd001e002c3228cc90a9a3dac110829f038e0794190825301fa185c13781ad0539088609a801b00ba026435f87290dd608f411d89150226097424d874c843b00948284077849a1544223848100ee2f8c22b82da80ef09342a884470902159419c854b0be6111c2a8801106722d5c23c80471a3a01642f98d1d076e2d5c4db853702ba0a44252840107f6004403b8499082e0054652805106d60dbc1c1895906521d3c258879d0fae389c2b882a90b3218ba028c45d06ce10f4028878303320dda03bc5f31a3a0edc5ab89b707f610041df8b5916aa00442b283390a6e0e8c1f184bf0a46138c03b836b13d20dbc01389590e2e1d3c3aa81990d6a1cb42f7819500ea0904122825b043a1c34152823c80ef0edc5ac8b55002214e429b845d0f5e110403b87cb047e05142fc863d01b6389a03bc3b70022096c12f825d032a)) (q (ReplayFast.packedGroup 6 0x71c0e2829f03ee046c35e849907ca0da41d2836f1afe176c8344407811601dc29b8bc91e9a26dc0ae83e503ee1af475c41ed80ee022c36240ff874e17f2045c0ff00ee022c1af40ff811601dc07f8f8280ff02e44fa866f080e07b4102807f025a0c8207fc0ff00ee022c5fe80251fc2004429b85f302ba37a40fb86bd1ff60f941f989b71fd9063e0c7854a81ff022c76d40fb8d461cb420d408b81fe16f4008816700ee0ce4318808b0bf6173c01080fb00b201842a886268b9f004407f808b0bf618c42de816700ee0ce43018077002203fc04585fb0c62175c2de859f1f5e059c19c85f30b9e381c1d8857c8b3f18d4709408b802203fc2eb86d9049216f40b385370c7a06140108261033e03ec3e987230396438c0e381c502e20bcc0cc819b0aa2167c044820f19fe0c941958229015a0964026881901ea022c076463d81fe01dc3418011003603ec02f80771de2004400d80fb00ae16f40b380770672152c0c78d388c6301dc01290468c4f173c31a906a8c07016403085cf0c6a1b822e7c5cf1a3517ee00d805d01f5101e05c90d1013a101c0a745d3875e15f22e8c15f226e081c0ae4373839601a40e281f7012509f60ca819304b615da07fc0ff00ee0dcc7fe827d1f060d7e2a88ffa84fb01dc29f8ff9004a3f841af8fed04fa17cc6f4435f80ee2ff40128fe1002214dc31a897906be37a224fc6bd03ee05721b9c0ff06e60984010801100ee00943019047093e419c276c0610ad5127e0128077208e008400886351c26017409a8691089e07e48494447880e0ffc19443db88d6101c1b643d3840214e424f83950556198419484b115110dce07f8077004a180c823837320ce09f470985f31f5d0dce0128077208e18d4709802500ee411c00885371f5e31142fd42bb80ee0a062a8909284fb00441d783f6834701dc7d740ff80ee3bea065c36f0bc101de07f807703460a042a180cb0576003c1b982850f1a1cb478c8f2d07b609f21b9c0770c610aee03b82810a86032c15d80611d750aee07f844900ee068c140854307a6008478c40ff81fe01de06582bb00ee1124151872b034601841b9819f1db50dce0088446857701dc00881a301960dcc01082bb050a43d4223c5d71f090dce03b84490022068c012869d051e1cac1b942bb83463b3203bc0cb00ee018422340778022068c140853f019601dc22382bb0952009401086990d2a43cc3b684ed20a5120614f878f1a850f6e14f866a87a7009414785d086e73f8c0cf8f9683470a042a180cb030a0f6c0d1806100be194a0d1c3db0502032c24085d30892150c31382850f0e1db41b9863d001e061429f85430be60f4c0d1463d89521a1453b44818ba61124240801b07b60a04065828f001e18f4254813522960a7c2a1866b8f1e353a31ec3db0c630a04313c5431d75174e1ed80fe89030f6c140854306e50f6e140853f0a86032c1ed806100be016c2f9862687b700441ed85d3090229dc1f280cb0d8e00441ed85d309020ddc351872d08363b6a240c0cb0ba60f6c2408015003600440128457050a1e0c3c690e321a61cb41a3834508360e9c1d8836f1bca337c4788d6a8903004401286a10d3a06fc1bb87050e56106c76b43db850214fc06583db0c7a18c400882810a7e150c24080ca8c7b18c42e9801100360a3a318c5d300220a0429f80cb00ee009431e86310be6380a318c01b037d0f6e030805f0be636e2097c0b9025e0f6c04045d38cf2112400882810a7e150c06585d3090317cc6dc848107620f4c69145d380220a042a1843f0a7e175422480cb00ee14dc0ae81f70d1203f485643118c6208f2151c003062243d41518346850301dc1408e1f0be613362e990a68503022403b80cb05021b3c366866b001e000c29b84cd09520a1409a878722961db414f86f307120fcc6cb44cd8a6e1332366c3390d9a19aa367c4490cd701dc14080110df50a06140866b14ee0f94065807711163bf2360c551214d0a063608547050201dc22484c30be642e42a88fc68d830ce436686c08d8f12a43f782848d5b12a435646c18cd60a0406580770d121adc0108e1f0be60aea35bc4a900c21a84356c78d0ee613b63d1845d09d91a161f286f28cd70a040658077004a37fc7758679037e00842f98f9889c7154478342818502032c02f801b0d421e343b984e3095220e2271c2810196017c00d86a106ee1124223c0770d110a3e3508376850301dc01280cb00be006c29b86950dd23bac254813502360a7c0e4905903ee03f61f986bc819703f40b38077051e01dc065800f050218d42a18537019e3632065c2810c6a150c03b8e1f0502111c1bb86350a8601dc29b801b01961a8402b84cd819e34f2223c54300ee11242664281804a150c03b904e81fb01dc07e801105020a3a1c1c201093d0d6e0018001093a243c1e7849907ca10ec3c2878722061ba404a8115014a047404042818672004400780ff0b7a152c0c78d4e81ff01dc37d405389c602bc1c180ff00a60c8207ec44700ee03f4335828f088e03f4335828106ee1a8c396835b1fde09240cf8171047221b47d1435b80ee0d6a2f7c44906ee09242f7466b8c6a372434286350cd637ac29f8537053a18d42eb8e228d0b112431a866b0a7e388a337c1ad147519ae03b86458c6a387a2eac163064e0584196825901b9174e2a88fba81fb) (ReplayFast.packedGroup 6 0x84207cc0f90a0a11ec02380d9075e0a8c2248f010ca2078469d8cc1001e016c45342a391260a8c02f805b0e5636cc76d8d3b04121e240f081c304b6175a23dc04701b20ebc254833506f211ec3b4876f21a644348798341087e17840a28d008a0b165c1d7804700c20cd41bc88930ed210fc88685e1028a3efa1f5c4ab0552046a1eec46309de226207cd0750a060f74779844907d6021c83d84ab01f10706157802881f33fbc02380d907d641ec21f82a90a9a41e483b8ced0b6e095c328800b0a7a17942a381c101f20cec54843eb808e445425a85b90a9a422a1eec0470a9a0f7483d8ef31fde281c15482110f1a08fc3968183047a077c12d8c3301650f7602384b51df2011c06c84b507ba33d400a864687bb158425a82dd07d6361a06cc6f901b107f60fe8e5503fa3afc023822503fa0f741d783790bc21da43b7836f21a643cc1a185050f45176e79085b71e3d141622e836d07ca118c2548f311eee12d47bc82a90c6203a434d43dd9ea607f67298ebb044a176c04381fd0aca0ce47a783af09520de43b7872921e61e8c22e836d14c63cb4500840d07ba14144e2813501d2374c154823c8bb7011c112861f096a44542dc85db066a15347bd45db808e153403b41fd844a07f42b0803d1e321e2412d8f6d09563d3c1d78f2d055218c22bcc78914de0824138814f0d5208cc02485ea83fb00f411280470a7a0b7478a83351e3e15342db8f20807b08942bd803d03fa15447228551097e158c0678da91a5a111400e800f0c8e176c350844906de1e34753836b0f5211745078eaa83fb1624112857b03fa00f2222c05900ba34820fec551008e00840c28563222212fc06781fd00ba04d422283630ae7008413082a4888b003c6c742a58d3a1a44395844f047a07dc14f80b683fb15546908e330c8e16dc2bc403d807a07f4150c5511c8907f601e857b044a07f41d78061066a0de42f088930ed2443421f8047028a3a6a0fec5511d1900f62c4857b044a15440fe82a1075e06ac030833506f21784449876b0ed21dbc47d8709221a1ca4222843f008e05148058261047a0aa401e414584ae19440c081cb0ae619242f281450b6e1f22150c5510042011c15084490c8e0a92176c4ab05d90a968448d850956192c0f088730f150a862a890850aa2008484486511fe2078413082a91b0a08f400780591139085650382530f1907f6112857b0aa2011c27e83af0356018419a837911261dac3b4876f088a155447d8709221a1ca430f803d222a12d42dc9010807b0084130823d04720a84152823f0302060c0cc81cb031a2f0c2b88573042a195c3ef84910e3e00f452f81fc8c8f003c338463f83c2060a26bc4d706d918c611e90ed0e5611743b8891d06d90a8e15188928c1b15840e442259d2a3d6c3188281008e3ebc30682248c7b2f2425f8137136e184c6e34631a0ce3bec1408f5b008e3a5423d82248c4f12b41cb46158a9a3eda306c015188a011c2b184bf136e04dc4a28e1307ca07dc6c58057014e0a264558f6f012d08966228faf01b233da0d5c02109d903664868913035603640ca8181044a0be414483208c0715347b545fb8a9a3c0a2f8c2890055173e2a68faa8ad700540108cd48a8f30cc0239115025641ec154856b0bb6151c6c0805d03c224fc70481830f1208241388973038515ae00d80151c1233b410489128a8f011c2ed86991b021ca40f0884085fb182430282fd06d911ee005801509d90f4e09a827c879b251419ec1e10a290b7636885f08523375c1298e60851f004c53441b59ca2006c6e341a5928a35c20c7c649047e179209ed115214501de7ac84b51ead011e0238077015700947414047808e01dc73940a9831e401a045c54d1d41011e03b8e430116011c2b58602808f01dc023808b0c060cd4334408b808e01dc04580110c06185419e408b80ee1cda023c603011615ac02380770cd1022e03b804706790146148866e808f01dc2e785fb008e0044729800f0c6a01dc29b80cf0369011e2fd85cf0c6a01dc29b8603008e151c0678e9b08920ddc29b847b1cc62dfc534812b0116004c10381a51969011e31a856500ee394c7318da705ba3a6402e80770a6e2dfc5c08b7d136e05741f281f7008e32d400986950d3a0a3c7b783cd088a110404c8097048a090409d813d015202ac3a440478a6e01dc5bf815d040e08044db84010a72011c6958291076e073c337832107a63a7c33a84ab055215340288e9d06d618341b7825b12b21c1c11e43d3936e0fec20085390a6e0f4c1558661138e18fa023c07716fe0ce4023854d1d39180e03b8e9480a70574103820100a517ee03b85ef8aa23a622ebc29f0479173e03b8e8a8ad700442f7454b9d3a14462a68e9889cf007453444078aa23a9a15dc26110c107b62a88f0a80ef0aec03b41a384c222820c7c54d2005022e29b864680ef01dc045818f00be152c0d1418f811618c403b818f1f4218d46eb805d1d95063e04580770be6384c02e8efa8117068c2f9818f0c6201dc70985f30a6e022c273808b0a86006c03b856b2121022e04580771eb5063e318808b00ee14dc0f68407001e002c0c78f171f42357c31a80ce831f16f40458077067214447a6818f1a99101e03b8faf0c6201dc203854b8be6384a203c4070a86006c34a86e90d22022403b853707d63bec09a827d02ee))) (q (q (ReplayFast.packedGroup 6 0x12fc2708e1683570624174813d082e13b4023853d007a00441d781ab00c23ecc2e9854d0e561eac3ed8fb703fa16ec7dc44ed807a004416e84ed20ce149429ac05d0a69149616e8e12883f313420f8e1689db384c1fbc3af007a00441fb413d8ac6062483384170ac20ba40c4803d0022011c1d781ab00c213b42e9801b0e561eac3ed813d03fa426209ec53b027a3ecc70b82a90f2a1e2220bc1891df50c1e138832085db100c1b642e983123a520fec061095a0aa41cb823b047a18b4317876f04820ba42cc86eb0ae204640e781cd0e7906260c4855505da00f400881fd0a4a062413284630a9a0cd406d8307008e105c2a3447b80ba006c09a847b0d31105e29e84bf082e16e471a805d0036174609a82a4882f12fc20b8fcc8a8f14f484285b92111149628881888947153473341fd831207b62a68efe83130bb401e8011031207b419a81fd094612fc2828e2509c3017427045058aa23aa20fec2ed03123f04176818903da0cd40fe8525007a00440e9850518f638dc4db815d0c263ab2292cfab0a0a422a0fec1ed066a011c176853d031200f400885b903fa12fc2928e6b1faa0e4c6f0452583da0bb40c4803d0022149402e8e9d0a6b006c09a86990d220014152827d0dd6438c12d8199032e05c40fb8237024b1af4092811a8a4b12fc71241fd9d223eac043908f188212ac16e815d1c2217440fb8207210e04d435e86670b46276a0f6c2ed1e06062601e8011008e14f42db81ed066a07f40c4803d00220a9c25f8e2300ba154475384e1826a15ca1a3c55121810a9e2a8908483fb07b419a80470a7a16ec01e801103fa1124124830714ee0a9c108845d1f5a0dac201836f1bc639b41a282530ea907f60f68335008e14f42db85bb007a004410f82eb09560aa40fe8a07147e0a743c187050e56434c11e834704b615b486c8199032a3efa0fec4bf0b6e00f400884e117d614d44db8fcd07ca39a435e82530fba07f2270c43f097e16dc01e801102ce17544db813707ca07dc71186bd1d350bae7e98c7f097e26dc09b8e390c263aba10fcfa91d1e423416e84ab05520d0c70741ed808e14f42db803d00220bac0f6818988920924183845d06d60dbc1a2821f03121d52175c0470a7a16dc2dd803d09c20bac292854708920924325829d0f8222fa2a3c0470a7a16dc78045259d923bdc282c449054d13867888449054e3b52251c551210d110e2a88f0c85d7129c17542ed85da162419a804709fa14ec88842ed85da0cd422185631f45110e19a853b007a004402384430ac6445483d8e8b0552281c251878c854f00f40088249060e0c0c22e82a68887158c224833520ee011c29d91150ac610fc19a803d002241ec74584ab0552110c11f85e50c9218b43ee84a38e5a094c11e85df1c11110e15484ab007a0044181823b0f1a1d543ee8723141e18b4871845d02e60dac2b687e2872712ac1b9c2a90687017400d8341826a06bc34c433589520baa176c2ed0ac63bca176c04705d6129c29d91151e090bae1d7803d00220bac1f283930ed21dbc86990f3068622e421e42eb86d20db41b7845d10fe256216fc4430c0908962248db8834b2fbc4a28d68828b35b45fc894481f3003c31940979812069201ec03d01f2025c78c40f9828a03e425f8097044a052c17582df06e60d0400d813505da0cd42a68f34866b12ac02e82a90426153408d845d17aa1b9c19a836c86e70b7c07c84bf012e0d042a6837288f71b5c079437380360514112804701f244442dc8563012e2f547bd8137136e11240fb83e50c8e1af46aa800b00a633421a0c54d1ba10b7e0a280f9097e011c8888097044a12d42db82df1b7e2f0479b8f3300ba006c09a8137136e11240fb83e5140e0264361878c85bf051411280f9008e44442db84b5097e025c16f805d003604d417684ab0552084c8a5811b08ba10fc373836d0baa0cd688183e50e1e04da176c0971ed90b7e16f8dd305da373a175c22501f2025c0a2814b008e4444175854d1cb10bae7258047096a16dc72d8e5709560aa422482ea8297158c72a8f3102962f4409b89b703ee0f9435e800f0016354466680531ef20a2625582a9122909364f78f3483fb16943174145812e3aea089c4e108ed025e11280f9007a0ce42b281fd07ca12fc2b18145012e044c12680cf1bb20a240078d60851304d400d805d0ac6094c34a86bd0c4635843d68f6f0b3a0dcc1db8570849b051404b8e62822712fc02391110ac6051404b8f870226033c02e8e671aca006c09a800f0c8e0a9422482651f9a16dc7e741fd936e128c5364097825612fc0239111067203640fe83e507f60a240fb8207012e44940ef8321160209345ab41df83be216a04bc339008e444406c81fd07f60a240fb83e5097e369c02e8cb5001612fc6d3856300261a547b78097014e033c69542898ac604dc05b81c505920c7c29482af060218ec08441fd86d227c4292851d0a6610ac4bc839f0abe12e20a2c5971c8612fc2b1804701b2033c25f8bab198236cc69d8137136e005402b80a703ee0f9414440f9807a08940fe80f91c86089401e81fd08f612a41bc876921a60ebc3b790f3068210fc8868335008e141406c80f90bc20dbc4168145197114162cb8047044a00f40fe847b075e03e4030833506f217844498769087e44340a28e6888f703e474542a3847e) (ReplayFast.packedGroup 6 0x11c29e85b70b76074401e824303a614b424e801b002a329a296c05900ba38bc68f8e2b019e130e10b8dca893b074401e86950d421ba41bb8449098642f409a83ea848700f424e803d008e08448418c3920fe0aa4255821704863d4402c89451b0513b60078011001632446658b05128912766838d0919de1124030842080f701ec2ae800b093a1336008803d008e0c4c06c84cc860f41f41838f50893b00f467e407b8a7601ec023911080f704bc2ae807a834700840d144478a06011c06c8f4e883b0aa425582428543179c18a407b83a200f4150807b20e50c1e06c85511f4901ee01e84a900c217842038021060e059c20e807b1f75107600d8e1e860f018425484070036008401e8047060e0c4c06c8fba862700f47b24307960a332c66d8ca703be04ac89283070f110a860e8803d042241ca121c01511561a6413c86e90e5214b2112c0b3224a0c1a108c4a900c20a820f8c4a9080d04be112800b0022003c0018047048614f42dd8211025e07c426b84010626107424e8599097110760238d3f1a5e154406c8d30862707bc64441f1808e14f42db8211025e18642dd81f1008e165c06c8f051d6e36ac75f83f312dd04be10880470a7a16dc2dd81d307b60c4c22481f1072a11247828d3b025e161c1f2844712de2e8a0f8ccbf197a322444981f1020e0e9c20e431387b62ed46a08cc3025e0e542238586844b07441218313008e14f42dd84d707f6100427681d30b6e00f42be8395044a0ddc2cb8f0101b203ec75d4225889208947848bb500ae0ca46a0857f83d20cfa2bec03d1dfa07bc6d9854780ae34ea0f7c3cf03dd13b6023853d0b6e074c30c83770d42006c6d94313808e14f42db803d09da151c18944ed808e14f42db85bb09da006c2be8dbb1b5e0894210457d808e14f42dd85b709da00842be844914ee0f94782896f05ba3b222bec0470a7a16dc16e8ed2862715f42bf83770e5a16746d78ba31dea015c69b85790f1e0c4c75b459d80b6017c6878db5168215e43c783131b5516660f484f28aff3bdc02f8db88afb1124112805f1ded151e16e859689db151c35084ed1e2110862108a768a8f131c3508ef709db11241bb44c7894e101e35082790ee620ba150c01504f222ac22e857e84871574108c03d1df9074674a824303a2000c00780110016011c276853d0b7616dc10882a10022003c01e84c70aa239546958e9b020e112415142a1808e14f42dd803d1cb62e2c2bc8ea484870744001800f0022002c02384ed0a7a16ec2db82a1042317a402385470afa112420382a909560844503914b04861e1c3c686e90e5a046411e82e704da1cec2878411147d15f67348e5701b232e22a3ce3d195a036471f44079cb639b406c8cba866b426c2a88fb0853b12b4030857d0c5a0e9c324859483a33a5414e804709da14f42db833503a2151c10b84068a8f074402384ed0a7a16ec2a341d1853a011c276853d0b6e16ec19a81d11d36085e224821683a339b4757844904920c0c3c68755050a10ec06b81d11d250a7602384ed0a7a16dc2dd8335054216647238e3f1c921124124829d06061cac3e0878d047622fc312843a8b3339047238e3f1c92129c22482490d9210ea2c9c4a7087a1b8c3c3876d0b460e622bcc1e312a915c62dd91308197032c21343358bde0cd22a3c5511d55131e2a88ea0882b12ac20a4335866a398a213c44913ee0a1219ac3351c863a5401e8e971d3e109c2ad81d30d5e131a10cc31f0a520c9c15782188a4b156c194815d079608041038109064213640f38594898f011c7298e9b1b4e03642248cb5140e004c2634427808e3a7c276853d0b6e12ac154803d1d2e3a2c7298e9b08921b2c51f8a77074e078c32484270b2513b601e855d1d2d139e25384e180be295224fc62d0762055c08c42d3884e078c16981828843129c1f2888c866b00f402385bb0a7a156474b42f79f0e139c6f642e9856215442aa90868563173c7d342918aaa154485042318c2a3eca0d5c6a30e5a291a0c4c5ad212505ce351872d02e6061e210823a827b15447d7407b87b615e201ec13d1fee0a4417480470a7a04f40c4807b035600f40088565030e15440e98bd91baa26dc09a83e507f6100435e90e90a9a07dc2ce85a51f1602dc16481c50b760abc11882f713b9061e14882e903a604f40c4807b035600f40088f87180a37b401089b700ba0f9400286bd21c607dc0c382b085d3062419a807b027a0ba21fbca0708923fca148c13d05220622174cff10aa23e020d5c07b027a39742a88e7480f7062409e803d05d20b7403d8e711bd20fdc0928fec80f700f40c482e9035604f419a807b093e0496008805d003604d434a8691000a09f437490e3033243640e581c5038e07dc14f8124893f0b746f544179be2303424f407b85ba00f40088de700ba006c09a86950d22001413e8f6f21c6066486c81cb039e07140e381f7053e024c03d86171ad906ae09e818905d239d40d5813d008e14f401e80110b7616dc73d8e770d0212ac3258983147e1eac3ed829f0c52071c2cc87a085d3062409e8ff7027a0a462b183351fdd06ae2a68e7883133b6c09ec417008e04f429e82e9031200f400884ed035607f42708551097e2f7c6eb8291136e1f741f2854d0d7a3edc0fb85a50b7616dc05b8fb91f6a0a7c31544e18aa23e820fed06b1f66)) (q (ReplayFast.packedGroup 6 0x1ec0458e9d0aaa398a0f3c4a31cd50746681854d19fd022e023808b01b200f409588c703a23bf483981e719f9074602383390aba0a840f181d083cf002c10841d38bf63bfa045c07b0116011c19c855d02560a840f188c703a314a429985150bed022e01e808b1d4504f609e909283831574357412f8aa242c2083c06100ba381a03fc52f044901ee03d8047067201fc4f781f10ab61abc08384d707f610040e081e7025e0a741ca822506520f2c1d184d905a21632097c1d1008e27bc2ad86af09ae10040e081e703a60e3c013800b03de0a0c0fe812f00b201742a88d12825f002c0d18f171f6a092409741e7808e021a0e0c1d10ab6074c357804713de0ce40e081e7043e0e5404182258a52116c2ea421f998e049465141e7808e27bc0e0855b09ae074c357802703de079c02c805d1a35079e0e8800b03a618f4092812f049238620e0c55b09ae1004043c2a1038214a425c4083872a26dc20083fb043d01fe03d81d1008e041c0f3800f0022002c112857100fe021c6a68bc9198e07a42ae878f12ce0e5428f84f301060abc194832507b6083a043c08703810a7666b855119f501fe04381c11a9a3d347b18bc9198e0aa4256896700fe3d7c0fb8dc707e624520e0c55d0381091e09a811a844b079c005801100f600f40238f5d19f2036419a41e7820e01ec0e8804703e215c411281e70506091c030906685070a7c1548f631f7215740e382610d5e072c3e990a4848f011c2b881d103463c5c7dc8fa10aba1abc7da824921c206ac39587230fba438c50b829c83cf011c0f88571020e01ec0e8824703ce018402e82431c0d091e14f82a920e215740e490a305ba07dc07e8e1c83cf01ec08381f1044a07442ae86af05ba091c0f38f4d1c0e41b400d828283cf157416e86af008e15c403d81d1054e079c00d869d0e560a8a0f3c55d05ba1abc02385711c3a2d4470c815d21c203ec1c1872b0fba079c14e42a79ec606d46e384ad0681091e0f8855d05ba1abc03d8107044a011c2b881d1048e1a7439582a71e9a438483642a78d3a1cac15382a3a1c2429462882a2854f3d7c7b18cc71b8e12b452a42a3895a00f434e869511461f6c374849e844b011c2b8808703a2089415182a70346018461782a0854f0a7c01482a085472f7c150c55d0af108960238571010e074406c8247054208940308c2f02e50a8614f802902e5091e00d80151946090e2ae82dc844b011c34e872b047608fc0f1818283e301ec01e909082e704ac0ef8224825f00543f390cd0e562912083cefb00f70744097804700f614f42dd85b70486041c0e984d707f610040b98003001e004400581f10892091c150813506b60b4c8ab8d568543074c02382ca848f07bc15182a9192d07c6023853d0b6e17a4189839503e2036415082a683e32f4c6a9857f065105ce083804700f614f42dd812f09ae10041fd83e503a2074c121824703e211241bb825302e60b2e16d839501b22d0c10f41f1872a074c023853d0b6e16ec2f481f10596016402e8d2316c607a419f857485970b2c00d81350a6a1a542b98fd30dd20faa165c395008e38e45b182a90346377c10fc1370a4a0c8c1c141f183a6011c29e821f00ba006c0f84247808e14f42dd84d707ca07440e9824303de091c224837704a60b2c0b9c24902e50b2e02382cb002a1a8402c8a270af23442165caed0af2326a123c1d3008e14f42db85e9048e0b2c02c805d1a450b2e023853d0b6e16ec16582eb03460aa41a342eb85d6107466e42cb83a6011c29e85b70b76061409282eb083a32aa123c1d3008e14f41898015043e01740f8c1350d7a0a942b981f704b6065c1534107825e01ec12180470a7a16ec0e88087020e0e540f88003001e004412384490596109c0e08f590dda2f1c25581e92296020c279813506520f6c6e241c18af20c7c0e042cb808e17843658381074e0b442c881e903c6353a0e0c57903be0702123c011008e14f42db85e9048e0a9c7b482a1808e15e42a88c72848f14f42db80d91ed1087e6e78b630af107c6023853d0b7607c422480cb06ee127422341f1808e14f42db85bb043e011c29e85b700c217840f8836f0702008400d824705420e9c1d882d10b2207a46b382dd1a45091e29e85b70bd2091c16e82a78bb62fac2bc42479b9e03646ef4107808e14f42db85bb06b2041c001800f0022002c18982a709520a143c3876d0de60f941b6845d048e0a7c154878f192d091e25482850f0e1db4379878d0e5a1ba436583a9075a112411d914b0232091c09a813905961bc43c083f90b263412153cc8d198a2bec4a24107808e14f42db85bb054e11241bb82530196127408386a1002a15ac16e8ca0893b1cb410b819f01f63eb2083c05906ee094c39680470a7a16ec213823d04b6098408382dd032e34642508dc4884f0a7c154878f1b110a9e1538cf300c207c4010801b19ba0b7465542a78422087e153821e8627333c5848578854707bc6428c95192e04d4224914e820f3c547d68d5d0546041a183c72d06ed090e12184cd008e14f42dd85b70486074401e830703a614b424e857d0036036471784c31c550c1e01e830709da018401e85e103e20dbc010801b084e38ac16e8fc6860f00f4023830700c217840f8836f0042109c18980d91f8d15f6010801b1bb513b6841821720fd090e01e804709da) (ReplayFast.packedGroup 6 0x3efa043c045010e039c7938fe7008a15347f58bf7008e05cc12a40e7810e0aa402284ab03ce039c82a8045008e30840b98f4281cf01141874087808a3f8c04381250a76158c07381a3008a3a0c15480110956011402381af087e063c8278dfd207e006c262418f8f1229bc12d8199047a1c8c39390e30fae05c40c7862c835f0aa4503878d0e5a094c11e825b0f1237f20d1c04503463a142a88e5e83470aa400880451f2e068c030903e81cf085c1548011008a12ac82d905d1d0e410c03083af06f2164c159876f01ce06ba092c04509560aa40f38011008e049418784f5020e06d20f3c54d02963a120dace8906863812092c217002212ac022905d1d0e15447ce8107024a0854701410784120b24083414b84ca28c2092c4bd1fd20dcc74341078d561e2417882ae810f15742b28045008e3f8c0439051042e153482986af20a903f6132846308f5032e2a8855520bd021e610904f05423d0a041c4a900f7153c8444045808a01440544045810600440078047096a014403d855d0a7a1abc0438d4503d21e3c28f84f3008a0abc2c78325118d021e2ae80470542087c4188b1e8107041c02380c50aba1abc25a80510672032c04180fd024a021c03f814b097e26dc1f281b503ce281c3c6825305ee15446ea41e788920f0c7c48601201506d67c6900f0c0237c20a5c0470aba1abc25a8ff51fe606d422484150f1a29dc1b782530d420dac6f3805908d211ac1ff8d6d0b320ca207ec047096a39ec72e86811cde281c25f878d0aa20bda041c0470aba1abc25a805106720b740a580fd010e01fc0f3878d04a61a846f38059136e020c0f78d1483cf05740fb82dd00a206d44db83e5082e1af41e18a06836b0fdc7fa408785421484043414b8aba0b740238e7b16de1a047378da30106281c02e88891965032e0838047018a157435784b500a201840da814b0d5a032c16080211f1106d602880c50aba1abc023810700c212d416e814b0d5a032c1298dee829739ec3408420824b008400d8f81097e3752083c0511db503f62ae82dd003600546f38b470106327a062c05100f5022e11980c480f700f4800405380be1a72028c07b00a20a4403d80510462022c0088053007a01ec02882250296157407e82650a9a0b7420f8c4d1c2e041c0ae801b026a15dc34840fd85ba0044028807b18aa428470d815d024a07dc07e906e8297426c2a6909c8117011c01e805101162f7c7d882a11e2d022e1128047007a01ec0288053011609940a5855d05ba0a740da8dc71792017409a815d03ee113c39286911132003c14f878f1a99052e023803d00f60144045854d2135022e7b08c5505424272028c0510aaa052c028807b011614141308021002206142a886b705d212fc719805d0ba1052e03d844300a1022e028855500a201ec04585511eed01de231844909de221a028c07700a2022c03d814b1f82099423182cb03cd07f62dc911483cf079c0fe80db0a9a3f420f3c047222a16e42a68fcc829700f40238eb11e423c6c13284630aba036c29e8f230b723c7c22484390f1a1cb444c8481001e11ec53b87af1b7a100c1d88f1480ef014403d81e680a301ec112805100220a94029807705ba052c132846301b611ec108854d1c690846132846308f60b74023853d0b72388a0d6c46304ca1a6413c86d70e5203cc088889882970a94008807b02960aa4255834305ba11e20a5c2dd002200f4023814b0036049402e81350d321a74348827d0dd61c140cc816f0396071c14f811b09520b44847414b9c6e38ec1588e2c821f430c2dc90be80ef00f42ae856100ee099423180db0a9a42ea03bc55d0421014e03d81d280a3022c03d803d058a0144154805304ca118c06d405389562f547b8855d05ba05746e881f700ba04d448a882914b5014603d808b058a00f40288f7d17ae3dcc13284630aba0b740ae8dd303ee017409a847b089e003c3928d5707222262028c07b01160b1402383390ac244542dc82dd00fe05740fb805104ca15340a58f751b9a3d4c02e8135050a113c3c240518ac20574103820105ba011c88a85b9007a3dc47bd8dd1021e112402e83210506334402881ad00ee0f4c3c2828480a315844bc815d00a60142168d0810562422a165c01108920c1c44342c5858a3afa158c55916290a96008844901f60dda067cbe905423f12045c08b0ac612fc03d82cb053a00f4158802104c2138c0678569026a0174152800f0aaa366214ec07b008e0ce415082d10a420a72158c2cb00f6022c25f8563007a0ac47e48ddb1d9e033c13284631ac6003c23d42b1867201ec023856305610b2e03d808b05a60b2a14ec52f01b20a72169c4bf0ac600f4023818505a2155475142d18542078c18f8331041e0712165c08b0ac600f402382cb1cca2dac15042cb80f6011c19c82b181b204ac151815d040e0a9e0ef912506410a8e290852f053b11c44f442838016004c534837683e315540f842258a2201ec74e421f808e14f419c82a103c60a0a0f8c551215d022e045807b008e0ce414e85550421022e045807b056207c4045807b007a011c19c821f044a0a762ae82a103c614f4141c5290a66148428a81c707be021c31b8594844b12a47e4826508c61e8c06d90ed0f0e3f2c14f876d0ac20e2418a83b11ac5087e0238ecf17260a82108c03d215507f62a68ed083e3)))) (q (q (q (ReplayFast.packedGroup 6 0x58c0178815005a2192017c16502c600cc01787fa848f095460e8247184d09561f783f51875094e5118b44849f293c40b808f12fd09360af884f1331091e1f683f3169906ce19681650662058c0d9804c83230cb4198819084730cb41938331063e08e2111c3a70a6614a419c83010396088c1268247008a2bf40228bdf17fa0144514424d808a091c5bc816502be1aa40228bfd008a2d440088045174a014457e8c1f06ea17f2123c0451791088e0228223179108e65a88953119d08c619c852f02ca14cc0b1804f008a0e1c0288bfc84532c041ba8c20844b0064268422382ca058c2ec41d7a1ea1dc40eb421f842e0f5c5208328842f114c22a8328842b0a6411681b8820b123c08285170e29084e27f8470842308cc063420d8a8605fa0ffc229038907860f081c283df1454194826b09e107ae23f848883cf017412341d583aa076e0ed84a9095640920edd02b095a407a0eacee71dc2129c76f41cd839a3b1475c84a71d6d07364dd84ad09563d320dbca7f081d06d62b181c4835f150c2c741ad88c6440407941a5813a1a9c05041a383ea15740e441a18b7217942ee8493052a186a0c7c5910b1a0b5c26f866282fb135424284f9065105ce02d83b1072d055e3d19117062905561aa8353090a24b20a6c3c906a505167b787408287095c38941398a860a82092c55b0299045e0fb860c8163082436885f5016104564418fc0821b0fbc2df41078932045207dc05d1c19035614f84132199032e01082ba816329bc10480d70ec1025e32e915480ef15841e6404580ee188402240838a9e3a32022c0451d0601de041854f00ee3bfa043c54d20a9020e0228ee900ef020c2b08107010e112403b8083008e154c29e85b92165021e03b8097001e011c0419145010e154c06a409780ee02c4043802313da1e0c3c690d3068a0dd40658097037e021c02380fb00ee008c06440cb80ee27b43c68047010645140118a6904ce03240658f6b224a31946c98d03024a389207dc1451e5103567b58c65128a364a04bc07713da1e3404380230106011c2a989ef049a032404b40b1810e01dc4f6878d0046032402381070aa6155c0b9408780ee021c0238083228a154c2a7900c810f01dc0588086819727b43c288fb0046118406540b18022011c04191450c3e154c2a7853d0162043a043c08700ee154c08385571f15021e00880770046118421c82670f0a23ec04380cb87ba09940864087820e162c03bc0470106451403b8045010e01147f540778196020c022804700ee0004007801101aa12d40aa80fb089207f408b40fb84ca118c1ee8439053e1e143c6860d0d5623ec396820701e608e409a823f169a370c07d8d1681ab3c4c5ed89451ab501de065807701aa020c022804702ae112409c815508c6099423d81fd1e9230ac25e812b02861aaa0abc13902aa118c13283dd08f60a7c30686ab0402081c5a682a71b8505566168f4b224a04ac4f38143855a0a9a09ccf9b0a9a3e7a06ac083008e12d203bc083008a011c25a80d500ee1124831854d20b901de065804500ee04e206ac04703fa020a03bc04500ee09240d5878d01aa0a1482241399f3a418c231826507ba11ec14f86ab1c05045e7a48c2b128a35f2065c0450196041e0418047228903ee0c08183035207aa06bc271041a065a043c54d1fcd020e04380830c1d02c633f80fb0f19021e0228ee90107020c0588087019f153c7554083819e02c4043804701060044005854f1ef2036468540838162033c04180870a9e403a041c08701ae158c041806100f5020e0118461010609e206bc08701ae01742a781071c69035e0118087008e099c0d6854f089214f486085b7218503563aa878d03b5033e0588087019e155c05840cf8a9e3f42058c087008a415a043c0cf022e03540588087008a011c06b800b0a9e3cc406c8ce2822f004406a80b1010e011406780d788c2008c507878d05820adc2a78ff1086e158c08340d58162021c2ab8f84816302c4067c621010d02c60678087055212ac230843d0f1a1cb411d802301921e1c3eb86e901b6097c12e814b0dc618b415f80b1049e1cbc39a8b250a1e104408b81390a9e3c92058c54f0161033e04380cf0c4212ac1548553042e00442308023087a036c37182790f0a1e1c3c1878d04b6097412f805911f61ba43eb90e321a61cb40aa862d0476153c15f81950332436406a864f0ada073406b89590e7a11041b881b7022d035615f867d02ae045c09c8f250fe2124406a865b099e0ae2073c54f1d4d033e0a18087019e039c2a78e668287155c04340e7855212ac0a584610046288421e80db0f0e1e3412e86e90fae1cb4064823b0286039a0b9c1a51e41039e2de84ab0c5a0afc12787350a1e104408c806101cd050e01180110582039e023854f1f9e3e9c2db91108193003c32c40b18956118421e87870fae1ba406d825f0552052c371862d0162000c0078213023204e420889fb1e4902c62558461087a1e1c3eb82a90c5a1934284878d0e5a08ec15f86e30cfa008c3c288fb02aa036c12f825d14421054064827905820adc185837100b20ef43ba877f0efa1c7c38881430e3a1f143dc81ff034202c40ea85a70445033e07382a9010e12ac0238611089228fc2ab854f0c96033c78e40e7842e0aa404384ab01ce155c7344125817205f417a40e79442) (ReplayFast.packedGroup 6 0x11bc007852102c6000c0b281290a5e11bc37c82bf065a0c7c139827d06ba28aa01ac00302ca058c574812900cd00c60af8163006a00b4018884a80cf0c7c19683270662233c15f852f0a4211bc593846100d100f6011806b165e000c2978533000e019c1a4806d007a0e2c37c80030a9228bc4428291185900f622e8003057e14bc196816502c2058c09480dd15fa095c23182190c3a00f4586406d80061524196831f052209da033c16502be0584036880100ce23f2036c16502be01bc032880e80d72cbc00780070a5e1484237800302ca058c0948b0080d30afc196816502be0c7c0b1881110a600b457486f9163e09cc58e82611335008e5e5800d165d003e0b2815f02c22044032890280072eac034800300da0f3c0118a33181e2cbc5ab800f00d601c41b789d080e30afc60780ff000501ae0358c0f057e2eac034802314662d5c00d800300da0f3c597800f0d2a3dbc09a852f0a660e3458080a70fb20252036cc0f00d214a4299800307c614bc111852103dd008e0018c0f044614cc29480230a2a0f8a011cc2100d601a400183cf181e008c0078a3480470afc0118003181e0e9c4478c0f0a6614bc1c389d1045101ae5d58c0f00d6023c001406b80b22cba02ac2bf02ca057c010801500aa1aa457940698a5214cc00183df0102303a02ac2c5057d000e60780030022003c0058a2d16322ba437c89fc80771184011827880070864001810914da0aec24c83e5007601145a8403b857e00e418f8327065a0cc402288cc80730d0c35e829f022d000e01c82c100720aec5d183b100d2018c06482bf04320aec5a0801b0d421d541d88055007603840d38ba100d62e344ac836f000501ae3288b97054205e2034c05b17450156036806a807705840b1883702ca058c44080690ff900e606f82b900b2086415d809700e20ec401c856101f21cac0bc823f038e274c1424039800a1acc0b08163039601d443a843f01ba08fc44790cd06de01544a9803900762d0c0ba886a80ab17540b1816101ba05940ba8055008a2bf2038c21901be0ae404b82bb00b2018c15f8c3f169e04d4036806b00e20edc61c81e3178e43341248bf880e32d3c15f816502c609ac2fe836f02f21d0c02a406d82ca057c0b0806d11fa01a4407406d82ca057c0b0807100da200204bc097008a30ba04bc2bb00c60ec404b80c9839608c4022823915f9025e1d880f90e0a03243b9805902c2058c04b865110ea223c21f80dd047e05c45e78379179105c61b78059057e05940af8163219a05c40e7819916ba015409a8b05109a00e440740978a7e025a15cc2bb05720afc0408b29161e0d0c2548b2a8573037c14f8029142a1a843b9849901022ca437982bb05722c3a06fc2bb057e006c5a782bf003600845a2801515da1be45a18219064e0cc40b18a2d161e0ec41658a3903ea2d740e7888101be01aa165c6f9064e14340bc42c5802a006c57642c181022c4a15ec4ad068501ae0b2815f02c225dc479806b100d0ae61f98b34828b051434a428585722fca12ac01f0d3902060b28161010107ae00690cc82f314bc0b0852902c6116c06e40818102023e111851480ff192c283404d80fe023c18f80030576158429781650a660cc40b184b50a92083c1c681c502ee0132047c25517c501fe196831f04e6000c15d816502be0c9c198816304b201fc5b58beb177a2f6412481eb06ce2e4c09a898d10120244107897c80ff0c7c0bc82a300060cc415d8561041e0714047807e82f30cb418f82730a5e187401e8254811f15041a58466807b16ec304400386d20aec2908533081a00f41b5817904b60a8c22e82bb0ac205940b089d1008e0b040018aed168e2d2c2a4844d092a2d0c5b18a270fce1902001c36b08ba011c160836907ca05940b0801b000611ec5cd8495011e289c1428ba480070cc400182c5057a2bdc0fb85490bd50b160048123006a04d45cd8549171900d60b2815f02c6203401a87f8858305940b08aef167e2dbc5b38b7916e6004c02e8495050a001c588408f96de023c5a34179807a0dac151832d02ca0cc40b1819502f2013c0dd41798df215240bc42a38a5e14841ec4179865a0cc40dd852f02c214a40b182a302ee05e434580dc854712d415142bd95da2bc400d88dc811f11ec5cb403d82ca058c160805514320cb418f803d064e0cc410688df05821a1c196831f04e60a945f1816502be098415e895f102a023c4ff420d8576094a069c1e3041900f6160803d0e62034c38a403d8582303c023803d02fe078c62c42c1865a05941988163009e06e215fc32d064e0cc418f88de857705940af86a905762f8a15ec32d02ca057c18f816304c209cc432895f102a038c01c8a0306ce206a15dc55118b909761328bee8087097402142b9808a2ff2141c4b705050ac61f982bc854b2f8c0cd8bca849f2d345ed852102ca057c2998331063e309c107840f03f2093a150c23f10c105ee1e3817a853b00240cd90ce852b4384004889c852312d410c428584f21a7424c872b0bae00a2141c1bd005107f610c854503f90866290821884fb057c0b1827d1152212c07488ca84fb09f453a80e3132d09f607280e1137909ae5a78afb12a62ca2134c5210a66102c0af82470cda29ec07089c884bf22dc45885ed11750976358869084ab1554632403384c209a4604402f82ca)) (q (ReplayFast.packedGroup 6 0x40ba092c53700cd02be023902f004a405c29b86351bee02bc0fb81f900ce3e42057c0471cfe009480b86351bee3b8c02e827d07ca40bc2a690330aa23e440928047004a405c03486351bee09f41f28f3d1cfe3b8c81381f70d7a2454004800d0956087c6ba80af20690496023802502ce405c8138665003604d404c86c30aa21ab47c8854d204240cc0958283053e245425590350556049405942838a6e1bf404b8177077509f61b4853706da0e9404783a084e70b5406e422586560c8c0fa81a7038d002e005822484df017c35d411f8532047a0ddc37f037509ae0308626828f0bbc0a3402f8a8200ba12ec011068903a609580e8837b08040de408b88660124045422b8456064a0c5c18b016907fe0228ee2813f028c04f81ff04ba238a134c5630ec907fe0ff88e484bf01140a940918766016c25390de809f0244027414789ee051a061d037008a427a060c4690079024601e848b018603041198090806f0a1c01b425d885e0d4a0afc4c102bd088e216822281ef13ec25883fb007900de01b84830ece03da129c249039e438400687c283bb1a843af877303ba0b8a127c4a909c10496138826f007104862a083c70b5e0494090413982720daa090c35706a6109409b40f9897e085c09081250b5e00d426a80f8849b0ab401c4247817206920c5c55d01a6062c4f142398cba197c1f041b788020fec09b81b700da0d5a118c09f0b0a0282114c00910c5088e11a85b2843f33940228cf683373ef40cd8cfe84330f0401e421787f6190a10ac2570ca2050c10a85e284270f141e0840100da0fa401e408d88fa0232106c37b007907fe2128433013d07f61b5821306d106ee44b81bb06d1060626e803c813710a404d4175832a06040c9817502fd05ae1b6864302d50406011810083df017c46d41ad84ca06b20eec365086a0e620dec55d03b904e627f8138837713fc0db409b813611ca0dcc297037106de1a98355084604da040c36906d6108c04041b3813a059405140af815e03820d8c37f06d1069e15782f3038906461f9805f0a25062e11a843082fb0a6c24b911c823f187408f81b9045a19420bdc2c705e600e20bcc72921e61c6411d843b0b8a18b20bac2f9000505c62d78541024201340bd416ba1fa03fc5244165885208420b1c46b06d9058600486a0824f0c5c287812682bf13ac21a8475076a1d1a0aec36d14c613ec01e4155804a14f2001c0030be104e60018154826f000c10b41178006087a07fc00302f903e600181b681d3000c15340e5800604e2071c00307350386001838281bf000c1df40b3800602ca064c0031501025e00189e68123000c243408f80060cda040c003031501e6001876080e3000c4a1406f8006270a036c00302d501ae00189b680d3000c09b406780060572032c0031371015600180788057000c015404d80060cba01ec003065100e60018320806b0f1c13a4033818619ec0ff40238a8a13d2007c6a10ebe0d92001c0230006003c616854f18ed00a61f78292801f154c6108003864e0c7c01c8029055e0aec0b1800302ca04a402a829f00460cb413b8161066201942a49113144e00cc0dc8197037a060c11f800f04762ffa007c00f113900ce00185490ac20aec18f832d04ee14cc198817f01a606f42da8197089a0a8c0268035168e00cc01e406582c6000c0b28129065a0cc40dd831f004609dc2978521032a01a42388064807314842948039096d00ce15f803304b90196032806680730864290852f004611c4519836d07ca2d5c24c800f057e00e45d5406580ca0afa034c2a51601019e15f815f02c60cca032c06501d203948934065857e057c0b1887101c225aa01ec31f0a4219dc15f803d11d629442d08c5c807b14bc196861b063e148433b815f007a25fc4d189a10b4217b463b403d8a5e0cb430d82bf02c6038c12f8c64806b0afc0af8163006a22d44734035857e057c0b188e701d2039442b403187da1b92017c3c70ab61632011c0230522000c2a08549005e065412d803500622ffa01ac0030a8a3182018cbcb001e1f4c0e58515165e073c62c402f804a000c2a4832d02ca0cc40b181bb02523082011c003052214bc19685450c3a14e4290831f04e6181c33a82bb004a094c026832d063e09cc15f8bf7143e093a007c31f065a00bc13b8023001e000c516829103fa0d3c2ea402f805e008c007800302c2059424a85210a5214540188283032100c60b2802f02be003c0018161092a1aa4018832d064e0cc418f81630252160412385210a66103415f8163049a09a407480e3115900be0078515041a000c0b08165092a148429484b7005206f4017803500c900be0338023065a0cc401381b1007a00ba033c32d063e09ca032c5210a52000c0b08165001e125425b8029053e0afc0af8afb15fa2bc409a84a9130a204c048869a807b019415f8261007901960118bbd00122bca01ec0231782002457a4035804606ca018c00300462d4415f816302ca2d0c0048aed02522d342308161001e12545a78a2d074e055c5a04023867a003e011800f165e0afc2978521065a05940af8161063e058c01a827708e200c201ac0030a920a42018c031006a038c29880650ff500d60b281611252019440e4031857e05940af816102c603a42b380650ffd003e011803d006200d4580816300060594094852f0a42) (ReplayFast.packedGroup 6 0x534036839f0b9a28141bd84030802044c01e406d800603241ce816a808f000c87e814d0eca0b3424684050079001604a800306d2058c036803d17220e7a001c047000615240028e52808f009402380030a9200147a14047808e001400185491eb5011e00280030a923aec05780e301d6011c00280030a9214dc06f8f4f0bc212a41bf8cc90be6019c00a866503ee03b206fc003012a085c13e821301bd03ae00280e30006152430140e3800a000c2a48f66815f000c0028549044100ce1f280ae800b00cc01280051fc5033611981a4815f017400d8130814b02bc01080a4815f02bc6d08017193102be00e801b015d00ce019800506c502561be83e880f312946d3403380f214dc03381f70be600140018033019a0d2c1bd837d01be3fdc04a8e751bda3fc407d8ce30036058435640959ce637ac7f78095020d038614b828c81bf17cc019853700ce081c10080030a921514167854104fa03841d184bb01ee0b9401c8477044903362f980330a6e019c1038201000615242a282cf0a8214e41b5836909fe033410b80e101be12ec0fe89c706a200e429183c901c6226c11240cd86d20f941b5845d00f200147f7881f1fed026604c8fff095a3fb204cc4a909563fd204acff709523fba03cc0051db501660cb81fb0bd60c7413b4005800a02540018545008e00948298e9b1e021a342f98e23006642b468080090726093c2a690b520ee42cc0018537042e09f42008213026e03aa002c0950be601e401980051c86369c65a805d0391001602c80051dfd016602c8015013202542f9805d000a388202cc0950be601e4019800519fd00ce01980cc800b02542f9853700f2019c0fb80030a921514167854d000a09f401980e107ca3c0c68180f51c49001604a853700f2019c0fb85f300b20334080800519da32942548106800b040403c80950be601641248009002a0c0c00286ad00ba3822080c0950be601e40668db31de6330400d805f01310336001837f112e0da427f80cc80b3092404a80030a8a15042a480250a6e424474a90471df617cc2d882cf00ce384c84982070036017409a91371326016404c8d8b19ee166c44b8033131a13fc2ff40fb80c203ea07ac0090d7903ce009800481d70e8c1a8837d01ed0336459840d06a210a4066812881c3000c29c8537042e09f4200821301be0e8c1a8837d06ce03dc17282df0202037203cc0950be601e2057c0131961029600d80151939016602c80ae8067000c29b821704fa100406f863506fe0d441e483c50066149c01e4095823a000c01280951f2e398c7668faf014a03841328fc101d6026466c837f112e0da422e846b07ca207c7d1821701be084c1a840eb81c2025408e8ecd1f5e398c0128f97049214dc000801b01d606ac6ec878d0c6a1e8c7d140e1812a000c76680a51f5e398c0128f97023a092443b87250e5623ec87a87e719b20dfc44b845d0f463e8c07086350f4d0386430800d1ac203cc078813501ea112c6ec40a5804a3e5c030805d1f4618d46ec4095823a17bc0cf872321c61cac392870911f61cb413080210b12000c29b809509fa01842a887e7043a1ab4052845d01e203d40708199095e33da070c18d056a1cca052c0030d5a225c67b4095823a17bc0cf872522061cac13080210b12000c012853701c21174088805d0aa204d4092869d0fce00346748d790eca02f41e483e5070a0e8c04a82e5014a1252092c11d0492000c44b819b19fe002422841118aa2087431a8e2081c304742f7819f0e4a23ec13080210b1203cc09a821f0b1217bc010811d033e1c9447d826101e61cac87a80e1000614dc21e8551093204441d182530792363a08ec0030a8a3efc00185450aa242b2070c0e10282000c2a08fbb1d2e000c2a08025209e067c01082610e4a1cac47d90f51dfa04943f38cfd112e117407987a3026a0472092c0030a8204920a0c31b00050496030805d023b08dc83940e18756000a055c6ad05520d3203cc0030a8a009403c8eed1d0a0a0c82e904b1c0204d4124805d000a02ac82f88870d2605da055c0250506000c2a2905d1dda380402e809919d6092474281350a6e00346bd812501c21bfc38191030e5204740a090e080f3000c2a2802500f209248294079804a411c0128457015637f400d805d026a0014006800900ba00942a68ce91af2415409280e10dfe1c148818771023a0ac403c903e824b14dc0e58169038a049409fd1030239038600185490a8a0b3c0b68199032604fc070913703ca25c2141ce0100363a1211bc0030a820094322904e843f00942cf90468393004c04c417788c609940794005800a1a74871830c824b1c9437f85370476290c0b640798a6e064c0cb81fb13be01e208ec1f70402081c04980a509a619bc01c4107803603b609a826e815f073c0f540998012092429b80d50529000e023902f008e3b8c0238e7f008e04946fb805d004a405c10f8fdb015e0a7c29b81c903ee071c00d8135204e026435c86bf2206438c36b86eb0ed615441588f912042081c13e83fb0802000c06f817701da03d406e8273023a041c1d141778396096c11b8195033205dc0b68f3c843f0f941f9806b2041049602385f30aa23e42057c047204e011c10f8f91015e17cc6fb40af808e087c7c8902f015e408473f83f3024a07dc77184a91229087e02381f98aa2))) (q (q (ReplayFast.packedGroup 6 0x85c03580cd06fa03aa018c1c9006101660068009191501562158238808f153c2a990388033002400c82c306c2170a018c2090062011c1218069018a066c0418fd8808f00c410f8031016e011c10581a505520864058855d0f12096c11e872b0ee201542a79015207a069c8244055a0d640a40d3909a808f011c02a80588107074c028901e80f73cac0288f3a806300c416e853b041207ec53784bf00f6012404183db01ae089c057814f02ca00e435281e5025a070c04282c702620372041c045037e05a203dc19b006301140188231006202dc022807b04be404c80c80bb0a9a406c058853b0f12096c06d818b08ba04cc094816280f70274018c0311fc600c405b807b0106129c05d82a901723a140a5805520bd02e605b80550429020e01880b72082153402a904480f702dc830854d00aa4192018c6550416160c03d84ab0552020c03081d7048202e404481851d32018415484ab0aa600c43b786eb0e521c6408d823d0c5e0b9c0a3826304d9020e105807b016e020c05cc4610bbe036a03dc0b70416160c104807b019e17242a7800d0012367468580b921a2091c35480bd02921022106c003001208320ebc003047643dc395843f0ee2075a105c0b701750276022822e808f0484023809c834b16a48264165841206940b2821104161a92118cfdd0a9e3f5a117d01d0a9e40ea115c1d320cd07d60fa8f2a843308648234227a23a05f424582fc84473c3c75585c92111087e2e08fe0843b086c043c08720a1086e2a78553215d08662a78553214108562a78086841f100c0cf806d018d083600a8110841714740a74205845608d44634131940a04c2101c37f01d507d60e98f4c828b004c0a241e383ee0f940a241d580060d5452083d707b60832050c1d5014104a61f286a480b7017c02d40b78ac60b72050c12914f207d405b831d055d02762b182090d5608bc04e821b014107562b18319064a083c164414580ae05120c0c2a903cd05b61d38274828b001c0a24079871e06040ea81b3071e01541c780bb03c600241c7804903a612a40b68079080d078e0ea81b3071e01540f141fd994a006c65a41e38366074c1c78049017612a435686ef194a32d40f3818d055234120eec24f017507561c7818100a207740ea80151cfd07561c781d303ba00240ea41dd83a601141c7804919c9075635081d483af22bc1cb41b383e204540eb81b308f1075e0eb838f009207420edc4a702d906fe02881be83af074c02f801300121a841c781d58d5a02ea0e9c1c71eb5014e0098052838f0a040e38fae8393158416e41c7871e06040c4838f038e072402a8e12838f071c0c481d3067200241c780bb051e03cc3b990930d1a0fcc25a86e52131074e0e3800903120e3c0288e7d031a40a40ea8190838f0e3c0248cf6809f0dfc44b804f06d101260248589038d013e27f81fd0a56013a0e3c0491d9a000c02480d90175026625381d6809f122c291804e8093067c0248099008a408209ec1c720f102668338049833e026402280491fed02667ed804980a2072404c81b5041229bc2f081bf0092035c0d24099827a026402281b583f23e4209ec13d0133026400180d8813306d40ed81d3008a02647958de9002239c40c88ffa83b701440e9c1b503b6074c7ed86ad0dde37dc81a82a903ce39fa0e9d02b1bea3f641548e7d026a0d0c34d83f3205106d60c681b48393014481341b5831201140df418b80c2062a057c205015e064a0d9c2dd00b214dc1048a6f0f1203640fd827716720bec0f081b2834f0ebc13541298ac606d437e82f30252069a070c0e12239071e2a6907481ef0dec07b41c5838a00240068c84838b326c0038d10835f04d40c5c2a9095a0c42069c55d03c6062c0698223035d016e02d8d1082c712b437282a90ede1ca438c827e820f041c1a940af844e02ba04fc003013d05860b0865082b3058c025c04b0285049e0ac8126837f40cc2a6902e83630aa43d286e483570aa415e41a3803617e20c7c3ff0c8505362aa814c8303018405d41699fba15347ef414d8aa20634857413989520bfa088c1bf087e0d5c1d382b2809b01340a640ed81da12cc1d240eb800604e2066c0cd01da03aa06ac69d0e56092406a90e0802f092400b40cd880212cc33940bb819a05a202ac0d714de015410480af034a17ac02480b90176044446480f4819b063c2cb818103363bcc75d80cd033f000c0dd405994de1e24104828b00b103367828cc11b663bfc77d800909cd016602c827705f61ec4066419b94de17cc10481bb015e17aa0c7c1d3031b000c25a41819dc6011477d40558aba08243c489670592033402a417b86ea07720b6c01300be101a079c249001203ca0b5c1cb12a505a63078ee8802f005c14e4081810202d2025c2570ca201f4025816082c715242db84590429058622c82730f6d05061ba825c8263108c0c04129864a083a092c2a9047504762ad818e822706c444b840107f60d9c09b83508223000c1a9410794da01340844101a0f641cc325907681ef0f4405a40c188d60302047c357011e0d5207ac00306a9031e11880c711c60c7446940ed878a0862075ca6d01ee0422071c37f00f9037e09681a6819b0be4178831d0632068c0e1402b8406082c015817b038d03260ee833b05c5011e2b1826907fa011a057c31d019901b600183c921fa) (ReplayFast.packedGroup 6 0x3e00580010b56007c2b1800f01aa153c01280c3008a13d4023400f80ba07fa005c03300020c24000800b0b560e3c09c80ba8017006c000800b0b56013c05d82b70ee600942a9854f002612d4843400b8002002c029855d02e2003c83b80230435003e0268000801700042d5800b0002009c05d800f0a9e0062007c0010016009c00f8561001e00f483e8d85210a092401d4027804e00bc02e8546805f158c00f833900720354120821b0046039c0178f0080a701740b880ba809b0954128403b80ae1a7a019c03d2005002e000800b0ca9006600c9088805f007c02e86990dae04d401d826708c2126c04680ee8027088c01780188017000400580090a9e32a4000800b0a9e004c05d800919e233ec0868cb68027002400680110ac6153c673804d1925002e000860f0002002c009800b00ba158c01e8445009a385c0228df880330e4c746400b8016000418482550e56049412081850a9e424c15482550e5608f400f86990dd60adc3c687db09560e4c507855308be046c09d826d0e721fcc792862e8017002c01980010a9e383465480191c2d002e01980010016153c00f805321120fbc68590a302f640ea029c05308b215141ab83a70dee4222029c2550e561c1420d908d02724292005c001007a002a007c07d08b2151401181a100aa0d5a005c561003e035402982b70eaa007c02c906b19f6312c627902907de0dd40058141001e0ea40af90dc80b3011400f902307de170a029c561089a421484f85c91d4d00f62a780008067000418480010066153c85840338ac6007c06a854f004a055425a8553021d00be1f786e480370c2400040138a9e03ea000c0011e86000479680010026006c024806d00a23cf200dc0011b9200bc000801b0026073405d81f50066018c01e8f531caa1ab43778180807b01741548f4f013202ac35682b107e61f6c377876f12de06c4316811902f209ec265874c805f0004009805300d610041f2806903ee00cc00d802f02a200f2029c06d00a2370201ec06b00d2026c103806d09a6014403d8e4d055e3acc1c981350552048c4054035812a00f2009c001002600cc024806900d6000c02881f707ca06ec7268dc11d660a2479d40338002006c7b640138026000401981d300b60264395838f01760aa4356823d04b6065c0fb803500a6071403384c680a71bbc1c780bb0552074c253828f03ce001c6924035993633341f9802e806700047a78cc91b9200d46a7402f998e326c65e84ab0552245465740138002006c6e98d5719a63de40038f63006a07747ac4001805e3f8c0178dfd00e600bc019801300b2411c81f805f094e014c000807901763a140d781350302096c373813f032d01e625381ef0ede1bac74181810175014e2538053017606ac7424059805e411c0178059001a35e202cc02f006640fc0399051094e014e0c88e82802700bc009800919d1004e00d802f20ae01e402c904700be00cc017801b094e33a4009805309ce1a8413c90dd184a30a43c6877307ce0fc4042807f08760e5c82c824908ea13241d7860a80b3411c02c805f094e33a400984e70d4235ec3c687730122092c0b9839720b210fc0b69018810b15740de81e90f1e037c28c407f8e56049405d4079806600bc81f4073803600bc82b4033805e00cc04e804f8ac60132019c033005e411a01cc69d219a1cac0c34033805e00cc02290168067006c017905702e235e42b18003020e0e9c827800d039e021c0119053049201fa017c033005e37aa019c033005e3fda019c02f007200cc024802f00e6338c004804e80e70124670800909ce3fba027c04f03b63fc2027c04919c500ce7fb803300da01147ed4033808a01cc7ed8033009d01ce67080351add00e600d802f201100ce10b889701820f14089402f803600cc01780791c1100be01780451c2500be71080731bee0814017821700da009c2b1806900d6081c10084010a9a389404a821301c200f408482cd09b6089401c850b01b901ce6fb821700d6080c652403380e600cc04240438026010a042c05100f24082021c057008501ce0198073204e004403583e500d207dc77d86bd1d2901ce00d805100d60f9403481f7206a3b8c15484ab122a39fa01ac013015d00ce01a822b006a006c019807900123a2c83d8393017500ce0248032806b006c039819f006a0212057c06903c601aa01ac205005e01b4034806b03ee0f940a28d8c805f156c2a083c7006a00bc2e5811c810b03e467e4073833e01cc0068009010901ce0398085015e01740368d3a815f01b419c80f30d2e024e0db806a810b01b4647407380ae073c0428013014e07cc1148695219a0ee4382872b0f561ad47b78241048a05bc5e18073033206740ca819304b607dc11e809305c2040c0934085810a158c01181d0810b073c680824903fa07aa021c0a70085019e0d18d9e806701e4676401b80360634054401b810a3d0c0018051015e01ec6e08561096a019c79f81f71c9a3acc00d8135016205dc79c86d500d63dbc01940af800612d4236856100ce07dc00184b5010607d405780bb0002448c72980b1895204d40d6826f1eed02be00184b5010607d405d80af1ca612a407e81911eed02be7ab80fd1c9d01360018765079201341d1409da02e01148234085810a000c25a8086810b000c25a81bf000612d40d9813d0107)) (q (ReplayFast.packedGroup 5 0x40c480258006009413880e8804b000c0ef80b2801704ac2b0800a8047008c0068e63000603a40ef80b304e2152a00ec01306f60df40018b910039008e00085ef1cc5008606c8ce4802f29c400b401d82ba03fc047401381020002005c09705560932004c00902ce0002004c3631f7a059c00b8025004601240098021004e002c00e8008804f004c0c68017004a004c0108167004607040288f931f2a3e3c12480ab017500867de8013031a0082004ccd90012059c6ec81dd0a0500860b38017004a008c024802119b200246ec8fa309ce3f0a010c1670042005c01280230092004c1ed801d031e025409b800301ea02ec1ab81d509ca031c1b380270a760bf40be80dd047e3e8c0558fc2804f14f411285b7223a037412c802b0591009600980170042009425f819f0ac6029466c80091bb23efc06a805d1d9900962db84648047074c7d04021836a014400bcfbd0a9e3e5a009c16700230004008400d850201140fc814d0019003e2298a40801b0614009800f002600342a481df0016198c069400d8026059c00686c08027004c01080130242061402780a0802713f42bd8017004615447fd80130049008e01180e314e1008e2a880230bdd005e27e82810af6005c0248a70802f154400b802399fe083477f40179cea32dc753801700c2391200ec18f07b600d2006c00d0af6007416c8021803629c2007c04b001d0076140812f14e215440c280491d32140c0f88cff0042009c014401b8806067c036801b013e1404176400d801a07c2007c6510286003c11681b8801b29c4044800d030a05642f485490aca06ec01781df004e0c14011907702020072011c55100de01c41d38cff02d6363a00ec549003a02247f78ced1b02001c05380570d321a54348879f0d6a1e7435880230396076403a856f017e0e9c20c83b9016a0d5c1b7810506f604dc020882709d2056a017c089001a06140ac812f005e42540c280270a92017c0dd85e9003a192c1af8d8b19ee0ecc4a98007014e072c34c86910f3e1ac4011402f830a009c2a481bb003a154467f8029803e363a013c54903761a3c07b83cd0c7e045c462853b0a3611ac056811f0c1100962ab904a8047060c0bf823f0332032c2e38037007d007e00380908037085c1074019800e010a002c2170009004e0b381c6802307c408a400f84ae0582000c0310001002e2a0800a801b0004110400b87aa11541ab4001800229f400d800b000216ac369854f1dfe043474c400b8002002c006801102a500360058001001a013c31c400b803600cc00085ab001e0004005805f0da5002e000800f003e002c35087730da60fbc01480c902a5) (ReplayFast.packedGroup 4 0x3002e00140008007004e01140129033006241e2001c001000a00a40d48007004e008c0018009002a0034072800b01d242ac85b8b39040e007c0f08d92801b000401280048013000c000800501b2001c0128d02800b003400285030046000c00b8027008a3e440038fc10376336400a8001005e039425a8fbb1f86007c6b0863f047e02ac7664005801a005c01380451f22001c7e08001000a084c0374001801a00040048f18800f17a40088033001a004c7e18ecd0046003400b8027008a3e44007804919b2005428180030222001c03b8d60801f005c001855f00ca003c0db80ec802700cc0138017008a00a40cc801d004200ac81a907b002601b41b78d950032006c71340218006005c06c8027008a0084682808319d9007601481a900060364019801d0016341200ec017005200cc011802f04ca009c2318003002a00d4009801d006e1ab42548111103e055c36d814b035a0f941d380f10266040c016803901a20d5a01cc92b100a042c051808a806f00a40d4800b1e0900d601481a9004e01140059034806700bc013802304ca118c06d81ec8057000c892800a802f005c0158000805f00bc1b140318006024a017c001004a02a2015c0250439009e00680271f5d00a60018174804f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31690 : (runProg 6 (evenMask 217) (s31690,get4 s31690 0) p31690).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 51] [63] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6271 := (m.poolC false [10, 51] [63] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [63] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 54] [63] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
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
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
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
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h52 h57 h67 h73 h74 h77 h85 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u75 := (R u74 (R u73 (R u65 Z434 65) 73) 74)
  have u89 := (R u74 (R u73 (R u65 Z440 65) 73) 74)
  have u105 := (R u74 (R u73 (R u65 Z441 65) 73) 74)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have good : Claims4 f s31690 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4751,(R (R (R Z7718 u52 52) u89 89) u116 116),(R u1 Z3 1)⟩,⟨(R u85 Z1175 85),Z5356,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2014,(R (R (R Z6512 u52 52) u89 89) u116 116),Z2014,Z2014⟩,⟨Z3041,(R Z7141 u119 119),Z3041,Z3041⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z4957,Z7810,(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1426 32),Z5697,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2260 48),Z6708,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7360 u75 75),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z616 u75 75),Z5066,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1607 96),(R (R Z6006 u52 52) u116 116),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2434 112),(R (R Z6871 u52 52) u116 116),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3491,(R (R (R Z7476 u52 52) u77 77) u116 116),Z3491,Z3491⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5224,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1851,(R (R (R Z6271 u52 52) u75 75) u116 116),Z1851,Z1851⟩,⟨Z2775,(R (R Z7010 u52 52) u116 116),Z2775,Z2775⟩,⟨Z3680,(R Z7580 u89 89),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4854,(R (R Z7742 u52 52) u116 116),(R u1 Z102 1)⟩,⟨(R u32 Z1221 32),Z5380,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2050 48),(R (R Z6578 u52 52) u116 116),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3108,(R (R (R Z7159 u52 52) u116 116) u119 119),Z3108,Z3108⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4981,(R (R Z7828 u105 105) u119 119),(R (R Z349 u67 67) u69 69)⟩,⟨Z1472,Z5748,Z1472,Z1472⟩,⟨Z2306,Z6740,Z2306,Z2306⟩,⟨Z3327,(R (R Z7388 u75 75) u119 119),Z3327,Z3327⟩⟩,⟨⟨Z680,Z5104,Z680,Z680⟩,⟨(R u96 Z1647 96),(R Z6060 u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2476 112),(R Z6897 u119 119),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3551,Z7499,Z3551,Z3551⟩⟩,⟨⟨(R Z1013 u52 52),Z5255,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z6314 u77 77),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2796,(R Z7055 u75 75),Z2796,Z2796⟩,⟨Z3762,(R Z7605 u105 105),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z163,Z4922,(R Z7772 u119 119),Z163⟩,⟨Z1309,Z5504,Z1309,Z1309⟩,⟨Z2138,Z6622,Z2138,Z2138⟩,⟨Z3154,(R (R Z7299 u75 75) u77 77),Z3154,Z3154⟩⟩,⟨⟨Z401,Z5006,(R Z7850 u119 119),Z401⟩,⟨(R u32 Z1533 32),Z5816,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2349 48),(R (R (R Z6787 u52 52) u77 77) u116 116),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3388,(R Z7408 u77 77),Z3388,Z3388⟩⟩,⟨⟨Z741,Z5152,Z741,Z741⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6110 u77 77),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u113 Z2554 113),(R Z6943 u77 77),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3615,Z7531,Z3615,Z3615⟩⟩,⟨⟨(R u85 Z1077 85),Z5274,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1951,(R Z6358 u89 89),Z1951,Z1951⟩,⟨Z2959,Z7085,Z2959,Z2959⟩,⟨Z3848,(R (R Z7621 u52 52) u116 116),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4938,(R Z7793 u119 119),(R u1 Z212 1)⟩,⟨Z1374,Z5592,Z1374,Z1374⟩,⟨Z2204,(R (R Z6662 u52 52) u116 116),Z2204,Z2204⟩,⟨Z3191,(R (R Z7325 u75 75) u105 105),Z3191,Z3191⟩⟩,⟨⟨Z518,Z5034,Z518,Z518⟩,⟨(R u32 Z1575 32),Z5879,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2387 112),(R (R (R Z6833 u52 52) u89 89) u116 116),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3436,(R (R Z7446 u77 77) u105 105),Z3436,Z3436⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5197,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u51 Z1782 51),(R Z6156 u119 119),(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u113 (R u85 Z2725 85) 113),(R (R Z6965 u52 52) u116 116),(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩,⟨Z3653,(R Z7550 u105 105),Z3653,Z3653⟩⟩,⟨⟨(R u85 Z1127 85),Z5317,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1974,(R Z6424 u105 105),Z1974,Z1974⟩,⟨Z2995,Z7105,Z2995,Z2995⟩,⟨Z3874,(R (R Z7698 u89 89) u105 105),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4771,(R (R (R Z7722 u52 52) u89 89) u116 116),(R u1 Z38 1)⟩,⟨(R u85 Z1186 85),Z5362,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z2024 u119 119),(R Z6526 u89 89),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R Z3049 u115 115),(R (R Z7146 u52 52) u116 116),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z300,Z4967,(R Z7814 u119 119),Z300⟩,⟨(R u96 Z1440 96),Z5707,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2274 112),(R Z6716 u77 77),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7368 u75 75),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z627,Z5070,Z627,Z627⟩,⟨(R u32 Z1628 32),Z6018,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2457 48),Z6877,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3500,(R Z7480 u77 77),Z3500,Z3500⟩⟩,⟨⟨(R u51 Z945 51),Z5236,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨Z1866,(R Z6288 u75 75),Z1866,Z1866⟩,⟨Z2779,Z7015,Z2779,Z2779⟩,⟨Z3703,(R Z7585 u89 89),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z146,Z4903,(R (R Z7750 u105 105) u119 119),Z146⟩,⟨(R u96 Z1235 96),Z5397,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2065 112),(R Z6587 u119 119),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7163 u119 119),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z359,Z4992,(R (R Z7834 u52 52) u116 116),Z359⟩,⟨Z1485,Z5781,Z1485,Z1485⟩,⟨Z2313,(R Z6744 u119 119),Z2313,Z2313⟩,⟨Z3335,(R (R Z7393 u75 75) u119 119),Z3335,Z3335⟩⟩,⟨⟨Z695,Z5132,Z695,Z695⟩,⟨(R u96 Z1651 96),Z6070,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2480 112),(R Z6922 u75 75),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3559,(R Z7514 u89 89),Z3559,Z3559⟩⟩,⟨⟨Z1017,Z5260,Z1017,Z1017⟩,⟨Z1925,(R (R Z6324 u77 77) u105 105),Z1925,Z1925⟩,⟨Z2864,(R (R Z7064 u75 75) u119 119),Z2864,Z2864⟩,⟨Z3813,Z7609,Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z186,Z4926,(R Z7777 u105 105),Z186⟩,⟨Z1316,Z5514,Z1316,Z1316⟩,⟨Z2144,(R Z6636 u105 105),Z2144,Z2144⟩,⟨Z3158,(R (R Z7306 u75 75) u77 77),Z3158,Z3158⟩⟩,⟨⟨(R u74 (R u73 Z486 73) 74),Z5014,(R u74 (R u73 Z486 73) 74),(R u74 (R u73 Z486 73) 74)⟩,⟨(R u96 Z1547 96),Z5849,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2359 48),(R (R Z6800 u52 52) u116 116),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3394,(R Z7415 u77 77),Z3394,Z3394⟩⟩,⟨⟨Z770,Z5173,Z770,Z770⟩,⟨Z1749,(R Z6128 u89 89),Z1749,Z1749⟩,⟨(R u113 Z2558 113),Z6950,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3619,Z7536,Z3619,Z3619⟩⟩,⟨⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z5286,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨Z1957,(R Z6374 u105 105),Z1957,Z1957⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7089 u52 52) u116 116),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3860,Z7625,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z261,Z4942,(R Z7798 u105 105),Z261⟩,⟨Z1380,Z5621,Z1380,Z1380⟩,⟨Z2223,(R (R Z6670 u52 52) u116 116),Z2223,Z2223⟩,⟨Z3210,(R Z7329 u75 75),Z3210,Z3210⟩⟩,⟨⟨Z531,Z5044,Z531,Z531⟩,⟨(R u32 Z1579 32),Z5954,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2401,(R (R Z6850 u52 52) u116 116),Z2401,Z2401⟩,⟨Z3445,(R (R (R Z7455 u52 52) u77 77) u116 116),Z3445,Z3445⟩⟩,⟨⟨Z895,Z5201,Z895,Z895⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z6240 u75 75),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨Z2749,Z6969,Z2749,Z2749⟩,⟨Z3661,(R (R Z7554 u52 52) u116 116),Z3661,Z3661⟩⟩,⟨⟨(R u85 Z1131 85),Z5330,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1984,(R Z6434 u119 119),Z1984,Z1984⟩,⟨Z2999,(R (R Z7121 u89 89) u105 105),Z2999,Z2999⟩,⟨Z3878,(R Z7702 u89 89),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4778,(R Z7730 u89 89),(R u1 Z45 1)⟩,⟨(R u32 Z1203 32),Z5367,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2032 48),(R (R Z6548 u52 52) u116 116),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z3077 u52 52),Z7150,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z310,Z4971,(R (R (R Z7818 u52 52) u105 105) u116 116),Z310⟩,⟨(R u96 Z1450 96),Z5720,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2281 112),Z6726,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3319,(R Z7375 u75 75),Z3319,Z3319⟩⟩,⟨⟨Z634,Z5077,Z634,Z634⟩,⟨(R u32 Z1635 32),(R Z6038 u75 75),(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2466 48),Z6887,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3515,(R Z7487 u77 77),Z3515,Z3515⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5242,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1880,(R Z6296 u77 77),Z1880,Z1880⟩,⟨Z2783,(R (R Z7024 u52 52) u116 116),Z2783,Z2783⟩,⟨Z3710,(R (R Z7591 u52 52) u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z154,Z4909,(R (R Z7756 u52 52) u116 116),Z154⟩,⟨(R u96 Z1242 96),Z5414,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2073 112),(R Z6604 u105 105),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3132,(R Z7167 u119 119),Z3132,Z3132⟩⟩,⟨⟨Z375,Z4996,(R (R (R Z7839 u52 52) u116 116) u119 119),Z375⟩,⟨Z1519,Z5788,Z1519,Z1519⟩,⟨Z2329,(R Z6766 u75 75),Z2329,Z2329⟩,⟨Z3352,(R Z7398 u77 77),Z3352,Z3352⟩⟩,⟨⟨(R Z721 u77 77),Z5139,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1655 96),(R (R Z6080 u52 52) u116 116),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2484 112),(R Z6933 u77 77),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3564,(R (R Z7518 u89 89) u119 119),Z3564,Z3564⟩⟩,⟨⟨Z1036,Z5264,Z1036,Z1036⟩,⟨Z1931,(R (R Z6334 u77 77) u119 119),Z1931,Z1931⟩,⟨(R (R Z2888 u116 116) u119 119),(R (R Z7075 u77 77) u105 105),(R (R Z2888 u116 116) u119 119),(R (R Z2888 u116 116) u119 119)⟩,⟨Z3827,(R Z7613 u105 105),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4930,(R (R (R Z7783 u52 52) u116 116) u119 119),(R (R Z190 u66 66) u67 67)⟩,⟨(R u74 Z1347 74),Z5526,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2162 u10 10),(R Z6643 u105 105),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3167,(R (R Z7313 u75 75) u105 105),Z3167,Z3167⟩⟩,⟨⟨(R u74 (R u73 Z492 73) 74),Z5018,(R u74 (R u73 Z492 73) 74),(R u74 (R u73 Z492 73) 74)⟩,⟨(R u96 Z1557 96),Z5864,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2363 48),Z6804,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3422,(R (R Z7419 u77 77) u119 119),Z3422,Z3422⟩⟩,⟨⟨(R Z774 u77 77),Z5185,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z6142 u105 105),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u51 (R u49 Z2588 49) 51),(R Z6955 u119 119),(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩,⟨Z3637,Z7541,Z3637,Z3637⟩⟩,⟨⟨(R Z1116 u21 21),Z5299,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1963,(R Z6386 u119 119),Z1963,Z1963⟩,⟨Z2985,Z7093,Z2985,Z2985⟩,⟨Z3864,(R Z7629 u119 119),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z267,Z4946,(R Z7802 u105 105),Z267⟩,⟨Z1404,Z5652,Z1404,Z1404⟩,⟨(R (R Z2238 u75 75) u105 105),Z6684,(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,⟨Z3235,(R (R (R Z7346 u75 75) u89 89) u105 105),Z3235,Z3235⟩⟩,⟨⟨(R Z536 u9 9),Z5057,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u96 Z1599 96),(R Z5970 u77 77),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2407 48),(R Z6859 u119 119),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3451,(R (R Z7461 u77 77) u105 105),Z3451,Z3451⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5209,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1819,(R (R Z6252 u75 75) u89 89),Z1819,Z1819⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6990 u89 89),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3668,Z7559,Z3668,Z3668⟩⟩,⟨⟨Z1140,Z5340,Z1140,Z1140⟩,⟨Z1992,Z6444,Z1992,Z1992⟩,⟨Z3009,(R Z7127 u89 89),Z3009,Z3009⟩,⟨Z3882,(R (R Z7708 u89 89) u119 119),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4826,(R Z7737 u119 119),(R u1 Z92 1)⟩,⟨(R u32 Z1215 32),Z5375,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2044 48),Z6566,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3101,(R Z7155 u105 105),Z3101,Z3101⟩⟩,⟨⟨Z326,Z4976,(R (R (R Z7822 u52 52) u105 105) u116 116),Z326⟩,⟨(R u96 Z1457 96),Z5743,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2295,(R Z6732 u75 75),Z2295,Z2295⟩,⟨Z3323,(R (R (R (R Z7384 u52 52) u75 75) u116 116) u119 119),Z3323,Z3323⟩⟩,⟨⟨(R Z643 u9 9),Z5091,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1643 96),Z6046,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2472 112),Z6893,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3531,(R (R Z7495 u52 52) u116 116),Z3531,Z3531⟩⟩,⟨⟨Z989,Z5250,Z989,Z989⟩,⟨(R (R Z1897 u33 33) u53 53),(R (R Z6308 u77 77) u89 89),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u51 Z2792 51),Z7029,(R u51 Z2792 51),(R u51 Z2792 51)⟩,⟨Z3758,Z7600,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z159,Z4913,(R Z7764 u119 119),Z159⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5463,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6610,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3141,Z7171,Z3141,Z3141⟩⟩,⟨⟨Z380,Z5000,(R Z7843 u119 119),Z380⟩,⟨(R u32 Z1523 32),Z5811,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R (R Z2344 u77 77) u105 105),(R Z6776 u75 75),(R (R Z2344 u77 77) u105 105),(R (R Z2344 u77 77) u105 105)⟩,⟨Z3382,(R (R Z7404 u77 77) u105 105),Z3382,Z3382⟩⟩,⟨⟨Z737,Z5144,Z737,Z737⟩,⟨Z1712,Z6090,Z1712,Z1712⟩,⟨(R u113 Z2508 113),(R (R Z6939 u77 77) u105 105),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3575,Z7523,Z3575,Z3575⟩⟩,⟨⟨(R Z1040 u116 116),Z5268,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1944,(R Z6344 u77 77),Z1944,Z1944⟩,⟨(R u113 Z2924 113),(R Z7079 u77 77),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3831,(R Z7617 u105 105),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4934,(R Z7787 u119 119),(R u1 Z199 1)⟩,⟨(R Z1355 u89 89),Z5570,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u74 Z2182 74),(R (R Z6654 u52 52) u116 116),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3182,(R Z7318 u75 75),Z3182,Z3182⟩⟩,⟨⟨(R u74 Z501 74),Z5029,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1561 96),Z5869,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2377 112),(R (R Z6812 u52 52) u116 116),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3428,(R (R Z7436 u77 77) u89 89),Z3428,Z3428⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5193,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1765,(R (R Z6147 u52 52) u116 116),Z1765,Z1765⟩,⟨(R u113 Z2712 113),Z6961,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3645,Z7545,Z3645,Z3645⟩⟩,⟨⟨(R u85 Z1122 85),Z5305,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1969,(R Z6406 u89 89),Z1969,Z1969⟩,⟨Z2990,(R (R Z7101 u52 52) u116 116),Z2990,Z2990⟩,⟨Z3870,(R (R Z7690 u89 89) u105 105),Z3870,Z3870⟩⟩⟩,⟨⟨⟨Z287,Z4950,(R (R Z7806 u52 52) u116 116),Z287⟩,⟨Z1413,Z5679,Z1413,Z1413⟩,⟨(R u48 Z2249 48),(R Z6700 u119 119),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3262 u119 119),(R (R Z7351 u75 75) u89 89),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z590,Z5062,Z590,Z590⟩,⟨(R u96 Z1603 96),Z5992,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2428 112),(R Z6864 u105 105),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3456,(R Z7466 u77 77),Z3456,Z3456⟩⟩,⟨⟨Z924,Z5217,Z924,Z924⟩,⟨(R Z1844 u52 52),(R (R Z6266 u75 75) u105 105),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2768,(R (R Z7003 u52 52) u116 116),Z2768,Z2768⟩,⟨Z3674,(R Z7563 u119 119),Z3674,Z3674⟩⟩,⟨⟨Z1167,Z5346,Z1167,Z1167⟩,⟨Z2002,(R Z6502 u89 89),Z2002,Z2002⟩,⟨Z3031,(R Z7133 u119 119),Z3031,Z3031⟩,⟨Z4734,(R (R Z7713 u89 89) u105 105),Z4734,Z4734⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4757,(R (R (R (R Z7719 u52 52) u89 89) u116 116) u119 119),(R u1 Z4 1)⟩,⟨(R u85 Z1177 85),Z5357,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2016,(R Z6516 u89 89),Z2016,Z2016⟩,⟨Z3044,Z7142,Z3044,Z3044⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z4958,Z7811,(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1430 32),Z5701,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2261 48),Z6712,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R (R Z7364 u52 52) u75 75) u116 116),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z621,Z5067,Z621,Z621⟩,⟨(R u96 Z1608 96),(R (R Z6008 u52 52) u116 116),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2435 112),(R (R Z6872 u52 52) u116 116),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3493,(R (R (R Z7477 u52 52) u77 77) u116 116),Z3493,Z3493⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5225,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1853,(R (R (R Z6272 u52 52) u75 75) u116 116),Z1853,Z1853⟩,⟨Z2776,Z7011,Z2776,Z2776⟩,⟨Z3697,(R (R Z7581 u89 89) u105 105),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4875,(R Z7744 u119 119),(R u1 Z103 1)⟩,⟨Z1224,Z5389,Z1224,Z1224⟩,⟨(R u112 Z2058 112),(R (R Z6580 u52 52) u116 116),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3109,(R (R Z7160 u52 52) u116 116),Z3109,Z3109⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4983,(R (R Z7829 u105 105) u119 119),(R (R Z352 u67 67) u69 69)⟩,⟨Z1476,Z5749,Z1476,Z1476⟩,⟨Z2308,(R Z6741 u105 105),Z2308,Z2308⟩,⟨Z3328,(R Z7390 u75 75),Z3328,Z3328⟩⟩,⟨⟨(R Z692 u10 10),Z5110,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1648 96),Z6062,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2477 112),Z6898,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3553,Z7500,Z3553,Z3553⟩⟩,⟨⟨(R Z1014 u52 52),Z5257,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z6318 u77 77),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u51 Z2804 51),(R (R Z7057 u75 75) u89 89),(R u51 Z2804 51),(R u51 Z2804 51)⟩,⟨Z3763,(R (R Z7606 u52 52) u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z164,Z4923,Z7773,Z164⟩,⟨Z1311,Z5505,Z1311,Z1311⟩,⟨Z2139,Z6624,Z2139,Z2139⟩,⟨Z3155,(R (R (R (R Z7301 u52 52) u75 75) u77 77) u116 116),Z3155,Z3155⟩⟩,⟨⟨Z403,Z5007,(R Z7851 u119 119),Z403⟩,⟨(R u32 Z1534 32),Z5833,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2350 48),(R Z6790 u77 77),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3390,(R Z7409 u77 77),Z3390,Z3390⟩⟩,⟨⟨Z742,Z5160,Z742,Z742⟩,⟨(R (R Z1735 u33 33) u50 50),Z6114,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u113 Z2555 113),Z6946,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3616,(R (R Z7533 u52 52) u116 116),Z3616,Z3616⟩⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5275,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1954,(R Z6359 u89 89),Z1954,Z1954⟩,⟨Z2962,Z7086,Z2962,Z2962⟩,⟨Z3854,(R (R Z7622 u52 52) u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z247,Z4939,Z7794,Z247⟩,⟨Z1375,Z5597,Z1375,Z1375⟩,⟨Z2205,(R (R Z6664 u52 52) u116 116),Z2205,Z2205⟩,⟨Z3206,(R (R (R Z7326 u52 52) u75 75) u116 116),Z3206,Z3206⟩⟩,⟨⟨Z519,Z5035,Z519,Z519⟩,⟨(R u32 Z1576 32),(R (R Z5930 u52 52) u116 116),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2388 112),(R (R Z6835 u89 89) u119 119),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3437,(R (R (R Z7447 u52 52) u77 77) u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5198,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u51 Z1785 51),Z6158,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u113 (R u85 Z2726 85) 113),Z6966,(R u113 (R u85 Z2726 85) 113),(R u113 (R u85 Z2726 85) 113)⟩,⟨Z3654,(R Z7551 u105 105),Z3654,Z3654⟩⟩,⟨⟨(R u85 Z1128 85),Z5319,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1976,(R (R Z6426 u52 52) u116 116),Z1976,Z1976⟩,⟨Z2996,Z7106,Z2996,Z2996⟩,⟨Z3875,(R (R (R Z7699 u52 52) u89 89) u116 116),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4773,(R (R Z7727 u89 89) u119 119),(R u1 Z39 1)⟩,⟨(R u85 Z1188 85),Z5363,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2025,(R Z6528 u89 89),Z2025,Z2025⟩,⟨(R Z3050 u115 115),Z7147,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z302,Z4968,Z7815,Z302⟩,⟨(R u96 Z1444 96),Z5712,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2275 112),Z6722,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R Z7371 u52 52) u75 75) u116 116),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z628,Z5071,Z628,Z628⟩,⟨(R u32 Z1629 32),Z6020,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2461 48),(R Z6880 u119 119),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3503,(R (R Z7483 u77 77) u119 119),Z3503,Z3503⟩⟩,⟨⟨(R u51 Z954 51),Z5237,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R Z1869 u116 116),(R Z6290 u75 75),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2780,(R (R (R Z7016 u52 52) u105 105) u116 116),Z2780,Z2780⟩,⟨Z3704,(R Z7586 u89 89),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z147,Z4904,(R Z7753 u105 105),Z147⟩,⟨(R u96 Z1236 96),Z5403,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2067 112),Z6590,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z3127 u53 53) u57 57),Z7164,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z360,Z4993,(R (R Z7835 u52 52) u116 116),Z360⟩,⟨(R u85 Z1501 85),Z5782,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2314,Z6745,Z2314,Z2314⟩,⟨Z3337,(R (R Z7394 u75 75) u119 119),Z3337,Z3337⟩⟩,⟨⟨(R Z697 u10 10),Z5133,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1652 96),(R Z6074 u105 105),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2481 112),(R (R (R Z6926 u52 52) u75 75) u116 116),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3560,(R (R Z7515 u89 89) u105 105),Z3560,Z3560⟩⟩,⟨⟨Z1018,Z5261,Z1018,Z1018⟩,⟨Z1927,(R (R (R Z6326 u52 52) u77 77) u116 116),Z1927,Z1927⟩,⟨(R Z2865 u52 52),(R Z7068 u77 77),(R Z2865 u52 52),(R Z2865 u52 52)⟩,⟨Z3816,Z7610,Z3816,Z3816⟩⟩⟩,⟨⟨⟨Z187,Z4927,(R (R Z7778 u105 105) u119 119),Z187⟩,⟨(R Z1328 u10 10),Z5517,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R Z2158 u10 10),(R (R Z6637 u105 105) u119 119),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3163,(R (R Z7309 u75 75) u89 89),Z3163,Z3163⟩⟩,⟨⟨(R u74 (R u73 Z488 73) 74),Z5015,(R u74 (R u73 Z488 73) 74),(R u74 (R u73 Z488 73) 74)⟩,⟨(R u96 Z1548 96),Z5852,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2360 48),Z6801,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3395,(R (R Z7416 u77 77) u105 105),Z3395,Z3395⟩⟩,⟨⟨(R (R Z771 u75 75) u77 77),Z5178,(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨Z1750,Z6130,Z1750,Z1750⟩,⟨(R Z2574 u116 116),Z6951,(R Z2574 u116 116),(R Z2574 u116 116)⟩,⟨Z3620,Z7537,Z3620,Z3620⟩⟩,⟨⟨Z1095,Z5287,Z1095,Z1095⟩,⟨Z1958,(R (R Z6378 u52 52) u116 116),Z1958,Z1958⟩,⟨Z2978,Z7090,Z2978,Z2978⟩,⟨Z3861,Z7626,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z262,Z4943,(R (R Z7799 u105 105) u119 119),Z262⟩,⟨Z1381,Z5624,Z1381,Z1381⟩,⟨Z2232,(R (R Z6672 u52 52) u116 116),Z2232,Z2232⟩,⟨Z3211,(R Z7330 u75 75),Z3211,Z3211⟩⟩,⟨⟨Z532,Z5046,Z532,Z532⟩,⟨(R u32 Z1580 32),Z5956,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2402 48),(R Z6852 u119 119),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3446,(R Z7456 u77 77),Z3446,Z3446⟩⟩,⟨⟨(R Z904 u17 17),Z5202,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z6242 u75 75),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨Z2750,(R Z6983 u89 89),Z2750,Z2750⟩,⟨Z3663,(R (R Z7555 u52 52) u116 116),Z3663,Z3663⟩⟩,⟨⟨Z1133,Z5332,Z1133,Z1133⟩,⟨Z1987,Z6438,Z1987,Z1987⟩,⟨(R u51 Z3004 51),(R (R (R Z7122 u52 52) u89 89) u116 116),(R u51 Z3004 51),(R u51 Z3004 51)⟩,⟨Z3879,(R Z7703 u89 89),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4779,Z7733,(R u1 Z89 1)⟩,⟨(R u32 Z1209 32),Z5368,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2035 48),Z6552,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z3078 u52 52),(R (R (R Z7152 u52 52) u105 105) u116 116),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z321,Z4972,(R (R (R (R Z7819 u52 52) u105 105) u116 116) u119 119),Z321⟩,⟨(R u96 Z1451 96),Z5727,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2285 112),(R Z6727 u119 119),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3320,(R Z7376 u75 75),Z3320,Z3320⟩⟩,⟨⟨(R Z639 u9 9),Z5078,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1636 32),(R Z6042 u77 77),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2467 48),Z6888,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3527,Z7492,Z3527,Z3527⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5243,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6298 u77 77),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2784,(R (R Z7025 u52 52) u116 116),Z2784,Z2784⟩,⟨Z3715,Z7594,Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z155,Z4910,(R (R Z7757 u52 52) u116 116),Z155⟩,⟨(R u96 Z1244 96),Z5417,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2074 112),(R (R Z6606 u52 52) u116 116),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3133,(R Z7168 u119 119),Z3133,Z3133⟩⟩,⟨⟨Z377,Z4997,(R (R Z7840 u52 52) u116 116),Z377⟩,⟨(R u32 Z1520 32),Z5798,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2335,(R (R Z6768 u75 75) u89 89),Z2335,Z2335⟩,⟨Z3372,(R Z7401 u77 77),Z3372,Z3372⟩⟩,⟨⟨Z724,Z5140,Z724,Z724⟩,⟨(R u96 Z1656 96),Z6084,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2485 112),(R (R Z6935 u77 77) u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3566,(R Z7519 u89 89),Z3566,Z3566⟩⟩,⟨⟨(R Z1037 u116 116),Z5265,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1934,(R (R Z6336 u77 77) u119 119),Z1934,Z1934⟩,⟨(R (R Z2891 u116 116) u119 119),(R (R (R Z7076 u52 52) u77 77) u116 116),(R (R Z2891 u116 116) u119 119),(R (R Z2891 u116 116) u119 119)⟩,⟨Z3828,(R (R Z7614 u105 105) u119 119),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4931,(R (R Z7784 u52 52) u116 116),(R (R Z191 u66 66) u67 67)⟩,⟨(R u74 Z1349 74),Z5537,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u74 Z2177 74),(R Z6644 u105 105),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3179,(R (R (R Z7314 u52 52) u75 75) u116 116),Z3179,Z3179⟩⟩,⟨⟨(R u74 (R u73 Z495 73) 74),Z5019,(R u74 (R u73 Z495 73) 74),(R u74 (R u73 Z495 73) 74)⟩,⟨(R u96 Z1558 96),Z5865,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2364 48),Z6805,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3424,(R Z7420 u77 77),Z3424,Z3424⟩⟩,⟨⟨(R Z775 u75 75),Z5186,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R (R Z1761 u66 66) u97 97),(R Z6144 u105 105),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u51 (R u49 Z2589 49) 51),Z6956,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,⟨Z3639,(R Z7542 u119 119),Z3639,Z3639⟩⟩,⟨⟨(R Z1119 u21 21),Z5302,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1966,Z6390,Z1966,Z1966⟩,⟨Z2987,Z7094,Z2987,Z2987⟩,⟨Z3866,Z7631,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z268,Z4947,(R (R Z7803 u52 52) u116 116),Z268⟩,⟨(R (R Z1407 u75 75) u89 89),Z5658,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2242,(R Z6690 u119 119),Z2242,Z2242⟩,⟨Z3236,(R (R (R (R Z7347 u52 52) u75 75) u89 89) u116 116),Z3236,Z3236⟩⟩,⟨⟨(R Z538 u9 9),Z5058,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1600 96),Z5978,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2409 48),Z6860,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3452,(R (R (R Z7462 u52 52) u77 77) u116 116),Z3452,Z3452⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5211,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1820,(R Z6254 u75 75),Z1820,Z1820⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6994 u105 105),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3670,Z7560,Z3670,Z3670⟩⟩,⟨⟨Z1141,Z5342,Z1141,Z1141⟩,⟨Z1993,(R Z6494 u89 89),Z1993,Z1993⟩,⟨Z3018,Z7129,Z3018,Z3018⟩,⟨Z3883,(R Z7709 u89 89),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4839,Z7739,(R u1 Z99 1)⟩,⟨(R u32 Z1216 32),Z5376,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2045 48),Z6568,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z3103 u116 116),(R Z7156 u105 105),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z336,Z4977,(R (R Z7823 u105 105) u119 119),Z336⟩,⟨(R u96 Z1458 96),Z5744,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2302,Z6734,Z2302,Z2302⟩,⟨Z3324,(R (R (R Z7385 u52 52) u75 75) u116 116),Z3324,Z3324⟩⟩,⟨⟨(R Z644 u9 9),Z5097,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1644 96),Z6048,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2473 112),(R Z6894 u105 105),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3533,Z7496,Z3533,Z3533⟩⟩,⟨⟨Z992,Z5252,Z992,Z992⟩,⟨Z1899,(R Z6310 u77 77),Z1899,Z1899⟩,⟨(R u51 Z2793 51),(R Z7031 u119 119),(R u51 Z2793 51),(R u51 Z2793 51)⟩,⟨Z3759,(R Z7601 u119 119),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z160,Z4915,(R Z7765 u119 119),Z160⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5480,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6614 u119 119),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3150,Z7172,Z3150,Z3150⟩⟩,⟨⟨Z386,Z5001,(R Z7845 u119 119),Z386⟩,⟨(R u32 Z1530 32),Z5812,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R (R Z2346 u77 77) u105 105),(R Z6778 u75 75),(R (R Z2346 u77 77) u105 105),(R (R Z2346 u77 77) u105 105)⟩,⟨Z3384,(R (R (R Z7405 u52 52) u77 77) u116 116),Z3384,Z3384⟩⟩,⟨⟨Z738,Z5145,Z738,Z738⟩,⟨Z1723,Z6092,Z1723,Z1723⟩,⟨(R u113 Z2515 113),(R (R (R Z6940 u52 52) u77 77) u116 116),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3578,(R Z7524 u105 105),Z3578,Z3578⟩⟩,⟨⟨(R Z1041 u116 116),Z5270,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1946,(R Z6348 u77 77),Z1946,Z1946⟩,⟨(R u113 Z2930 113),(R Z7081 u77 77),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3832,(R (R Z7618 u52 52) u116 116),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4935,Z7788,(R u1 Z201 1)⟩,⟨Z1360,Z5582,Z1360,Z1360⟩,⟨(R Z2183 u105 105),(R (R Z6656 u52 52) u116 116),(R Z2183 u105 105),(R Z2183 u105 105)⟩,⟨Z3184,(R Z7319 u75 75),Z3184,Z3184⟩⟩,⟨⟨(R u74 Z504 74),Z5030,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1572,Z5870,Z1572,Z1572⟩,⟨(R u112 Z2378 112),Z6813,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3430,(R (R (R (R Z7438 u52 52) u77 77) u89 89) u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5194,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u51 Z1771 51),(R (R Z6148 u52 52) u116 116),(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u113 Z2713 113),Z6962,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3647,(R (R (R Z7546 u52 52) u105 105) u116 116),Z3647,Z3647⟩⟩,⟨⟨(R u85 Z1124 85),Z5306,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1970,Z6414,Z1970,Z1970⟩,⟨Z2991,Z7102,Z2991,Z2991⟩,⟨Z3871,(R (R (R Z7691 u52 52) u89 89) u116 116),Z3871,Z3871⟩⟩⟩,⟨⟨⟨Z289,Z4951,(R (R Z7807 u52 52) u116 116),Z289⟩,⟨(R u32 Z1414 32),Z5681,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2254 48),Z6702,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3264,(R (R Z7352 u75 75) u89 89),Z3264,Z3264⟩⟩,⟨⟨(R Z591 u10 10),Z5063,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1604 96),Z5998,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2429 112),(R (R Z6865 u105 105) u119 119),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3465,(R (R (R (R Z7468 u52 52) u77 77) u105 105) u116 116),Z3465,Z3465⟩⟩,⟨⟨Z927,Z5221,Z927,Z927⟩,⟨Z1845,(R (R Z6268 u75 75) u105 105),Z1845,Z1845⟩,⟨Z2769,(R Z7005 u119 119),Z2769,Z2769⟩,⟨Z3675,Z7564,Z3675,Z3675⟩⟩,⟨⟨(R Z1169 u21 21),Z5347,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z2004,(R Z6504 u89 89),Z2004,Z2004⟩,⟨Z3032,(R Z7138 u105 105),Z3032,Z3032⟩,⟨Z4739,(R (R (R Z7714 u89 89) u105 105) u119 119),Z4739,Z4739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z4763,(R (R (R Z7720 u52 52) u89 89) u116 116),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z1180,Z5358,Z1180,Z1180⟩,⟨Z2018,(R (R Z6518 u89 89) u119 119),Z2018,Z2018⟩,⟨(R Z3046 u115 115),Z7143,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z4960,(R Z7812 u119 119),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1431 32),Z5704,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2269 112),Z6713,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7366 u75 75) u119 119),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z622,Z5068,Z622,Z622⟩,⟨Z1624,Z6010,Z1624,Z1624⟩,⟨(R u112 Z2436 112),(R (R Z6873 u52 52) u116 116),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3495,(R (R (R Z7478 u52 52) u77 77) u116 116),Z3495,Z3495⟩⟩,⟨⟨Z936,Z5230,Z936,Z936⟩,⟨Z1859,(R (R Z6280 u75 75) u119 119),Z1859,Z1859⟩,⟨Z2777,(R Z7012 u119 119),Z2777,Z2777⟩,⟨Z3699,(R (R (R Z7582 u52 52) u89 89) u116 116),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4900,Z7747,(R u1 Z104 1)⟩,⟨(R u96 Z1229 96),Z5390,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2061 112),(R Z6585 u119 119),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3115,(R (R Z7161 u52 52) u116 116),Z3115,Z3115⟩⟩,⟨⟨Z353,Z4985,(R Z7831 u105 105),Z353⟩,⟨Z1478,Z5752,Z1478,Z1478⟩,⟨Z2310,(R (R Z6742 u52 52) u116 116),Z2310,Z2310⟩,⟨Z3331,(R Z7391 u75 75),Z3331,Z3331⟩⟩,⟨⟨(R Z693 u10 10),Z5122,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u96 Z1649 96),Z6064,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2478 112),(R Z6918 u75 75),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3555,(R Z7512 u89 89),Z3555,Z3555⟩⟩,⟨⟨(R Z1015 u52 52),Z5258,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z6322 u77 77) u105 105),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u51 Z2805 51),(R (R Z7061 u75 75) u105 105),(R u51 Z2805 51),(R u51 Z2805 51)⟩,⟨Z3764,Z7607,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z184,Z4924,Z7774,Z184⟩,⟨Z1312,Z5507,Z1312,Z1312⟩,⟨Z2141,(R (R (R Z6630 u52 52) u105 105) u116 116),Z2141,Z2141⟩,⟨Z3156,(R (R (R Z7303 u75 75) u77 77) u119 119),Z3156,Z3156⟩⟩,⟨⟨Z404,Z5012,Z404,Z404⟩,⟨(R u32 Z1535 32),Z5834,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2351 48),Z6798,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3392,(R Z7410 u77 77),Z3392,Z3392⟩⟩,⟨⟨Z743,Z5164,Z743,Z743⟩,⟨(R (R Z1736 u33 33) u50 50),Z6118,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u113 Z2556 113),(R Z6948 u89 89),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3617,Z7534,Z3617,Z3617⟩⟩,⟨⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),Z5280,(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨Z1955,(R Z6360 u89 89),Z1955,Z1955⟩,⟨Z2965,Z7087,Z2965,Z2965⟩,⟨Z3858,(R Z7623 u119 119),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z258,Z4940,Z7796,Z258⟩,⟨Z1376,Z5603,Z1376,Z1376⟩,⟨Z2208,(R (R Z6666 u52 52) u116 116),Z2208,Z2208⟩,⟨Z3207,(R Z7327 u75 75),Z3207,Z3207⟩⟩,⟨⟨Z522,Z5036,Z522,Z522⟩,⟨(R u32 Z1577 32),Z5942,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2389 112),(R (R Z6842 u52 52) u116 116),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3439,(R Z7451 u77 77),Z3439,Z3439⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5199,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1787 u33 33),Z6164,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2734,(R Z6967 u119 119),Z2734,Z2734⟩,⟨Z3656,(R (R Z7552 u52 52) u116 116),Z3656,Z3656⟩⟩,⟨⟨(R u85 Z1129 85),Z5327,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1977,(R (R Z6428 u52 52) u116 116),Z1977,Z1977⟩,⟨Z2997,(R Z7119 u89 89),Z2997,Z2997⟩,⟨Z3876,(R Z7700 u89 89),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4774,(R (R Z7728 u89 89) u119 119),(R u1 Z41 1)⟩,⟨Z1191,Z5365,Z1191,Z1191⟩,⟨(R Z2027 u119 119),(R Z6530 u89 89),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R Z3051 u115 115),(R Z7148 u119 119),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z308,Z4969,Z7816,Z308⟩,⟨(R u96 Z1445 96),Z5715,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2279 112),Z6723,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3317,(R (R Z7373 u75 75) u119 119),Z3317,Z3317⟩⟩,⟨⟨Z632,Z5072,Z632,Z632⟩,⟨(R u32 Z1632 32),Z6022,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2462 48),(R Z6885 u75 75),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3510,(R (R Z7484 u77 77) u119 119),Z3510,Z3510⟩⟩,⟨⟨(R Z957 u17 17),Z5239,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R Z1870 u116 116),(R Z6294 u77 77),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2781,(R (R Z7022 u52 52) u116 116),Z2781,Z2781⟩,⟨Z3706,(R Z7587 u89 89),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z152,Z4905,(R (R Z7754 u52 52) u116 116),Z152⟩,⟨(R u96 Z1238 96),Z5405,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2070 112),Z6594,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z3130 u53 53) u57 57),Z7165,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z366,Z4994,(R (R (R Z7837 u52 52) u116 116) u119 119),Z366⟩,⟨(R u85 Z1507 85),Z5784,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2315,(R (R Z6764 u75 75) u77 77),Z2315,Z2315⟩,⟨Z3339,(R Z7395 u75 75),Z3339,Z3339⟩⟩,⟨⟨(R u74 Z714 74),Z5137,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1653 96),(R Z6076 u105 105),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2482 112),(R (R Z6928 u75 75) u119 119),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3561,(R (R (R Z7516 u52 52) u89 89) u116 116),Z3561,Z3561⟩⟩,⟨⟨Z1023,Z5262,Z1023,Z1023⟩,⟨Z1929,(R (R (R Z6328 u52 52) u77 77) u116 116),Z1929,Z1929⟩,⟨(R Z2866 u52 52),(R (R Z7071 u77 77) u89 89),(R Z2866 u52 52),(R Z2866 u52 52)⟩,⟨Z3817,Z7611,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4928,(R Z7781 u105 105),(R (R Z188 u66 66) u67 67)⟩,⟨(R Z1330 u10 10),Z5520,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2159 u10 10),(R (R Z6638 u105 105) u119 119),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3164,(R Z7310 u75 75),Z3164,Z3164⟩⟩,⟨⟨(R u74 (R u73 Z489 73) 74),Z5016,(R u74 (R u73 Z489 73) 74),(R u74 (R u73 Z489 73) 74)⟩,⟨(R u96 Z1549 96),Z5859,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2361 48),(R Z6802 u119 119),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3397,(R (R (R Z7417 u52 52) u77 77) u116 116),Z3397,Z3397⟩⟩,⟨⟨(R (R Z772 u75 75) u77 77),Z5183,(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,⟨Z1752,Z6134,Z1752,Z1752⟩,⟨(R u51 (R u49 Z2586 49) 51),(R Z6952 u105 105),(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩,⟨Z3632,(R Z7539 u105 105),Z3632,Z3632⟩⟩,⟨⟨Z1108,Z5293,Z1108,Z1108⟩,⟨Z1959,(R (R Z6380 u52 52) u116 116),Z1959,Z1959⟩,⟨Z2982,(R Z7091 u119 119),Z2982,Z2982⟩,⟨Z3862,(R Z7627 u119 119),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z263,Z4944,(R Z7800 u105 105),Z263⟩,⟨Z1385,Z5648,Z1385,Z1385⟩,⟨(R Z2236 u105 105),(R Z6676 u119 119),(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3222,(R Z7331 u75 75),Z3222,Z3222⟩⟩,⟨⟨(R Z533 u9 9),Z5053,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u32 Z1581 32),Z5958,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2404 48),(R (R Z6857 u52 52) u116 116),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3447,(R (R Z7457 u77 77) u119 119),Z3447,Z3447⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5203,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z6244 u75 75),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z2754,(R Z6984 u89 89),Z2754,Z2754⟩,⟨Z3665,(R (R Z7556 u52 52) u116 116),Z3665,Z3665⟩⟩,⟨⟨Z1137,Z5334,Z1137,Z1137⟩,⟨Z1989,Z6440,Z1989,Z1989⟩,⟨Z3005,(R (R Z7124 u89 89) u119 119),Z3005,Z3005⟩,⟨Z3880,(R (R Z7705 u89 89) u105 105),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4787,(R Z7734 u105 105),(R u1 Z90 1)⟩,⟨(R u32 Z1210 32),Z5373,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2039 48),(R Z6556 u119 119),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3081,(R Z7153 u105 105),Z3081,Z3081⟩⟩,⟨⟨Z322,Z4973,(R (R (R Z7820 u52 52) u105 105) u116 116),Z322⟩,⟨(R u96 Z1452 96),Z5733,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2286 112),Z6728,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3321,(R (R (R (R Z7377 u52 52) u75 75) u105 105) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R Z640 u9 9),Z5080,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1638 32),(R Z6043 u77 77),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2468 48),(R Z6890 u89 89),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3528,Z7493,Z3528,Z3528⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5247,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z6300 u77 77),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2785,(R (R Z7026 u52 52) u116 116),Z2785,Z2785⟩,⟨Z3733,Z7596,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z156,Z4911,(R (R Z7758 u52 52) u116 116),Z156⟩,⟨(R u96 Z1245 96),Z5453,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2084,(R (R Z6607 u52 52) u116 116),Z2084,Z2084⟩,⟨Z3134,(R Z7169 u119 119),Z3134,Z3134⟩⟩,⟨⟨Z378,Z4998,(R (R Z7841 u52 52) u116 116),Z378⟩,⟨(R u32 Z1521 32),Z5801,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2342 u105 105),(R (R (R Z6773 u52 52) u75 75) u116 116),(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨Z3375,(R Z7402 u77 77),Z3375,Z3375⟩⟩,⟨⟨Z735,Z5141,Z735,Z735⟩,⟨(R u96 Z1657 96),(R Z6086 u119 119),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2487 112),(R Z6936 u77 77),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3569,(R Z7520 u89 89),Z3569,Z3569⟩⟩,⟨⟨(R Z1038 u116 116),Z5266,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1937,(R Z6338 u77 77),Z1937,Z1937⟩,⟨(R Z2892 u116 116),(R Z7077 u77 77),(R Z2892 u116 116),(R Z2892 u116 116)⟩,⟨Z3829,(R Z7615 u105 105),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4932,(R (R Z7785 u52 52) u116 116),(R Z192 u67 67)⟩,⟨(R u74 Z1350 74),Z5558,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u74 Z2180 74),(R Z6646 u105 105),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3180,(R (R Z7316 u75 75) u119 119),Z3180,Z3180⟩⟩,⟨⟨(R u74 Z497 74),Z5020,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1559 96),Z5866,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2375 112),Z6810,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3425,(R Z7422 u77 77),Z3425,Z3425⟩⟩,⟨⟨Z777,Z5189,Z777,Z777⟩,⟨(R (R Z1762 u66 66) u97 97),(R (R Z6145 u52 52) u116 116),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u51 (R u49 Z2590 49) 51),Z6957,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,⟨Z3641,Z7543,Z3641,Z3641⟩⟩,⟨⟨(R Z1120 u21 21),Z5303,(R Z1120 u21 21),(R Z1120 u21 21)⟩,⟨Z1967,Z6394,Z1967,Z1967⟩,⟨Z2988,(R Z7096 u89 89),Z2988,Z2988⟩,⟨Z3868,Z7632,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z270,Z4948,(R (R (R Z7804 u52 52) u116 116) u119 119),Z270⟩,⟨(R Z1408 u89 89),Z5666,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u48 Z2243 48),(R Z6692 u119 119),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3259 u119 119),(R (R (R Z7349 u75 75) u89 89) u119 119),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z565,Z5060,Z565,Z565⟩,⟨(R u96 Z1601 96),(R Z5986 u89 89),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2410 48),Z6861,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3454,(R Z7463 u77 77),Z3454,Z3454⟩⟩,⟨⟨Z920,Z5212,Z920,Z920⟩,⟨Z1822,(R Z6256 u75 75),Z1822,Z1822⟩,⟨Z2763,(R (R Z6995 u52 52) u116 116),Z2763,Z2763⟩,⟨Z3671,(R Z7561 u119 119),Z3671,Z3671⟩⟩,⟨⟨Z1147,Z5344,Z1147,Z1147⟩,⟨Z1996,(R Z6496 u89 89),Z1996,Z1996⟩,⟨Z3026,(R Z7130 u105 105),Z3026,Z3026⟩,⟨Z3885,(R Z7711 u89 89),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4843,Z7740,(R u1 Z100 1)⟩,⟨(R u32 Z1218 32),Z5377,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2047 48),Z6570,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z3104 u116 116),(R Z7157 u105 105),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4978,(R Z7825 u105 105),(R (R Z347 u67 67) u69 69)⟩,⟨Z1463,Z5745,Z1463,Z1463⟩,⟨Z2304,Z6735,Z2304,Z2304⟩,⟨Z3325,(R (R (R Z7386 u52 52) u75 75) u116 116),Z3325,Z3325⟩⟩,⟨⟨Z671,Z5100,Z671,Z671⟩,⟨(R u96 Z1645 96),Z6050,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2474 112),(R (R Z6895 u52 52) u116 116),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3534,(R Z7497 u119 119),Z3534,Z3534⟩⟩,⟨⟨Z1001,Z5253,Z1001,Z1001⟩,⟨Z1911,(R Z6311 u77 77),Z1911,Z1911⟩,⟨(R u51 Z2794 51),(R Z7033 u119 119),(R u51 Z2794 51),(R u51 Z2794 51)⟩,⟨Z3760,Z7602,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z161,Z4916,(R Z7769 u105 105),Z161⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5501,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6615 u119 119),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3152,(R (R Z7293 u75 75) u77 77),Z3152,Z3152⟩⟩,⟨⟨Z392,Z5002,Z7847,Z392⟩,⟨(R u32 Z1531 32),Z5813,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R (R Z2347 u77 77) u105 105),(R Z6779 u77 77),(R (R Z2347 u77 77) u105 105),(R (R Z2347 u77 77) u105 105)⟩,⟨Z3385,(R Z7406 u77 77),Z3385,Z3385⟩⟩,⟨⟨Z739,Z5146,Z739,Z739⟩,⟨Z1725,Z6096,Z1725,Z1725⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R Z6941 u77 77),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,⟨Z3613,(R (R Z7525 u52 52) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u85 Z1070 85),Z5271,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1948,Z6350,Z1948,Z1948⟩,⟨Z2946,Z7082,Z2946,Z2946⟩,⟨Z3842,(R (R (R Z7619 u52 52) u116 116) u119 119),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4936,(R Z7791 u119 119),(R u1 Z205 1)⟩,⟨Z1363,Z5583,Z1363,Z1363⟩,⟨Z2189,(R (R (R Z6658 u52 52) u116 116) u119 119),Z2189,Z2189⟩,⟨Z3189,(R (R Z7321 u75 75) u89 89),Z3189,Z3189⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5031,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u32 Z1573 32),Z5871,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2385 112),Z6815,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3433,(R (R (R Z7440 u77 77) u89 89) u119 119),Z3433,Z3433⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5195,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u51 Z1773 51),Z6150,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u113 (R u85 Z2714 85) 113),Z6963,(R u113 (R u85 Z2714 85) 113),(R u113 (R u85 Z2714 85) 113)⟩,⟨Z3649,(R Z7547 u105 105),Z3649,Z3649⟩⟩,⟨⟨(R u85 Z1125 85),Z5309,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1971,Z6418,Z1971,Z1971⟩,⟨Z2993,(R Z7103 u119 119),Z2993,Z2993⟩,⟨Z3872,(R (R Z7693 u89 89) u119 119),Z3872,Z3872⟩⟩⟩,⟨⟨⟨Z293,Z4952,(R Z7808 u119 119),Z293⟩,⟨(R u32 Z1419 32),Z5692,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2255 48),Z6704,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7355 u75 75) u105 105),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u74 Z605 74),Z5064,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1605 96),(R Z6002 u105 105),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2431 112),(R (R Z6869 u52 52) u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3488,(R (R (R Z7474 u52 52) u77 77) u116 116),Z3488,Z3488⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5222,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1846,(R (R (R Z6269 u52 52) u75 75) u116 116),Z1846,Z1846⟩,⟨Z2771,Z7006,Z2771,Z2771⟩,⟨Z3677,Z7566,Z3677,Z3677⟩⟩,⟨⟨(R Z1172 u21 21),Z5353,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z2007,(R (R Z6506 u89 89) u105 105),Z2007,Z2007⟩,⟨Z3035,(R (R Z7139 u52 52) u116 116),Z3035,Z3035⟩,⟨Z4742,(R (R Z7715 u89 89) u105 105),Z4742,Z4742⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z4769,(R (R (R Z7721 u52 52) u89 89) u116 116),(R u1 Z36 1)⟩,⟨(R u85 Z1185 85),Z5360,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2021,(R Z6524 u89 89),Z2021,Z2021⟩,⟨(R Z3047 u115 115),(R Z7145 u105 105),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R Z299 u66 66),Z4966,(R Z7813 u119 119),(R Z299 u66 66)⟩,⟨(R u32 Z1432 32),Z5706,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2273 112),(R Z6715 u75 75),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7367 u75 75),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z626,Z5069,Z626,Z626⟩,⟨(R u32 Z1627 32),(R Z6014 u119 119),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2456 48),Z6875,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3496,(R (R Z7479 u77 77) u119 119),Z3496,Z3496⟩⟩,⟨⟨(R u51 Z943 51),Z5235,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R Z1865 u116 116),(R Z6284 u75 75),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2778,Z7014,Z2778,Z2778⟩,⟨Z3701,(R (R Z7584 u89 89) u119 119),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z141,Z4901,(R (R (R Z7748 u52 52) u105 105) u116 116),Z141⟩,⟨(R u96 Z1232 96),Z5394,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2064 112),(R Z6586 u119 119),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3121,(R (R Z7162 u52 52) u116 116),Z3121,Z3121⟩⟩,⟨⟨Z354,Z4991,(R (R (R Z7833 u52 52) u116 116) u119 119),Z354⟩,⟨Z1482,Z5760,Z1482,Z1482⟩,⟨Z2312,Z6743,Z2312,Z2312⟩,⟨Z3333,(R (R Z7392 u75 75) u119 119),Z3333,Z3333⟩⟩,⟨⟨(R Z694 u10 10),Z5127,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1650 96),Z6066,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2479 112),(R Z6919 u75 75),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3557,(R Z7513 u89 89),Z3557,Z3557⟩⟩,⟨⟨Z1016,Z5259,Z1016,Z1016⟩,⟨Z1924,(R (R Z6323 u77 77) u105 105),Z1924,Z1924⟩,⟨(R Z2861 u52 52),(R (R (R Z7062 u52 52) u75 75) u116 116),(R Z2861 u52 52),(R Z2861 u52 52)⟩,⟨Z3810,(R Z7608 u119 119),Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z185,Z4925,(R (R (R Z7776 u52 52) u105 105) u116 116),Z185⟩,⟨Z1314,Z5508,Z1314,Z1314⟩,⟨Z2142,(R (R (R Z6632 u52 52) u105 105) u116 116),Z2142,Z2142⟩,⟨Z3157,(R (R Z7304 u75 75) u77 77),Z3157,Z3157⟩⟩,⟨⟨Z405,Z5013,Z405,Z405⟩,⟨(R u96 Z1546 96),Z5848,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2352 48),(R Z6799 u105 105),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3393,(R (R Z7412 u77 77) u89 89),Z3393,Z3393⟩⟩,⟨⟨Z749,Z5167,Z749,Z749⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z6126 u89 89),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u113 Z2557 113),Z6949,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3618,(R Z7535 u119 119),Z3618,Z3618⟩⟩,⟨⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),Z5284,(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨Z1956,Z6370,Z1956,Z1956⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7088 u105 105),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,⟨Z3859,Z7624,Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z260,Z4941,(R (R (R Z7797 u52 52) u105 105) u116 116),Z260⟩,⟨Z1379,Z5610,Z1379,Z1379⟩,⟨Z2209,(R (R Z6668 u52 52) u116 116),Z2209,Z2209⟩,⟨Z3208,(R (R Z7328 u75 75) u119 119),Z3208,Z3208⟩⟩,⟨⟨Z530,Z5043,Z530,Z530⟩,⟨(R u32 Z1578 32),Z5951,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2390 112),(R Z6844 u119 119),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3443,(R Z7452 u77 77),Z3443,Z3443⟩⟩,⟨⟨Z883,Z5200,Z883,Z883⟩,⟨Z1796,(R (R Z6234 u75 75) u77 77),Z1796,Z1796⟩,⟨Z2748,Z6968,Z2748,Z2748⟩,⟨Z3660,(R (R (R Z7553 u52 52) u116 116) u119 119),Z3660,Z3660⟩⟩,⟨⟨(R u85 Z1130 85),Z5328,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1981,Z6432,Z1981,Z1981⟩,⟨Z2998,(R Z7120 u89 89),Z2998,Z2998⟩,⟨Z3877,(R (R Z7701 u89 89) u119 119),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4775,(R (R Z7729 u89 89) u119 119),(R u1 Z42 1)⟩,⟨(R Z1199 u119 119),Z5366,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R Z2028 u119 119),(R (R Z6546 u52 52) u116 116),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z3075,Z7149,Z3075,Z3075⟩⟩,⟨⟨Z309,Z4970,Z7817,Z309⟩,⟨(R u96 Z1446 96),Z5716,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2280 112),(R (R Z6725 u52 52) u116 116),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3318,(R Z7374 u75 75),Z3318,Z3318⟩⟩,⟨⟨Z633,Z5074,Z633,Z633⟩,⟨(R u32 Z1633 32),Z6030,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2463 48),(R Z6886 u77 77),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3512,(R (R Z7485 u77 77) u119 119),Z3512,Z3512⟩⟩,⟨⟨Z967,Z5241,Z967,Z967⟩,⟨Z1871,(R Z6295 u77 77),Z1871,Z1871⟩,⟨Z2782,(R (R (R Z7023 u52 52) u116 116) u119 119),Z2782,Z2782⟩,⟨Z3708,Z7589,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z153,Z4907,(R (R (R Z7755 u52 52) u116 116) u119 119),Z153⟩,⟨(R u96 Z1241 96),Z5413,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2071 112),(R Z6602 u105 105),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3131 u53 53) u57 57),Z7166,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z372,Z4995,(R (R (R Z7838 u52 52) u116 116) u119 119),Z372⟩,⟨(R (R Z1515 u77 77) u89 89),Z5785,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨Z2319,(R Z6765 u75 75),Z2319,Z2319⟩,⟨Z3341,(R Z7396 u75 75),Z3341,Z3341⟩⟩,⟨⟨(R u74 Z715 74),Z5138,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1654 96),(R (R Z6078 u52 52) u116 116),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2483 112),(R Z6932 u77 77),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3563,(R Z7517 u89 89),Z3563,Z3563⟩⟩,⟨⟨Z1029,Z5263,Z1029,Z1029⟩,⟨Z1930,(R Z6332 u77 77),Z1930,Z1930⟩,⟨(R (R Z2887 u116 116) u119 119),(R Z7074 u77 77),(R (R Z2887 u116 116) u119 119),(R (R Z2887 u116 116) u119 119)⟩,⟨Z3823,(R (R (R Z7612 u52 52) u105 105) u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4929,(R (R Z7782 u52 52) u116 116),(R (R Z189 u66 66) u67 67)⟩,⟨(R Z1333 u10 10),Z5524,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R Z2161 u10 10),(R (R Z6639 u105 105) u119 119),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨Z3166,(R Z7312 u75 75),Z3166,Z3166⟩⟩,⟨⟨(R u74 (R u73 Z491 73) 74),Z5017,(R u74 (R u73 Z491 73) 74),(R u74 (R u73 Z491 73) 74)⟩,⟨(R u96 Z1556 96),Z5862,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2362 48),Z6803,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3399,(R Z7418 u77 77),Z3399,Z3399⟩⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z5184,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨Z1755,Z6138,Z1755,Z1755⟩,⟨(R u51 (R u49 Z2587 49) 51),(R (R Z6953 u52 52) u116 116),(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩,⟨Z3635,(R (R Z7540 u52 52) u116 116),Z3635,Z3635⟩⟩,⟨⟨Z1114,Z5298,Z1114,Z1114⟩,⟨Z1960,Z6382,Z1960,Z1960⟩,⟨Z2984,Z7092,Z2984,Z2984⟩,⟨Z3863,(R Z7628 u119 119),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z265,Z4945,(R Z7801 u105 105),Z265⟩,⟨Z1395,Z5649,Z1395,Z1395⟩,⟨(R (R Z2237 u75 75) u105 105),Z6680,(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,⟨Z3234,(R (R Z7345 u75 75) u89 89),Z3234,Z3234⟩⟩,⟨⟨(R Z534 u9 9),Z5056,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u32 Z1582 32),(R Z5966 u75 75),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2405 48),Z6858,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3449,(R Z7458 u77 77),Z3449,Z3449⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5205,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1818,(R (R Z6250 u75 75) u89 89),Z1818,Z1818⟩,⟨(R (R Z2756 u50 50) u53 53),(R (R (R Z6986 u52 52) u89 89) u116 116),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3666,(R Z7557 u119 119),Z3666,Z3666⟩⟩,⟨⟨Z1138,Z5337,Z1138,Z1138⟩,⟨Z1990,Z6442,Z1990,Z1990⟩,⟨Z3006,(R Z7125 u89 89),Z3006,Z3006⟩,⟨Z3881,(R (R (R Z7706 u52 52) u89 89) u116 116),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4814,(R (R Z7735 u52 52) u116 116),(R u1 Z91 1)⟩,⟨(R u32 Z1212 32),Z5374,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2041 48),Z6564,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3082,(R (R Z7154 u105 105) u119 119),Z3082,Z3082⟩⟩,⟨⟨Z323,Z4974,(R (R (R Z7821 u52 52) u105 105) u116 116),Z323⟩,⟨(R u96 Z1456 96),Z5738,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2287 112),Z6730,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3322,(R (R (R Z7383 u52 52) u75 75) u116 116),Z3322,Z3322⟩⟩,⟨⟨(R Z641 u9 9),Z5083,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨(R u32 Z1642 32),(R Z6044 u77 77),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2471 48),Z6892,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3530,(R Z7494 u105 105),Z3530,Z3530⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5248,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1896 u33 33) u53 53),(R (R Z6306 u77 77) u89 89),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z2786,(R Z7027 u119 119),Z2786,Z2786⟩,⟨Z3756,(R (R Z7599 u52 52) u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z158,Z4912,(R Z7763 u119 119),Z158⟩,⟨Z1255,Z5459,Z1255,Z1255⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z6608 u52 52) u116 116),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3138,Z7170,Z3138,Z3138⟩⟩,⟨⟨Z379,Z4999,(R (R Z7842 u52 52) u116 116),Z379⟩,⟨(R u32 Z1522 32),Z5807,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R (R Z2343 u77 77) u105 105),(R (R Z6775 u75 75) u119 119),(R (R Z2343 u77 77) u105 105),(R (R Z2343 u77 77) u105 105)⟩,⟨Z3378,(R Z7403 u77 77),Z3378,Z3378⟩⟩,⟨⟨Z736,Z5143,Z736,Z736⟩,⟨(R u96 Z1658 96),(R Z6088 u119 119),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2507 113),(R Z6938 u77 77),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3572,(R Z7521 u89 89),Z3572,Z3572⟩⟩,⟨⟨(R Z1039 u116 116),Z5267,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1943,(R Z6340 u77 77),Z1943,Z1943⟩,⟨(R u113 Z2921 113),(R (R Z7078 u77 77) u119 119),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3830,(R Z7616 u105 105),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4933,(R (R Z7786 u52 52) u116 116),(R u1 Z195 1)⟩,⟨(R u74 Z1353 74),Z5569,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u74 Z2181 74),(R Z6650 u105 105),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3181,(R Z7317 u75 75),Z3181,Z3181⟩⟩,⟨⟨(R u74 Z498 74),Z5028,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1560 96),Z5868,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2376 112),(R Z6811 u105 105),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3427,(R (R Z7435 u77 77) u89 89),Z3427,Z3427⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5192,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R Z6146 u52 52) u116 116),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u51 (R u49 Z2591 49) 51),Z6958,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,⟨Z3644,Z7544,Z3644,Z3644⟩⟩,⟨⟨Z1121,Z5304,Z1121,Z1121⟩,⟨Z1968,Z6398,Z1968,Z1968⟩,⟨Z2989,(R Z7100 u105 105),Z2989,Z2989⟩,⟨Z3869,(R Z7688 u89 89),Z3869,Z3869⟩⟩⟩,⟨⟨⟨Z272,Z4949,(R (R Z7805 u52 52) u116 116),Z272⟩,⟨(R (R Z1409 u75 75) u89 89),Z5671,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R u48 Z2248 48),(R Z6694 u119 119),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3261 u119 119),(R (R Z7350 u75 75) u89 89),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R Z588 u10 10),Z5061,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1602 96),Z5990,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2411 48),(R (R (R Z6863 u52 52) u105 105) u116 116),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3455,(R Z7465 u77 77),Z3455,Z3455⟩⟩,⟨⟨Z922,Z5213,Z922,Z922⟩,⟨(R Z1839 u52 52),(R Z6264 u75 75),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2764,Z7000,Z2764,Z2764⟩,⟨Z3672,(R Z7562 u119 119),Z3672,Z3672⟩⟩,⟨⟨Z1148,Z5345,Z1148,Z1148⟩,⟨Z1997,(R Z6498 u89 89),Z1997,Z1997⟩,⟨Z3029,(R (R Z7131 u52 52) u116 116),Z3029,Z3029⟩,⟨Z3886,(R (R (R (R Z7712 u52 52) u89 89) u105 105) u116 116),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4848,(R Z7741 u105 105),(R u1 Z101 1)⟩,⟨(R u32 Z1219 32),Z5379,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2048 48),(R Z6574 u105 105),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3105,(R (R Z7158 u52 52) u116 116),Z3105,Z3105⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4979,(R (R Z7827 u105 105) u119 119),(R (R Z348 u67 67) u69 69)⟩,⟨Z1466,Z5746,Z1466,Z1466⟩,⟨Z2305,(R Z6737 u89 89),Z2305,Z2305⟩,⟨Z3326,(R (R (R Z7387 u52 52) u75 75) u116 116),Z3326,Z3326⟩⟩,⟨⟨Z679,Z5101,Z679,Z679⟩,⟨(R u96 Z1646 96),(R Z6058 u89 89),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2475 112),Z6896,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3536,Z7498,Z3536,Z3536⟩⟩,⟨⟨Z1010,Z5254,Z1010,Z1010⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z6312 u77 77),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2795,(R Z7054 u75 75),Z2795,Z2795⟩,⟨Z3761,Z7603,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z162,Z4921,(R (R Z7770 u52 52) u116 116),Z162⟩,⟨Z1307,Z5502,Z1307,Z1307⟩,⟨Z2136,Z6618,Z2136,Z2136⟩,⟨Z3153,(R (R Z7294 u75 75) u77 77),Z3153,Z3153⟩⟩,⟨⟨Z400,Z5004,(R Z7849 u119 119),Z400⟩,⟨(R u32 Z1532 32),Z5815,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2348,(R Z6785 u77 77),Z2348,Z2348⟩,⟨Z3386,(R (R Z7407 u77 77) u119 119),Z3386,Z3386⟩⟩,⟨⟨Z740,Z5147,Z740,Z740⟩,⟨Z1727,(R Z6106 u75 75),Z1727,Z1727⟩,⟨(R u113 Z2553 113),(R (R Z6942 u77 77) u119 119),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3614,Z7529,Z3614,Z3614⟩⟩,⟨⟨(R u85 Z1072 85),Z5272,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1950,Z6352,Z1950,Z1950⟩,⟨Z2958,(R Z7084 u89 89),Z2958,Z2958⟩,⟨Z3847,(R (R Z7620 u52 52) u116 116),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4937,(R Z7792 u119 119),(R u1 Z207 1)⟩,⟨Z1372,Z5586,Z1372,Z1372⟩,⟨Z2200,(R (R (R Z6660 u52 52) u116 116) u119 119),Z2200,Z2200⟩,⟨Z3190,(R Z7323 u75 75),Z3190,Z3190⟩⟩,⟨⟨Z517,Z5033,Z517,Z517⟩,⟨(R u32 Z1574 32),Z5872,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2386 112),(R Z6830 u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3434,(R Z7445 u77 77),Z3434,Z3434⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5196,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u51 Z1775 51),(R Z6154 u119 119),(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u113 Z2724 113),(R Z6964 u105 105),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3651,(R (R Z7548 u105 105) u119 119),Z3651,Z3651⟩⟩,⟨⟨(R u85 Z1126 85),Z5312,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1972,(R Z6422 u105 105),Z1972,Z1972⟩,⟨Z2994,Z7104,Z2994,Z2994⟩,⟨Z3873,(R Z7695 u89 89),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4956,Z7809,(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1425 32),Z5694,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2259 48),Z6706,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z7356 u52 52) u75 75) u116 116),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u74 Z606 74),Z5065,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1606 96),(R Z6004 u105 105),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2432 112),(R (R (R Z6870 u52 52) u116 116) u119 119),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3489,(R (R (R (R Z7475 u52 52) u77 77) u116 116) u119 119),Z3489,Z3489⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5223,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1848,(R (R (R Z6270 u52 52) u75 75) u116 116),Z1848,Z1848⟩,⟨Z2774,(R Z7009 u105 105),Z2774,Z2774⟩,⟨Z3679,(R Z7579 u89 89),Z3679,Z3679⟩⟩,⟨⟨(R Z1174 u21 21),Z5355,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨Z2010,(R (R (R Z6510 u52 52) u89 89) u116 116),Z2010,Z2010⟩,⟨Z3037,Z7140,Z3037,Z3037⟩,⟨Z4745,(R (R Z7717 u89 89) u105 105),Z4745,Z4745⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31690 ok31690)
