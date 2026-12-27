import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s32493 : Store4 := (node (node (node (node (node (node (lf 106505) (lf 3490121) (lf 106505) (lf 106505)) (node (lf 163831125229611) (lf 9372062976718496792620) (lf 163831125229611) (lf 163831125229611)) (node (lf 57730333745221) (lf 91268860657676) (lf 57730333745221) (lf 57730333745221)) (lf 1990885)) (node (node (lf 13892722831) (lf 3539325) (lf 13892722831) (lf 13892722831)) (node (lf 16174686377) (lf 9372081014206750490710) (lf 16174686377) (lf 16174686377)) (node (lf 5436448785) (lf 135249997512726) (lf 5436448785) (lf 5436448785)) (lf 68727597867061)) (node (node (lf 963870386419859607) (lf 6346391615862070296604) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 3825655833) (lf 765700457405693974) (lf 3825655833) (lf 3825655833)) (node (lf 1108007568621101266) (lf 11140956198) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 139105067032763)) (node (node (lf 34636696838159) (lf 7527109338470707314718) (lf 34636696838159) (lf 34636696838159)) (node (lf 12685058221) (lf 141301337882706) (lf 12685058221) (lf 12685058221)) (node (lf 6241869901) (lf 16778215528) (lf 6241869901) (lf 6241869901)) (lf 3440913))) (node (node (node (lf 91269532598408) (lf 3342675) (lf 91269532598408) (lf 91269532598408)) (node (lf 97318390292645) (lf 9150548930943806783542) (lf 97318390292645) (lf 97318390292645)) (node (lf 181425459003467) (lf 945832894541742092) (lf 181425459003467) (lf 181425459003467)) (lf 66528037642281)) (node (node (lf 44531361882121) (lf 6420178585559972954128) (lf 44531361882121) (lf 44531361882121)) (node (lf 29140480991253) (lf 801729253485199368) (lf 29140480991253) (lf 29140480991253)) (node (lf 1522266157846528083) (lf 801725403047018522) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 9298276040563618513076)) (node (node (lf 7969822190145161576596) (lf 6641602571436743295004) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16711622809) (lf 10335821850) (lf 16711622809) (lf 16711622809)) (node (lf 8120901657) (lf 11409358890) (lf 8120901657) (lf 8120901657)) (lf 68727732019261)) (node (node (lf 8191210140627843072142) (lf 9371909846634584522782) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819325087) (lf 5534662808028219293704) (lf 12819325087) (lf 12819325087)) (node (lf 16980353229) (lf 1126034055449444456) (lf 16980353229) (lf 16980353229)) (lf 3391773))) (node (node (node (lf 110511187435657) (lf 3178861) (lf 110511187435657) (lf 110511187435657)) (node (lf 11142112670088899641358) (lf 8855419042361449857082) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 100344827939109294114897932) (lf 9530310670) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1639378441399271468)) (node (node (lf 1220629) (lf 9371765723749927010320) (lf 1220629) (lf 1220629)) (node (lf 134702859460773) (lf 1157509776025010188) (lf 134702859460773) (lf 134702859460773)) (node (lf 102762974726248130400632852) (lf 107763145932836) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 136905775308983)) (node (node (lf 119857371906203) (lf 9150422815860589019164) (lf 119857371906203) (lf 119857371906203)) (node (lf 103916399583387) (lf 141298385125414) (lf 103916399583387) (lf 103916399583387)) (node (lf 67626341195803) (lf 134152364916786) (lf 67626341195803) (lf 67626341195803)) (lf 14093889002893577273406)) (node (node (lf 125906229502117) (lf 9372062974519473537064) (lf 125906229502117) (lf 125906229502117)) (node (lf 96718788214909369626001440) (lf 9002704737087451774984) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 17114587355) (lf 3522857))) (node (node (node (lf 112711552966797) (lf 3424633) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719401) (lf 9298276015816687157320) (lf 3288719401) (lf 3288719401)) (node (lf 52232104534031) (lf 107762072190996) (lf 52232104534031) (lf 52232104534031)) (lf 111225898279994892218925104)) (node (node (lf 30238650343447) (lf 7600770210677578252312) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802102669491) (lf 1157560353694859278) (lf 135802102669491) (lf 135802102669491)) (node (lf 9003002018649834406036) (lf 765703203097755686) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 9445854497302812229816)) (node (node (lf 121506572230805) (lf 6420241643651337650206) (lf 121506572230805) (lf 121506572230805)) (node (lf 9224227824150619963546) (lf 141300398391364) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122610245066907) (lf 945863680867319876) (lf 122610245066907) (lf 122610245066907)) (lf 2105593)) (node (node (lf 89464347826477860678565896) (lf 7379535393577343860780) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 9445588753034933305504) (lf 9127657480) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1827037) (lf 3326259)))) (node (node (node (node (lf 172045) (lf 3260747) (lf 172045) (lf 172045)) (node (lf 1053944579064430763) (lf 9372026949020989390894) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 99135754527527676485861384) (lf 9224137725765430362124) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16443547813)) (node (node (lf 11745353871) (lf 3473791) (lf 11745353871) (lf 11745353871)) (node (lf 168229171789875) (lf 9372063014101892137072) (lf 168229171789875) (lf 168229171789875)) (node (lf 14027448525) (lf 7748371185964799000602) (lf 14027448525) (lf 14027448525)) (lf 1675407238955171892)) (node (node (lf 84628054144109948558278664) (lf 6862900449926877265948) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 3825541145) (lf 1157536164975558678) (lf 3825541145) (lf 3825541145)) (node (lf 1108007568621101206) (lf 7748542329347709157414) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 138005018534075)) (node (node (lf 86441664369572614550798350) (lf 8043618172535514284062) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 16980091053) (lf 135247849914401) (lf 16980091053) (lf 16980091053)) (node (lf 8389369941) (lf 137455463252086) (lf 8389369941) (lf 8389369941)) (lf 3211543))) (node (node (node (lf 4899151881) (lf 3424599) (lf 4899151881) (lf 4899151881)) (node (lf 103915460059277) (lf 7527172404258653405242) (lf 103915460059277) (lf 103915460059277)) (node (lf 129207314800843) (lf 81373390077966) (lf 129207314800843) (lf 129207314800843)) (lf 1925323)) (node (node (lf 82209907429036952849072136) (lf 7895918111459421437968) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 93091568025198314593222676) (lf 909815644542287880) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 120410953392339) (lf 115459056353306) (lf 120410953392339) (lf 120410953392339)) (lf 9298276040562678857908)) (node (node (lf 32437673631771) (lf 6862999529118679597084) (lf 32437673631771) (lf 32437673631771)) (node (lf 34638576115755) (lf 1157559254988521498) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564384921) (lf 137450362978346) (lf 14564384921) (lf 14564384921)) (lf 114852675792886373586534460)) (node (node (lf 270361) (lf 9371927861033094037534) (lf 270361) (lf 270361)) (node (lf 17114325175) (lf 7748272096877392019464) (lf 17114325175) (lf 17114325175)) (lf 6376087639) (lf 3522845))) (node (node (node (lf 1155085) (lf 3408241) (lf 1155085) (lf 1155085)) (node (lf 11879702695) (lf 9150666026733141884986) (lf 11879702695) (lf 11879702695)) (node (lf 112713566560397) (lf 1098956382189453326) (lf 112713566560397) (lf 112713566560397)) (lf 16174932143)) (node (node (lf 46732801155093) (lf 8043708236831480463376) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759956) (lf 141296640262156) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510330785989) (lf 11006738468) (lf 121510330785989) (lf 121510330785989)) (lf 1144050661371822294)) (node (node (lf 1286173) (lf 8043699236229295472668) (lf 1286173) (lf 1286173)) (node (lf 105015911276699) (lf 17248370730) (lf 105015911276699) (lf 105015911276699)) (node (lf 67626072629275) (lf 945853785262669874) (lf 67626072629275) (lf 67626072629275)) (lf 17114816703)) (node (node (lf 125356406571173) (lf 6715425585324827770924) (lf 125356406571173) (lf 125356406571173)) (node (lf 1564833) (lf 6567788562548890320904) (lf 1564833) (lf 1564833)) (lf 14967038111) (lf 3260715))) (node (node (node (lf 112161730035853) (lf 3539321) (lf 112161730035853) (lf 112161730035853)) (node (lf 7583703085) (lf 9150666036628746534988) (lf 7583703085) (lf 7583703085)) (node (lf 114912858300559) (lf 134150351650836) (lf 114912858300559) (lf 114912858300559)) (lf 16846332147)) (node (node (lf 1252047977422454807) (lf 7822194189957278826520) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 135802505322675) (lf 693635715132768276) (lf 135802505322675) (lf 135802505322675)) (node (lf 1761367) (lf 7231925408891845099558) (lf 1761367) (lf 1761367)) (lf 69827377979483)) (node (node (lf 121506572181645) (lf 8043555122140730982430) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094124085) (lf 17248632906) (lf 4094124085) (lf 4094124085)) (node (lf 138003407855819) (lf 115462277578826) (lf 138003407855819) (lf 138003407855819)) (lf 3318163)) (node (node (lf 97318121808009) (lf 9371783753541599313964) (lf 97318121808009) (lf 97318121808009)) (node (lf 5704851525) (lf 137448081276936) (lf 5704851525) (lf 5704851525)) (lf 1826977) (lf 3350935)))) (node (node (node (node (lf 565269) (lf 3490125) (lf 565269) (lf 565269)) (node (lf 1417261) (lf 7527172400960118521908) (lf 1417261) (lf 1417261)) (node (lf 972891882211803272) (lf 111060070252556) (lf 972891882211803272) (lf 972891882211803272)) (lf 860199)) (node (node (lf 927837191354318991) (lf 6420151563962208682000) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 133603213631667) (lf 88520619204628) (lf 133603213631667) (lf 133603213631667)) (node (lf 14027432137) (lf 91269800181786) (lf 14027432137) (lf 14027432137)) (lf 139104933028053)) (node (node (lf 84122774184073) (lf 7895918118056491204636) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416639145) (lf 1098966829831716886) (lf 12416639145) (lf 12416639145)) (node (lf 5973401673) (lf 9076743931454231822374) (lf 5973401673) (lf 5973401673)) (lf 9372081034555501002938)) (node (node (lf 122606218076311) (lf 9371783745845017919518) (lf 122606218076311) (lf 122606218076311)) (node (lf 4228341791) (lf 141303619682412) (lf 4228341791) (lf 4228341791)) (node (lf 8389369885) (lf 1126010965705162826) (lf 8389369885) (lf 8389369885)) (lf 3490073))) (node (node (node (lf 40134926082057) (lf 3318163) (lf 40134926082057) (lf 40134926082057)) (node (lf 792728653582860428) (lf 9371846811632964010042) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 128657491853515) (lf 90169483231246) (lf 128657491853515) (lf 128657491853515)) (lf 15772246187)) (node (node (lf 114908697059469) (lf 7379472327789397770256) (lf 114908697059469) (lf 114908697059469)) (node (lf 103915996995733) (lf 141296371859464) (lf 103915996995733) (lf 103915996995733)) (node (lf 133055538430163) (lf 135250265948186) (lf 133055538430163) (lf 133055538430163)) (lf 8121147479)) (node (node (lf 1270046982769180699) (lf 8043600157037493141532) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 67623924949019) (lf 17248321572) (lf 67623924949019) (lf 67623924949019)) (node (lf 16711885001) (lf 107764085456946) (lf 16711885001) (lf 16711885001)) (lf 1153060609606975708)) (node (node (lf 1319065) (lf 6641602578033813061672) (lf 1319065) (lf 1319065)) (node (lf 9371806279240076607646) (lf 81372987424776) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 6376054863) (lf 3473695))) (node (node (node (lf 42333143965709) (lf 3506545) (lf 42333143965709) (lf 42333143965709)) (node (lf 11745452199) (lf 9150503904843137646664) (lf 11745452199) (lf 11745452199)) (node (lf 990906280989769924) (lf 84672327663636) (lf 990906280989769924) (lf 990906280989769924)) (lf 139654084772046)) (node (node (lf 117110136316053) (lf 5829873772398985314328) (lf 117110136316053) (lf 117110136316053)) (node (lf 1499191) (lf 725160913396727822) (lf 1499191) (lf 1499191)) (node (lf 134704470319253) (lf 7748542328248197529636) (lf 134704470319253) (lf 134704470319253)) (lf 1144050111280234678)) (node (node (lf 33537051025421) (lf 8855419025868775440412) (lf 33537051025421) (lf 33537051025421)) (node (lf 138001528610971) (lf 17248436274) (lf 138001528610971) (lf 138001528610971)) (node (lf 121510733439179) (lf 111063828348996) (lf 121510733439179) (lf 121510733439179)) (lf 9445881521099733975230)) (node (node (lf 100617059377319) (lf 7600869300864496861228) (lf 100617059377319) (lf 100617059377319)) (node (lf 1548449) (lf 7231925392399170682888) (lf 1548449) (lf 1548449)) (lf 778333) (lf 3506477))) (node (node (node (lf 43432789811215) (lf 3244411) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879702701) (lf 9372062994310682837068) (lf 11879702701) (lf 11879702701)) (node (lf 999913480378728590) (lf 90170020102166) (lf 999913480378728590) (lf 999913480378728590)) (lf 16577880275)) (node (node (lf 100615985504407) (lf 8043618169236979400728) (lf 100615985504407) (lf 100615985504407)) (node (lf 135801968320663) (lf 747686058761961492) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215151126) (lf 9076599816266155704358) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1702429936701104218)) (node (node (lf 8117414157133615890572) (lf 8043591150937750011934) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8389107765) (lf 2105452) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956933029675210) (lf 137452510462026) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3482023)) (node (node (lf 792726454291169416) (lf 8855337969871575646252) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 125907840344261) (lf 7231790286609372577804) (lf 125907840344261) (lf 125907840344261)) (lf 1810593) (lf 3473729)))) (node (node (node (node (lf 1368201) (lf 3195219) (lf 1368201) (lf 1368201)) (node (lf 59926403964941) (lf 8043618185729653817398) (lf 59926403964941) (lf 59926403964941)) (node (lf 972891882211803272) (lf 134149814779916) (lf 972891882211803272) (lf 972891882211803272)) (lf 7584161833)) (node (node (lf 44531361898509) (lf 5829873768000938803216) (lf 44531361898509) (lf 44531361898509)) (node (lf 133053390684339) (lf 666607520298729480) (lf 133053390684339) (lf 133053390684339)) (node (lf 14027399313) (lf 7231889373497756303386) (lf 14027399313) (lf 14027399313)) (lf 139104664461525)) (node (node (lf 119307280490633) (lf 9297870667660967264284) (lf 119307280490633) (lf 119307280490633)) (node (lf 12416622745) (lf 738678859909857306) (lf 12416622745) (lf 12416622745)) (node (lf 8120901717) (lf 107763548586026) (lf 8120901717) (lf 8120901717)) (lf 2072701)) (node (node (lf 7010483411371519295630) (lf 9371864810638310735902) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4228243487) (lf 5460866824533992112136) (lf 4228243487) (lf 4228243487)) (node (lf 14832853149) (lf 1126015363751673938) (lf 14832853149) (lf 14832853149)) (lf 3277083))) (node (node (node (lf 11342651529) (lf 3473761) (lf 11342651529) (lf 11342651529)) (node (lf 1433647) (lf 7896134307331279798330) (lf 1433647) (lf 1433647)) (node (lf 42336231399437) (lf 7231925395697705566222) (lf 42336231399437) (lf 42336231399437)) (lf 68726792233005)) (node (node (lf 7674566190327676371080) (lf 9150359758868735950864) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 101716973625493) (lf 1157503178955145228) (lf 101716973625493) (lf 101716973625493)) (node (lf 46734814781461) (lf 7231871364596804927524) (lf 46734814781461) (lf 46734814781461)) (lf 140204444672243)) (node (node (lf 120407194837147) (lf 7822257242551085383708) (lf 120407194837147) (lf 120407194837147)) (node (lf 94905178124558541550665754) (lf 1157562554194542628) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1794139) (lf 9076680887656518287410) (lf 1794139) (lf 1794139)) (lf 1153060609204125884)) (node (node (lf 1315079681447624741) (lf 7527172394363048755240) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 499761) (lf 9002686722688942260232) (lf 499761) (lf 499761)) (lf 6375989279) (lf 3227941))) (node (node (node (lf 42334217805837) (lf 3309941) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226791) (lf 9371909869724328706120) (lf 12819226791) (lf 12819226791)) (node (lf 990904631520952460) (lf 93468420816916) (lf 990904631520952460) (lf 990904631520952460)) (lf 139653681889454)) (node (node (lf 116560313385109) (lf 8043483061248158040088) (lf 116560313385109) (lf 116560313385109)) (node (lf 65424633258007) (lf 1157536164438687758) (lf 65424633258007) (lf 65424633258007)) (node (lf 134705007206549) (lf 6567806593440074252326) (lf 134705007206549) (lf 134705007206549)) (lf 113643749955258445950812216)) (node (node (lf 85837127663781805736280076) (lf 9150666010240467468316) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 138001260044443) (lf 1157562555134066738) (lf 138001260044443) (lf 138001260044443)) (node (lf 121510733373595) (lf 134153572876356) (lf 121510733373595) (lf 121510733373595)) (lf 1056889)) (node (node (lf 100067236446375) (lf 8855247897879028072492) (lf 100067236446375) (lf 100067236446375)) (node (lf 2105529) (lf 107761266884616) (lf 2105529) (lf 2105529)) (lf 761945) (lf 3195187))) (node (node (node (lf 1216014782356914191) (lf 3391869) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 11879686313) (lf 9372026969911710318676) (lf 11879686313) (lf 11879686313)) (node (lf 7583965263) (lf 107762206408726) (lf 7583965263) (lf 7583965263)) (lf 16309182643)) (node (node (lf 118209782161559) (lf 9372026936926361485336) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076626847213796245654) (lf 141297177133076) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415255) (lf 9224254833649393369126) (lf 135804250415255) (lf 135804250415255)) (lf 140204713140467)) (node (node (lf 52228882915351) (lf 7896026205547059920926) (lf 52228882915351) (lf 52228882915351)) (node (lf 12685107381) (lf 17249026170) (lf 12685107381) (lf 12685107381)) (node (lf 9224362949183415074970) (lf 137453047332946) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3162383)) (node (node (lf 1400875) (lf 8855419034664868462636) (lf 1400875) (lf 1400875)) (node (lf 125358554284229) (lf 9224038646573628030988) (lf 125358554284229) (lf 125358554284229)) (lf 2105553) (lf 3293509))))) (node (node (node (node (node (lf 172041) (lf 3539273) (lf 172041) (lf 172041)) (node (lf 102816082665643) (lf 9372080991117006307372) (lf 102816082665643) (lf 102816082665643)) (node (lf 57729259970569) (lf 93467883945996) (lf 57729259970569) (lf 57729259970569)) (lf 1990891)) (node (node (lf 96217938927759) (lf 3359103) (lf 96217938927759) (lf 96217938927759)) (node (lf 16174686353) (lf 9150666044325327929434) (lf 16174686353) (lf 16174686353)) (node (lf 7583965257) (lf 137449020801046) (lf 7583965257) (lf 7583965257)) (lf 66528305913909)) (node (node (lf 1253401) (lf 6420178592157042720796) (lf 1253401) (lf 1253401)) (node (lf 8120639543) (lf 1157518572789252118) (lf 8120639543) (lf 8120639543)) (node (lf 999917878962176150) (lf 134151559610406) (lf 999917878962176150) (lf 999917878962176150)) (lf 140204578857179)) (node (node (lf 52231030431767) (lf 7600896314765679738910) (lf 52231030431767) (lf 52231030431767)) (node (lf 12685058205) (lf 1157559258746617938) (lf 12685058205) (lf 12685058205)) (node (lf 8389369947) (lf 16509747308) (lf 8389369947) (lf 8389369947)) (lf 3457297))) (node (node (node (lf 1122313) (lf 3391829) (lf 1122313) (lf 1122313)) (node (lf 97318390292621) (lf 9372026953419035902006) (lf 97318390292621) (lf 97318390292621)) (node (lf 181425459019851) (lf 9002956940865608237068) (lf 181425459019851) (lf 181425459019851)) (lf 62129453998121)) (node (node (lf 44533509398537) (lf 6862900443329807499280) (lf 44533509398537) (lf 44533509398537)) (node (lf 64324987412517) (lf 10805641224) (lf 64324987412517) (lf 64324987412517)) (node (lf 185823237144659) (lf 107762474844186) (lf 185823237144659) (lf 185823237144659)) (lf 9298276040563618382004)) (node (node (lf 7969822190145161576584) (lf 6862963500321660567580) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 9150418326558640242840) (lf 1157536165243994138) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14564384981) (lf 11409391658) (lf 14564384981) (lf 14564384981)) (lf 68727329366077)) (node (node (lf 1318945) (lf 8855419026968287068190) (lf 1318945) (lf 1318945)) (node (lf 17114325179) (lf 5682236760618164142088) (lf 17114325179) (lf 17114325179)) (node (lf 14832738461) (lf 1126035154961088616) (lf 14832738461) (lf 14832738461)) (lf 3440925))) (node (node (node (lf 110512261177481) (lf 3244397) (lf 110512261177481) (lf 110512261177481)) (node (lf 97318524510375) (lf 9150566947541339553850) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912724082885) (lf 135249460641806) (lf 114912724082885) (lf 114912724082885)) (lf 17114734827)) (node (node (lf 1946361877) (lf 7896044212248988041232) (lf 1946361877) (lf 1946361877)) (node (lf 134702322458773) (lf 1157516373094875148) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400518164) (lf 111061680865316) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 140204310421719)) (node (node (lf 981886983952629915) (lf 9297996768450533867548) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 138001394393259) (lf 1157560355305472038) (lf 138001394393259) (lf 138001394393259)) (node (lf 67626072694859) (lf 135251876560946) (lf 67626072694859) (lf 67626072694859)) (lf 14093889002893308837950)) (node (node (lf 98967590600869) (lf 9372080988917983051816) (lf 98967590600869) (lf 98967590600869)) (node (lf 1564861) (lf 6125057697579801018376) (lf 1564861) (lf 1564861)) (lf 14967070879) (lf 3162411))) (node (node (node (lf 94568470151309) (lf 3449251) (lf 94568470151309) (lf 94568470151309)) (node (lf 3288719377) (lf 9372062992111659581512) (lf 3288719377) (lf 3288719377)) (node (lf 1504253957957607498) (lf 111060607123476) (lf 1504253957957607498) (lf 1504253957957607498)) (lf 16174948529)) (node (node (lf 47830836387863) (lf 8043492068447412797464) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802102669479) (lf 1157562552718147598) (lf 135802102669479) (lf 135802102669479)) (node (lf 9002984002601856041108) (lf 765703203366191142) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1153058410315055288)) (node (node (lf 103914386186381) (lf 6641602572536254922782) (lf 103914386186381) (lf 103914386186381)) (node (lf 9224218816401005428890) (lf 1157559257807093828) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 138003676356811) (lf 107759388131396) (lf 138003676356811) (lf 138003676356811)) (lf 2105585)) (node (node (lf 97318121824421) (lf 7527109346167288709164) (lf 97318121824421) (lf 97318121824421)) (node (lf 1613893) (lf 9127690248) (lf 1613893) (lf 1613893)) (lf 1827033) (lf 3391797)))) (node (node (node (node (lf 303117) (lf 3293515) (lf 303117) (lf 303117)) (node (lf 128654538801323) (lf 9371765743541136310324) (lf 128654538801323) (lf 128654538801323)) (node (lf 114912455598217) (lf 97865930522636) (lf 114912455598217) (lf 114912455598217)) (lf 15369543845)) (node (node (lf 13892837519) (lf 3506559) (lf 13892837519) (lf 13892837519)) (node (lf 168229171806259) (lf 9372081028500401651824) (lf 168229171806259) (lf 168229171806259)) (node (lf 14027448521) (lf 9224110711864247484442) (lf 14027448521) (lf 14027448521)) (lf 139104664576213)) (node (node (lf 84628054252200188107210772) (lf 7526983236581629083676) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8120639529) (lf 141297311350806) (lf 8120639529) (lf 8120639529)) (node (lf 1108007568553951382) (lf 9224281855247157641254) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 138004481663163)) (node (node (lf 86441664369572614550765582) (lf 8855274911780210950174) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 16980091037) (lf 141303753916520) (lf 16980091037) (lf 16980091037)) (node (lf 6241820701) (lf 945866979402203210) (lf 6241820701) (lf 6241820701)) (lf 3408153))) (node (node (node (lf 22541666230281) (lf 3539287) (lf 22541666230281) (lf 22541666230281)) (node (lf 97318390243469) (lf 8043681238323460374586) (lf 97318390243469) (lf 97318390243469)) (node (lf 1053962173398221003) (lf 82472901722126) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 1925291)) (node (node (lf 82209907429036952849055752) (lf 8043492064049366286352) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 101716973740197) (lf 945844441561317384) (lf 101716973740197) (lf 101716973740197)) (node (lf 133605361361107) (lf 10335617050) (lf 133605361361107) (lf 133605361361107)) (lf 2023543)) (node (node (lf 50029859676187) (lf 8043591149838238384156) (lf 50029859676187) (lf 50029859676187)) (node (lf 67624193450011) (lf 1157562553523453978) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564368585) (lf 909820590197129258) (lf 14564368585) (lf 14564368585)) (lf 139105067245757)) (node (node (lf 270353) (lf 9150666011339979096094) (lf 270353) (lf 270353)) (node (lf 12819226783) (lf 9002650693891923230728) (lf 12819226783) (lf 12819226783)) (lf 6376087631) (lf 3359007))) (node (node (node (lf 1946296333) (lf 3441009) (lf 1946296333) (lf 1946296333)) (node (lf 11879702671) (lf 9372026955618059157562) (lf 11879702671) (lf 11879702671)) (node (lf 121509793849485) (lf 7231799298206673846292) (lf 121509793849485) (lf 121509793849485)) (lf 17114685647)) (node (node (lf 46732801187861) (lf 9372026932528314974224) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002839869819446395028) (lf 141296640294924) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510330785941) (lf 134151425392676) (lf 121510330785941) (lf 121510330785941)) (lf 1144050661371822262)) (node (node (lf 15944730714125) (lf 9371864809538799108124) (lf 15944730714125) (lf 15944730714125)) (node (lf 138001528610995) (lf 141298653528106) (lf 138001528610995) (lf 138001528610995)) (node (lf 104575551798932480008470554) (lf 97863783481394) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 17114783967)) (node (node (lf 1368103) (lf 6862999537914772619308) (lf 1368103) (lf 1368103)) (node (lf 2105535) (lf 7231871349203642138632) (lf 2105535) (lf 2105535)) (lf 17114587343) (lf 3309867))) (node (node (node (lf 918828892453732493) (lf 3162491) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3288670225) (lf 9298239989218691383372) (lf 3288670225) (lf 3288670225)) (node (lf 14027448463) (lf 135249863294996) (lf 14027448463) (lf 14027448463)) (lf 16443662547)) (node (node (lf 1252047979033067543) (lf 7600842268271616311320) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 135801968418983) (lf 1157509776561881108) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426915254355) (lf 97867675353126) (lf 65426915254355) (lf 65426915254355)) (lf 69827377979451)) (node (node (lf 8117288054694580748428) (lf 6862972508620426952734) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4094124061) (lf 17248698450) (lf 4094124061) (lf 4094124061)) (node (lf 120410684874907) (lf 13556842570) (lf 120410684874907) (lf 120410684874907)) (lf 3350935)) (node (node (lf 101716168319113) (lf 7527172396562072010796) (lf 101716168319113) (lf 101716168319113)) (node (lf 5704884293) (lf 1107960283043528712) (lf 5704884293) (lf 5704884293)) (lf 1810649) (lf 3375425)))) (node (node (node (node (lf 565285) (lf 3359055) (lf 565285) (lf 565285)) (node (lf 24741897609229) (lf 9371864822732938641460) (lf 24741897609229) (lf 24741897609229)) (node (lf 114362699776136) (lf 115458116829196) (lf 114362699776136) (lf 114362699776136)) (lf 974887)) (node (node (lf 1187857) (lf 6715299469142098378768) (lf 1187857) (lf 1187857)) (node (lf 102266796671155) (lf 17247830049) (lf 102266796671155) (lf 102266796671155)) (node (lf 16174948557) (lf 7453232287984164061210) (lf 16174948557) (lf 16174948557)) (lf 139104933028021)) (node (node (lf 101715094462613) (lf 8043492070646436053020) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416639129) (lf 1157559254720086038) (lf 12416639129) (lf 12416639129)) (node (lf 8120901719) (lf 9224317884044176670758) (lf 8120901719) (lf 8120901719)) (lf 9372081034554964132026)) (node (node (lf 105014032031887) (lf 8043681222930297585694) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523341883) (lf 141303753916524) (lf 8523341883) (lf 8523341883)) (node (lf 14832853205) (lf 115455969525842) (lf 14832853205) (lf 14832853205)) (lf 3522841))) (node (node (node (lf 10268844169) (lf 3375457) (lf 10268844169) (lf 10268844169)) (node (lf 846773498580123788) (lf 8043699252721969889338) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 128657491869899) (lf 91268994875406) (lf 128657491869899) (lf 128657491869899)) (lf 68727060930637)) (node (node (lf 97316510998665) (lf 7895981161854204739600) (lf 97316510998665) (lf 97316510998665)) (node (lf 99517816152213) (lf 1157559253780561928) (lf 99517816152213) (lf 99517816152213)) (node (lf 133055538446547) (lf 137449289236506) (lf 133055538446547) (lf 133055538446547)) (lf 8121147447)) (node (node (lf 1270064576834273307) (lf 9371765730346996776988) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 67623924883483) (lf 909817295487451172) (lf 67623924883483) (lf 67623924883483)) (node (lf 14564270233) (lf 882803390479368242) (lf 14564270233) (lf 14564270233)) (lf 1153060609606975676)) (node (node (lf 1319057) (lf 6862963506918730334248) (lf 1319057) (lf 1319057)) (node (lf 516153) (lf 7231799291609604079624) (lf 516153) (lf 516153)) (lf 8523604055) (lf 3490079))) (node (node (node (lf 42334217707533) (lf 3539313) (lf 42334217707533) (lf 42334217707533)) (node (lf 105015105904783) (lf 9298077857433082495048) (lf 105015105904783) (lf 105015105904783)) (node (lf 8117504253868195217548) (lf 90169885884436) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 139654084772014)) (node (node (lf 117110136348821) (lf 6715317487938654404632) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638307680295) (lf 1157507577135939598) (lf 34638307680295) (lf 34638307680295)) (node (lf 119311307415701) (lf 9224281854147646013476) (lf 119311307415701) (lf 119311307415701)) (lf 2039929)) (node (node (lf 51129237069837) (lf 9150566931048665137180) (lf 51129237069837) (lf 51129237069837)) (node (lf 102816351084699) (lf 141299190399026) (lf 102816351084699) (lf 102816351084699)) (node (lf 138003542139091) (lf 115461874925636) (lf 138003542139091) (lf 138003542139091)) (lf 2105473)) (node (node (lf 11745435815) (lf 7822230229749414133804) (lf 11745435815) (lf 11745435815)) (node (lf 2105533) (lf 97865662087176) (lf 2105533) (lf 2105533)) (lf 778329) (lf 3359023))) (node (node (node (lf 43433863553039) (lf 3277179) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879702697) (lf 9372081008709192351820) (lf 11879702697) (lf 11879702697)) (node (lf 1712209) (lf 91269531746326) (lf 1712209) (lf 1712209)) (lf 16577880243)) (node (node (lf 118208171548823) (lf 9371846792941266337816) (lf 118208171548823) (lf 118208171548823)) (node (lf 7010591510958326464662) (lf 1157516373631746068) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12618104422856315822102) (lf 9224173768856100552742) (lf 12618104422856315822102) (lf 12618104422856315822102)) (lf 1702429936701104186)) (node (node (lf 1302559) (lf 9297969747952281223198) (lf 1302559) (lf 1302559)) (node (lf 4094009373) (lf 17248977012) (lf 4094009373) (lf 4094009373)) (node (lf 8191345281055680184474) (lf 14093713490) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3514795)) (node (node (lf 828755251310133384) (lf 9150485875051465343020) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 125908377247941) (lf 81373255860236) (lf 125908377247941) (lf 125908377247941)) (lf 1777873) (lf 3506497)))) (node (node (node (node (lf 1237135) (lf 3227987) (lf 1237135) (lf 1237135)) (node (lf 59926403915789) (lf 9371846809433940754486) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663051) (lf 135249326424076) (lf 1663051) (lf 1663051)) (lf 8121032777)) (node (node (lf 26939175854089) (lf 6420169578360718196752) (lf 26939175854089) (lf 26939175854089)) (node (lf 133053390700723) (lf 1157506477221642248) (lf 133053390700723) (lf 133053390700723)) (node (lf 16174948497) (lf 93468823470106) (lf 16174948497) (lf 16174948497)) (lf 139104664461493)) (node (node (lf 119309428007061) (lf 9371657643955939688476) (lf 119309428007061) (lf 119309428007061)) (node (lf 16711622837) (lf 1157518573057687578) (lf 16711622837) (lf 16711622837)) (node (lf 5973385241) (lf 882798992432857130) (lf 5973385241) (lf 5973385241)) (lf 68727732084845)) (node (node (lf 8191075032088930599054) (lf 8043708244528061857822) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8523341855) (lf 6124949611188743929864) (lf 8523341855) (lf 8523341855)) (node (lf 14832804045) (lf 135247849947240) (lf 14832804045) (lf 14832804045)) (lf 3293467))) (node (node (node (lf 13490135177) (lf 3490145) (lf 13490135177) (lf 13490135177)) (node (lf 26941189349415) (lf 8043708259921224646714) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928551710733) (lf 97866064740366) (lf 59928551710733) (lf 59928551710733)) (lf 1639378441600868428)) (node (node (lf 7674638256168252850316) (lf 7600842263873569800208) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 134702591025317) (lf 666609719321985036) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327135158293) (lf 91270471270436) (lf 64327135158293) (lf 64327135158293)) (lf 136905775538391)) (node (node (lf 120409073885339) (lf 7896044218846057807900) (lf 120409073885339) (lf 120409073885339)) (node (lf 103916399648939) (lf 11141390374) (lf 103916399648939) (lf 103916399648939)) (node (lf 67626206978075) (lf 9224254840246463135794) (lf 67626206978075) (lf 67626206978075)) (lf 2089087)) (node (node (lf 99517413531813) (lf 9371846801737359360040) (lf 99517413531813) (lf 99517413531813)) (node (lf 466993) (lf 7231817306008113594376) (lf 466993) (lf 466993)) (lf 8523603999) (lf 3211559))) (node (node (node (lf 95118293082253) (lf 3252619) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745419407) (lf 9150666034429723279432) (lf 11745419407) (lf 11745419407)) (node (lf 990906280989720716) (lf 7231925398996240449556) (lf 990906280989720716) (lf 990906280989720716)) (lf 1974385)) (node (node (lf 116560313417877) (lf 6420178589958019465240) (lf 116560313417877) (lf 116560313417877)) (node (lf 65424633159703) (lf 141296774479886) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470204565) (lf 7231889380094826070054) (lf 134704470204565) (lf 134704470204565)) (lf 113643749955258445145505848)) (node (node (lf 85837127663781805736230924) (lf 9372026939125384740892) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 7010609527555859234970) (lf 13154656324) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 138003542139035) (lf 135253084520516) (lf 138003542139035) (lf 138003542139035)) (lf 1056881)) (node (node (lf 1384489) (lf 9150395803058917769260) (lf 1384489) (lf 1384489)) (node (lf 1450145) (lf 882780300735184904) (lf 1450145) (lf 1450145)) (lf 761937) (lf 3227955))) (node (node (node (lf 1216014783430770703) (lf 3416479) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 11879686289) (lf 9372062998708729348180) (lf 11879686289) (lf 11879686289)) (node (lf 5436465169) (lf 10067181590) (lf 5436465169) (lf 5436465169)) (lf 9224480056519836713138)) (node (node (lf 12282224791) (lf 9372062965723380514840) (lf 12282224791) (lf 12282224791)) (node (lf 9076653869361651826838) (lf 1125988427461771284) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804653068499) (lf 111061815083046) (lf 135804653068499) (lf 135804653068499)) (lf 140204713140459)) (node (node (lf 34636696870927) (lf 8043600158137004769310) (lf 34636696870927) (lf 34636696870927)) (node (lf 12685107373) (lf 141300801044554) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956382669815962) (lf 884840) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3211535)) (node (node (lf 1342104577880981547) (lf 9298140892434703007788) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 125358554316997) (lf 6124994649384040972300) (lf 125358554316997) (lf 125358554316997)) (lf 1712289) (lf 3408201))))) (node (node (node (node (node (lf 303113) (lf 3162443) (lf 303113) (lf 303113)) (node (lf 129205167038635) (lf 8043618181331607306286) (lf 129205167038635) (lf 129205167038635)) (node (lf 12101460473106039078920) (lf 765688909446594572) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 16242262244)) (node (node (lf 113810124972175) (lf 3383707) (lf 113810124972175) (lf 113810124972175)) (node (lf 1466419) (lf 9372026973210245202010) (lf 1466419) (lf 1466419)) (node (lf 5436416017) (lf 90170288537626) (lf 5436416017) (lf 5436416017)) (lf 68727329169461)) (node (node (lf 13745439023113) (lf 6641539521041959993372) (lf 13745439023113) (lf 13745439023113)) (node (lf 3825639449) (lf 801729254424723478) (lf 3825639449) (lf 3825639449)) (node (lf 9076798002144061571222) (lf 135251071254566) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 140204578857147)) (node (node (lf 86441664234464075638292494) (lf 7822257243650597011486) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 16980091061) (lf 17247862888) (lf 16980091061) (lf 16980091061)) (node (lf 6241869853) (lf 135256305746036) (lf 6241869853) (lf 6241869853)) (lf 3490065))) (node (node (node (lf 1677860873) (lf 3424597) (lf 1677860873) (lf 1677860873)) (node (lf 103915460059301) (lf 9372062982216054931510) (lf 103915460059301) (lf 103915460059301)) (node (lf 120410416455883) (lf 1098955282677825548) (lf 120410416455883) (lf 120410416455883)) (lf 66527500509225)) (node (node (lf 82209907356971112272592904) (lf 7379409277394614468624) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 64324987412501) (lf 9127862280) (lf 64324987412501) (lf 64324987412501)) (node (lf 185823505580115) (lf 9224254827052323602458) (lf 185823505580115) (lf 185823505580115)) (lf 9150688575524852891828)) (node (node (lf 7969822190145161560200) (lf 6862972507520915324956) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1531963) (lf 141297579786266) (lf 1531963) (lf 1531963)) (node (lf 14564384969) (lf 134151828045866) (lf 14564384969) (lf 14564384969)) (lf 114852675792889672658288700)) (node (node (lf 270367) (lf 9150566932148176764958) (lf 270367) (lf 270367)) (node (lf 12819292335) (lf 6567680476157833232392) (lf 12819292335) (lf 12819292335)) (lf 16980353181) (lf 3473693))) (node (node (node (lf 110512261243017) (lf 3260781) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318524510351) (lf 9298140900131284402234) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912724082829) (lf 137448483930126) (lf 114912724082829) (lf 114912724082829)) (lf 17114734799)) (node (node (lf 29139004497941) (lf 8043618164838932889616) (lf 29139004497941) (lf 29139004497941)) (node (lf 6936804533563976614036) (lf 882782501436162060) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311307530437) (lf 115459727441956) (lf 119311307530437) (lf 119311307530437)) (lf 135805995245751)) (node (node (lf 119859250954395) (lf 9371783744745506291740) (lf 119859250954395) (lf 119859250954395)) (node (lf 138001394393243) (lf 1157522972178006058) (lf 138001394393243) (lf 138001394393243)) (node (lf 50033349713947) (lf 137450899849266) (lf 50033349713947) (lf 50033349713947)) (lf 17114816759)) (node (node (lf 125355869667493) (lf 6641611587432091074604) (lf 125355869667493) (lf 125355869667493)) (node (lf 1564857) (lf 90169080578056) (lf 1564857) (lf 1564857)) (lf 14967038159) (lf 3195179))) (node (node (node (lf 112160656195725) (lf 3473785) (lf 112160656195725) (lf 112160656195725)) (node (lf 7583703087) (lf 9372081006510169096264) (lf 7583703087) (lf 7583703087)) (node (lf 12322848423588720623630) (lf 115458653700116) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 140753663295664)) (node (node (lf 47832447000599) (lf 9371702677753190219800) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015642841255) (lf 725162013311025172) (lf 105015642841255) (lf 105015642841255)) (node (lf 9003002017000365523092) (lf 9076563787469136674854) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1153058410180837560)) (node (node (lf 121506572230797) (lf 6862963501421172195358) (lf 121506572230797) (lf 121506572230797)) (node (lf 9224227823600260169882) (lf 1157560357318737988) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610245001371) (lf 1098986069003403332) (lf 122610245001371) (lf 122610245001371)) (lf 3187075)) (node (node (lf 101716168335525) (lf 8043618180232095678508) (lf 101716168335525) (lf 101716168335525)) (node (lf 46734412161093) (lf 134149546344456) (lf 46734412161093) (lf 46734412161093)) (lf 1827025) (lf 3424565)))) (node (node (node (node (lf 565261) (lf 3342667) (lf 565261) (lf 565261)) (node (lf 128655344107691) (lf 8043618184630142189620) (lf 128655344107691) (lf 128655344107691)) (node (lf 119310502109321) (lf 107761535320076) (lf 119310502109321) (lf 119310502109321)) (lf 134155788124324)) (node (node (lf 13892968591) (lf 3539327) (lf 13892968591) (lf 13892968591)) (node (lf 102816619602099) (lf 9372081032898448162936) (lf 102816619602099) (lf 102816619602099)) (node (lf 16174948559) (lf 6272640667264605274138) (lf 16174948559) (lf 16174948559)) (lf 139104664576181)) (node (node (lf 84628054252200188107210760) (lf 7600770212876601507868) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8120639513) (lf 88520753250326) (lf 8120639513) (lf 8120639513)) (node (lf 1777753) (lf 945847188192903206) (lf 1777753) (lf 1777753)) (lf 9372081034555501134042)) (node (node (lf 87421577519247) (lf 9150422816960100646942) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228341815) (lf 137449758998632) (lf 4228341815) (lf 4228341815)) (node (lf 8389369933) (lf 111057923014730) (lf 8389369933) (lf 8389369933)) (lf 3424537))) (node (node (node (lf 40133852274697) (lf 3359067) (lf 40133852274697) (lf 40133852274697)) (node (lf 103915460010125) (lf 8855337977568157040698) (lf 103915460010125) (lf 103915460010125)) (node (lf 119860593524939) (lf 675618016410648590) (lf 119860593524939) (lf 119860593524939)) (lf 16846250187)) (node (node (lf 79724190736521) (lf 6641602564839673528336) (lf 79724190736521) (lf 79724190736521)) (node (lf 101716973740181) (lf 88519813693448) (lf 101716973740181) (lf 101716973740181)) (node (lf 119861130461395) (lf 10335649818) (lf 119861130461395) (lf 119861130461395)) (lf 69827109511255)) (node (node (lf 50031738724379) (lf 6863008536317934354460) (lf 50031738724379) (lf 50031738724379)) (node (lf 32439015923739) (lf 11006148641) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711885013) (lf 945849387216158762) (lf 16711885013) (lf 16711885013)) (lf 139105067049149)) (node (node (lf 1319071) (lf 9372026940224896368670) (lf 1319071) (lf 1319071)) (node (lf 17114325167) (lf 6124985639985762959368) (lf 17114325167) (lf 17114325167)) (lf 8523604059) (lf 3408159))) (node (node (node (lf 5167521805) (lf 3457393) (lf 5167521805) (lf 5167521805)) (node (lf 105015105904807) (lf 9298276008120105762874) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912724033677) (lf 82473304375316) (lf 114912724033677) (lf 114912724033677)) (lf 17114685615)) (node (node (lf 99516339658901) (lf 9372062961325334003728) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002857884217955877012) (lf 1157559254048997388) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704470319301) (lf 135250937036836) (lf 134704470319301) (lf 134704470319301)) (lf 1117028513516011702)) (node (node (lf 33537051025429) (lf 8043735265026314502172) (lf 33537051025429) (lf 33537051025429)) (node (lf 105015911211163) (lf 1157562554597195818) (lf 105015911211163) (lf 105015911211163)) (node (lf 104576584825608357357961242) (lf 1107983372787712050) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 17114783935)) (node (node (lf 3691372583) (lf 7379508371979579588652) (lf 3691372583) (lf 3691372583)) (node (lf 1548473) (lf 91268592222216) (lf 1548473) (lf 1548473)) (lf 14966972575) (lf 3326251))) (node (node (node (lf 1171471) (lf 3187075) (lf 1171471) (lf 1171471)) (node (lf 7583703081) (lf 9372026965513663807564) (lf 7583703081) (lf 7583703081)) (node (lf 14966972619) (lf 137448886583316) (lf 14966972619) (lf 14966972619)) (lf 16443662515)) (node (node (lf 1252047979033116695) (lf 9371765728147973521432) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 135801968418967) (lf 738678859507204116) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426781003799) (lf 801732000116785190) (lf 65426781003799) (lf 65426781003799)) (lf 68727731871803)) (node (node (lf 8117414157133615939732) (lf 8043564129339985739806) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8389107771) (lf 1319016) (lf 8389107771) (lf 8389107771)) (node (lf 138003407855771) (lf 134153975529546) (lf 138003407855771) (lf 138003407855771)) (lf 3416479)) (node (node (lf 6789194545579406164104) (lf 7896107278036934131756) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1459212463857270853) (lf 5682263784414951669772) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 1810641) (lf 3408193)))) (node (node (node (node (lf 1171593) (lf 3457359) (lf 1171593) (lf 1171593)) (node (lf 59926403964965) (lf 9372026952319524274228) (lf 59926403964965) (lf 59926403964965)) (node (lf 118760746287240) (lf 9396092940) (lf 118760746287240) (lf 118760746287240)) (lf 8121098345)) (node (node (lf 9346855575561) (lf 7600743184681767469072) (lf 9346855575561) (lf 9346855575561)) (node (lf 1089973376620331187) (lf 1157502079175065608) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 14027432081) (lf 7748380193164053757978) (lf 14027432081) (lf 14027432081)) (lf 136905641205941)) (node (node (lf 119307280507029) (lf 8855148809891132719132) (lf 119307280507029) (lf 119307280507029)) (node (lf 16711622839) (lf 1157560354231730198) (lf 16711622839) (lf 16711622839)) (node (lf 5973401625) (lf 7231925411090868355114) (lf 5973401625) (lf 5973401625)) (lf 9298289549712696230074)) (node (node (lf 122606218076303) (lf 8043699237328807100446) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228309023) (lf 137449758998636) (lf 4228309023) (lf 4228309023)) (node (lf 14832853197) (lf 1098993765584797778) (lf 14832853197) (lf 14832853197)) (lf 3195163))) (node (node (node (lf 11342585993) (lf 3408225) (lf 11342585993) (lf 11342585993)) (node (lf 846771849111306380) (lf 9298077849736501100602) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1679437) (lf 7453232281387094294542) (lf 1679437) (lf 1679437)) (lf 68727060930605)) (node (node (lf 114908697043081) (lf 8043555114444149587984) (lf 114908697043081) (lf 114908697043081)) (node (lf 134702322573477) (lf 1107974028146950152) (lf 134702322573477) (lf 134702322573477)) (node (lf 1744981) (lf 945840591123136538) (lf 1744981) (lf 1744981)) (lf 66528440148023)) (node (node (lf 1270064576834289691) (lf 7379535384781250838556) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 94902964506261946789871642) (lf 141298250874916) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16711884953) (lf 882803390747803698) (lf 16711884953) (lf 16711884953)) (lf 9445872513900345000124)) (node (node (lf 1351717) (lf 9371765736944066543656) (lf 1351717) (lf 1351717)) (node (lf 516145) (lf 82472499068936) (lf 516145) (lf 516145)) (lf 6376054815) (lf 3522847))) (node (node (node (lf 5167620109) (lf 3178869) (lf 5167620109) (lf 5167620109)) (node (lf 12819226795) (lf 9371864833728054919240) (lf 12819226795) (lf 12819226795)) (node (lf 936861435992506508) (lf 7231871355800711905300) (lf 936861435992506508) (lf 936861435992506508)) (lf 131957100495022)) (node (node (lf 98966516727957) (lf 6862891440528599253016) (lf 98966516727957) (lf 98966516727957)) (node (lf 30239992635415) (lf 10805690382) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704738771093) (lf 9224317882944665042980) (lf 134704738771093) (lf 134704738771093)) (lf 66528440393833)) (node (node (lf 85835946946058649289785356) (lf 9298140883638609985564) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 138001260109995) (lf 141299190431794) (lf 138001260109995) (lf 138001260109995)) (node (lf 121510733439131) (lf 13154189380) (lf 121510733439131) (lf 121510733439131)) (lf 1056895)) (node (node (lf 12282306727) (lf 7896017206044386557996) (lf 12282306727) (lf 12282306727)) (node (lf 1515697) (lf 7748434226463977652232) (lf 1515697) (lf 1515697)) (lf 778321) (lf 3506479))) (node (node (node (lf 43433863667727) (lf 3309947) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879702673) (lf 9372026966613175435342) (lf 11879702673) (lf 11879702673)) (node (lf 5436465229) (lf 93468555034646) (lf 5436465229) (lf 5436465229)) (lf 16846315731)) (node (node (lf 12282175639) (lf 9371864807339775852568) (lf 12282175639) (lf 12282175639)) (node (lf 9076653869361651925158) (lf 10805739540) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415315) (lf 107763280150566) (lf 135804250415315) (lf 135804250415315)) (lf 1702428837122097210)) (node (node (lf 17044242358287) (lf 6863008537417445982238) (lf 17044242358287) (lf 17044242358287)) (node (lf 8389107757) (lf 16510099574) (lf 8389107757) (lf 8389107757)) (node (lf 9224371956933029675162) (lf 14093746258) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3547567)) (node (node (lf 828759099802173576) (lf 9371864818334892130348) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 116561924391109) (lf 7453151215494289850380) (lf 116561924391109) (lf 116561924391109)) (lf 2105561) (lf 3522881)))) (node (node (node (node (lf 1368207) (lf 3277139) (lf 1368207) (lf 1368207)) (node (lf 90671650296583557193433100) (lf 9371864823832450269238) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 50033081294923) (lf 137448349712396) (lf 50033081294923) (lf 50033081294923)) (lf 8121032745)) (node (node (lf 44531361898505) (lf 6862891436130552741904) (lf 44531361898505) (lf 44531361898505)) (node (lf 1482805) (lf 725164211529007112) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 7231925402294775332890) (lf 1728595) (lf 1728595)) (lf 139104664330421)) (node (node (lf 6789122479188201341064) (lf 8043537106642709839900) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12416524441) (lf 1157522971104264218) (lf 12416524441) (lf 12416524441)) (node (lf 8120901705) (lf 9224254835848416624682) (lf 8120901705) (lf 8120901705)) (lf 68727732084797)) (node (node (lf 8191210140627843104918) (lf 8043735266125826129950) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819325111) (lf 7231754255613330292744) (lf 12819325111) (lf 12819325111)) (node (lf 16980353237) (lf 137447141638248) (lf 16980353237) (lf 16980353237)) (lf 3326235))) (node (node (node (lf 13490266249) (lf 3514795) (lf 13490266249) (lf 13490266249)) (node (lf 26941189349391) (lf 8043735281518988918842) (lf 26941189349391) (lf 26941189349391)) (node (lf 59928551661581) (lf 801718805977251854) (lf 59928551661581) (lf 59928551661581)) (lf 1639378441600868396)) (node (node (lf 7674638256168252850312) (lf 8043564121643404345360) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 134702591025301) (lf 1157506477490077708) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327135043605) (lf 93469494558756) (lf 64327135043605) (lf 64327135043605)) (lf 140204444672215)) (node (node (lf 120409073901723) (lf 8043618171436002656284) (lf 120409073901723) (lf 120409073901723)) (node (lf 103916399648923) (lf 17248337958) (lf 103916399648923) (lf 103916399648923)) (node (lf 67626341195859) (lf 115460666966066) (lf 67626341195859) (lf 67626341195859)) (lf 14093889002893577470014)) (node (node (lf 125905692598437) (lf 9371864816135868874792) (lf 125905692598437) (lf 125905692598437)) (node (lf 1056825) (lf 84671522357256) (lf 1056825) (lf 1056825)) (lf 14967070935) (lf 3424553))) (node (node (node (lf 112710479126669) (lf 3375481) (lf 112710479126669) (lf 112710479126669)) (node (lf 7010555477762724118670) (lf 9298239987019668127816) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1695823) (lf 97866467393556) (lf 1695823) (lf 1695823)) (lf 13577380161132188794928)) (node (node (lf 954862087519273109) (lf 6862900447727854010392) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 101717107957927) (lf 141296774512654) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834406084) (lf 93469628776486) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 113643749955257345633878072)) (node (node (lf 86322065875085) (lf 6862945487022662680606) (lf 86322065875085) (lf 86322065875085)) (node (lf 9224227824150620029098) (lf 17248583748) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610245066955) (lf 137452107808836) (lf 122610245066955) (lf 122610245066955)) (lf 2105599)) (node (node (lf 22542605918217) (lf 9371756731943835041836) (lf 22542605918217) (lf 22542605918217)) (node (lf 2105521) (lf 111059801817096) (lf 2105521) (lf 2105521)) (lf 1056857) (lf 3277107))) (node (node (node (lf 10671497359) (lf 3441021) (lf 10671497359) (lf 10671497359)) (node (lf 16174686381) (lf 9150666042126304673878) (lf 16174686381) (lf 16174686381)) (node (lf 5436448841) (lf 10067214358) (lf 5436448841) (lf 5436448841)) (lf 2007157)) (node (node (lf 14429708439) (lf 9372080980121890029592) (lf 14429708439) (lf 14429708439)) (node (lf 9076653868811560468630) (lf 1157509776696098838) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122609976631447) (lf 115459861659686) (lf 122609976631447) (lf 122609976631447)) (lf 140204713140443)) (node (node (lf 52228882915343) (lf 9371765731446508404766) (lf 52228882915343) (lf 52228882915343)) (node (lf 12685107357) (lf 1157559258209747018) (lf 12685107357) (lf 12685107357)) (node (lf 1810525) (lf 16375513192) (lf 1810525) (lf 1810525)) (lf 3293455)) (node (node (lf 163830319906859) (lf 9150666019036560490540) (lf 163830319906859) (lf 163830319906859)) (node (lf 1646665) (lf 90169349013516) (lf 1646665) (lf 1646665)) (lf 9445732885817342951584) (lf 3424585))))) (node (node (node (node (node (lf 565257) (lf 3244363) (lf 565257) (lf 565257)) (node (lf 102266259734699) (lf 8043708253324154880046) (lf 102266259734699) (lf 102266259734699)) (node (lf 12101532535098593320968) (lf 9002776796880513089548) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 16443547845)) (node (node (lf 113811198713999) (lf 3408255) (lf 113811198713999) (lf 113811198713999)) (node (lf 168228903354419) (lf 9298276037806919712880) (lf 168228903354419) (lf 168228903354419)) (node (lf 7583965201) (lf 7453223280784909303834) (lf 7583965201) (lf 7583965201)) (lf 1675405039931916340)) (node (node (lf 48932092846101) (lf 6715326497336932417564) (lf 48932092846101) (lf 48932092846101)) (node (lf 8120639541) (lf 10805755926) (lf 8120639541) (lf 8120639541)) (node (lf 1108004270019068054) (lf 137450094542886) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 140204578660539)) (node (node (lf 86441664369572614550798358) (lf 7896044219945569435678) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12684992669) (lf 141303619682408) (lf 12684992669) (lf 12684992669)) (node (lf 6241820749) (lf 137455329034356) (lf 6241820749) (lf 6241820749)) (lf 3522833))) (node (node (node (lf 4899086345) (lf 3359063) (lf 4899086345) (lf 4899086345)) (node (lf 95119232770189) (lf 9372080996614564446262) (lf 95119232770189) (lf 95119232770189)) (node (lf 129207314784459) (lf 1125976880844701708) (lf 129207314784459) (lf 129207314784459)) (lf 2056427)) (node (node (lf 82209907429036952849072140) (lf 7526983229984559317008) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 64324987297813) (lf 17248092168) (lf 64324987297813) (lf 64324987297813)) (node (lf 185823505596499) (lf 111061009776666) (lf 185823505596499) (lf 185823505596499)) (lf 9298262528114529304756)) (node (node (lf 1269787) (lf 7600842270470639566876) (lf 1269787) (lf 1269787)) (node (lf 67624059232283) (lf 141297579819034) (lf 67624059232283) (lf 67624059232283)) (node (lf 16711885015) (lf 135251339690026) (lf 16711885015) (lf 16711885015)) (lf 114852675792889672121417788)) (node (node (lf 270365) (lf 9298140884738121613342) (lf 270365) (lf 270365)) (node (lf 12819292319) (lf 78074452492296) (lf 12819292319) (lf 12819292319)) (lf 1826911) (lf 3490077))) (node (node (node (lf 900812294652559497) (lf 3285391) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11879702699) (lf 9371927876426256826426) (lf 11879702699) (lf 11879702699)) (node (lf 121509793849541) (lf 909805197034340366) (lf 121509793849541) (lf 121509793849541)) (lf 17114734767)) (node (node (lf 46731190542357) (lf 9371864802941729341456) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857885867424759972) (lf 10805673996) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311307530389) (lf 11006705700) (lf 119311307530389) (lf 119311307530389)) (lf 140204310192311)) (node (node (lf 119859250970779) (lf 9371846795140289593372) (lf 119859250970779) (lf 119859250970779)) (node (lf 105015911276715) (lf 11409825834) (lf 105015911276715) (lf 105015911276715)) (node (lf 67626072694811) (lf 909824988243640370) (lf 67626072694811) (lf 67626072694811)) (lf 140204578889919)) (node (node (lf 125356406538405) (lf 7600842279266732589100) (lf 125356406538405) (lf 125356406538405)) (node (lf 1564849) (lf 6272640657369000624136) (lf 1564849) (lf 1564849)) (lf 17114587351) (lf 3244331))) (node (node (node (lf 112161729937549) (lf 3506553) (lf 112161729937549) (lf 112161729937549)) (node (lf 3288702993) (lf 9371900864724097204300) (lf 3288702993) (lf 3288702993)) (node (lf 14027448523) (lf 9932963860) (lf 14027448523) (lf 14027448523)) (lf 16577896691)) (node (node (lf 47832447049751) (lf 6641602569237720039448) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015642841239) (lf 725164212334313492) (lf 105015642841239) (lf 105015642841239)) (node (lf 9003002018649834291348) (lf 9224137740059081523238) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2056315)) (node (node (lf 103914386137229) (lf 7600833264370896437278) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548349) (lf 13557309514) (lf 1548349) (lf 1548349)) (node (lf 138003676356763) (lf 1126007667170279492) (lf 138003676356763) (lf 138003676356763)) (lf 3285391)) (node (node (lf 92919941079177) (lf 8855274919476792344620) (lf 92919941079177) (lf 92919941079177)) (node (lf 5167980613) (lf 135249057988616) (lf 5167980613) (lf 5167980613)) (lf 2105567) (lf 3359035)))) (node (node (node (node (lf 303125) (lf 3391821) (lf 303125) (lf 303125)) (node (lf 128655344124075) (lf 9297996781644673400884) (lf 128655344124075) (lf 128655344124075)) (node (lf 118761216090308) (lf 882782499758440460) (lf 118761216090308) (lf 118761216090308)) (lf 974953)) (node (node (lf 113811198828687) (lf 5829855753602429288464) (lf 113811198828687) (lf 113811198828687)) (node (lf 133603213615283) (lf 88520216551438) (lf 133603213615283) (lf 133603213615283)) (node (lf 14027448465) (lf 6567788572444494970906) (lf 14027448465) (lf 14027448465)) (lf 134706483601589)) (node (node (lf 84628054252200188107194376) (lf 7822131141761518780444) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12416639157) (lf 141297311383574) (lf 12416639157) (lf 12416639157)) (node (lf 5973401685) (lf 945847188461338662) (lf 5973401685) (lf 5973401685)) (lf 9372081034555501134010)) (node (node (lf 105014032031895) (lf 9297996769550045495326) (lf 105014032031895) (lf 105014032031895)) (node (lf 4228341807) (lf 141304022384744) (lf 4228341807) (lf 4228341807)) (node (lf 6241755165) (lf 1098989367538286666) (lf 6241755165) (lf 6241755165)) (lf 3473689))) (node (node (node (lf 40134926016521) (lf 3391835) (lf 40134926016521) (lf 40134926016521)) (node (lf 846773498580123812) (lf 9298059835337991585850) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 128656686547147) (lf 84671925010446) (lf 128656686547147) (lf 128656686547147)) (lf 16846250155)) (node (node (lf 97316511015053) (lf 6862963493724590800912) (lf 97316511015053) (lf 97316511015053)) (node (lf 103915996995749) (lf 141296371826696) (lf 103915996995749) (lf 103915996995749)) (node (lf 133055269994707) (lf 134150754304026) (lf 133055269994707) (lf 133055269994707)) (lf 69827109511223)) (node (node (lf 50031738740763) (lf 7896026204447548293148) (lf 50031738740763) (lf 50031738740763)) (node (lf 67623924949035) (lf 11007172644) (lf 67623924949035) (lf 67623924949035)) (node (lf 14564368537) (lf 1125993373519118378) (lf 14564368537) (lf 14564368537)) (lf 139104664395965)) (node (node (lf 1319069) (lf 9372080983420424912926) (lf 1319069) (lf 1319069)) (node (lf 17114325151) (lf 7231790284410349322248) (lf 17114325151) (lf 17114325151)) (lf 6376087583) (lf 3440927))) (node (node (node (lf 24740957921293) (lf 3482023) (lf 24740957921293) (lf 24740957921293)) (node (lf 96218744414351) (lf 8855355999663247949896) (lf 96218744414351) (lf 96218744414351)) (node (lf 121509793800333) (lf 7231817312605183361044) (lf 121509793800333) (lf 121509793800333)) (lf 17114456239)) (node (node (lf 117108525703317) (lf 9372080975723843518480) (lf 117108525703317) (lf 117108525703317)) (node (lf 9002857885867424645268) (lf 1157562552583929868) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 117112149942421) (lf 137449960325156) (lf 117112149942421) (lf 117112149942421)) (lf 1144050661371592886)) (node (node (lf 51129237069845) (lf 8043744272225569259548) (lf 51129237069845) (lf 51129237069845)) (node (lf 138001528610987) (lf 11946696754) (lf 138001528610987) (lf 138001528610987)) (node (lf 104576584825608357357895706) (lf 1125997771565629490) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 140204310257855)) (node (node (lf 1324087980348211239) (lf 7527082324569524437036) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1548465) (lf 93467615510536) (lf 1548465) (lf 1548465)) (lf 17114587295) (lf 3391789))) (node (node (node (lf 25840603766799) (lf 3219847) (lf 25840603766799) (lf 25840603766799)) (node (lf 7583703057) (lf 9298276018015710412876) (lf 7583703057) (lf 7583703057)) (node (lf 13893197967) (lf 1125981278891212820) (lf 13893197967) (lf 13893197967)) (lf 16846348531)) (node (node (lf 10671562903) (lf 7379535382582227583000) (lf 10671562903) (lf 10671562903)) (node (lf 135802505322663) (lf 1157515274120101908) (lf 135802505322663) (lf 135802505322663)) (node (lf 12617996333166656897046) (lf 801732000385220646) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 69827243499579)) (node (node (lf 8117414157133615939724) (lf 6862999530218191224862) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4094074909) (lf 2105448) (lf 4094074909) (lf 4094074909)) (node (lf 138003407790235) (lf 135253487173706) (lf 138003407790235) (lf 138003407790235)) (lf 3449251)) (node (node (lf 828759099802173604) (lf 8043681230626878980140) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 117111747322053) (lf 6124985642184786214924) (lf 117111747322053) (lf 117111747322053)) (lf 2105565) (lf 3440961)))) (node (node (node (node (lf 1237129) (lf 3162451) (lf 1237129) (lf 1237129)) (node (lf 59927477723179) (lf 7896044233139708969014) (lf 59927477723179) (lf 59927477723179)) (node (lf 118761216090248) (lf 9396125708) (lf 118761216090248) (lf 118761216090248)) (lf 7584161865)) (node (node (lf 26939175854093) (lf 7895891089861657165840) (lf 26939175854093) (lf 26939175854093)) (node (lf 133053122248883) (lf 725160912994074632) (lf 133053122248883) (lf 133053122248883)) (node (lf 16174948553) (lf 9224119719063502241818) (lf 16174948553) (lf 16174948553)) (lf 136905641074869)) (node (node (lf 101715094446217) (lf 9150296715071022415900) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416622761) (lf 1125988427595989014) (lf 12416622761) (lf 12416622761)) (node (lf 5973385289) (lf 97867943788586) (lf 5973385289) (lf 5973385289)) (lf 9372076526007534436538)) (node (node (lf 122608365592731) (lf 9298077834343338311710) (lf 122608365592731) (lf 122608365592731)) (node (lf 8523341879) (lf 1157560360539963508) (lf 8523341879) (lf 8523341879)) (node (lf 16980353243) (lf 1108000964973756498) (lf 16980353243) (lf 16980353243)) (lf 3244315))) (node (node (node (lf 13490069641) (lf 3440993) (lf 13490069641) (lf 13490069641)) (node (lf 846773498580074636) (lf 9371864826031473524794) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 59928551710789) (lf 765690008958222350) (lf 59928551710789) (lf 59928551710789)) (lf 62129722466349)) (node (node (lf 114910844559501) (lf 8855211853688846254096) (lf 114910844559501) (lf 114910844559501)) (node (lf 134702322573461) (lf 1157560353292206088) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327135158341) (lf 1125984577426096154) (lf 64327135158341) (lf 64327135158341)) (lf 69826975031351)) (node (node (lf 102815008792731) (lf 7600896313666168111132) (lf 102815008792731) (lf 102815008792731)) (node (lf 94905178124558541550665770) (lf 1125990077601628196) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9150562459341049888920) (lf 9002893911361545863218) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 1153060609606779068)) (node (node (lf 3557138469) (lf 8043618178033072422952) (lf 3557138469) (lf 3557138469)) (node (lf 1056831) (lf 7748308125674411048968) (lf 1056831) (lf 1056831)) (lf 8523604047) (lf 3178789))) (node (node (node (lf 5167751181) (lf 3228021) (lf 5167751181) (lf 5167751181)) (node (lf 11745452175) (lf 9298113886230101524552) (lf 11745452175) (lf 11745452175)) (node (lf 990906280989769868) (lf 91269397528596) (lf 990906280989769868) (lf 990906280989769868)) (lf 139654084542638)) (node (node (lf 116558702772373) (lf 7895909108658213191704) (lf 116558702772373) (lf 116558702772373)) (node (lf 65424633258023) (lf 17248141326) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510330671253) (lf 90167202086948) (lf 121510330671253) (lf 121510330671253)) (lf 113643749955258445950943320)) (node (node (lf 85837127663781805736280084) (lf 9371927859933582409756) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 138001260109979) (lf 1157560356110778418) (lf 138001260109979) (lf 138001260109979)) (node (lf 138003542139083) (lf 13154222148) (lf 138003542139083) (lf 138003542139083)) (lf 1056893)) (node (node (lf 12282355879) (lf 8043591158634331406380) (lf 12282355879) (lf 12282355879)) (node (lf 1515681) (lf 9002812823478508863496) (lf 1515681) (lf 1515681)) (lf 1056863) (lf 3162419))) (node (node (node (lf 1215997190170869775) (lf 3342715) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 16174686383) (lf 9150666041026793046100) (lf 16174686383) (lf 16174686383)) (node (lf 5436465225) (lf 7231925400095752077334) (lf 5436465225) (lf 5436465225)) (lf 16846315699)) (node (node (lf 14429659287) (lf 9150666008041444212760) (lf 14429659287) (lf 14429659287)) (node (lf 9076653869361651925142) (lf 909815645347594260) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441748119) (lf 882796793678037030) (lf 119311441748119) (lf 119311441748119)) (lf 1702429936633724986)) (node (node (lf 34636696870935) (lf 7527091324072197799966) (lf 34636696870935) (lf 34636696870935)) (node (lf 8389107741) (lf 17248993398) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956933029609626) (lf 135254024044626) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3383707)) (node (node (lf 828759099802157192) (lf 8043708252224643252268) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 125358017413317) (lf 7748299120674179547148) (lf 125358017413317) (lf 125358017413317)) (lf 1777825) (lf 3547567)))) (node (node (node (node (lf 1368215) (lf 3293523) (lf 1368215) (lf 1368215)) (node (lf 90673421238059478307602444) (lf 9371900852629469298742) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 181424653697099) (lf 909804097522712588) (lf 181424653697099) (lf 181424653697099)) (lf 66528037642313)) (node (node (lf 26939175837705) (lf 8043483056850111528976) (lf 26939175837705) (lf 26939175837705)) (node (lf 64325524299827) (lf 738678858701897736) (lf 64325524299827) (lf 64325524299827)) (node (lf 50033618231379) (lf 97866870046746) (lf 50033618231379) (lf 50033618231379)) (lf 9298276040563618513108)) (node (node (lf 7969714099905612644488) (lf 9371702679952213475356) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 16711622825) (lf 10805788698) (lf 16711622825) (lf 16711622825)) (node (lf 5973286937) (lf 111062083518506) (lf 5973286937) (lf 5973286937)) (lf 68727732019293)) (node (node (lf 8191210140627843104910) (lf 8043744273325080887326) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819325103) (lf 76974940848136) (lf 12819325103) (lf 12819325103)) (node (lf 14832803997) (lf 1108019656671527016) (lf 14832803997) (lf 14832803997)) (lf 3375389))) (node (node (node (lf 92919001391241) (lf 3539297) (lf 92919001391241) (lf 92919001391241)) (node (lf 25841409253391) (lf 8043744288718243676218) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344237589254090412032012) (lf 107761669537806) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1639371844329504812)) (node (node (lf 7674638256168252833928) (lf 7896026197850478526480) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 103915996881045) (lf 1157507577001721868) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762089264516544363790356) (lf 97867541135396) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 140204444672183)) (node (node (lf 102265185861787) (lf 8855274910680699322396) (lf 102265185861787) (lf 102265185861787)) (node (lf 138001394393267) (lf 141298385092646) (lf 138001394393267) (lf 138001394393267)) (node (lf 67626341195851) (lf 11946229810) (lf 67626341195851) (lf 67626341195851)) (lf 115457138711704186634616894)) (node (node (lf 125906229469349) (lf 9372026945722454507560) (lf 125906229469349) (lf 125906229469349)) (node (lf 1056817) (lf 7748326140072920563720) (lf 1056817) (lf 1056817)) (lf 14967070927) (lf 3457321))) (node (node (node (lf 112711552868493) (lf 3408249) (lf 112711552868493) (lf 112711552868493)) (node (lf 1450033) (lf 9372026963314640552008) (lf 1450033) (lf 1450033)) (node (lf 44535523139599) (lf 801722104512135188) (lf 44535523139599) (lf 44535523139599)) (lf 13577380161131920359472)) (node (node (lf 1237015) (lf 7379409281792660979736) (lf 1237015) (lf 1237015)) (node (lf 101717107957911) (lf 1157559254183215118) (lf 101717107957911) (lf 101717107957911)) (node (lf 8117540287063797563540) (lf 7748398214159633039398) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 136905775554777)) (node (node (lf 103914386186389) (lf 8043537107742221467678) (lf 103914386186389) (lf 103914386186389)) (node (lf 9224227824150620029082) (lf 141300398358596) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003676356819) (lf 909834883848290372) (lf 138003676356819) (lf 138003676356819)) (lf 2105597)) (node (node (lf 57727112224777) (lf 9371765739143089799212) (lf 57727112224777) (lf 57727112224777)) (node (lf 2105505) (lf 115457848393736) (lf 2105505) (lf 2105505)) (lf 106390194915959185433296928) (lf 3309875))) (node (node (node (lf 11745239183) (lf 3506557) (lf 11745239183) (lf 11745239183)) (node (lf 11879653521) (lf 9372026971011221946454) (lf 11879653521) (lf 11879653521)) (node (lf 7583965261) (lf 134150485868566) (lf 7583965261) (lf 7583965261)) (lf 68727597867093)) (node (node (lf 118209782210711) (lf 6198817663272125448220) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825655861) (lf 1157515274254319638) (lf 3825655861) (lf 3825655861)) (node (lf 135804116164759) (lf 11140923430) (lf 135804116164759) (lf 135804116164759)) (lf 139105067163867)) (node (node (lf 52231030431771) (lf 7379535385880762466334) (lf 52231030431771) (lf 52231030431771)) (node (lf 16980091067) (lf 1157560357721391178) (lf 16980091067) (lf 16980091067)) (node (lf 6241869909) (lf 16509747304) (lf 6241869909) (lf 6241869909)) (lf 3408145)) (node (node (lf 163831125213227) (lf 9372026947921477763116) (lf 163831125213227) (lf 163831125213227)) (node (lf 57729796874309) (lf 7231871351402665394188) (lf 57729796874309) (lf 57729796874309)) (lf 1925349) (lf 3457353))))))
set_option maxRecDepth 524288 in
private def p32493 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dbc3d08781106e056405385df024e05f40368ea712f90fc63ae8761144a1d8c511875f144e17e42fa83dd07b20fc431089b51d562ac420c81f70c6a18cc30589df143a06ec1f78a0b0d521a045594eab8eba1d8c5118761144a0fc4310803d1369060e06f875f0eba289c3a985e707be0f2c2c883770bbe05641e08183024e06744be43f18eba1d84512876314461d7c51385f90bea17bc1ef83d9170a18d431989df143a3aac1f88edb08b6012402f8061118224cc0d5826f0b220ddc76a877f0eda1e840ac815b01823b5c29088ed1dba3b7e00b81209d571d743b18a230ebe289c31a89df0ec228942fa83d906160c341838ee1136a23b45058eab003e38521f8caaf0eba1d845128a1f0a321d7c513867f0ea61b7443287710f7e21843b787810ec6288c5c28633143a18d44ef85f90bde0f741e98edf1daa116c11b83f1036a2e1c0f086a9037626d276ac04900be23040d58ed49dc30c2c18689b5008a23b276fc26d04de26d402188c09dbb17e42fa84109db71d743b18a230ebe289c1f78ed9943a18cc5c24ed7824e1d743b08a250ec6288c3af8a270ea617e42fa85ef07be0f4c06084e702da19f449986dd1da6052c43086350c661dbc4ef8a1d0f02116c02f88c104de3b5624380aa9da70ddc2c886dd0e523b4642f8ecf90f621e2766c5f907be0f7402f80be9ccf1304733885e9d972cd40078af88ff320c43fc4ec98eea1e4a763c6030bfe1d843af82c30d413b1600d8e149d8719e414d4ec18bea0f7c1ec8ebf8242005c0924ebd87a60f2c5b5835e9d7719dc1ab829a9d73180414d4daf8c1219b46d74eb786ae04fa75ac54309493ace31586509d631d8c3ae85ff0ca13abe3ae85cb0bf93ab62c285a91cd93aae13c81bb03d93aa61e086db1cde1fba736ce6d02b520460fa81f304f2204273dc5e70eba39ea753c3cb0bce067a752c67305353a8e0a3816c9cd3177c73484c29d43177c6f68cd510653a460d785991d213a7e3f182a891071ddc4418dec9d3b09cc0e881f49d37136c06c4dbd874a36f274cce810ae53a5e30581c69d2b19dc14b48db80e601c446d4e9384e208ca748c5bf0bf93a3e29584e09d0b122c2df8aef1d0a17f4212852b07f5394e3b18e529d1b19bc17b46658ec61992577c5930b2a0fea576caef15da0f82475c5c50a052386470806f11d53a2e3f683c09d13178c20b4e87845a0722742c48b08e13a0e21284709d0312b425786750aed39fe3088c0e9cfb199c3654e7b88e218a43294e7985e60bec73bc673053136f66de82990ce6075417d4e75865e0a2a739c5131cd939c63ba883e9b7b074417942ff872e0bfa3c4cdbd0f1139be3b788609cdb177c3d0887b10692bce57981549cd706bc2d1806102dd39a641a8e6790f6208a41dc7731076177a732c48b082d398e1ba87d09cc3178c2384e5f84f239760dd81f6902318240e447d18b1a18e410f84410fa220f440842ff85fe1adc72dc3c11bda1fac66ac88511051e563ca886f90de1e22669ccd50a8a334a72cc87b0fc5395e2528e55826a206c3cbc85b0f2d34561988d149ca7125c3324e5189b60b1a727c34b05ca19dc14d4e4d8c16072259cc37b05312cde59b8b3907c1392e0d88e150bea0f82724c15b05521e8c723c8630fc9391633786049c8738c406d4e41837638fe1c082c69c7b0f0c71dc3c7045d38e61c0827907c138de3058450823b06c408e4199835a066271ac52b1c671244718c3ef08312bce3d383c10ee61fca578caf115e60f82717c5a10e7138b63a486529c570e741ad4e29857207940e34e1f81aa387c06d4dcd9b9a1e22713c31d1c3d38963cc8e23908e1f22710c1c701aa036c0f28e1f8a5e385270ec2b301a9386e20f8dad9b5a07fa70cc6770c09385e0d88533024538560d881229c2706b41d081989c231294707c4211c1b201c40d4e0b826a1bd43cd8e09906221d2703c62f0c0937d63378df49c0b18c43024e0386ee37aa700c62b0c0937fe31884329bfb19dc6f94dfb910a1f9a6fcc629086537de3158355041d37d63058df38c4e18126f8c7450da137be3a286270ca11d0e3aa85b70e8537b63aa87429bd71d5c2c883c102b61fb46f4c87b0f41379e3ad865f0782213442787f09bcb133c2584de38ce212ca6f0c1350f321d9c40484229bbf21ec4244ddd903621c642d88709bb7089c0314dd98c1218126ebc6730c09209e3398296903f22144134813910a204a3b4c4a5103e1a243b488589bab1f0c420c86d10811d963e18765108219026e8c2c303912dae0e587630ebe1d741ee83cb0c4e2dac33b870f06aa1944329808d04b91f3611f82008ed71dac3e64dbb884636b41004b6b8c4e072c3b0875f0eba3744337870d0e1e36ec36486cb0a720c9427482d116a237045b54dd18c2637426e9c175026a01ec3ca877b90de1dea6e8c6111715373e33a86049b9b21bc40c480790b6201a6e5c44907f537260a581329b8f0a246df84a49b8b20c440f4dc3908e20726e0c4a7051636fe40f88310fbd36f643787d89b771d843ae83d907961b2436584ff05e52c5616a8b148f6f21b43db4db985460a226dbc4cf01b536d63b0875f09a21a7a6d9c8470fb936c601b80bc9b5f1d843af82b50d4136b63e58dab9062202a6d4c43708411f1e42d87c68f7721bc3dd4da78ec61d7412886529b4b120c13686230cbd) (ReplayFast.packedGroup 6 0xca633081c11092089c108829d0ec21d74538876314da087c4de862104da0c2c024875f14e60f641e989df0cfe299c5a58b8515261c6c3918b8f1436189c30286770cde19d41648b5317162e0406080d3103a252c3b38deb0f920ca40fd4a1b8c4e08e4505c75d0ec6194a4efc7610eba29c43b18a6d043e277a330c7610eba29c43b18a6d043e26f4310875f14e6284c0e386810c122e1a10fc849009206d43ae876114e21d7c539876314da1d4c5118a550a3a120c30f821f13ea06ec0de8a1307ee1a041b883070dba217c3b687e3055203045c382698ec21d7c2fa85ef0d421a8c33584de843f09a431a8375043e19846ef87ce918f069c7244849836a1d843ae8a710ebe29cc3b18a6d0bde0f7c1ee83d907a6282c30f862114aa26f450d88c7109206ac50e82330376284c1b88ab102e2252c51383070046011447a8521018a043c1548e590f152ac63b0875d14e20c1c3af8a7306e21d8c5368621137a187c52a80c105521f8c3b6878b1562008c02288f50a42043a558c3dd07b2289e0fa8a258c56369a511c5f90bea287e01e8416943b21243ae876114e21d8c5368a0b0c3e295431089bd1436231c3af8a730bde0f7c1e989f50c6a2b2c5c8804f0c12252c6e8817090931d743b08a710ec629b4505861f14aa18844de8a1b118e1d7c53985ef07be0f4c340867f1426299c0dd89f51092252c0698170943717e41ef83dd008602fa505c7610eba29c43af8a730ec629b45c2863513ea282c30481c1170e1a045094a0b87a60f743ae876314da1d7c5398b850c6a27d41198a0b170e1c6c5c7862f1c0e19bc5c586131b4e2cfa40ec7dd103a0a1c35a84a294170f4c1ee875d0ec629b43af8a73170a18d44fa82330c5618143ae875f15921d842fa85ef07be0f641e98a0114261a8c50584db02e22be40e383f71296031447a80450249282e0068b5e940319ac5c0875d05862be43478edd14ce12e45af49df937a18845c349b58ec21d74538875f14e60f641e9867d0d0219fc5098a67059e030406980d1129623d40d3859106ee056c290830d021e25f63d0887b0f1524ce3b8884c91db007405e48c18a423b4a424c149042218d4027806b15951ffe3b187610ebe1d745468a89140218cc02f8a708d53213c3ff46a38d52180435147c18ce61b2a1f8c01d07ba0f6400a81f483071d8c3b0875f0eba1d4c2fa85ef144e288c51283f11436120c28e861f143e2ac44be88ed03520c343e089df04d218d4330884b0ede1e343fe8183021e26d42044183830601243ae897d11da0fc450d85f907be0f74011802d017e23020c1c75d0ec6288c1f88a1b09061d84512861f0ebe289c3e089df0c6a1d4c1348661109a1dc441c87f110961dbc3c688490eda1f3c3d08ab117221a04505837512fa23b418681a9143e14741ec83d3043e06d416780c101a6042c0c189328f831d743b18a230ec228941f88a1b0c3e1d7c51387c11db126d61f180c109cd1f063ae8761144a25f4476830d03520fc450d851d0ec6288c2418e9f0f820124030805f126623041378ed50efe1e043c1876d0ede1dc43d0878d0fe220e40c1810c8f833a7c3ae8761144a1d7c5138a1d0d02282c4be88ed061a1d8c51183f11436187c28e84830bf217bc1ee83d308b608dc1f181b5037610244da880304da07843ba87c0943b1d743b08a2512fa23b41868ab10ec6288c1f88a1b0c3e1474241875f144e1d4c2fc85ef17221b743198865143a1dc43ff8e9f08123afc1f1845a9d3f1d744be88ed07e2286c011802d1d9a23024beca1f0eba1d8c5118761144a0fc450d861f0a3a1d7c513875307ba0f4c7708ee51d82030406880cf141624cc1b883070dba25f442f82370eda06d474f4ee5943e1d743b08a250ebe289c3408a0b1dc703447604ee18eba1d8c5118761144a0fc450d861f0ebe289c4ef8ecb8c6a2e1275fc0490eba1d8c5118761144a0fc450d861f0a3a120c3a9830d0dba21843b7897d03521e04499805b118209bc055497d80921d743b18a230ec228941f88a1b0c3e14743af8a270ea63b4c4be86331182017c50e4ab18cfa287c3ae876314461d8451283f11436187c28e875f144e17e42f78b850c6a18cc4ef8a1d1562116c024805f00c22304499897d06160c3418389b511da282c0dd80d11d952ac63ae876314461d7c5138761144a0fc450d861f170a18cc50e863513be19f450f851d0bea0f7c1ec84db1562012402f8061118224cc4be830d1d7d2ac63ae876314461d8451283f11436187c57c875f144e2e1431a89df0bea17bc1ef83dd07b20f4c11b817112662ac475fcebf11d92ac60da875d0ec6288c3b08a2507e2286c30f851d0ea60c3406286dd141621940dd8771136a1efc136803103c1287e3ae876314461d8451283f11436187c3af8a27143e19fc55883f90c0e2e1a558c75d143e17bc2fc875d0ebe289c3b18a2307e2286c5b08a1d08b601243b08a250c3e0f741ec8b850c6a277c02f8061118224cc558830b061a0c1c4da88ed141606ec01c81f696c318cc1f28b609dbb181c1fd43f187e2008c76dc5f90bea105a76bc5f907be0f7405e8eab80fe020432b497d8ebe1d7451383770b221d8c511848704de06ac3b08a250ea60f7c4be4ab18ebe1d7451383770b221d8c511848704de06ac3b08a250ea60f7c33f851912fb1b7442f88610eda)) (q (ReplayFast.packedGroup 6 0x39724d0c7ab10651e0e3c68863106d1dc63b88782933317d42f383df07b20f2c0778e15129700540d047ab910a1eaa4a3c03b01de385248fc6dd0c1e1b6247dc10f12fa056a476c4a31b7e0a1a40ecaa708062dba3c3c7630ebe1d743c3881d151523963b0875f0cda0adc35048c1817e232a424c625137d07b630481c680a7014c066876703da212410f83dd07b2230447282c303ed23063b381ed00a603344768849043e1d8c3b0875f0bf217d42f383df07ba0f641e586a309a223940fb81f503a607547638609003e00743028e7b0306140c0d08667085e23045c98b65086e2dfa472c5f90bea10643ae88f511ca18cc48f8b8511e718844dd40cd8ec21d7c06780cd0d4523b62fc85f508321d8c3b0875d11f223ec48f88f291831d8c3ae88ed134229fc07088c091db1d8c3b0875d0d6a039454488c18c662c3a424c75f0eba1d845468763151617e42fa84110cc3247c53241ed843e1d843ae85f50bce0f641e58019002e07b4300894705e6060c365866111da142442446618cc21d8c3b0875d118218cc54449478ec21d7c3ae85f50bce0f641e582b7052e1a8c17d84d1119b140c36448c1802e00643b187610eba17d42f383d907960bcc33081830d9618cc4768509118107b600b801900a6087c3b187610eba17d42f383d9079607b4333866b0cda140417d8661030623b442486331512230635a8a7e90931d843af875d151a1ad454041ed8ec21d7c35080d30d3d014e3b187610ebe1d740f68a8b151a014c4e1862116dd207631b8a0280a7014c408801907ba0f640f748118586182406a87ff8072071a029c1ed07ba0f6402982c30c12387c0e3868f803e07d2029c21f0d1e0194029468f8eba1d8c76b40538ebe1d743b18a8b0bf20f7c1ee83d3017e08dc4678a0300a618dc56541ed8ece19f410f87630ec21d742fc85f507be0f741ec83d307961a3c06b80db0ffe0b0c15b88111c9607b400d80f701ea104405e818310922a245318b6114f5204610f83dd07a600cc0328661046e1e1a347c767043e1d843ae85f50bce0f741ec83d30796134434780d50ffe204400b80390066140c032881d0c02182411b87870d92198417d82968f0f1d8c3ae8786903b1d8c3b0875f0eba0f741e986a1038e19b440e48118ffe17e41ef83dd07b20f4c1e58e4b003603dc07a80bd030617d42fc84110cfa1d843ae83d91022212453189c1119a00bc55348498bea17e420887630eba0c0c4248aa7123e26fc01788ca90931d8c3ae875314be26ec4a38a590c6618842898ed28fff0f741ec83d30796006400f8e4a8d1f13443b3867d043e1d843ae85f50bce0f741ec83cb05860adc068868f0ffe212400f85030d920bdc0c181f70bea17e4208875d0ea623d431988e50606247c4dd8947118223ca48fc61f16dd23963b085f50bf210443ae8a6311f627040188aa6909317e42fa841907b20f740f687610eba23d431988e514c623ec4e08623109123961ec83dd03da23d43ae875311ca26ec4a388f30616230631088c091cb0f641ee81ed0eba1d4c28e861f166a2cfc55781dd123e23941868ed291eb1d8c3b0875d151223e44df8a5f0c4a21260188aae8fff1d9c1ee83d9003221240f78019002e0f641e582f3030617d42f38503002a0f7c0d0821f0bf20f7402380bb00d208443ff866091db2d5c58a8b428fff1d8c3ae86330ffe29fc4d689bf14be039c3128b0a909317e42fa840e903b198411b87878c6618e44ff476789b63b72391c3d907a63944162466196aa0f641e58019002e2d041798b0f05aa060a194c015017509b63ba8786843f09b43b0875d14e21d8c5368723137a188457c821f166a3b0447a866116160ca40828015155d198600b801f155e077459f43298eba1d7c53983d307ba087c194822f04da19843b08a710ec629b439189bd0c421d9c5928353146e0db476088f50a420a1457c830b03f208dc02487530bce0f7c1e58b0b034204144cc89b507221b7419a8dfb10b91d9e10f87610eba29c43b18a6d0e4626f43108b350bce0f7c1e5876684db087c3b0875d14e21d8c5368723137a188459a85e707be0f2c1368767824e207459f81dd155e005c00a876684db212410f83290eba0f4c1ee823701821d84538876314da1c8c4de8621152609b41858049045e1d7c53987530bce0f7c1e58b2502ba0d4c4a58065146e04fc1bb8af3071a01f40c180fb0341212610f83290eba0f4c1ee823701821d84538876314da1c8c4de862115262cd4136830b00921d7c53987530bf20f7c424812702ba252c032837715e627d400c88ec93eb2d4c1ec83cb167e07741698aaf0306277e00b82f290931d843ae8a710ec629b439189bd0c422d4c592881d167e2dac75e8b8f066228da40ec7610eba29c43b18a6d0e4626f43108b250bce0f7c1e5801f003a1d9e585819d15b605d44cc46618ec21d74538876314da1c8c4de862116a6087c59a83d907a62be416286608e47087c1ee83d903ee00640f746618542284a194c75d0ec229c43af8a730ec629b44fa8635170a187c3108a55144626f210fc75d0ec229c43af8a730ec629b410f89bd0c420ca476589f486531d843ae8a710ec629b410f89bd0c42212411383291b5e19845a98b4b0eba0f4c1e58b8f06ba0cbc51b46618ec21d74538876314da087c4de86210652198450081c11be5) (ReplayFast.packedGroup 6 0x1d8c3b08a890f161f0447c81df01823b023f7c03f008221220c2c8350f5a1d7c3ae8763151616440d3805b0ec22a243a985f907be0f7435a818301e226b42da85df030a01b404c80bb1195077e3ae87610ec62a24183875f15161a043a9885f0dba1e2c3e088f903be3b02347ca7f0d6a060a0efc1df0ebe1d743b18a8b0ec22a24340829d00b617e42f7868f16261a8c02987e789b6116a347c75d0ec21d8c544829d0292016c2fc83df07ba0f6408880bf1196014410f87e70d1e21223f3c5f90bea390a0efc75d0ec21d8c54483070ebe2a2c34083770b22016c1ee83d9157a2afc4638111036a2a540fb81df137d1f0618381a70a42031408547bf8ec21d7417587c08f1b213c3df469f835223ea2c6c7610eba39f2208c7610ebe1334335869e87730f0408687ef06eb218c3c643358fde0f020c0c7630eba0f741e5806d047e0974504405b8eba1d8c50988f900b63aac3ae87610ec62a2418685210ea617e42f383df07ba0f641e580bd002e006401b8035034221244d68b0b15b62cfc21f80e1030205d43558183164a1b6c179885d0eee1f9c19a825d169608fc5044335850a1d7c3ae8763151607e41a98a4b06da0cd202dc7630eba0ee400c83dd07960054465802300b600f452f848507b207bc1ba825d07e10dd60da875d0ec6284c47c81a900921d7c54581f9044e27fc1ba8267043a02ac3e7887b0efd0fc63b1875d0bf239ec32b43b980b61d8c2fc83dd07b20fc40fa81d31cf6016c3ae87630cae1d8c3ae83dd0796074c759825c80b7284c02d8edb11e9016e3ae8763119626fc1358a1311f200ac02d876115120c3429081a900921d7c54587530bf217d42f785e707be0f641e983cb002a005c00c8047034226b41dc80ab0f021dbc3c68861021a10fc07180e10d5629fc0c186d90a060bcc33f8681081e29e450a83ef09520a34751806487731d743b185f90bea179c240847b043e29d42388449081d016e3ae87610ec62a2450988f9061a1484024875f15160f4c060841107720ddc1ba895b13fe0574735805b043e232c2408a62882303043ae87610ec62a2450988f9061a1484024875f151610442ed85910b1a256c10f806100ba27fc465826714c72964016802b14be288e51189be94b306a408780ab14ab1e3443187808823284c2088a27802a00744dd4a0194f2034c50a49bb8bf217d41ee83d903ea105c47a443f8ec61d742fa85e707b20f2c28482fb14fe03940c14411882203043ae87610ec62a2450988f90a4206a402487530bf217d42f785e707be0f2c0d089ad087e280451380e314fe11c4281850914ea19c451b8a550952133c5428451043e10744dd8b7b15b239b43c3807112b6016c4654a5594261d7c3ae876315161d845448a7901ae19fc0ae8b2902ea2b7a51bc5f90bde014c6da860708a1289e060875d0ec21d8c5448a1311f20c3429081a900921d7c54587530bde179c584810b14aa1e2c33e876d0f4221e44de872512b61b9c0ae857715fa15245424a018eba1d8c2f3841107960f7c0d089ad01821d845448a1311f20c3429081a90ebe2a2c3a98a590892289c53f80e315a6042c3c5878d0eda1dbc50087ef12b60574030805d15fa27fc465817b04ce0f02513c75d0ec6179c06087611512284c47c830d0a421d4c2fa85030a1212743558a270cfa134436c8e6714f1289e2f385f50eba1d8c50988f907960f7c0d089ad0a121aac281867101821d84544830d0a4206a4024875f15161d4c2fc8a5501c2060c51384b11bf239ec0eb80210046043c4fa878b0d0228da52cc75d0ec6179c1e583df034226b450988f900a629540718a7f144e18a42184a5581821d743b087631512284c47c830d0a4206a4024875f15162c4c085867f0d021e2c53c8a37942a1db406987a1137a256a513c75d0ec6179c1e583df034226b43af8a8b0ec22a242fa8503095215ac53c867f16522b7c0ba8b12887f1d743b185e707960f7c0d089ad0ebe2a2c3b08a890bf217d42d785b90b6a2a1453a8a7f0a0611c4254856b084a29e4029867f165205f456f441181821d743b087631512284c47c830d0a4206a4024875f15161d4c2fc85f50bce0f7c06f80170036042c3c5878d0eda1dbc3d0880f106e26f44ad815d1d4e26b451385df0b5e16e45428a7508e2109420d821f087e0f8c208881d14bd289e3ae87630bf20f741ef80bd119617d42f3847b090a120453a8a5f043e11c42248410942701243af875d0ec62a2c3b08a890ea617e41ef83dd14263b044cc801701ea03dc00d8a1b018226b40c186cf14fe02f44ad81a506060e5428985b50d6a232c2c883771c0639b40518ab6943b1d7c3ae876315161d84544867f0d0229e40688a1494371d7c3ae876315161d845448ec1019e033453c867f1435284e1ee83d907a60f2c5098e4a94371d743b08763151203d407b81830d9e29fc35a8b96942701243b1875d0ebe2a2c3b08a890bea0f7c1ec8121018200e401d8999006600544df8849135a232c1858a9316162b6c135818102ea380c592815d12b5280e2ba86e70e4928062fc85ef0f4226f4024845a93eb0c3436c810f10ce1e4641e879084b71d8c3ae825b0ca5270607c8e14937b0ddc0ad49bb8ec61d7423f847514e923ce20b83f8903b20745ae48498ec61d74479861f109123ce3b1875d11e6297a4dac3dd07b2))) (q (q (ReplayFast.packedGroup 6 0x2a2c1bb8591034e016c2fc85f50bde0f641e98121018228740ab8b290f3e014c3bb882d0a9e1b9c3768a4b08b60d7c30388e48133016406f875f0eba1d8c54583770b22069c02d85f90bea17bc1ef83d9013a03e447c8121018228740ab8b290f4e014c3b9887f0132116a07cc09d0eba1d8c1e585e700b2037c1ef819d135a1d7c5458761151217d42f780e301c229fc0c180f9030229e425485750a0a18b4362870e83030c3429083770b22069c3b0875f0ea60f641e584b50cfe031c594815715d61a8c15b87a103020bda07cc0590eba1d8c1e585e701be0f7c0ce89ad01c2038c3b08a890a42027429c875f15160ddc2c881a7064a03e435a8a790cfe031c594815715d61a8c15b87a3163a1dbc6e0882509811ad63ae87630796179c02c80df07be06744d6875f15161d8454487530bea17bc290830d01c6038453f8183095214142ba86ab0d8a1b9c30286b50cfa1a0426e8a150c160a3439146b586ee16443928ed10db106063b686ab10be1b6207cc3d3079618c43168360813b1d743b183cb0bce016406f83df033a26b402c809d0ec61d7402c85f907ba0f7c02d80bb119605d40258ab8813b037c1ee83d907a60f2c00a801d1c9626ea04cc3770b221d4c2f785e70cfa181c2088a0280b3016404c876d0f42016c3b1875d0bf217bc22d80f9157e005c04d809d14f20fbc52f40f98d6a1d743b1805b07a60f7407c823713fe17e41ef804f0436232c0c08afe8d6b1d743b1805b07a60f7407c823713fe17e41ef8b0f1596013c4658181802e02fa02cc0f900b61d8c3ae83dd07a6087c11b89ff0f0e016456540f9830203e404c876d10461d7c3ae87631516164402d8761151217e42fa85ef07be0f6435a845b07c60fbc53c867f0a32130c06080c71dbe23e235ac0f90302087c02d8441002e2afa220c7630eba014401b88ca843b182c1fd418181321db443c875f0eba1d8c54583770b22016c3b08a890ea617e42f78a5f030229e433f872904ce116c10f83e50f0e2d8c35181bb0439099e30583f8830b115c3c3821e83031d743b18185018208740c08a15018a3b0447c421d81f21d8c3ae87611512212400b8b0a830303e40da80990eda1f3c3ae87630376079c4ff80150ebe1d743b18a8b06ee016c2fc83df07ba02ec465804f04ce2b0c10e8ab903f206020c2c0f9036a02643b687e30f421d7c3ae876315160ddc2c881a700b61d8454485f907be0f744de81df142a0614194c329119506163b1875d0126013c0c289fe83bf1a0418382a8830b06ec771804681f302643b687a10ebe1d743b18a8b0b22069c02d8761151217e41ef83dd017e232c04d8a79030a19f43408a1503be26f402789ff0376110452f88f501a203e2220c05b0eba1d8c2fc83dd07be02fc465875f151616440d380990eda1e840c2867d0ec22a243408a1503be26f4028821f013629e42fa8e3083bf1d8c3ae809b14f217e41ee83df00b602fc465880f0f421d7c54585910bea17bc1ec80c103be049427388f907c60fbc10f805109021ad422041858ec61d7404c876d013629e42fc83dd07be016c05f88cb10f21e843af8a8b06ee16443a985f507b21c9439481850182049447c80c5142a077c20c83ef043e014435ac787152a06ec01589be83bf1d743b183df07b217d4060812511f2031450a85f907ba016c05f88cb14be23d404e81bb009e27fa0c2c6e70eba1d8c2fc83dd07be016c05f88cb0ebe2a2c1bb8591034e17bc2f389bd02ae0144093821f08b60fbc52f80f909b6133c2ba8b830a8e2a1207cc75d0ec617e41ee83df00b602fc46585f507b2049454d802d11f1026e3ae87630bf20f741ef805b017e232c41187a10ebe2a2c2c881a70ec22a242f7867f0a32026c4de84c300a20f8c22d821e81371d8c3ae85f507be0f6406080c7013502763ae87630bf20f741ef805b017e232c3af8a8b06ee16440d385f507b2056c54a80c1005a026e09288f881331d7c3ae876315160ddc0d3805b0ec22a242fc85f507be0f743c5809b142a026447c8521061a04340858023018e02fc53c88cb005600b44df8a5f013a06d40dd89ff009e106413383e307de087c24087d0813b0f741ec81f681331d743b1809b142a217c3b08a890bea0f7c1ee83d907a60f2c04c81211c9628740688b1314f20b0c28c809d061600e44df409d87be0f642fa8121143a016c55f83dd07960f4c725875d0ec21d8c54487530dba1fbc465804f046e27fa04cc85f00b61d743b0876315121d4c2fc83df07ba03dc53f85130132232c05f87ef022200fc4df830b15922be436d814b030902663ae87610ec62a2407b8a7f0a2620d43d6875f151616440d3805b0ea603e41d9830303063b040788111135a16d42ef818b013a026454a40f990be1d743b18761151203dc53f85130ea63b0450e86d90d6a03d40c1409b8fda1eb43c5875f0eba1d8c5458377034e016c3b08a890ea617e41ef83dd060e1f0447c81df0ba6144c28e8a7f14be231c07980f9135a060c1ca83c1031601b405d88cb10c2026a463c3dd07b20f4c1e5803b1c9521863b1875d0bea0f641da826b012e26fc0c58045135a03cc70a409b8eba1d8c3b08a8903be147452f851314fe174c3c587c111f20c1c3f687ad0ebe2a2c1bb81a700b61d4c55f80f301f226b40c183950782062c135809b137e011454a41df8eba) (ReplayFast.packedGroup 6 0x2a343a983df0bea179c1e58023002e00f401d81a1138623f44d786210616148432f884d109e21943c786db021a1aac208443f907a1e1221ec3df0bf20f746d840a784de121c053441181c6142454043298ad610c20efc4db07f106163048dd08307181c20840f9907a1e9a066c6670c090276303860480b7016c4ab8945025e246a02dc05b132204ac523409b87de116a04ac09501360cc41998b4481372d341968b5881331dd43da409596362cac1978b1c80b704b409489a880b31d8c3ae865080a71d743b0876315120f4c02d85ef07be01644ad81710182026404a80cd11f206a402980230ea614844fa86ab0bea179c1ec83cb0032005c17d85090d1d025604c8b7280a7026402d8053012a2b32029c05300b61d743b1805912b60f4c2f783df02e21d7c3b085f901361f9c351409b8ec61d741e9805b0bde0f7c02c895b02e2034c02985f90bea116c30388f2812b1d743b185f907ba0f7c02d80bf11960264559809515be289c3ae876300b2256c2fa83d914363852029c05301330f4c02d85ef07be1d743b1805912b605c43af8a8b0ec22a2433f86811401014e2f7805b07a60f7c3ae876300b2256c0b8805316e5016602d875f0eba1d8c5458761151217e41ef83dd07b20f4c1e5805901be026c05f8e4b119623e404c821f00a22a54082802b157a26fc0298acd0d0228544da8787159502662fc805b013217bc22b409b8132016c2fc85ef0306069c3af875d0ec62a2c2c883770046026c53c809d01f2056402d85f907be0f74028832881f3026402d85f90bde03e40c1c457043d03e63af875d0ec62a2c2c883770046026c53c809d01f223e43b08a890a420c340c080c10bea17bc0c2867d018a28541ec83d3059e139c305805b086a0fdc0c184411595060e3ae87630ebe2a2c2c883770046026c53c809d01f223e43b08a890a420c340c080c10bea17bc33e84e707b2031450a83d3059e182c21a83f709c20b2404c805b07ba1c6c3c38183088208cc567862f06a615b438941858f421db442f875d0ec6008c04d8a7901f223e43b08a890a420c343a9891e83072c8c21d8ac08303069c0c140f9813a026402c80df0ebe1d743b18a8b06ee16440d3805b0ec22a243a985f90bea17bc1ef83dd07b20f4c0908a1d01a2030450a81570f461e9c3b787730fca21fc0ef8729036a08dc0c2409d8132016406f805b0ec61d742fc85f50bde179c1ef83d90796049c0ce89ad025204ac5258a850aee15cc38587090d6a23e40908a1d146e133c5668b6316fa114c21c821e8137026402c80df0ebe1d743b18a8b06ee16443b08a890ea617d42f785e707be0f641e5867f0a32026c093819d135a04ac54285770ae61b9c24e872510fa1dbc41284c10182031c04e409b8eba1d843b18a890a321d7c545867f0132016406f83770b22069c02d87530bf217d42f783df07b2106447c81210182055c3d187a70ede1dcc412887f09861ca41f18453043e014c21e8acc8133016406f875f0eba1d8c54583770b221d8454485f507be0f6404c81270136008c07c8a79083223e40c08120883314640d3830d018e060e087897d02ad06063ae87610ec62a2407c8a790a321d7c545867f0136026409383770b22069c0a487530182055c06b87a1007200ec3b689bf1092217c18586dc81f3026c04c87630eba03e4542856b00b2016c2fc85f50bde060426f84dd08b6014a0c0c0df0ec61d742fa85e707be0f641e580150342140c4d68a7f01c623e40908a1d09b62dca04dc05903021d8c3ae8099024e026c53c81830ec61d741ee83cb07a60f6402c80df1c9623e42fc83df00b602fc465802b1445026e3ae87610ec62a241ee83cb07a60f6402c80df1c9623e418685210bf20f7c02d80bf11961d7c54583770b22069c2fa867f018e026c0ab876d0f461e2c3b7810f104a00b42618a5f07c610620c1c75d0ec617e41ee83df00b602fc46585f5152a0144719821e83031d743b183dd07960f4c1ec80df1c9623e42fc83df00b602fc4658a5f005a2a9a07cc05901be1d743b185e707be0f2c07c85ab0b5e29d436289ac81f314e404c8149028a14e404c812700b2037c3b1875d0bea0f7c1ec81810e4610fc09080f911f2031450a828d051e060c0728a7f0ec21d742fa85e70d96142221fc539013205240a08127083601643af875d0ec62a2c1bb8591034e03040ab879f0eee20b42a5849d0f82180c2f380df07960f7c0d087630ec21d742fa8999003a23e428186c9087d1f062f3805901be0f2c1ef8099029205040d0808b08651c8e04c805901be05242f383df07a60f2c1ae8dff02821b1604581a081f3016406f805b0ec61d742fa83df07b2048455e80f911f1060629c8099024e106c02c80df0ebe1d743b18a8b06ee16440d385f50bce0f7c1ec83cb0dce0d5c316854f0e1a20b433786750eee0bdc282879f030629fc0ab80e50182027609088f88133106c02c80df00b61d8c3af875d0bce0f7c1ec83cb033a26b404c8a85025616bc560809d11f203840c180f9018a28540c08b2b0c5a1c4c386828d1d1906063af875d0ec62a2c1e983cb0dce1bb4525828d06bd03e63ae87610ec62a2418685210ebe2a2c1bb8591034e016c3a985f907be0f740ab87a10eda1e2c41a810f0bbe008c05088c0813b1d743b183cb0bce016406f83df033a26b42d7812b0ebe)) (q (ReplayFast.packedGroup 6 0x28ba57fc60f16ed1f963b1875d07ba0f2c12e846f0ca100f65b787e307a60f2c307861116ee2cf45bc803d0fca1efc1ad47cf8cea1f3a57ec17500f52be63e087c895e73b3c4194aeb8a86129a570c359041d2b6e2128570858b0d4c107426987b20f4c162826895b324cc44441ab835620dc41a877106ea02a41dd810e82d705ac0b7838301b12b4e2c98576959f19dc55c4acd870e08ca565c045063a0492564c6750ada12c2561c1c5038e084414e82fc957b13b42514ab985660a62491c92303912ade2b68a24956712343324ab184f208ca557c38104e20f82553c7170e1e165c52f4a9b8c4e09647164a958cd21a7438a4a93896e1a22140c60b14f60a041fb8a8d89261992545c43b086e2ffa4dac677055e26d2544c52f02412a1610881fe85b713b416d4a81900e108253fc2b5052d29ee3058e53050209f40e242bb857607b253cc4950eed26fe4df8a758f961f7c4794a71886a0fea3b5c76b101929b6196882294cf001c5e14a658c1e331a531c7170e1a0dfc39c4a5f870a1ce2525c3150dc128e651c8064948f0b6414547b98f721f1c0ff42fd83fe1f7414442f985fa0f1417c4a39870e08ba51bc4cb0961289e29285088abf154c2af85fc944b19d42594a23815e018a47cc15d10f6050406b80db068a0d440d688f8943f383c2534a1d86ae21ea50dce0d0949285617b81d89427189c04e491b92362182504c013000a280e00c8bd8940305040d781650bf91df63be87ca85b70b6c076476b8ed607f2389c30d0fe91c4638986030e2127fe03e80ef034127ee43780ec93eb004c0028bca90c3184c43049c3847e07f24dfcdc51b5626f62a28421094a26ee21a84b504391b5636a8686936b0cfc14c49af9266197a4ccc345133126b615d81e503d926a615282869343125405e499986a20f824c8c53501b125f615f81c892b718040e4495790721f5a4a5c44f07f525161d381a092470a74144491b8c1e246c663491f8026355248dc00511fb00645f048fb87121ce247cc31907c123d6196884c907f20fc320409d8cd20272479c32d051207fc472c29d04220722470c6271109236e1bd8232919f044406b48cd9076222a465c21908761902463c67706ae0a62431c5451c1e218a442c6691bb121ee0ae81448f130a1c3c480ea90db1f8440648638a8a129a42dc15d01b5104628f841090ab069c736484f834e2bca423c1a71d59114e0d4845290870c446de483d834e37aa20cc58b083120c646d88e09003069c70147858a361e12091c31d02451a3e0d4868e8e471d5c39147f7862e38e236ec7590db91b6e3ac86da8daf1d6436b4159834e05620abc1a702ad05560d3815482b7069c0ad473f8eaa1cfa3a0c7550e811cf63aa873c814b06ac05246d98eb21b62055c1ab0155043e0d4810e821306a4084410b8352042a086c1a902191c963ab87248cbb1d6c32e47a98fee1ea23f4c83d10011ece41e87b28fc31fa43f0479d8fd21e723cdc8310f35205642788149053218c414482590c620923fec8630ff920be43d882e905b22144164799908e1e6241fc85b108520e643688548bbf20fc2ef48379072177a41ac8370bbd20ce41a85de8fe720cc2ef43c18fe60f023f8c7f10781061e0d28186831306940c440a9835602a23f2c62d0fc91db62e4876c8ee716fc3b9477783661dda3a9c1b30ea50f7e0d883de8e530dec39440a78356029a362c5850d89230e3af8e2e91830c5c72040bf836602fa05cc1b3017102f60d980bc82db06bc0b640bb836602ea0b5c1af02d505be0d7816e834306b40d0419d835a067245ec75b1b4904960d88124823f06c408f41218362048243ec66b1b691ce63af87388dcb1d8437246e38ec21b8a370c7610dc1066e0d6819a833f06b40cf47518eba1d4239bc75f0e6d1cd63af87348e671d7c39947318ebe1cc220ac1b3082921e61c38e6a90e71f8c5a447bd90c61ef2430c60f19fd213614587dd03fd1fd61e085df1ce21fd23f5c7eb078121261e087f70fe9208e14582010fbb388c3ee47d3910a1f4a407c6cb10170bc446647ef9c12202a3f6c987147201c4461403d8ebe1d7401e47e78a7210c23f2c75f0eba15bc337870c8fc7289459e861116dd1df6418877c8fa315ac21947cf8ebe1d742b4870c8f83211c43947b58dde1bb401847a793c6248c02888ae8f43279437589fa8f271e2c455807511791e2e038807312d91e1e15980da8f0b069c0638309021d1046087840708221e4a3c1c68b0d3218123bbc27b01751dd608b80d8824700e4091441589360a0c05e4413882617cc20a477389123a0a3b7c4910b2a17f232fc75b0cbd1db60d880f303411d4e24c80ba82e306bc0b8472984063a4a393c67309651c8e1bb87268e1717842f284568e1314942e2848b0bf9062e2ef89a103151b160d3836b025a055a35ac5f10bc20e844a5468f8a2a038c085467f835601442c7815a8cc30a8c1538c5c898319ac26884b088a70c3429085df0f06042a1efc529024100f6337870e80631d7c3ae8761151a014c2fc85f508a600f43af875d07be17e42fa83dd07b2005400e801b155e105c0fa812314ca270c01888fc88a7187c3108a65143e270a220cadf15b61b5457041e18616078221ec44900c910463fb8802807b014c3af875d0ec22a343308edb00a61d743af843d119e121c13781ab0ec2) (ReplayFast.packedGroup 6 0x14123dac4ff0ce212ba3d0c31f0dc91dbe0788120860f0c1c34086d88ec7171c1d486c70ea11d7e29a81208ebb059c06a47098a6a1b92346c68d070a181431387368c6715a4218461984160e7c10645fd8bda17ac2f0801d0a12140c33885f90bea16642cf84b08bf316542cd84b08beb01a4032827b0179157e2f581690996103e06d80d706323852018c031155d0f8601888f887bb00c450043d38062157a1e5c03113310d96018876e86c700c438442cd80623a12165c0311d2107ee01887f683cf00c42fe418380620f8202cc36307860d9201ec2cd079a0b2a018c183006218b4373803c80a705d416c8978806321cc0188b79065e2d444b2867303cd00c65b8887312ca180c3b1875d0ca608e45bc818300a607ec3e187c910821f0401886410dea10d43f3403193721f8c1ee83d300a61864119818312ca180c3b1875d0ca61f945bc85f90bea0f2c38d87a106ba016401886e90ebe103c4a48a2d0c6628a202cc18312ca180c3f187630eba194c3f2805908de2de42fc85f50ee611242078019103a1ed451540539372084402949b98fc60f741e9822f0c320854598461992ca180c3b1875d0ca608e40c1805908de1f8c5bc83d3079607ec3e187c910821f0430c84350ee6190438d87a106ba27a437489e48f431e844b2461992ca180c0c187e316f21d8c1e983cb086214e437a871b0c320d743d0c66d0ce62bfc5c346198c32279a029c18312ca180c3f187630eba194c3f2805303a607123afc18312ca180c3f187630eba194c3f280530bf217d43af83f70032105a3afc18312ca180c02c846f0fc62de4029875f07ba0f4c1e58773089208cc3d081c9051e0d724d5c5e7134d2656095894292cb060c02989598c52181242ccdc510b1252600c881c920319e425948d79222038446b48d3920e038c46948f78cde381a43ec949132a04a451948658ada0502407c90112d204b44b2480b8c5e0d6410647cf82b2087e05387710f4900c6018821e8f7f0c3429086db0cbe24cc43247a78cf20a623cac33304011d8626783fa8307014c0c18b6e8c7719bc6f945ef8c5e2b822f3ca4502522552220c32f10450236420880480a717fc3b1875d0ca6194404680530bf217fc3b1875d0ca2179c23843fd8a8a12921f8ce6f10690f666d6842084b70574034405380a621ca04ac43500d1014e30080950bfe07e43b1875d0ca61f9402981e795fe2dba029c7610eba17d42f3880e8063014c319803081db05d409a879501d902563f185ff0ec61d7432983f11d6217fc31d83dd07a61f944058095045e11bc12d40959d6211bc30485ff0f9e0f2c31d832907a60d840f387610ebe2b74571809515be110438d8a4c83cf0fc42ff863b06521f3c30087610eba17e42fa83dd07a60f2c03687e306c2079c3f2825b045e182c0e0840f0532075c00c86cb103a0ff212dc5f907ba019c00c80bc83cf17fc5054095864a3ac42ff863b0652096c3e787630bf20f641e5809503ce3ae417d81d71cf50fc675887bf0a7217fc31d832908ba096c3e783d3079621f403687e306c20fc411c87e50bde02540eb8eb88bdf0f741e982330bf201b405d85ef02de23dc6e98b2715821e9c58d48f787ba0f4c1198b0f16062afc3d3c2190f4d21f6758846f15ad202e3b0875d0c02296a3dfc5ff086218ee758846f0bf2180475884250966096c2ff87630ec21d742fa85e70fc6142473d86cb03ae1f9231cc77d00f5079e3b1875d012a1efc0f34637930e25d407288dc84b717fc12d80588c3318cc4f1458d889210ba1fec7e3012a0f4c1e5835d0ec61d7c5168a2f145218cc57f8b8484b717fc3b185f904b6007c3f187e51cf509a6117806284b717fc3f187630eba00740f3c7e50ca5060e13485f90bea060c21a83f7082e184400c8b3c8307060c3ae87630ca2180c32b87610c222bfc52d8b3c830721cc0c18b6916e20ff43b0875f0bf217d42f3845d08e2107c402884104b62de438d863b0c82184430a8211042a2cf45308b3103ce105a12dc62704b5060e0c18b7284d30ff45b885f90bde11442fa840f03062da43f18b7304d210dc5ae42698ec61d843af83dd07a6293c5298a510c321a0431089eb11ee28420c1cb7107fa1d8c3af85f90bea17bc134858d0306114420786190c6e18e452e46198ec61d7c527863514a5163630c858c84d309a430cc66715fd09a65b483fd0ec21d7c2fc85f50bde1a842c6887d03061144207861115fe186459e8b5d0f7e10dc13489b9037627aa2c6c7610eba17d42f3861115fe2cf4405858c91ef2c244dc43fd8ec61d742fc85e707fa189c328847104b7096c3088b3c87fb0ff45bc471f844e07121fec3fd0dce185c0298b7116161bac374871f0e4229dc30d80530ec61d842fc85ef0bce2a0c5248a690ae215dc09d813d08ae11440938959135601241fc839b0b7605642678a310f3e3b0453e87ab11ee038c0c34a7796e22c2c38d861700a61ba437586e707fa1d8c3b084350c72186c5418a4913fa0fdc2f785e70ae20f741e983cb14ee1814102835d045e36bc5894a778ec61d84255866b14ee0f945b14b0b8c2e1d8c3b0875f16152c560c380990bbd2c4e5be843716c52c2e30d8a86961306ec11741e783ce071252dc1d70d9528c62f785e7095215c23b5c76b083d18663b187610c3a186452d47b58f6a1d7c3ae8a310dd2)))) (q (q (q (ReplayFast.packedGroup 6 0xf4439b81ad034606c429d85470a820edc32e88d90eae028c09588530c6e261c28a8835105213c2051c757035a06c408081b3034606bc484889d125a24ec0708301072a14542788b0d1056207c3908ec90fd61fcc051810c876f06b40d786d8864f1ba42f883d10dce1cdc0d681af064e0edc36cc12f025a1bb448c43b78dce17a41e487510d5606cc0d78941076e1b64429812b113a121c23d893f0c8a24da36cc65d0a420c342f883d10dce1cdc46c87570a8214ec0d981a3035e17ec1ed883b10ce199436c871d0fea2354095889d04de24fa46ac1b3035a228c137898a876f17c41e886e70e6e236432e85e907921d4435588d5076d25060d681af131a04ac4a048d9835a06bc4ca48d5836606bc429812b0732227449284870c8e24fa429c1b3035a228c243847b131619144c1465d835a06bc0d888d5025623721dbc3b507660edc2a0853b035a068c0d785fb07b6148441d886710a2199436c871b0cba262c095893e864f1b9c2f483c90dd21d4435585f107a21cdc0d981ad034617ec1ed81b10cca23641938989118a29144788a4314821d5c1bb830d0a4209bc243885304da3b24424817b02ee0cae053814b02150c9e0d981ad03460c9c19586eb025226944d388ab1c96268a46cc1b3034606bc0d8893d12aa254c44f88d912a20c9c1958e4b8eae0c34290826f090e2124429c86910a61b6438d865c91c704a42c889a68dd706b40d781b111c604a446c43f18eb20c3429083f10db51ba62f883d10dce1cdc0d981ad035e17ec1ed805b0dd61ba44628e4b04de3952725c1af127a17c41e886e70e6e29142c88377035a26242dd839b0eaa068c2fd83db1c9621244468ded0d56394c72ac6651481394e0d181b111e206cc46285f707ae121c3fa85210dc6290a725c1ad131216ec1cd81b111e206cc46287550bee0f5c0d18301061a0c1450c8a43141a26ac52084870dc6376435586c1147a37b451f850f119926ae2fd83db0cc91fc605487710fe11bae0d681af0dde1bac4d546e9835a06bc3748995932a263a724c2eb0ce60a5c33982eb1c83189c3a286cb1c8237c2721c6950c09390618d85270c0a1a543724e398e8a1b2c5578df09c6709c411b4e2f8b3205b2716c5991291388e19e82989c3b0cec14c4e0d8b7a140a704c31901a214bc0924e038c5619526f9c0ff0b9206726f5c5110b62177a6efc631085d37760308b0a9bb30c6c34b86e49ba709ec05f4dd18a5e13726e0c62b04ae083a31cc6390401129e25385471ca936fe2188489086536f63b6852901e60f140904db58b2a115a6d8c21908760f623b0c60b0ec128b61a982b305260a643018601058a08340e38271074a08945164daf8fb6206c14484a5053a12d406d4dad86a629226d3c5cf0ea12c9e2ca826709222c9a3e8c7d10ad6094e30184b2848b094c12281829b4b0a64187829a978711242164b978c5a298a592c429084a2c92528c39d039229440f649e3891219d42fc8675144a278c2584b93898e13dc2564b91894a377437a4ae18c5e095c5704b8f8bf617c42288b7c97172db43088b3a970f13b46e04b8587a20f6c1178b7e97071c6c3b44b81864a04fa5bfc1b3035e018a5bec1b3035e01925bdc6710c092de60ab81870f561e7a5bbc37506692dce1bb872496e319b414b4b51871e0f02454c48f16a1129e2a384a6912f04fc2cc8170846b22a40708896846308c41e7823494ab09bc243865e8a170c34290810d14aa02a2283c50b0bc6141a5b7c3111d392dae2e781a096d319e45b5829b1c260e840cf84fd16d12dae33c83a7149a067c5b4c5c309652d962a384a496c716642ba4b61845608b40c14b5f8c5a39125aec62908de10ba5acc22704192d5e2cb873696ab08341078225044209340c14b0f844e2c3a324c48d0c92082c110866496a70c540c14b0f8416083430c8b0e96a309d404380ba969b089c22d47078b821c1c3a84b4b8c622d261d683a3041d2d16298852d04cd2d0e31883a5073a083a5a0c7110e2e19a439c4b3f8c1618c458181c9038a08341bc8b12967b0ea43a84b358c622cc6592842e96571944594c65904ee1992593c5bd03ce14942918266964b182c10e843107ee14ac2df85930916079a52ec5bd14b92c3e113871f15c62c3c0e44b238e361a22579caf30e492c3e1bc8b0e963b18ac1054b1b86b20512589c6311492082c1cf8b0f84e6060a585c5a302e12c262cf81709607072418b81c48dab129442c86d495ff07ac0e34ae3844e1c7c18b81c895bf006c51284b1101b148c284479d8f3a203256ec59b03cd2b5e15f875c958307141c081c688b3089453e82070bfe0de40e4445588b217b422a4abf8d961b44557c5270dc92a0e2b48a2494fb083c1bd820a94ef090c13e820a94d318ac1064a618c56196252ec52506c9296e317825115c1294e1a1820c94a30c445184a4f841e28c41054a4d874e03fc2e481a0949718ac1288a4b13d60e8400f81a093d718ac4f54a4b8b9a173c32c4a498c620832518c27906f6060a516c311030528a60d681af06a604fa508c1af03623872505c1af0362035a500c679095d27ae128820e93d317240cd49e38a4626e62e281e693331d1436449798cee0a624b2c3a10b8604f40ce4949870e05b247cc275041521ce32880870ca5207618a86e48fef1b0452547e58a4e1b8a3f1c5230952) (ReplayFast.packedGroup 6 0x6bc095889d090e1d6c2d7865d03461934327893700e205440a6894105ea0aa4496893b01c214540c5414d8a4205320a8c1af07a217c42c1857f128624e40a7c7830e7105360d981af113a121c137875b0bee068c2fd883b0bbe2144136865f0152187c0118417126903260d981af009e04ac44e865d035a0ed41cd817b02ee0e641ca805b124a24b432382f5127e250424380250a15013e02785fb07b639540d8804f11e203245218521061a07840d7893d036623140d6898903460f442f883db04de121c0be85e70e6e1ce43348153029e0dbc1b9814d02a228344f28a590d3600ac4db81bb1c0e08ba0a9c1b111e206cc46281ad131205ec0bb8399072a142c5028a19004600ac5b789b6829f05e4243826f0fea0f040a78153087e1e440538175021505e6137817882fb09bc290830d06ee0c040bcc17f02fa05e41e0843f0f220caa180c3770b22121c1378521061a1fd42ef817b02ee09b4053814b08a503260f0804f036223c40d781b3118a06b44c480a30bee0cdc064830906020c144db8a19141a26ac17a8a4100b6121c2dd87a1036223c40d7893d035a26240d1867d0d2e1a4c51e85e70b16146c57941e1809e17ec1ed875b1ca90326027836b066e03240d888f1035e24f40d988c5035a262405185f707ae068c1e08e8b0f223b3c19389b700561e1451e81e10dc90c9e027836b066e03240d988c5014626ac193848714810dae0d68989035e0e6c1ca805b05ea286219bc1af009e24f40d6898907a217c41b78377141a1a742f34327836223c40d7893d035a26242fb81a307823a2c3c88ecf0f42078451e858b0a36031c3fa81790215078633e86910bce164439240c98366231413789ab1481013e05181b3035a068c0d786eb019204a41b588ab009e174c2ee85d90a361454290899d133e26940f082a900b60cdc1d9832710910ece2fb81ad06120c144af89710d2e1e8219bc5f707ae06b444688810e7e1aac370867d0d220cda154c5f707ae1af437141e1835a06bc1c6839312f60bd402d404f835a032409481b311560dac37580a307ae068c0d783d10552257c015826b06120ecc02d84f113461d6c2438589071a25ec17a89a50c42013c52c80ab018203143c089711cde1ef436e81e10cfa06d4167404f861209ac01581ad035e0f441ed8049009e052c407810f046e1e3c0da878d03c11626184826b00560f0435c843f0db113c60d981ad1156068c3228647133602444b6847b0f160e3c54787f087671bac18481b3035a04a4455826b00560dac0d1875507261ae442483c10296223421f80ab0baa1d02154c1ad019204a40d988ab0dd6028c0d181af07a217c427882a907660c04186830512f626944b889ab1346121c17a805b0b121aac360899f0b661cfc445883b11c61a7634987388b1317dc1eb86e2866b24cc52a42f58bee0f5c35f86e28553032409481ad014606bc154838f071a0e4c4b6897b00b6074432389a3066a19342c485e907ae0f243a882f50cee1c522c4c1ad0e8a1afc4d2861517190cd60e883d707a217c41ed87370e721bec2c442a9819204a40d981ad11560aa4193c26f064d0aa6064812909e206b41b580a30bee068c4248881055225c419a89a50f4219f434988e3066f1c944d34335819204a40d682a912e21bac0d988ab034613c41b5833506ea26ac4d187eb1bf6212444083d10be20cdc39c869d0d022672154c1a3019204a4278836b066a0dd437580c50552043a340c0c7004a043a19bc0c906d604a405181ad035e0f441ed88e3134e1c8c39286810c6a19f44b8880f118206ec142822f03f20cda36cc14b015513c60d6875b064f26ac4d142a9835a032409485fb07b60aa43ad866513450aa606481ad02521bac0d988ab005a264c01180c5053a0dac2fb81a3035e17ec1e080f90cfe21f41548e3113390aa60d781b1096a037457a40c98dd60f5c0d981ad034606bc1e885f107b606c4489889f07220c9c4aa87390cfa13c43498691125603744a68369060a032428d8a910d7224744d5895104de0cd41ba8e47021e0aa401181b503ed1ae6015826b16ee043a278c5f107a206bc19389550e6e1ce433481ad12260e4437585fb07b6254c332895109e21bec35c836912561a6c30246b9835e06cc44f826f0a420c343ac867d0346212443486150db9162644281ee89e306bc19389550be20f4439b87390cd2189c38b4327835a06bc48983910dd60db41938953061a06bc0d9889f034617ec1ed866512a209bc2438de7035e0f6c2fd86650c2a25421dbc67305361b1c393432786da1d5c0d681af12260e440d9889f0dd6028c2fb83d7034617ec1ed832700b6199437186e512a21aac33e826f0e7a221c4468ecf10921c94182858912561a5c4a643278e3217dc2f483d707920c9c3a886e10c4e19a438a4327835a06bc48986eb014606c435f86bd126204040708745162d028e2f481ad035e0f442f883c903621b9c39b86e90ea20c9c35c86bf0d7a040405183b706620ccc37586d90252179c4a7893101ce13c236cc1ad036204042f883d10dce1cdc4d3897b133e0394278cb0d160a2c0438d82950c56390c58843b7835a06c42f883d10dce1cdc0d981a3035e17ec1ed8989118a291449e88f1147e28643ab859106ee14542da8301072a1994520826f090e1fd2051c6e70bd20f243a886ab0be2)) (q (ReplayFast.packedGroup 6 0x5742bb491386361b92488c3190a523852487c1490265241e1bc8ec290d30e0c1c08869120d242616e81d8920f0f3c1c18381017a018a47fc52309cd238e218842f0b7e15d246cc2eb03b123562a18b8291a309240ec48c987020de452448a384a2076244fc49508a1227638d86f491030e94018487f8be621f622885f4909304ec424486980d212540314853873a060a340c4450d0105de4a48066825f214c0978905025a25c2097c12f02ed214e4948a0d025625ba424c37d02d920f61968288905710cc6df89b88fef17842f184e68fe317b42f984e68e1b1d1438647e38b86066a3eac31302411e36257878d096507ce00c81f28f7b0eac0d047a1836206bc06a479184ea02f23c6c59309cd1e2e27a81e68f0301a413d80648edf165c398475f827e15da39ec25114f91c9e621860f18811c960b484dc8e47255c34447218a8a0cb46e3471d8a8a1082389c6010d9a1b2c29485c70a051c2629c87078e8a18ca37dc71b17211bb617582968dd714bc06a46e98b26166c21846dd8b82194236cc467088a10ba35fc3550f4d15ee2b4857b13c610ca35ccc350c22311a34ec5790d1a2d4c28a44e586a60a62271c4e50bd6138a34dc21104b51a5e106861906bd1a4e16885788c6718042ff863308611a36114832a8d03112c0f3465d8aea013a322c3310a8e371a31ac27500c518ce2258b968c43179c61945fd8bc615d22f3c611188117761118247041503860d480e085ff1d5417f417b835205ea04dc1a9013510460d4841087e306a41f845d588ee37aa2c4c60914a1114e3ac845283e7007c2fe41ef863e07ba0bfc52102fd077e30381de83e307cc1ea81f08b070c4c3b7457f8b7a1f8a2bdc62d0c6515e63378df08a2b19bc4cc450b84a22982278c6791571048e0d88122887f18c421843b9874e37ca1dac3871bb90ece2968dd8875f0ebc6d34397875e2daa1cac3210e110dde29387f686e70c843af437187461c1a1b7c631041d0db62998aca86d7182c1fb43698cda29fa19bc3890b3a1cda195c62f14a50c9e2bd85e10af10c1e33982ed052d0c0633686a485eb147430f86da855309c412e41ef8a5a1b920f0c2650cbd068e13983a503a209720bfc30d0db505f635586e282f31bbc0bc417b8a420c341dc417987261cfa0bbc1291255054e3a2871682a3193c388414f836606b44cd88c900de281a0a6c46f1bf103862908712819303845bc40a3805a278204dc30d0a423aa2027c1ad035e050c0278b1e80b703040ab404f8bee0f5c0d981ad034606bc1e885f10362028c027809b025e04b44688899135624543ad84870192053402d815307261cdc3a08919110e33542c1836d1d9e1fcc39285210cfa1b9448b414d819206bc027809b025e06cc0d6812d113226ac48a84870eb6068c1e885f1029a053c52a88511076160c2bf8919121e1cdc39c86fb0f05053e027809b025e04b40a680c9035e06cc0d6889913562454243826f0eb606c446880a30bee0f5c0d183d10be20f6c0a786ab0e8a1cdc5ca89190b060db431a8833106a20ec4078ecf1cde1c9433e86e5122e0c343108307078223fc482838d0376230448382eb03dd053e0d781ad0bee0f5c3718615122d05360d781ad0362234428a852112220aa448b40c9835e013c04d812d025e06b41e885f101920db41b48919120a1ce434d868c8193026c027812f025a06b40d785ad00b616ac486864f12060e3c0d888d10b5224441548917061a06cc44c89ab122a121c13781a30c2a379a04dc1b3035a17ec1ed80c9114605dc4d5804f0cba026c4a08521034606b40d780c9121216140a8814d00b616b441d88510366228c4c58a55035a0324027809b128218544c5414d8bf60f6c33281ad01920544027865d0136250429081af121216140d1814d107621444c588d50c2a197a0a6c04f013625040d681af0192028c2f483d10be20f6c1e485a90b56261c4c186451316192c327814d0e6e2e543a88b8d11b218d4361820f0c42203c302895d037a08ba0a6c7450bee17a41e885f10a0219d438a814f0961026e0a881ad0192013c0d78179013605342d485ad130e0aa402d4151835a03242fd83db0eb6054204dc1ad019206bc484804f0cba17dc1eb851b0a2a147c4c2898712fe0aa402d89ab11aa026c37186e51bb21b04348896f12ea23641b880c5060a0e5c41e409b835a06cc45181af121217ec2f8804900a2026c4c04179835a06cc45185fb07b605de2438150829b013c0d681af019224242c281a31076177c43f8ec902990546332898a829b013c0d681af019224242c2865d014617dc1eb814d0cfa1b920a6c1ad0366228c0d7890907a217c45b9898f0e721a44349898512de0c1434040c9836606bc027812b113a26ac49f8487035a053402d8755019216bc32e80a30bee0f5c0d183d10be21d0444581530e6e23642c1883b0a4225040a886e482a70f442f886271681054633e88871d9e222c0d181af0b061c9441d83710a3624a434b8938829b06bc027812b0bf60f6c0a68665127d053606481af009e04ac32e80a30bee0f5c0d681b1029a05444a082f5055224b408080e1162e1d143714151836606bc095889d124a01bc243826f0eb616bc32e81a30a42054441d87d510a20904308865e82a306bc1e885f10b06250c0a88736829b03240a6804e82a31bec0a8414d8366) (ReplayFast.packedGroup 6 0x37c24e83e317fa32145978bc518a6177400a89fb02ba0c941a0834d0516060c3ef81171b8a035406b82bd096a1ba425284dd0a72178c0d081409c8b0b0c0f64e138116051a593c15d12390bfe2d982fe885b122c2164adf8cea2b7a2bdc62d0af52c3e593821c8e7b18ac39e4aa38ce21bb24a4c62f1291294623c81e08db318a436c46eb82ba1bac42d4a078c2633324fdc15d06de21ec09f82550aca0682384c15d027d1c1e18c82c6865715bc43d4053800e014c195870713f6281c5e7870902ea285e00e8ba6940f006419549fb80322f72384c32d0a8a1c22383c32b00a6001c008800d0e0e25ec00c8bdd17622f8c5ca899d17c925ee00c8b9e8e0f0cac00380131ccd0cae029832b000e1c1c67d8cdd179a15141968015186605d4384c79d07d6395a383c6110656001c551432b8656014c008800d0e0e1c243088cfb18ae34045ca8a508e1335ac6338d7b172a26746be4707940e3052195c013151d014e0068013000e014c733801d065600645d38bcf173e05d4196870717d21c245f384ed05b225ea384c62d1c8a22145f284b70e111c1e1968175000e151c4fd8135096e1e6c7458be480a70cac0038013001a049c06f8285093a2c3c7548cdd180232ec5e6832d002a30cc0ba87070a0e0be468284ed05b2014c7098a168e0f0cb43168b5f110a340c25b87071cad3aa6003832b0c222a8e67f8d2117c20b541968aa29c6308fc4114b0f8656001c5878e31002618446198cdd1976341c0ba832d0a8e27ec09a84b70f36340c745c60914e938c63088e84961f360467f8d2117c20cc416a8aa3802a208c11f8c408657001c0088013001a2a8c7598b0f1c623a2c1954e31961e00340098011000e2a8c75980150c6238c4745c8611d552c3e00680130022001c5878aa38c62007400c8bc5173e2a8c5d882270c32082c12181d3123a070c0b382b903052c3e0038011002600341f18eb3002a3aa45af832b0c4205d4587867d096e3a2c3064ebd8cb2192632486529d1718c43088c010e0e2d641928e56865718c45b68e8b198e319c1958619041625c475cc24703053aa60068013000e3acc00a86311c62188458784b713f63aa2587c6310c222c3c65d86091a0538c6009800d1b0238c46208b6b096e27ea759cbcd19cb18445f04ce199ca183c6704eb186f60d6a756cd6b0c1e35ba755c6111a0939ee31782511cf61d14329848d14ee1992754c6111a0d3a9e5598cdc9d4709441b74e9f8c1e333274eccff1d23183c6824da38c22368a746c6111afd3a2e663822718293a1600a8bcc9c632db47188cc69d0700545f04e7d8c2234ba384c7091cad39ee3a2850a9ce30cb414487db0f8e2552736c01917cd39ae70a85eb02dd29b611f8a6c9bf311b46fc4e6780322f124fdc3310a8e27ea72ec2891cb321dc37a4e5580322fa2729c62f1719392e3078d2094c310cc3818650948f18b453049818c5a26024bdc97b148d391e3078d3e961f32ec59d8b0f1801390e3078d849c632c3c60a4e1d8a461b3270cc1c7039207945b04e0f8eaa1d5c3794e078a8610dc1ec4df38c5203326f8cc6b1bd7183c6334ddd8cce38025c3c2d9170d1b7621286dd0ae935c62a38d709bb3184c6354dcd84fe02f2251cdcd094534463078d109b9f0d040c14da992fa38a40c14da78ae6013a6cbc6111841364e3088d989aef05d409a4d2d9b2618446874a1b8a8a286c38e4d1d8c22307a685c543065e36ea678c81f09e519761e485f107a20d7c32e4b838a8a342a153c2a7170533b63138dce99af166c2cf85f492fb08944be442d8bda17942488575085932960b285f496cb2d94479c81b11e620825cac22703092dde5bb8b94988f089c0e44c438a921082350c6131b2d0cde35283370d4130d63168e1896470a945914b958c562c3a5c6cb0f16ef089c5bf48f38f8e1f844794b738c5a373a5b5ccc70c1235f25a9c2a519952d063088d8a96530de41644b178c2234b2588c61118cd2c36676860f19e12c1616481c296031794228463f9baa18fa579c60f1aed2b2e10a81fc957318446a44ab38c223482549c61119552a463088d72951f32ec53fc611198d1e76210879d0269261e4c3828a94c315bc2184a598c2235ea30dc61b0d0d294e3088d3e94a326746814a4199f628f63088d6a94330e243874a0d874a0972503c611180127ee0ba8e568e0f14e42a387071a0d278e1988d2893c316f42b949b98a8a36a24d5c4bb0949267621b899c934b0e840ce49a384fa2aca4d0c5e303411f7610a832d12aa1f746dc465b8cb637ba4cfc32f040126762a28e0f096e0ff24cdc21903fd26662238b96932b0e1c106499384fa19924c6ccd70c16358a03cc77b00f1262e3088d94930f04d44c2c79b0fbd20f6152883c930707d40e149818ade10ca4bfcd1d194a0cb469d497b93f61f62253c331094d25d629c8dc692e307ac4afc2b90385257638d8a9292ab0cb40ff44f989f214524a9c5ff1655254639d850a929f36e443b889c929b134c4a648778fc221da4a6c40d07e925261aa820c928317fc3a28b291bdd24fe3008e1c927717842f585029273018c03385a302d924de2df8ad2926b057406b49318bda166c2fa492d84fa0a0c033492b87461962494c6010bfe0d1c14d83a5041d249619d83810419247603189a100d124661c0822e922f0b1c1c180d6922b))) (q (q (ReplayFast.packedGroup 6 0xd5414d48bb86aa3b0a3d0cac700162cba3c9c7a11ca2035a095c12b16fd1d7e00f8b8a8e1b06b40d781408dbb06bc0d884cf01ad197632e88f716be1b72376c13f02820c944ba465d8bd21972095c12b11763c742fb85e907ae1e4c31d875f0e1a19cc1758aaf1bae1bb436686cb0376193478247938bfe18043c949038ae2050245dcb750c1e2db2450c4710ca9213621a83d8825704ac00d8b3b160e21344b58627114219dc3c948a1963e2d1c1088b4f05aa23d2426cb0716ce2d1c78e8211035a06bc4508b4f05aa2e0442648a1835a06bc5088af5027e0504192853907b210d45be889b80122b1a095cb67168e17a42fd847107920aa478e8ad5042206cc0d681af11762cec4e1823f0f9636ac48188a11136249c210853902562432493c43516fa0154563490393861f2c6d5823f035a06bc0d8883100e2240c568892708412b965be8ac695a314e4061804b15ea2b1c5088f1a921b050458f48bb842222ec4868ad10ed524364868927886a2df40288ac6921b06b40d7892700de243245dc1b311762b4611f8b3a94c31f143dd81ce92d717a41e885f1079225aa36ec5e907a217c41e486dc92d70d842bb804e8e1b0f242f481ad035e0f442f8870c8f273c741e883db0c0a08cc3058b8e8ebf17a40d681af07a217c41e4835d0ebe013a386c571009e05041b0414f836606b43c9814e8dbb0d6c6d3430186020f8c2fd85f1169a004c59744e78cde1c32180c30107a20f6c119430187c606bc1e481b11e3a2e3c78c86dd1e3e0054154830109ce25ac3d08f2301ad25ae1f18b8f0ad615a400a83c907a20d8400b8b4700220f5c0d683d107b60f245688af115f62b94573823f066605d44b544e787c629840088af486030f8c78b84e714c20f8c5c78f171e3617c41f184e70bee137c33b801707ae0f442f883c906021ce438682fb186a070414b43018bee0f5c3048301019a1b8a273c04f0bee06b40d783d10be20f24432835b14223bac44284e69e3f3c7c7904f17809e17dc2f481ad07a217ec1e48f169e3f3c741f18b8f1e323c7c0d781b114221e8406b8f1b1e47070425586049e3f0f8c7908a618bee06bc2f881b10f42035c16184dc8dbb007478e80191e3e3c9479183e3171e0f6c1e485fb1e3219942f481ad035e0f442f8860503a6071c79387730ca2298436e8751027e19cc1ae4f27809e0a3c78d4f259e3a0f8c5c783db003217ec3328f231e3217a41e4860516e62dec33c87511e361dcc3284f1f9e3a00641f18b8f1e323c7c791c1c10f423c860038011152d3c662fb85e9035a0f442fd83c9084e18b478c4f1f8bf60f6c33285e907a20f2432a86530c0a1dcc027870506ba375c3a84f1d87a20f6c1174f1b8bee17a40d683d10bf60f2402783dd06b53c660278f1787ba0d8278ac11509aa035a789c4d309ae079a18fc31f1e2309e40fa4f0f87460d82786c1e505563c2e78581c6932314b44c84f0b8c020a5a180c2b50c120c0276ec67907423b72784cefb02413c1e74b8a310391241e175890715453c1600f81d905d61422781c7330e72154c2ce8eea9e0314243c64eff83aa070a557c6791dfa2a8c1d982b5155e280277ec6e30fca14b42574efb8a5214bc2574ef98ce61b2c7708ef78a4e244a77ac6730dd9396e13f80be9af3148c2ce81e68e6b0e1439a4d718b6e1d541378e5a9ad31b343a84979867e25e22c0c581194e35c46b445818b0235e42a48ca88b0315142a18cb28a9f10742c08833105e153a56cc65f15b21d02779c2750cad277e00c89de9d9f00547674ef1893e1532777c60b03893b4e24a8ed3079e02ea769c05d1da53bb600b81a08b4b169439c4ecf89363b3a75cc227040d37de1108d0983d20712566c2791599334e1468eeb01a605124e0c38302e1252618989c090a70c3c4294881861e25244408df6927f17fc492893e85c30b8415682968c7f18fc0fe4cd181aa03642cf816e992f19b414c49c18a522702645c5930b82079a644c62f0e2d095612a8eb8990f325c6458c890a86321a64bccd30a92151c6684c958c620d1c126820e992723fc7754b839706344c64a85491a112e0e5c185470a86324a5c1cb83192d3bae33c84b090571ba44154ee98b2a10942bb4ee78c62082a772c2ab05c23b62771c7b509fe0bb418380171c120402770c67305d61b424cac995027d17f62c985fd09c13b7e09f8edd874e0a6a76dc225055e08342ff81c89d9b078c7664ed98cf20a5a76bc59f02d93b561d581989da7168c0b74ecd84423b342ff81c49da319cc7004ecf850602ea766c2210486082a765c66d056a0a5c2c482989d8f19ac25786071b9d3b06032848f010217d275fc515103a15e2415c52310551c36313870c9d67164c29185bd03cd373e6e783f89d5726443524ea982ba0192745c3a106b91bc62a186f09ccf0d741d081409caf297422383630865373e1fd8a5d09612b761988ce693f70fe41fb852315b90a2e22483f6815b18a4003861117c202b416a800d0c2230540088053039600541458d2113f6188411f8823064a319c1958caa93f718440e58621047e208c1978d808517089c2ee8b590c322dfc6338cab12e2373a056c28b000e0044009800d05aa014c65e8bfd190a2f14629815d13f621344118211047e018c0568c3093f70c94197887b0ade333a145c0070022004c00682d500a6) (ReplayFast.packedGroup 6 0x1b4c27f84e0819704a4096896313ae170c0cf409786ce1eb46f48159009202643d58389070a032c25a80c501820f341e78097024a01044e685170fd6177c3ad8ecf13b11fae1c48385079e11f42418373939e0c2e54689d8812f17cc29a85330a5202fc4ed89cd13aa00fc3ac89b10baa0c2c4e887eb115209844e2406f93960e4409481a5079a0d9c1e781870312037c0368121023a0dcc1ef85f30a1a14cc4ed89d5139a1d6407389c900de22b401f80bb13620124185862502b21e8c07c87a91cde0f042ea86db04c2274435689c50c9e2772037c75913960e4409481a506ce01bc24289c5106637a40ac80970fea0c2c42189b091d311f44198de902b2012402880c7817622b2062c0c511ce031c4e940c581960314474418b834a11ec03885b90315259e19085351c2925861d081a0926f00ec70b492f81de0e5a3f2c59b092206ca0a7c495029d1b4e29a83210dc11ade35b873e835306a4290883a8d7b1ddc2c984a9092610bc2b844878d7a1f9210dc4870da5084e49782131a46086c601492f99922ff410c8cbc842708541098c16821b038c08648b98ce213ec259468586f20e7c0c144a59b66370c3e08289094a1a1437a48b7898a06ca45ac42f046a10c2459c62908920f22458c4c50a663bec30083f88f4313343d048af8a62211e24581b28d4f12a4353480f91020fe22abc32d0f39153e2ab843082671f2c3cd8132882316ac23a854e877b02f41de8085010e25821dec9670106271a182c26516a1028e28685e30be606a427480a3018a031c4eb89cb13a627344ec85a9025a14b43ad85df106a276c3d487fd0c3e056402488b1080d028e28685f308220c1401180a313f222dc3ad80bd017e012442a85b50b6225a404289f68147008c28685f3035216a41de88470bbe01243d480bf0d8a028c45743bd82061d6c4f389fd025a14b406e814515d10c1628681a9101e16a418285df0eb60ef44f3812d03010c163d48ec90d8a043c18289ca901f14342f181a913ca275c4f789f9060a1d6c0c0810f024e04a43c78ec9101e1dc42ea819f13ee01b404288b50da709bc05444118a1a06a43ac830d0da6043c1ba88350b5227bc4fc861f08211b4e3ac86d309d214342f185f3004622c40248855108e16d42d88969116e27dc04280bc916306a401180bf116622c445b85850b5222e43ac88331bd224bc06289cd005a22b2497c45301be038c0ab8127033a203a45cc9f3005a22e245bc9ef005a22d2458c8b713e2121c45848b7805a120c45b48b393da00b4459490b879e0f5416448f986320472476c4cf113106b677184ff035a04f448048df82820df41ae48d78b86172448048d386a60a6a45fc3411329054e337862702a522ae25789370965229e1e6831719a118e611f8638914b035406b829d096a23b244cc899095d226e24584971bdd00960128eca913300946e74255804a0952449c02513f522060128f1290a700946bc482b804a20aa3d0c0251d8d1e4e01288808f1700946454777804a3aca3afc02510a51c360128f068ddb009472b46dd804a386234ec0251b5115ee012857a8d030094340465d804a1a722fdc025145917de0128b608be300945aa4245804a09122f4c025164916260128a5c8a0b0094587445b804a16221edc025149d0f5e0128b1287a7009451843d1804a2cfa1e5c02516690f260128b30806300940184365804a0f4a1b1c02507950c060128364859b00941b14235804a0b320fdc0251d5d079e01281fa836700940f34183804a060a0d8c4b71c2106be0128671086636fc259846d0f1506b61768ea4829f017c6e9412b81761ddc47c40738c0e033202ac6711c01013e3328656809b0a74726404b8a861082013c67112b100965c5804b004a009c18083d7035e0f440d88792804b2e2c0138301035e06cc012843d0bd217ec0d6812b009e013400e835516fe2b541018471029e01cc36e8019190e001402a41ad804e00945148b8482572e2c0128301035e06cc21e85e90be215cc36e804b8032012a039c027060206bc0d98025087a0f5c1e883db079201cc0078b331632152459b407395ee2b9c2a48afa80ab17a42f88301035e06cc012843d0ae6013c19288a5035a2aa45558a9d02ea15144b688ab00e63782026c027170a0092025c02700962a7c0078a968097009c1eb83d107b60f24002800315d9009e0128301035e06cc21e8ddb025500963d08025158e009c0048af4804f0c04452875f0bee17a41eb81b3035a06bc1e481b10dba284401382f70a0a012a013ca1106021b7430580270cb9012e02a823501c6234c0258892804f06c40d780d501ae12d414e8a1106021b7400081ad0e1a04fc29c8325004e013211ac1b3035e24bc02588be80ab22940d981ad035e06c407388d7009608d2026caab1b8e2a82012c7a1009a226c012830104ce12d430581ad035e06c40138aad152e1b745088aab1542183c55a865d01aa0a7437640298c52375a013c019171500960d681b10052009401388de809b2b1c1808009009a0fbc5058af4809b06cc0d681af00aa2264026890a80ab06cc0d680550096229a180caaf16b60c045bf85f10bf6116c5574ad18cf2134415b86a6955f2d6c0068ae492eb2304023496b88ba08e46dd49278c5210ba486c251163922963af8b06805306cc0d681b1114a00a444748f78cee)) (q (ReplayFast.packedGroup 6 0x169c0d383cf0196258c03780c901421ec2065c5e30b4e170c2e785c90b06275c4ee89d513921bbc3aa83930a22233435b40c9890a178c2d385e1034e01c403789d10f5607ec2e289dd13aa1d5428887f2813f12144e589210bc6169c2f081a70f3e1ea404f8cd50192258c03889d103f617144ee89d50eaa14442ef40419396248419a85e30b4e008c01688e71c2a049406f80c102ae1e7c66a87ab0192258c1c8818680570d9c1c2838906fe272c1c58921033e0104456802b03660cd4065815481cb239c34883948197272c49081b3066a169c3cf8cd50f5620b404f80c912c60e44038818713a20b340fd85bf13aa27744eb86ef0e7e13b42a640c98b4e170c2e789d713ba0e4c073409f8f3e20b43d58cd50f52272c49083350b4e069c09789d504d6258c2e185cf0b9a275c4ee89d10eaa0e4c377873f08f6153427585de80570e141c48041115a0e2c490837f13960d9c1e783c30bc6143429885250a6604344ed89d511ce0c3404f806d0056043c3c780a18ee2086c33289d8813f023c0ab87a306ea042c34780df0342258a047c127019500ae1c283890a66239c29889db061a1d6429289d507162484086850d0bc6069c1bf89cb079a0d9c1e783c300da00ac028809f0142273c04781570d8a049c09489d712c6067406f84530b6216cc4e889dd0dfa3ba2047c7a301f237a41ba83c110661a3c1c785b112c6271404789d0805714cc473802b1362008c29889db061a14944ea810d0a1a056c3cf87a30fa60dd408580e513922dbc0fa89c503960e3c131824080830e2c1c483851242069c1bf89cb06ce0f3c1e1804111ce03242f1850d0a62149408689db13aa1d64186817b004602fc05e804902b61e8c07c87a906ea1a3c4b18083010a27144e883050b6227642ef84750c4905ee186875903021a7c09381290092032c4b180bf0106067402189c501be26c41c7826102f50cd6094812d12c6170c4eb40c9879e032405f80150ea5032601b819f0366169c1c283890082239c1c5892106fe272c1e68367079e0f0c05e801b003a01f40348e7912c638d44e4812907220314064412f8b4e272c2e485bd12c604bc135c391031101061e683cf0082385c00d80bc833f0e2c1c4838512420dfc4e583cd06ce0f3c2f585a10e5a16742cb89cf13ae04b40c587a30f4a37a41ba8771033e09ac020833484d724844e988e704d601a405f426b8046010c3c289b0833f24844e7819f1396275c09689d3034e01ac4568051090209ac06e88e717da2fe455d851b106614f429f8bf717ea18a4194426b84d60cd606d812484d7008c02280ab04d626c20cfc0c1018a04941b68023008226c44568051090209ac055418b82b2055c02880c1018a22b40208124821b14ac29980c4812f0e241c280c7012e27441bf89cb07220e2c4908129079e15f42ec858b0b0a274c4eb85bf0eee06cc4ea852f0a56239c4e680e3061a061c3d78375021a008c01688ad010202f2063c38906fe0e144e583910716248409485e50be6031c2c78585139e275c1808495092612244e688ad13b2274430f807103120cd43d840c788e60e241bf838513960e2c49081290eb2069c1e68367018e062c3d687ab1bd21fcc0ab851d0a26148406089cd13aa239c24883df033e273a0c5c4730bda272c1c881290eb2069c0c4818b1bd220cc28e8513139a2754166849913a201c4456418b939604a41b3815582b200240ab40c7939604a43ac81a706ce274c28c88330bbe37a404c8157018201bc062409787120dfc1c289cb07220e2c49081290eb2069c1b383cf02aa275406380970f3e37a466a87ab031201b403888ad017a008c0c589d30a32106441988e708ee01044e6418b87120dfc1c289cb07221ddc42989d70b8e2774073c6ef0e81031e1c2838902aa27541c589210b16039c29189d2812f0e141c4815513aa0dfc4e58391071624840948759034e0f341b381570182031c4e980c50a320f7c03780df012e062c45640c7870a0e240aa89d506fe272c1c8838b124204a43ac83cd06ce16743bb852310a6275c2e389dd018e148447383df01be13f43f540c787120dfc1c289cb0dde0e441c5892102520d9c1e780c70e8105561c4837f070a272c1c8838b124204a43ac81a7079a0d9c1e7851302aa1eac27987f308f211d41b94625951a273a279c3cf06ce0f341c28389071624841bf89cb02520e440aa87af1052144c1e1858b0b0a274c4eb80e70bc614bc47380e309e61aac35689dd0dfa1d42073c389070a0e2c490858513ae15f407381b282ab144c3ac81a70312061c036807101be038c45688e7017602f401f8049004601044d889cd0c4a11dc20387fb0d5237a441b81550b16030454489d2818f069c443888b1bd21ecc41d8159031211ec024806d018d039e1c4837f070a272c1c8838b124204a41b383cf0b7a17044ea89dd0d5a1d0c443888b1bd21ecc0c4818700da01c406f80e701c622b44e488e701761f5402480c102a91fae0c387ad1bd21eac3ac81a716f2056406084df0fd61fcc28e8521139a239c1f78125139e010402888ac8fd711dc23a89cd07de273a370c6910dc1067e06f838906fe0e144e58391030e1eb46f480990f5617cc23985ed071624840d383670b1e2de40ac80c100a222b424d8499091e27644e689d10eb617543f989d50a3a147c4ed88e70d22) (q (ReplayFast.packedGroup 6 0x2734028861f184a308434488590941026e1c4837f070a272c1c9802b071624841b380c712c6026439f86ab0d5e15fc07f89c88133163c23981a7110e222c6f4883b0cfe147445684991399021e23984950922122445689cd13a209bc30f85b715b1016e01585ed0e620e24015805b092a17942f6838b010e15c4266806308a9021e02d84270f05016e1c4838500e2276c01585f30bca17b41c58921079a0f0c4e7858f010e1a2c34c805b095215c404c89dd0136174c28e8521018e2734473894712c5026e254802b0be61794280838906fe0e144e58393071624844e7858f0eb600ac23981a70d561e0c21489d10b6e3a8204ccdf30ea1016e1c4838513b61d6c01585f30bca11cc2f6838b1242069c1bf89cb06ce0f0c4ea8513012e27746b48751019a18a4325864d0aee27444e281270b620e3c13280c70bbe03844b187a911ce016c2c140978a261d6c015847307160e241c28921034e0dfc08589ca810f00ac2f6873080e300ac2f983cd00e1010624489d080570e141c4838b12420f34015858b13a601044ed852d00e101061c4837f070a01044ee838b124200ac2c289d70b16274c3bb858f139e17442be83cf012e258c2e181b30a5614bc473830b061a27344ea86ad13960e4c17a888310b901061c4838507162484015858513ae163c4e7858b13a60f3c3c5852b0a5a14bc4e689db11ce0c2c1e18389070a0e2c490858513ae170437e87510d56162c4e985db0c3e1efc13289c50c9a1e0c3b7402b87160e241c2892106fe272c1e683670056273402080a1013e276404381b30b3a1cbc2cb86e513ae276c30f80f901922742043c389070a021c4ee802b139a027c4ec848300820e2c490837f06ce0f3c1e185eb0132149c29a89d511ce028c37e87510dbe1cc204cc389070a02644e9850d010e277401589cd013e2764241804101420e2c49081a70786276c30f809b1076177c3f9886710a21ea441680a913aa02fc3a886ab0cbe0eec36d40bf87160e241c2892106fe272c37386fd13ae04b477840a987160e241c2892106fe272c1b383c30a52239c06280dd0d8a02a437e89d681370e241c2802b139a027c4ec89db0c3e026404389dd008202841c5892106fe272c1b383cf0786026c4ea852911ce031406e80a90dfa275c2d580e681531d443b18c6f0d561b0c0bf829510be317c6f4833102ad026e1c48385139a276c30f850d0bd6120c2d485b10b6a275c4e889630dfa0ebc355864f138a07844258e6f025e1b5a04cc389070a021c4ee802b139a027c4ec848300820f0c429852d019614bc4ea89db0dfa239c30f87510d561efc1f882650b62271432789d0810f0e241c2809f13b2010401589cd013206cc043852d13b6187c0864087808202640d98389070a00ac4e6809f13b2120c050838b12420dfc4e58367079e0f0c04d89db0c3e021a04dc50d034e149c29a89d511ce03142d988350bbe21541ba87a90092055c093812912c6067406f8109004600b405f88ac813302841c48385005627341c5892106fe272c1b383cf0b4216742cb89cf13a6275c28b8098810f0e241c2802b139a147402080a1071624841bf89cb06ce0f3c04381b30b42165c4e7809913ad021e1c48385021a274c1bf89cb072600ac4e6851d013e276424180a1071624840d38367079e0f0c2f5814313aa14a447380c5021e16dc2dd89d112c602a44e486af013605fc137826510be22b44e28de9010e023c0ab410f861a069c41a80e110aa0dd41378049021e22b401180be828716cc356883b1116219c39f86d70dce04be33e8730821b0e241c2802b139a027c4ec84830082167442981b313aa14bc2d986ad07e2239a085c3930b661ab475040f987120e1401589cd013e2764241804101420e2c490837f13960f341b383cf036616842ce89cf13a60f9428b809913ba193c4e281e110a203e43f486c50812030406280230249039e4e9850d139624844eb812d139a276424181a711ce031405186c513aa1e946f48527126620cc4ed8a5503c216bc20c88ad00460ef2065c389070a00ac4e6809f13b2120c020838b12420dfc1b383cf0786214c4ea852f0146239a064c9d30a2e120c0d3812d0b5620ec2ef88510f5222f452a86c502b226c445680c5009200fc72d40bb81e60f7a054ca4d0772021409388ad005a106204cc47d034e04b437784110b5a23a44e885df00da1ea404c826b02b2258c0288085115902861c283890eb6276404fc3cf0cc901c634886e480830e141c4837f13960e2c49083350bc6169c2f0802b139a069c1b38041115a01c44b18391013e223405080a90bbe11dc4e881fb0b7e277407389d681530e141c4837f13960e2c49083350eaa27742e08143164102862f185a707120dfc1c289cb079a145c28e851113a6276c4ea86e10b7a171c35589d713ba1bbc39f409f86ce0f3c3d4809902b209ac024806d017501c619a81a70b9e17342e489dd13a227543aa85d50f520552020c38507120dfc4e5838b12420cd42d3802b139a069c1e68367090a010404f88e70a3e01c44b185c30b9e275c4ee86ef0eaa0e4c41a883b0ffa222c203860f0e7d01c62f185a70bc20e44050807113a207ec2e289dd13aa1d540718b14814306243d887ab0ee21fcc1df80a8813f0d9c1c58389070a24841bf89cb066a00ac4e6809f02ae03041e68041090a) (ReplayFast.packedGroup 6 0x1bfc217404187120e14015802d115a123c4e88499139a126c4ec838b124200bc4e9858b0bca11cc0d3837f13960f341b383c30b6e16c42d585b913ba27544eb89630dfa121c3b1875113b6272435583030c3e0e3417a8de710be09946f489c502ae020c047402d805e00ac1c28389071624841bf89cb079a0d9c1e1806f005a175c02089cd0922122c24b89cf13a22764028867f0b6e16c42d5826f0f4a27744ea89d70ee21bf424380a70ec6276c03689c90606023c1c6884e80830f0c1b3838b070a0e241bf89cb005600bc037892113a6162c2398041011e055c3d2893300e2276413786170cbd01c61b3838b07120e14490802f13a6162c1bf802b00de0f0c4e58041011e055c3d18825079a00b402d848d092627444e785b70b560f944ee89d709861bf433e876e80830f0c1b383cd07160e141c4837f139600ac017806f005a175c2f284730bda24840d3806d008227442db85b10b5627744ea89d70dfa121c3b189db13920c0c1c6807113b2124c32389cf16ba2714028857704c6049c427407184de187c6f34041891212344e789d900a2087c33f402d9242016c4e9858b0bca11cc2f681a7005a037403889d90eb621543f985df00a2204c3d489cf02ae1b140938129011e275c4b1806d033a03cc74c841b08ca0102038c0931242274c2c58473092e124c4e689cf00d60f94028885507ea2b12016c92100b6274c2c585f300e2049447380870eb62a644ec802d092e2732043c5f308e6069c42a85df00a21ea44e781570922023c4e6806d012e06aa038c92113a6162c23981a70046021c4ec875b106e177c3b887a9043601c40ab40878126274c4908497092627341fa89cf00d60f940288bf080df024c1e18367079a272c490805b13a6162c2f98473034e03040628121024a008c03789d9092e123424989cd07ea27444e7806b07ca026c0288ac5010e177a037c0c5079a17cc06081250046048406f83c306ce272c02d89d30b1611cc0d3875b013201444e78491091227344e8809b0fe620dc3d5881f0d5201bc4b180f313aa101425c84ee813716c42dc89d501e6258a04cc26f0eb6274c2c585e508e617b40d380870156177c3bf8de902b2049c094812d011e258c4eb80f313aa3a642d8846913a1016e4e9858b0be6174c28b85190a36143c4e689db11ce27542488499090e273c45689dd0726016c0c5867f0252030405d896280b71e7c66a817d1bd900be0158389070a016c4ec8497139a00bc28e851f01ca276a017c38b07120e14490802b00b6276424989cf0b1e12344e8849b115a125c4e685e508e6069c1b38099018219fc3d287a90ee200bc2ef85d50b6e16ac4ea89dd13ae1bf432186bc805f0e2c1c48385124200ac02d89d90926273c24d88ad00a2125c4e684730eb20efc4ed80ab0d2207bc01789b081330e2c1c48385124200ac02d89d90926273c2c7849b115a014424b89cd0be611cc1bf89cb079a0d9c1e18097010e026440183e3080902661e18367070a0e241bf89cb07162484015847300b6276424d88ad0926273c028858f079a17cc24b89cd012e021c24689d10bda069c3f884df0d22276c3ac85df0baa16ac4ea84a913ad021e3d4826d02b20294038c06d011d016e01585f308e60e2c1c483851242069c1bf89cb079a1d6c02d89d70b0a01c424a8491091222b44e689d10b56021c4ea85d50a221ea441a86c50ffa030404b8405080e0f8c30f87f10d22276a04bc023005a0494473408787120e1402d89d7005601c424489d10b5612444e68495115a0e2c49085850eb611cc0d3808713b6147430f883b10a22952043c38906fe0e144e5838b1242016c4eb80870d8a03040158071091227442d58495115a16143ad85f308e617b40d383cd06ce1a44370848709c21aac35d89dd09fe0e4c7848d711d42041c473408787120e1402d89d7005601c424489d10b5612444e6838b124216143ad85f308e6069c1bf89cb079a1e7c6f48cd5106614744ed86e1090e1aac0bc89dc80e30e241bf838513960e2c490805b13ae04b42c2802b08e60d9c1e189cf00e216a42d585af13aa27444b1848f091622b44e6805104de05643e787a500da1dc43b680ab005a239a038c389070a273c1bf89cb0716248402d89d7025a16143ad802b0be611cc0d383cd06ce01c44ed80c712c6025c04388ad00a202640ac8e7313a9021e1e6838507120dfc4e5838b124200ac23985f30eb6016c4eb80c712c6025c04389dd025a16142f681a70932123c4e689d10a3a187c20e883b0fe621444168a510a96271424e864d0f06138204cc75b034e01440ac87cf1bd201b44198dbd0a42239a04bc585034e03043628de91066147429089cd128e239a043c38906fe0e144e5838b1242016c4eb812d0b0a00ac2f985ed079a0e4c37785ad010e276c34886e10d561cfc4438de9105e1b142a680c1093a1382043c5ad07120dfc1c289cb0dde0e4c1c589210b0a1d6c0158473034e0f341b383c3018e258c04380c10e82222c41d81a90a26239c05d89d4810f16b43778393025a161423981a70d8a02643cf8de90e7e37ec41986ab0d5e0ce429089c9050a239c07882f680b71d6c25a802b0be617b41c58389070a24841bf89cb0e3214e403889db00b61b9c39586fd13ba0e4c04389cf0b1e025c4ea84a909c2030404d85b713a2123c24588ad00d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc82087c261021e001c135826f17c2007c098849d0cfa014c3078bbd17ce05741438e1f060a38a2143c00704c2043c135826f17c204c425b860f17ce014c5de815d053a0ae419a825b00c610d41b681bf003a247413a81d905a20a1c3ef87d70ff220e430d83ec86db07140f1801d12390cd611581bb0bee055c14a81d8860b387c06a82e305eb0e54389429f85663bd2137c01f049f001c5da41979c520bd2087c007021e007c5da410f800e285c137800704c2043c1358bd305660c12087c0df04d609842af81310cfa093c0fc800707c60a140878413066a2f840cb857b0e622fa4197871b06da0a7c0ae80cb1c410a7e0038be9154a0a1403680df001a004402c8bbd141e28bc52281750a8214ec14f83ff07ce10044c78855146a27a44a1887912b612ca1b6c06d01be15742b5819b00b22ef41b3c175131d065e19a80df04d609842af806d0262093c0038bdd086e065c1b385390ada2ef40ba855686cf001c12782610262043c19a826b00da037c2af8bdd086e065c313867517c20a1433e81f906da0d9c0b3873909ce0c821b3ce1f06ce0f1447d8eb10e290db6512815d10ca17240904197850a07e45f4832f061a14e42a48bbd02ba065c43d8141045a3a2a186c4210fde2272185c6270e8a15e40eb8658821f098406f826b0abe01b41278007021e065c186836701a60c2c33a84b10a722f8c0038bbd17ba05d419684370f390c2e135806d01be09842af810f032e0a74098867d049e1cd4185833486cf2474034806303c602dc19cce3703890cd60038be28643183c5f3430d84c209ac03680df0abe043c0cb829d026219f412780070af61cd45f1830b850a07e402c83e30826001c5f4832f0616255c144430b865e1c6c34483e9145d065e0ae825b123a018c0f180b7038a032c71b410f84c20ae414e80df04d6093c00382110bee09b41858be902ba219455b8197021d0c2e0038e7117790b9e1ce83a7027d0a5634283ab027d09be0038bde826309ac1278261000e09bc14a82e7030a0b0c4d6830b003e2edc098802517a904c6130800701be04c45df815d1c3d04c606f8261042205d419689550f961e6c09881491c3d0c2e13082e7058609ac4d68007004a007c70f815d17a62ed40298bbc852b09bc0038295003a2eaa17ac6dd057e060a14ac26b04c2001c4d682c3003e00740128e1f17422ea45d2815d00a62e8a137c261000e007c00e829504de2eaa14ac261052a0bd4173860909a219ac352430583de13c476c839d060717dc77f42f584c20b0c173c00717c90a56130801f04d6093c0038967052a0a7415982c317ae2ee41d980d7029205745e08175065a04c43cb87db05110a564b380d909a22f92137c6090586134433586a512ce0362136c32f05f909ae003800d173d093e003800d049e2e7a131c1e505c60762127c261000e093c13182271d9a2e5475c820b0bfe180c71481c90d3a06b41d18abf04cb2f9c3078be0849f093c1138263800e2f3a127c00704c22f3c766824d049e24740b3818303a6257a130c011000e2ec2121c4370a8606c2120c241002200340038b98848309045d7800117e1090600480031739087e17d81e30305086e17b83c3059107460e883ad03de09240c1837b0d0a074c0e141d1875a07bc1248183055e0a641d681ef0492060c157860104360744149421b83de09240c182af038d07ee3078d8083df0b7478641e18be639820c0c677030106be16f82ad052506b61bc875e835716fc24481b2835308845a48182834f0acc785419f873a07240e3831107a5062e2968e1c813b18b404e418987860f3c12e418186aa05ae14c816b053505fe33884b1095e154427a81b282f7133c6f286030c0210c40bd83f882fb17242e687d082f70fbc25884ad0c061bb20bcc66d0c0e1a940ef80d9052e0c8407a893682d70c3c1b78a49168600c20adc2e7068e0a4a0acc97d038e072413c818282af0b8c17785f682ab1d143138def1656198c5464143863a07d2097cb03025b095458e412987ee0fe42448880824b245c06c410f803a057408784a9024305044b08144821f057442d801901b9023e32a808f0ca103e6106820b069a0d0407c410d879e0f54163410b8ade2c6a084c56f148e1d144cc40cb8c0215ac06584b2820f36043078d8881ff02c403240f98486060a079c44d04b5039e2aa8a3681cb133c56440e182d6035a06ec91101ad032e30085ff0ad620ac25840c98a52035a063c15d1d8103162b484b0817f16fc3b983f507f6122c3008471095e154416640bb8a2a14b475f40ab920220ac77540a9886219c42fc81ae814f06b45b48ee2814b0a646d28030814719dc75d879309c9028607881a0813f1d143138652813718b42a74099893200dc05e409781f62512047c3ad0ea1021e26483fb099201ba038c61118f501be30084b080b717042b840418cd61344257402f85063bca016c017072d00ae1c4838506fe0e2c1e68367139624840d3802b08e617cc01789d30b16016c01688ad09361264247849513b227344e889cf0eb60f9402080c1018a0484092809b004600fc41b89b10d52188c204404187120e14015802d115a12644e6802f13a612544e783e5093627643ad848f06ce0f341bf89cb0716248402d858b0bca11cc2f681a70082177c41a87a9104a055c36284bf024e275c24e85730aea) (ReplayFast.packedGroup 6 0x17b42fc859907ea233c20b47918cee0d543c982988f1f0b0c0ef8e171d35187e204861f11251e2e16181df008a3a6a18fc60b0cce136c18f415b8ce60fb419a41598566056c0ac4785879a387a2c2c3b30b091dfe159819e8987240450084c30b821d14569477d8b3215da3bbc7f715a5067e76c819f0f4d1b1615c8afe881b103436247718e8a145429686c8871312241c446d18b821b423b6c9930ca51d8e46f81468ebf0f1c1e7835c8eb70de41ae45d18546174208fcefb023d1b26364881d0da11d6653d836a82ff19c40bf855d0961094e12983288eaf0cc414442cd8772133c16683f48773133c1dc83fa8eab14ac2928a008ea70a942d340878aa2021a3a1c629085e10c423385aa8e83180c32a473f8bfe0fda39ac60b0e3d0eee26783ba8e5f166c45b472d8122006c76e819c8e5712543c84723898a16aa37ec6fd1a2e278c64d46fd8e461bf41998d448e47327c1978cb28e27242c388c381046510ce30184328e1b133c2564701989a05d462846ff9c9a2c0c59446fd86620cb469446ef84f2236a376c93b0892163421882cd0a620fd21ebc2cd05150f4e33c816b0c460cec1a383d307ad1b866c88d8d0e36363a36fc1b3082e1692037c4c900de1b6a2d2c4c90b491b6e264894a8daf243c06d46c5881606ca241c4070992120c42383f6805700ac39c4407888e101a361c3330f2a38946bb46c189760a943b446bf872e148a35ec67111d91aee15988268d3b0714560869c8d6f19cc14d8297097e244c36546af85360de414b46a18d42184468846a18d4234322d5c55d0b551ab64bf86ad06660cbc64e46ad9a2a3262289c32f0a251aa620a86548d4f2a3432a46a58c222f6a34fc6111ac11a76749823304fa195234cc1e303ca060a160c1e303ca182436e82c103051a5615b8c968d231134033468f8eb61d5c3ac8a8684db07140e38211053a09b2345c5ff0ca6380c2e587508d0b09f432941e9844207a233fc2150f7206e2330c0d31611175e2eb86528833006408742d785ae29b218ac60109620a6420c831487b719dc3138714870b3c0c1c28978867f054c273833f1e0505e615b8178862f3b4412886010bfe0bac46c882705360c5c1a383da8cbf0ac4711465d854616ca052c6010bfe24a405243158cf212bc76c86a3062a1b0477e42ed8c020c1c1768e408a5311341fa44eb8a5213aa328c3170d09192e1148a688c8f017c53c4643863200c2312c03306263852311c311062e3b6230fc5250a05186e0a68b5d08de370412b8965163a185e0a780908bbf089c48645dd8c020c4c18c82968bb7018c0328211109917661a382e1030504de048801b134a04dc03245d78bfe082c53e827d13261b6411b45d58c0217fc53145d38c0e25042f98ebe8b1f163c365405b875e04fc0a3859900b51746198871b0a9239722ddc44916b916e6565877d15f916de38d89728b4b113c1fa438b871616922dac449148d16ce10a826c8b63183c6ad45af865a35da2d6c60b1c1223e415c8e1707f1037606e80da8b5715440d945a984e209d449c45a7865e1c6c27045a18532067c413458f8d2a3bda084c66f02110a561e382948b17135475545858ce21b3210fc311043d086e187821a835308940d4458385d63be22bfc54b0cb905e626d81788afb0d2476f45738c161c322abc3171cbd119623281aa874f15ac0bd40a1874e0282062c6750189116e161845a8a9f0cec76d441986fe10620d5c5950355153629587e48a9718ac2ee4541803a292a29dcecd0d3914d611882791471010e24c80431b9914c620487768a471b44365893b0812172429381b28a4318c42c640b9893202e228fc0150ee514763098d2682670cb409982008a3717142e386588a330f3c0b640c98a46032228bc5c50b8e1942246c48d0cb1144e16a8e308a230a846a08661197d11de2d88476819f033c71783cd151114366398d0509da33f2150c50d05420a8c634450d96a6314a280c39f03120d6a23bc51108ee33c43f944f3873e00c2277c3ad006113ae2ca85bd036501d64188895111e01d444844e18e460a2226fc4cf0cf22262266c5610365130e33c86d0897f1d1478744b98b7a14242f58576894718ac187828d124a095410744a191761e4c35f40a586a60b14052820c892f057c19e813e890f0bbc171818281bb037425744858ada2b2446383570c4e2a52241c62d0ad210aa240c1830bee07a60f481c288fb10dc0d8447b869e060a229c5e50c52114a08ec31d023911e60ae806288d3083438885a111f511962f185eb15b5114e2368b2a883b0e9c0c144198e022d5a208c5890b7a113444944098bca17cc2814407888606ca202cacf0566067c74a431f85860614722831f0d491006158897887ff092434243f182ba03521f6c60b0566067c14b43678e360d9a153c4bb054d0fa60328e2d00cd0f9e33587010d4d0f962ff86030d490f8e1e283cd055a0d721efc5ed19ad0f06234842e877f19d447643bd8b9225821ddc3f90773180425743938ac222e21c8c0c7085d0e3e224843085b713b425182da871b135c06c43898b3606ca1bac59f09b90dce15b8b7084ef189c6f7865904ee28321b6c23f14c21f3219ac2b31ced0c861598306860b1d341778abe850f0adc77a426f91820762098c869058d043e087800700262f12087c261000e2f840878bd3053e)) (q (ReplayFast.packedGroup 6 0x2f624b1ce471a85257e057893892b7002c0028b9e92af2bcc6b9494b9c96349a4a3c2150c8124ce1b0892586fa387a491c019179d24860ca8570922f0d741bc8784922700145d8490f801e3192485ced71dd523e648d8ccc91ef00045fe48eb8b3215c2474cc5300062f1243bc8771ce9239e33c835311a6139466987090ac2025a167c35309ca36941674131899e04c46db48df87d210fa46dc07f08f1229e2b580a88cd3133c043817b017e157429088a688d311a43348c88919b17ac2f1857091830cc46bb480d9dd6203448048bd8ad605745c9814102fa03f43408252917713fc6f148b78a6214242e48140915b11e403e8708826324d418c81309153181c33588ec8e7f12ec59140c788920574063843d0bea163424c873e914f377c07088b1080d225e2d583e7898e05fa18ac3e7062922562278ca491273ad42a184b514e21082448c44d1101223e1a08206911b08446d9892290530b0c414437581b20dd406a488782c2036a417c2d5105d220e16c882e906320c469c48678a920ccc6e446618cc2209242fc2b9030521763088d6690b318446c84855873e195a076c549066603b2421c54910851dde48087771401214e24783e890a32fbc0008bac909f27a43f18a24909b09845dd8003189d212e1308bd10006316a424c2611766000c625484784c22f2c0018c54906b20d45e5800117fd20ce4fa8832908708fc361483b9792001c67448378c26368a41ac007001a043c5cd483394ce32e2417c175066220ba418c60f1a6520be2a48986877f182c1df482d838e3c440e4482b844e3342414c82501b5209e30886131b3520960e38acd03911dc633887708f73182c676404d8fbe1f2c19781ff0512084402646ff8c161bfa241c4c50905167e2f0859e862b0c543dc45d9867617622d4c3cf0b51168633985a0852b0f1414a481f863a229a18fc31f0f171e2c72242538ad6094a043c447010d189607a86248a6312a429846d78a66251a02ec05d1da5172e36b85ca8cc30e0c330465184e6194240ec59910910b8633982e0813706d404d44698c5e11a2182c3c506090b3e167838114d1204e05286048b3f1554775859f0241200e2f2887c8137184404d47fd857a24da3fdc755082d026e04d846d800a3a0a099c63b190103962b381950281026e04d846d02661e5407285d3077a2a42072c00f00162fcc0728d96813712742368005001e026c09987950fd218443098be1002e319c6bf815d05da18ec3a28a131276032470685d48ff318ec5f347ef86b21fbc2f743bd82ba15b455b886510f603f41de47f5896a24d23f9c897028d1fbe43d87ef0e111fc61ac85ef10f61c242b383ab1dd91fbe2b387bc8f571c242b38944890b13242ea43db8c4e19bc3a28a1905ad0e162b6848506ae0e141ed47718ee212ba1f3c4c100820c5434a82b707cd04ce00281328d4b004c00286a4826704cc672448d8c4e1d14246809e8ba7003c5884133801e002c009813316221f443088c1506ca1f4a2cbc5b11aa915fe33a87aa8267179c0998a9085db189c31d80731d7e07842e941338266001404d846d0fa61fa4672862700e61d14346854b05ae005c1a7857f08121994595851708e10b5e3a2866f0c4e054c13bc70f0b2e1ce2099c7ef04ee04ca0a4c6110c263532099c627001e004c099814900e6294c55986111afa1f746bd414994a6147416b8e8c8267151468c8c611a6208fc19681330f9a05243e38dae84ef13f404d87d308da0bb433b862700e61d1400781cb16220b8455f827703c223ac75f47ef813628f23f2c22303051f3e3088d2a8e0318446af453598a600446604109802a186a04dca7f0212026c523844908db004c3e8410b948e042c030880a846b08d4145409b81362a4a084c7e917fa1f3c3808a47088e26043f4846d00022f1429a840d03be184c0848ccc8f9f1fa45fe87e9001a3302380c09b0fd2321230dc01b0c351b5e2b7898106ae384a2e5c56f130218b436b867706ae1c042e587168e033aec1ab8945028d1b5e2b78ebb06ae03ec0a346d586e2194a2b1c01517890bb6176863a8137026c53f453597fa002462945198c2234ca24fc4b5093e1b5a288c5f50a3202f216dc6d9128105565ae846f02a906de0db82888303171c5cb40cf847e2b2a04dc00519ca1f3c009800b001e033c0c087e5093a18b43e8809d089210c404d85390ac6103414583f50c02005c25a85310db21dc4440851118d231ac36a8c66819f00140058013019e0b6c00a85bb17b10b6e00a8b9e819f001467287cf0026003c3f4849d0c5a049c00b87d1013a112437684310136158c20683f5096a033c05a8881017630a43808c6b05b63132067c44907ea10f403380cf0a6a011a3f5c74504ed1fa600587e58c2230523eac00519c91f4e3098e8c8fa318446aa47cf8c2215ec6b947bf84ae2c723dccad109821a541bf8b568f6329dc34543658cde133c2578de509f613d42a98365081a14a23cac795190a00643d647af800631423d6c005177907de00c8361078a0f1c1cf81f711b11ea63d48cb08f57154c51b4315856e134418a47a98c1e32aa3d2c1ff0f472be444e479f8a96060a3caca9319211df633884cf1bca1ed425780dd09f61df23c9c5c10d911e4622683f68bf3152c49f8929030513f63c888f689ef19e42678de5140212e427b84fd0aee) (ReplayFast.packedGroup 6 0xc5c1c243d38b5e32f2150c02b098607e415084bf070b0bac551890707a60ffa150c4c3005619e413283850542007c6648ccf198623e41758aa300323b0c3d08bc5064a332c38d85830b0a1cec48886f310d6000c4208c531196133c49a8bfc898709943d641f785d619cc357829b062e39240fb44bf897e099466644bf84ca2992241c67905410a4627e85af052213f424143ff9d8619e425f84c307fe1b2a2c2c5851401120e00f867904a218ac24184b9140222ac56985c10a15120e480851b10190ffe3d08ef684cb004c13243d385d63b0c4838aa30cf20a844ac84bf0b1e3b82132c69b005609941e9859d0032274c1758ec3064a2a8c14e80190cfe003c00281db1762076417083fe87a70f4c2ea865b083619e46ad8d2704a218ac2d784f70906181463585f90012306a1e9c3d30c7d120e311890887a7007c3148019000a003c4b6895b09062ec2148c3d30522228a34dc6ab0b3b0064002859c8d2702cc23c465b89fa3924693463f9a3e0c5c6b7429184a20dbc39e8c950c520b7414881830f6225622eac317138d16be128862b05890a1e22487e684cb2824002802b04ca0c5c4bc80190ce639241758005001e256c5e78bb117d22f8c143829b042a1abc1828be5064a0d843d280c70a862f722cec91b17cd0996002801904c915062e181a08a2318a422486d9086204ec2fa44a78b8615c2241c4490b1a157c166420984a2082210bc7450cea085c25843d7860a06843b14153868a054a0c0c4c90ad22a0c0c0848285ff0e5c38442a18196256211ec27f08f1085e273859d0ba905de2b28df882630ccc2a387a48153225c05440bf8a2205dc2fa403d8bfe180c476402b803200f4618802b199e32fc5e280bf197a0cbc10b801f18e2001c00088e919822ff40ae8131018e03a46628cc3090a0f5c59387cb1509085e01e802b199e32fc05f8cbd065e2f146188c8500b2007c6388175000e00044748cc117fa085c66287a10abe332c3988cc90e36382c4c7853913d21c3210bc175065e2cb42a384a70d8616bc4c3823d0f2e1e643cd87db0f9221d4664875712aa1bdc10b82fe817f00f45e282a1017e3314003800111d233040988bfc817f00f465f802b18622f1405f8cc30542007c6388ccf0a86001c00088e919822ff41eb815d01d221d46648ccb113a0c942a0813e854300f40158ccf017e330c65f8c31190a0cc42a4801f18e205d46bb8de10f36117443a89510ded02fe01e8bc500561bb405f88f6836f24d4383885a807b00644e78019007903a626d81df10b61ff449a403d938a006400281b7007a0a8407489cd0056256c00f8bb512da04c43be879511062f9a204c66b09a20372098c15d0f4204c2194c4350d3506de00c81b684a7010c03341b7939203a401e8329001e094c4ad800512da2f3c5d8832f003e2ed41eb87cb0fbe06dc0ff43d78a861e6c6d58dc51182108475a8795086a12d442d893507ea0c6449b40e9805603a2194c019005603a4150862b04a2083c00f8325000a25b45ef8be3176a150c5c38be700e6253c5f242a1807a094e0028bdc81d300145f4403d803200f4349896d0c0e11241458629116900f6015869301d20a84204803d0032094c4b6417d828205f4090425380de0ca4657406f889215ac065825300de0f5c5e14409803200ac34980e9054210244b644e1845e24643c2448587aa043470f4409803200f44d88329018e243c204832f001e3162204cdb90fae20e44e9873f12250ca664d865d19590a86074801913a6275c4b941b19cb236e2074c693003200ac4b680bf8c62112429080e908620ca405f866910a61c8a074c6310892148400c80e908623b0409d8ea281d318c42248521003210c4061cec10b7e2d8a01ec0051ca900ae015803d197d027622e865b0c7d00f64e8802b805600f450987ac807b00ac0d88cc50f5a00ac4d2809d198623e400f8c7119da1d14664867518620bb418284e909ea13ec0d0803d0ada1214564403d8cea3214196803d0afe379426781b30a72226c6d8852917f900f66428175065a332c0fc8c53007a0a8441e896f0fb20d6c1be886f120a030c07441b1805602743fc8c85093a332c6618cc911f2102466084b7086e06c429c84e702a61c64192834509c21ce414e82a10b3a221a204c7450c4e19bc00f82ed0c0a24ec20485d51282078470647f9824e12746658cc3199223e44ce87451982007c176863b0e1f24ec4f085d4805728244d2809d0d26189c509800500322f945f18be10c1e0a8c10a87f917ce0bf430082ed0e8a0c940f9802b0e1d1a4e005800512f5027604e8c310032271204ec9a5013a1a4a3d6c0190dd91a4e00c86930ddb043c66046938f5a15ec3168449003e331c523843118e21bb4642853902ea183c19689870d2633323d6c0190f5927763378e388f5b23dc5e2409d8f5a006404e896c93b7000460a47ad80321eb24ecc013001630323d6c9a512da274c4eb895b0892291c3d649d78fba26c24eac00b1829274e0028be293a300644e7c00517a5272e00989ca934b269465e8cc71cf63a7a4e6c00f1225272e0078c60939300145ef49a5934a271e00c8972934b00644d249c5800a2e9a4d8c00517c926960028be10c1e39ec5f349998ade26040a085cd0241265673d8d5a92ff0df406a497980322f7a4b9c005179d25b60098969800a))) (q (q (ReplayFast.packedGroup 6 0x16f40ee80cf0542006c00a855f122a0372067c1dd00e604942678a011dd616f410982310eaa162406784170bda12647548576819f01cc26781251dd628040ee8213046216f406781cb081a15542cc8611030e28f43108a93119e31ec4218d20846316f426783f50a52169427589350aed084e3f4829083bb01cc267812514023bac2de8679007a021c1d381f101c2077477d83c10b5507c6043803d0a2507760928073074e072c04384cf1dd619e40708efb0b560c5c205416f899e0eec1dc8e81089a3a22092c0731152146c27b816f099e077400d8125079a06dc3be80cf140e1e5445486130a3a209c6c287dd1a85077653f81cb0a3607c403984f7019e006c09283c5079a0d741188611030e3a0c1098d3f1a420cbc0ee89b28a37005427b416f807a133c043801b074e0054092816f0a271124166858c82df0f34070816f0632036a27bc4f700e6133c0e580210f6a1f4a27bc0cf09bf005c23fc1cb0c22061c3108d3f1a42144c63d440b8fa6133c3da8020862f102c22183f4819f01cc26780cf1dd6137c33c8a01014a16f418b801b002a03742cc81090aed0c5e03984cf019e3bac50085bd09be029418b84f70aee1df42cc859508fd033e53f80cf0fa5049645484cf024a22c470a40cf80e600f426786710f6a379428d841b019e005406e877d02ba057c09d820d1c66083a067c0731152133c3da851b030e072c30886211a7e31ec41789d5019e1e5228dc073099e19c425784fb09ea37943da803d0a36005406e8599036628f41e0c4070781146e0398317147910f62e0865880f7146c284407380f601ca0d8c6530cb2124c23840c38c6209543b68ee680e706c4039810900e606c431880c30542112429084310b7e130c2f680b50aea057421e44c38b7e253444082cb08ff0fd401d80d685431fa453f40c380e606c4061895b14fd030e31884490a4210c406380c2836306c451e423f869a0fc408b8182836301cc0d886071bba1f4a0d8ca910fa601cc53f823f030e150c31586111af635f469f871b03620cc4549859d13a908fe0398a7f0fa60a843f440cf897e06da039c07300f706d403d8a5880e72acc3088d7b0c22033c53f823f0fa6061c69f86290cba01cc6be423f8c22072c0bc87d3030e35f433982e10c521c6c0028be1002a188400b823f18f6002c60a858d0b0a11742dc8a9288bf1c6c4a340cf956629fc22f8611030e35ec6b98d6b042a150c0678d3f065e19741ec8d7d086a1d9a067c6110fa605e400a80cf1881117e3ea8a7e83fb072c3088621030e34fc0fe8d7c87db0acc1f641fd865e150c25287c9098501ee0e5807b14fe050c0fe85e7002a18445f085bb13b50fb61f68298863f072474b88250dde051216ac32f1335050e3c5814283fb2a4430581fd12fa0b542f381870c2234fc6be8d6b16ee3704097871b0a863054192821108761294422864085ab07f4305897d0566072411085fb1d2e311c40f8183068e0a4c1d282990c06083a0feca91063e11fc0c382d508be18445498d6b1a7e07f4690445f8c1600543088d7d1a4235ac69f845f0a860cbc58182110f4911fe0ad87d288bf150c22f804d08c736ac6e2842113763ad222fcd4117a60004605815d1c3e0a742d687f511a911064128e1e863f006c2f342d58396184435c8c3d186e31246168543065e0b5443b889c839b073473a407b80f61f4a0a1c1851c8a188c13c814280f701b403d829085a70b4c1b583fb09ae1032169c447088610344074201968a1b9203dc07b0c162acc4be861116ee30540008be10d8a182c6fb81830c5609543a6865303f32a343ac41cf844205261a6818280f71f4c0a481cb0d56056c18f818714a6144c3088d7318f6005c11f832f04021f246d9851303f2182c0e5828908820a7413682d3039220b41088279079a01ec11988b31b1d061e3088d8080f708fc10087c90f821f0c42087c50ef61c6c2d786f30c8218f429e85471bda11fc444888b102a1ecc231818700f5052611f81cb0182073c32d81490c2620dc4cf832f009a1f246d58dc50f8218443508e0f1712150c2d7845e8cb7073c0e5831f0c2235f46c08d731a7e150c19785ae83fb182c4df41cf847e182c0e5815b056600940e48e970422076c308861303fa1f143dd81cf05a20a4c1928d9f0d4220dc2a185ae8c7f17b444a45d98ce61762311c2c31d35161e00e802a819f19cc14880cf000a1f2c3e187c91b56371442087c11b02161c21a8d7d1ae62f8438d8aeb129a1bc4274873b0d91161e4a384210e36150c6ca450f8bc2200a230c33303ed117e2a18d0b08423ad4575846108be161c28783eb1cd117561ab8ebb0f5628722d7c7a30f990a861508ed08b3b12fc1ff81b7096a135c5c8832510f6129c384458f9baa232a2c2c65f02ba15f40c180b308f2019410884350eca270a288c3310949130e11f899e897f0d0432544538e96114a1ffc67310250f4e31d87d2870b18a43388605070a05fc2f984430e850e1626283f30e850c5e1d3866885430b842fc429180562a3a132c63b0c4e15a406282170f06139a0fbc1751c1500ae01584bf04ca0c5c65e84bf005607dc13284c3052212fc01586731c920bac00c829b0d5e0c941a48cc5199e2f140008bfd0a22330c2a188e905c205740c185db049209fc46c42918986099401582a107a60e141488cbc870b) (ReplayFast.packedGroup 6 0x8941be8a6882bf17fc15f81c10d2d04ae30485ff06aa07a40de815f03d6045c3ba83750be614ac02383f10255057e304860102be027e1d6809e82bf182430089df0306057c1ca41bd83d218242ff84590416083c0e7823f037a045c3ba83750be614ac095804686ab17fc15c82bf067f09540e741478762051c09f874f11d50ca62ff84590416083c113835f073a0bd466842138bc616f43c941cf841e073c10541cd83160dd2056c62b04aa1d3410989a30ca500fe03987d1007e2a42046c2b31cee1aec17082e9126500fe01f86130c220acc04e81cb1566023428e80150c421f4c0c385a11cee35ec192800d0b5e30542a381531525023601281b516d616146c2403f9522102c01f851d0c2234fc308841b002e02b202bc00717cd012e1e783cd057e08b44c1403f807e009402b86111a9201cc04e803f00ae18446b0808d030a012c304823b0422072c6968d8b1b3210dc19783bb07b2108c65a408d962e015e01f81850096182411d82110586027403986111a4202346a38d4f1a66352c21b8e0708020c9402b8ca0811b1844690809d030a084451e840b030e0cbc7038d7a80af216c121870909b2129a025ca91009601cc046861100ae150c27586111a66303c1978db11ac5015e308809d00ae309a046c0730c22346c0068c0480af00341aa404b80e618446af800d183d00fe04e80730396015c0258601011a0acc14b8299073a054c1b083cf079a08b40b38ad703861e1c29781f509ba00fc2cd806a82a70acc300829705320e740ae865f07e203d42ee84811c3d0236548808d013a012c02b81b500e628f4205861102a607345b541539b3a36844ce847d196e0afc42d83f10a5e13742c9859b048608b412d408d962e02743e7833f0c2210e4697404b82a6012c4c5804b157202342028329009611d402b832f047602741dd8ca9048614e46ba830d886e0c321ddca750a9236ac21084371ae90ca65a0804b88ea101402b808d094a12dc6a08543065e0eec657815d1b5e1f1c40381ff0652012a1ddc3bb14ea0fac6d5804a896f18440e6c4b7039a34fa252cd6d0c22351c04684b70c22101423a8057047602741978b65194e090c29c86e1172111d623a809d1b2511d602b808d08ea02743088da10c2208ec04e8d9d08fb11f429c82430b0211f223ac09d10b1101658b8405011a1f3c21cc5431a4a11f469144238a72090a202c09d1cf9090e0ae8e6710f508ee15f8e86811b184c039808d0b0a356a046c3550c220cfc039840500ae01240da8d611a6602344728543065e07fc3e484391ab102362a1832f05120bf43ef87db1b561f1c438804b0846267c37a84750476398a02bc09d00ae02340068c171b2e090c2a1847d0c223092121c611184d02360068d1c80af01cc04e80570486101434f80731cfe02740da807310ba18446b2898d08761c6c025808d119510e619784a4880b01cc38042439a322c5c3e7800d182e301c1218c0888030ccc2a483d880af015c0a9c5850fa5015e0a98057001a302a0a9c05702a61004202800d184510166b68c1908721014197854300960f644468808880b02746c3440180ae054c2008c13001a015a200c09d096e10040068c1d039b0cbc2a18eb5094a20843e487e1039a267a200c00d1821015e02b80730a31015e0398d5900e60cfc60680731aa601cc1aa832f1aa2150c25288090f92012c02b81fe86ab01cc04e885c867f01cc68c42579cd6387a04ec09d04ae15a426082778ad22dcc10b87d284af027412b852909e20d2c1598ed9080200943e982e1067e1dc424089490952036212bc35504ee18242ff809d0a521a34113820b03961f4c12a82570ee213fc289435584ee18242ff8073039613dc20586110fa60d541fec0150a350d561fe83c084ef33b404e41558e9209da04eca9102aa02741aa8ace813b02745294155881602740da81cb0c222acc69f867705662b3c2028297118e0c943e98a930a7a0c846b58c7b02aa31043f5817508ba18e22ccc18306c616260c987088b0b0acc2d042db8bee071204eca91013a06d403982db0fa214a472982271016184429ecb6b1af62674655452988e2102a16dc52105b6102a290c40b002e1476308851b800e2f82289c971004114064be8df70d8a060a1a7c66f0c5e0d3c3a3827685b71844056cc7b015a35aa0d1c1a313b9054e0068c02813f0e9455f409d82a61f4c0c286091566102c30882111af637cc6b58437013e02743b5409f8472027c246899282a71f4c16d840b08e22a440aa87450c4e184451e8d7d1af611f44ce85391526139c0a9815d11861ce403480650bda264c43944718c2213aa205c0730fa10b6e1428073039611c43a2863b09ee0ff436c863305b6027c205866489ef18446aa84eb801a3052238c66f0396189c3a283c10472062416b8325073e09741ea8abf05a2208c559440b8ee624b21fec18905ae14041cf815d055218d412e43c18e8a19bc246865903c211c42e286c884ef09dc38b439581b603540c584dd072a044449d86cc877723cc1fe407380e6026c53f87d31bea01ca1dcc01b02ba039418b80151102077218bc44d01fd0b4e11585f706c60a860c787088463182c169421384aa19620eec9350b5a216a067c7610c16072443c8db680e701cc067860b0d7a1f4a092cc4310da1d5a067c073099e049477586791402)) (q (ReplayFast.packedGroup 6 0x85c5bd45279866026e013809b0521144e1968adc89b3136466e44cd86320c740e340238046000c42844438be6179420383c882a30f44112860b1c0a11ec50983c91186110c5958ebd0bd2144c0a8448d86be05dc266435f8b0e0944486873d0a160dbc5a581a903de0d7a181c61b0db2152c22480bd11bd069e34c81ef034e0acc18181bc834700ac24682c1078209240d1801f0a4d068e01581e50345149e337848d05821d1429483cd05c60b5c2bc86cb06b607cc293873909ce15b470645298e8a19bc4ee85f7038606b455342c18c1226b416082da891b0f1c12c8a9b091a199228dc74d0a15086e0f7821a8a17161c12886490a15086e0f289ad04c638a40ec821b038d030e11281a9018513362c3890d04a23af45a581a904c61d4223dc7050e061be426643db9736005c5fd43438be20d0c23d420d87b60832289c7291dde194472644df91f6297c7264463809a150c23144b9802612e226cc027197a026c69444cd86de05446ff43e78c76182410b417f82fe0f9c26581b30b5622e225ec1b50b0d11be237824b0ca9061e0c38013051512e614880070ac505f60ae88bd0ad605f223fc15d002a006c204446982ba096c03280b30809116603e80b1099a05020c3c7d1004e061c15d8290880b08bc48c8b3887a717740c1430785c219c42b584050cbe0574480887b1172060c0a084f5015e02240458681026d02a631480a8830f0c1c00a8969030d0c1e14582bb80e6174a145c02714fd094e398876f146d061e0138cc082bf1124129828a804f1f4c0af80270c1237ca0afc513147a0aec18384b9004e18245bb851b02be2acc0c380270c1201346d58dc511262a4215dc0270c120f4a0edc1eb0575057e3d08026807f089c5248459007d009e0138512807f0f34464815e804f009c01f84b9044e0f440ed44598c622d6411388c906fa070c01a8dda87971c6c41f8856830310d41e54123948e26042b783590bde193c234403f947a00440138123007e11643e882270c16393437f8ae30c960b22091c12300123062091c1810fa2182c309803f0245060628d81810c2235ec15284bb11aa002460e418188fe00fc0c0447f83b6009c30580548653182c6238ae3097e0b2213bc6030c022e32013c0271565031630580c4804f009c01f847e804f184401381fd8c163552013c03f162207f428d80270c221f4c6b98d7d1af62d7c15284bb0b4e061a013c51b0c2207f401f81b50652009c5b58d7b04ee2c4425e8186804f13640138dd889b32dcc0138613104e20dc25e8d84865307f430887d31aaa182c01341fd95660c1c51e832909b2182c1e9845903fa2a4226cc03f0f722c44194845909be1362290c00317d10ca600a83288a3b00d4031451b8c22116469f41db8c22076a25ec2a5097a169a139c71b04e510e60018009173d0e9630583a482ab19dc0aa43a59c9a3a5c41683cd15610d2e032804307ed04d62a2813482ab0d2c313815484ff089c2a7827f0bfe0294494820b04ae16a421c427f8a9e089c5c68ae30e3e180c103893904fe060c1a38eb9074a0a6a20ec35311a6369420e451986a60512289c03f162112e630884b889ef39e414944eb976200045f943fb87ee3a3c1fd445988b20c1a23fc011162111660128459065211fc3e944d98c220c7a25cc009182912de63284a780062f7a252c29d0b4111fe339860b08fe393457f822d06aa120223fc2af05560d541b644758c1620941c1847488fb2bbc2b8447596122c2c1fd442388d6108a238c2af1c45116601f8611182a00246334213842622e221cc2ab0305108e125802f0121102e20687910365081e05283530a9e2b8c4698eb9040e0e940c144058cf20ba418843fd9c5e242a1f5c00317b10eee1d684b90eed0eb677587f710190e56649890086eb17dc4af818286db060c2fb8d0886ab0ba43a68abe865300fc3088c67063f000c5f0431186920a6a183c03f0c22319c0edc0111aa90606609800918c9048e31d8c1b001231aa062c7a10cea0604062409d810e15ac18f871313821bfc0a2403f807e048c15984f10fa63b94183809d0bf6095c19d83110bb1027609182b3007e1dfc3e983071dca18440398d5509e23b641ce82d1064a02740e58ab3001a30540a985f7011a070c00a81db06da18820afc3cf06f6260a091c0730c223554308815f007e02740e581230bfe061c69f8471002a188400b847f18f6089c4b88329025635ac4178a928247048c02a803e8247057c00a809d0a4211fa04fc609013e048a095c12b067d0ca62ff80cb0d2e0afc11281c314d200e44bf412389a20b0c722866b0b16048c06c40a98db202a2139c58f05a909ae45d87b504262b4a02ac0550fa507a6249865682bf01cc28e87d0813f1344161804101ee036201fc15f013e0acc01f81e90fa6176473b415f80e6184404f8d55007e0acc12b826a813f1844039809f1aa9056615982570bf625f40af81590379081e11081c504e6081a188c1e90379095e6238227127e17fc30081c30c32082c14b831109022dba04fc09f0fa506f612b8cd082bf0ae440f81c6825708941a08a68813f18441fe8611007e027403981cb025617fc0068c15044e2d642a5809f0c32012c593835e825700fc3088b7709d5027e095801702be06f43048601013e0ca20dec3cd022e20ac4b8409f813e07a44ef8183072a) (ReplayFast.packedGroup 6 0x9c413e8465084e18343a08604829b03bc0ae847909da01f448e8e15078e268207ac50d02a6057429c887b02820cf41a4803b01ea11e40a6807d010205dc156818301660a3e0c3883282ef216c1f882970a5e18920a6c0f508f2096c24a853910f60cf401d834902ba050422885e10bd6166c49a85a90b4d03d6017850d148214e40c380a1829a21ec19e8153045e169421a821100760c940ae8141143a1434148808101420a7415b8d0301e207fc3e18841002633dc22f8cf881e3337c6738ce30796336a050c3f1052e05dc05040818cda0a3c2a7403b805e14340a9815d00e633ec22485d8805f05740a9803b083603d405180f1005e231c162833d04d20fc41a48183022e08bc12d8b2700fe0204141ca8d0e8103c601d802f07e2057432f857d01e20a5a07ac03b005e0fc40ae86791db2197c2be80f18626060a01dc02f10b60fc42978187083614340ae803b0cf2163c26787a71db210741928625028214e42ed8cdc8077106c01788c700760b14192885b0b4a0f7422688810a1a061c339860301460574078853902820ebc2e68b2a81e3057407885db19c103c62d2885b07aa0fc4297815d006609d41418e1f01de05040d58740807700bc14c8325052e106c05185a5086a0f5442d83f10a5e061c286815d0c4a03d40318e1f042209c413e8cdd0bb6386c29c845d028200540168656805f106c0ae82ad056211a401d857d030600bc2d2403b8cee0a3c162402f878e11a41f780d10836057401785eb0be6178c08a853300760684511864304fa11441fc808b0bfe195201dc5e30bd63adc481402f87de03440ae802f028200ec00a818d081d00ee15683ef01a2106c017815d028200ec077815d028221ec20781210d6a2c0201dc44f089a1b5c0d983f90b9a173c4a9402f883611a405183ef01a20adc0c3850d02ba14e40d580f10b8617043848325051a17540178017007600cc1fc85db05ea3382017c41b08d2028c1f780d10a1a061c0a9815d081e006c148802f0bb600145e345d588360fbc23480f10bca17162ca845081e316540d98571089a03c475d446987de034415882ad030e14340a9815d0cf2163c77d8a011dd6039c2be80f70a7215840c180dd0366169c2d2801509da113438484350522084419283d90026336a1f7c2b1055a05741f786790afa060c2d289350996133c28681870836054c22880b70922018c13c8411808e20ca1f7c93505620ab420d815302ba028c2f38411002a005c2ea82c5051e0d2423481830b8a02cc1f7806304f2011a2f3c0a30562054c2cd85d304b5104649a841b0822171415882ad02ba134c18b81b301ca06541628141069216fc0c180af144609c404845c5856e0ac4156815d07ba13742be85f3030616de22885a48823106c0518935056e0ac40a9815d0b6e13742e284110bb301a42e9c5a5045d104649a815d07e611340d981910e12050414684110201171628680208b73235467345b7883624d40ae85f309a621f22d9c5f308a116be2f585e30b5715c409045a982ba03bc0a045a78b4e0682078c0d102ba0a3443d87090b2a170c0788451128a17cc2d3c015081d16960ae806504f6096a20ec29707e20c4c42d852f0532054c0788e15002a1ad42348b0101410f760ae86770cda0b14147834910b60fc429784dd0bc217b42c9859b07ba27fc03242c582ba21ec38485c30ae217ac2c98595126a01940778033081d028e0ae80a306a6146438485c30ae2164c2ca893510b6096c18c82b1044610740c18603052a0b122c7c67902ba15f42c788e68a1b054c2c34307898e05742b5817d117a240418388b688ff216c49a831908fe06dc71f83791159012e12182fb00950f2e1e5895c89db00cc23c437f81ea0a4a081c167079a040c4348e1e8207059c1e683c305f632ec0818ceb05620354019806306f613da17dc167079a0f0c2fb82bf0a3a070a081c28502ce0f0c33e81b505f63244088813f068a004c0818cf485f70a8c3108c730786049c0ba819905f63374346864b1a0e0de41bf85b71a010bee3ee8d0085e700145e64111836e057442d893507860de44348111027d040e25a810319fa133c143c00f18ad040e1518d071a0216cc38d88d519ba1da467d8631050d03ae0ae82e705e60c4c18783f081bf33f468180df1a0a141c28680eb19d60d5c33b8ebb0afa369417d40eb81be0a1416c82f9114a040c36984ed01d62884437868310322af22cec00f1975086610c87a48b1f197c2728353055a1f944564583899a38522bcc6d90b1a112426184308ad315b410b427f84fe095e15982568a831c6c522415382ba0acc0a981c707e2072418e85f706920b9c149413f828a150409f456385720352295cdc71a61074615782b50ce6160c0e8829a89db13b4295454f82ba216c1f8852f09ba17842f6855907ba03bc09045298cf2179c619802b0a9e158c76c8ec30d5e1c9c294858307461a622b1c5e718660bac393454f8c42149e012802a819b009c61980190a9e1e84293809f0cd6182408f84130e4e033461f8c45185230ec6208c2b185e2e9c2018105066223bc31580588a9f009c00f8c328a7b19e44ac452b85b21e220e8c1d107461a6446c406f8f420e9c037809c840f182c13b8ae3188e23b410382c88a4f14ac61f84190a4d14ae29387b9005514a655188d9004a07442c142178c4e)))) (q (q (q (ReplayFast.packedGroup 6 0x24d40ae81170256025c2f5859b0b26096c0428140812f015404b805501ce24d4095813d069a0d041f8804102ba088c0c182bd09ba17cc46684510282052603e80648257045c0738935016a0154020815d1262143c2d5411781ce0fc449a80b500aa01040ae8015097e0b141a6810b0b5e137415e818304461a4a085c5e10b260482073c0550082042c00a84ed022e1fc425f80e70589042e05a80550082057408587ef0a1e04842b888cd1262103a085c10b0452088c02a804115c2052408d812a82932b8405a810b00aa01040ae840f027a081410180850282164c2b885bf0879021602a80b502ba103c09e8203044606540a48e0307120214032414993262a3407f413d808221ec3848593124104ae4668183069a21ea085c0b500aa057412d80ad08a203762f5859b081d02d605a8081002e0154020815d126a0fc406e82230452060c15e801b126221fc26e40dd926a015412d80ad0b36114205ac081022602d41a0879e816b03bc3844081869a0a8202ac15d00aa020443d8141087e37fc1d083410892173477681a1003e152c07880b50521020602a86310aca020409e820f16b21ef4148802b002e031c05ac6a513e902062b2855900aa18c4020802f02ba22fc04080170722031c3408f15019204540508101061e04ac163408180aa0374773822700560084384834d0c6222fc06e8ee70446060c02a822705220c942b28539008200bc0ae823f022e0a740f38935096a03dc6ef8065016a130c04040f78c8e153402340dd8e120d341928631117e159429c8055008200bc101847904b609d422486810e56060c08c823f12e224d414e8291096a0206009852b1aa5015608586310082057400a801b0722015423280810e12037403f820300c5037630b8ee6810302244b2836e80ab01540a04041805e0574020857b0ad605f445e887b028200541d0891700ab022c6ff4041805e057402084cb098e134402a8015003611640318081032a037443d837b01ee090c05183e715bd03de0ae80410996131c02a845900ca02040ca81b3092602240458e0281bb057402084cb098e015422c8065010206540d9849303260224031801d00360054268856d095612a44b28dc1005e03ac0ae80a30bee0ae41f884cd12ce17fc6b4865281471214270408182ba010426584c700aa1164032806300360054017870910ca05040d5809104060e7c48b40558082131c265802f02ba0ef402a80a30102019401980b507e206cc1c08561117221ec0a08243075e08142e680d184061962040c0a30102015400b83bd0082132c267864701ee03440168451091207a2068c4d1098e00bc0ae870902820dec2b0830101ba088c11f80d112e903de01780f70e120dec1cf820306b903de58087bc8147010426584cf012f096c05684508103015402084cb02ba020412d80ad0a3a0ce2040c09700aa0bec00b83bd0082134426384cb005e0574113804b007615840d980b500ca147c180849301461c243de808112ea0fc2051c3a310a9015604b83bd0082131c26584cf005e0574010850f036602b402a802719f608ac113822d009614e466e80f10e120c941ae839f0746028a078c0ef031e217c1f840558082133c0ae80970a1e131c26581b3015a0ef401080f107e221a4268802f021a08bc267860d01ee015467a40f780260a42078c02f022603bc384837b01ba039e111814881bb0dec71d835c812f007c00c802b077a010426884c70996133c017815d0a1e06cc0568227012d02b623c849504b5025e116803b078a0b9c12c826f1c3d010601780dd08fe04440ae8935008203dc20484c10cd63bec42d83190b7a142404b84ed044612fc056818281bb025c42d815d044e376c0c282bf04ee096c10380e7113d025e42d89350632057404b847904b6053424a81410ac215540d988b108a1025e42d8935063200bc0ae809701e211fc00d85f701ba103c0c982950c0617cc38489930746194a078c85b126a0c640ae80f1005606ec2fb82e701eb0a540ec40f1812e2b24017885b0702090c2aa85610a7224d418c815d00421ed407780f7022a1c2402081b3064a0d7427983a3036e009c67d8ce10147176c20a848f0cad025e564802f10b60e0412185550ac224d40ae8015002e00cc08c806503661dcc249803b052a020438483a30cad0206497865680770d7409f402f8a1a00bc520803b0ad60c1c775403b82ba00ec1a9851901461c242e18dad06de088c11480890f7a0eac0d7818280771434040803b07860f341588497067a1d7407784f6810300bc2868a41030e172c07a850d02a6057404b8709092e050419283490aca09e4148808102ee153c681829d055a060c2d2843501e208441ee847881e303c40098cf70f4a33e20bbc15d056e216c0bb84d50d02019213cc15d028215642e58015003609e41f88e1f01420c4c1b942798e120d240ae8141092e0ab40c185a5144602bc23284f30121028642d8dd107e1025e0ae809710b60fc429780a10a9e137403e844b00c902860ae866d0d2a05dc09e80a100c5025e2e5815d055a0ac415b83cb126a09e423c825b00fa112c26e85e3012e0fbc0c1834906220a5443d846505050fbe13c847902a614341eec0b3106509e61e589350a1a0ac40a9822f0142169413d82790b86153420843cb856e054c15882ad0b96053411780a10b4a) (ReplayFast.packedGroup 6 0x5401a85f300c700b402a802f02ba028c48c80e90b6d012e0ca8041005a00bc01a838100aa0574121857100fa0194213891904fa11ba01ac015005a01540ae801b1c3e0f541e6822e805b0154020802f02ba00b400a803510f605040c9818d122e0ee4025822b0bee0f8415c83f10dd6389c0f684dd00fa166c032404b806a21ec0ae802d0282064c02a8015005e063448b83450772010412d8a23030a03740c182b9014100d6025802d004e00bc29c803500c617842b385c30e120c9403b825b030a10d471b81c9053a007467d8d030102108203bc0630b861c2419285670bc614e4025802d002a009c02a8041005e0574108822d06ba0f1400e801b19f6103c70f84b5053a0b0c681808303fe01dc3e4408399be16e46714063805a00540ae80630bd6164c00d840e8103202403bcdb30f8201da031c08104b600b403180af006a012c020857103661bac15c83630b1217da040c02d00c602bc01a804b002a01042ca8e37029e15c411d8b030b31018e01a804b005a00540ae80650b2a02042284035805a0054020815d0bda17cc18b80b100ca006c244840f006a13741f88e271c89012e016815d00961594031844501fd018e025855900c606cc15f86ea809700b400e8055005e05740a0804b00f3022c4c04063805a15640d98b5d005a1bac2b78041057211942138035015e01fc03e818312561c2201ac15d00c600b415c85f703260a54048402d80aa0104017815d009e00b401a806300ca08b412185950106114403c856510221a040508119037603dc49a40838b2a1794222857080f3057401a806500aa00bc0168063045a090c2ca822b009e11442b28681019201e408a80f107e21c240d6810080f3057401a806300aa00bc016822d004200ec1e282e71c3e06ec07a403580f200d4016802f00aa020c0258595092a013c2284083806a12540168055005e057400c80bd078e0f3c00f803a80f300d402a802f005a191c0c2804f0082153c15f8243084e119403c80170e561aa203cc15d006a0154017802d0c8e061402780410a9e0afc121842708ca00ec1e382950d4d00d60168055008200bc12d85a5045a090c01a80bd0bda179436c857080ef0a2404b403580aa00bc016825b045a090c027804102ba005c00c8811006600ec075893507e2042c26e852d0a62070446680350d9e0e8c17f40358cf6249c2148604805b0574016807900c900b603b801702ba00b42f08595024100b601a822b00ee0574408804f0082028415c85f706c60a5443d87090656147c01681e908a101e601a822b00ee005c017801901d60574408802718e6013c0208033126a158c08584dd0a5a0d8c0648709005a1b3c06f403580ee005c0ae847904b602b42768971006a02cc49a81c506c6042c1958e3680ef013c0ae8077010617ac2f985f500f204842b7845080f3057404185f30bea17ac013802f022a021478a83f115ae0b4c14e8479012637340e2801f1c6e1ce4310832b0ade2604192814108ba05cc273807905122c3203cc0790fb1020e03b815d01060214169825b015a06cc2cd8595126a05340a0408582260ae41f84083809e01040ae840f0242164c26e82c31c8a0fc418e8e1e80ef013c0ae8567028217344c0850e809f0574305823b009e01dc31f80810bc6159c43d814106a206442c183f1057217dc0c1823d05b502060ae8081110206cc49a811503b90206226806509320daa03bc60b04761b141b6835110f6156c2b3840d07f222441fb404f8c1608ec02a802f0486013c06385650461013e02a802f0c1608ec1218041058a11f41ae85e50b7e17041e3839f009d0156020815d00aa020c042808909ae01dc384814106b20d342b885e501a2020c04484db005e010403b870906b205740a08539064a12d4042807300aa161c1488cfb1a06020421a8421100a202440388390f82025c1518daf0d12343c38d8d12812f33bc44e8cf28103057403b814100aa020c04484d700821c241ac85710b8216fc2f2808500d217d400b809680ef020c04484db096a0214039802f02ba05cc05a8017003e03bc0c880fd01f6188468183f111020a74079844d0422089c1118e3f00ca0a4404c831b01260fdc30086cd010217bc11c80770ef21edc41c81b90d0e2184002861d17d5020601780830112136c02080b501de0fc40c8888101e6089c71f831b01f603f4226815d00ca0214111809907ee18042ff849b00aa02041628d690406194a05ac08501060154020815d0fde0b141a689610bca02d4068cddb0c161cd42808dcc816b021402a804101061fbc16289610b9a17241a083970112136c017858701d6025c05a82c7029a0fc205ac0890106096c1f9808509b6010402a82c5068200bc0ae83d5123a08fc18d86cf0cf6380204bc085008201543f782c5040a0342044c083005e24d442d8319011203bc36b814d01d2099c11481b6811324d442d83190e120d041a6879e810b020c02a804102ba005400d8085012e050404488cd09ae103a04bc0550082020c04282c50682006c074815d062e00bc0ca807d1102376c0db4089811201040428055058a05740a085710b7e17043df82050cb1022602a8041010a0b1410188da810b17bc1ac80890e11020e02a804102ba02d4073893507e202143f785ef0d1a0d64122887b0e120af42ad808309ba16cc032408581ce)) (q (ReplayFast.packedGroup 6 0x161c318800b000a30042bc8bcc8197021c0bd803d099e0e9c2ae80e11162101c166842e811b0c84046406f819601ba05ac0b5039d0446315851a821b18a4246410b87860552080c62b067d00d61e2803481ff0f0c1a740fd939614d207dc62b0a1503de77f858681eb177c2c340f38d2a0dcc22d858681e300740158ef505d60742077c06d052103ae6e584490dd2238a074c3e50d46221439b40e78a8e2302072c4bb0ea5037e315820c81bb1e2c3c740d18502194a064c4bb0df5031e1ea83cd04662c0a05ececd0c5e0d0a05ac225111d02ce05980390c62181423d850a8073182c01c80ad016a35543078994816b00e4059c63106bd02b620c8039804e02b401c8c9119fa001c5e6801718e6014c0068ceb04fe300201cc57b015a009c01c8062815b182c0138cf48147005c01fc007179900e66488d07007e026c6008211044208940518ceb015a00e430580af801a33d2056cd01053a0b0c3ab8d030fae003438d884119ea06043204039838e00fc683809b044a3004668803900022f32051c2b319a202843ff8158814324a41e9409b8dce3244680806519f600fc3188ee7048e026c097869704aa0acc2ee8cd0813729241e688c906fa070c0fa803901a900fe318803f044e095c34b40999a0201960328d0301360c94198809881370194681809f19fa02843e5818504220b0c04d854903fe33746238c010876310c50d8a1f10121e6424f40a19b5637144dc89bd19e901962a48065113a21d46d58dc5084210d421b8cf50ec226f467e406581360cc4032409b8a92182c3048cf51a0610dc38d8c4310c2202468287c10dea0c94198833519d5026634a8cea812b09fc65d8095013231cc00b82f28133128461980991a0e19e40da80a319221524681809b0141028e01782ce814330cc2508d07192207dc19284a31d85026668184a11a0e19e414c84e5064a32442a4809918e607dc04dc71b1a01026633c829906760a5c1ce82df0f3d025600a82f28127340c0498cbb19d602540178286812b025404bc01319e9025664882871a0200145e68cff0ba2341c1b28e90812709dc1138093012e33d43058e4d1ca62b8c476829d1a0e0b2402083830129025e113801118ae001c5e682fb12e204b2049c02f18ae0ca4044c01119e9021633888990d7a315c04280888117020c62b408980062f32042c393098a132435e8c570816020e0048c008103007c00e87f3027e06842f0817080ff078c0e240558b0e32ea011c8510046015203ec43909d501e619286ff04220bf203bc02f00bd019667585851d3900b602f802d00c7004462b405f801a300202ac0091735012e0018bd2808333ac0928c90806b19cc1aa4033830e33aa017c02f00aa00d423c80ad00c600cc02083f100fa13b4384875f017a012c1e2805e8097010401a83f109da11e40ae807d015a00bc02a80630e121d7c05e801b122d01060198063006a02b412d847900aa00bc03c85950366170c38483e30eb60f1c02084ed00be02f2020c02f00c600d4019825b00f202b42ca81b300aa170c384802d07c60de416389350aca136c228403380c600d412d802d008200bc2f585e30dd601e4466844900ca00cc3848077126a1354086804b1dda2c9a03bc0330e1200d403b86ea8067019403180350dd611e40168055005e0f8c1bc875b058e0f1c26a8b27006624d2032c6eb00ca01e60318055005e21ec1bc824280cb1bac020802f006a018c12d847900aa11944668427115a01fc495875a80c700d4056825b00c616542b7845100ca018c2b38035015a00b4017801b110222b40748345036d019601a80ad04b6018c2ca8567036600b40178065110224d4088811501d1019601a825b00c615bc05685c480c705740a0807d10f60d4401a806300ca01e4016858700aa00d412d807d015a00bc44084db0b9e1734086825d151a195a03ec035015a096c23c885b07e21bac2cd84ed036606540c880bd07aa3852032c15d028200d4031806500f324d403bc3190299019643d8351068a05740a08035015a096c016802f0b36019416384d5036611442e6898080cb00d412d859b00820f5415e8b2709ba178c776406382ba050401a807d08f100d601680551c7a00d202fc0151d89012e1e283c3005a010401782c7014100d602a802f02ba00d4025813f06f60d744cc806500be10d401a8041005a161c017815d009604fc1bd805506ba026c19282a9042233ec0318539028204842e6826904fa01e2032c035005a0574025813f06f601542e9406388420f644038cd91b5e337a025c035002e012c031886900ed018e016805500c600b42c380810096015401a82a9005e057416381831e2a169413e81910d02005c0ae8065036624c4077893480cb17b4244807900aa010401780648103012c03bc0ef07e101962b8824280971c241bd8055005a012c031c3d5045d012e01a802d0b0e00bc384837b00aa0d7404d815d028215bc67d86e70a720c940c1827b0bb6136201ac01b006a0e0400a802d00aa00bc0ae804b0e12245c0728063062e03a444081b680c70574025814100aa00540178709122e156c2b78041006a018c00a85f30162103c03284dd09120af40188090809700540ae804b01ba0522025c195008200d40ae804b00ee169c0d983170162137403282bd0912124c01880798c4e195203bc04b00f2) (ReplayFast.packedGroup 6 0x3004006810c8133300405286010cea29d4683879b10ce026462b40a5980202bc05680a4820b04140c38103197600bc62b8011021b33d4084c60b010a3a72082c187020632ec0668cfb00e23244196810518ae000c0088bcd19ea0054305862114ea1e6c6768d770a92341a082c0cd030e32441968d01020632ec67d8071050a019468386750afe0efc67a8007086e2f3400a8621109e05d43ce80c30a72289402383e71a0a0be428482d90bca11444bb4103830e03340da84b9001e002c67a8c5718021e840178d031a021f7464840cf810e133c06781f10b5a0382080c57b1a0d01c603885870202182c63c8019049d040663d860f020201c60388c728203040400e8c2a8203320401b8c7500da04cc63e80c3190631fc32e8291004e31cc00c8bb5021e000c63c86bd1899015e30780571ab503f618a87a1004a03f2061c0c301f7027c01387a101f600e207fcc5d002234c207dc7a1013e03d600c80ef84c20fac63040c381861e8425c80fd198200bc4ec40cd806e3a9a061c0cd0186009c0778e850f42001c67a40ef803a0332075cd5d000e2fa2066c66b0166030c30480eb19da149c0668019013e03ec01b86fd00b21e84426866b023e1e8407a80ee81f71e8442440f58f4205d446e810500222f62077c26118c103ae061802701d6027c62b40eb804e1e8404440df91ae0672061c7a10b0e061c04b8cba816b14a461c4037806e00b40e586210c22009c2368cc6806f00b401380ef0c22247c0168027057603ba016c037005a27aa04dc2e5053500b605a809b006e007c01682030436030a016c0df016a00b401b809b1d9a0724581837903060d1c16440df806e026c4d680c3813600dc315890d035203ea05ec8b909f61b4205dc5e50be63c0205ac0370032026c305802d01ea0902016c03701ea00dc00e8037013602ec061802d01be03ac3048185135a391429d80bd049a0d3405a8603003e0cdc2c586e303aa1afc0a340eb806e026c06f80eb12fa38a408040f988ae220410e40eb818602ec06f80f9013600dc2ff80eb044a094408080fb14b60f143a8868b0bca264a07cc09b01fe182c07c40ff806e026c766802d12fa14ec7148487049a007c1a680ff016a051c30186be81f300dc04d8ecd0bfe180400f80eb044a121c17a81cd01b103ae04d80370386079407c40df806e007c01b809b0176037c1e681e519a20c4c45140df806e006401b809b0176387c0de837d044a25f42ff8208817700dc04d8ecd05720afc0c1824d0186007c00c862b0222037c05d860481bf026c15982c3057200dc05e867a818700dc00f80c3013614ec2ff86010c16182401b809b1d9a1cf407d82510306083c13183710966011c03d40c3806e026c00c801f07860f1406181010379036e10981b3098e3bec27a89910a6d030e01b890d013606ec3158037049a083c1ce81d8817717fc05a820b038206f2059c9e90fc612ca056c60b11d9026e2c38036812b18ec6834093822a2e6a031cc55005e2ffa020ca131a0d00de049803718ae010467a8607001e32ec5bb80828083018c01bc03719ea024c0068c01172a010203bc07719e901060098cba806f024c01681df0ece136c2488037005e36d422b85a30282035c06d82bd0dad00de01b8cfd012605e46758767086a00b467d8c911426286c431871d1a0e202402083310f320a7424f4093805a33ec0498c01012a10ec6804095805a33ec01b8cfd1a06024c600800d19ea0024000800b18ae2f3465d860b0d8a08044be862b02021814648854510c61c7427488091d3a14543398d070a2233aa049cd03006e33f4016809319ea0254648802f00c5025667d899d1a01024e01b8cfd1a0600b467d8d01012632ec04a8ceb09fa341c2a1871b054e315c0178c91064e00145e68015002e1884639810302ea07dc3998325134e18ac76a820e812b340c0498cbb050e00dc67e8d03012632ec680802d19f600bc64885d11a0e00145e68015002e33fc3108c730c1e05d468280df064a04d44c28db88127340401b8cfd005a33ec3058227188e394c14e8d0711aa12ec62b802f013500de0168cfb006e1e840568c01012a024a056c0370012002c62b80a19976182c35e8e9c80bf13fc3da80bb04d500e60448c56806f33d40318cf500be00b467d80370126025c5ca8cba806f00b467d8315012900b601c802d006e00e41c28e9c806f00dc01c8cfc808f17ac25884b3098e23fa01bc037007300e4091810c807302cc2c340378072045c009804719ea00e424e8037014202b41a98c90815b13f4318816b14920dbc3008271015a08dc01780ea815b0f0c1e68381070e0354149837f1cf1028627e8d070a8e049c01b8039022e127431880ad064a0cec06181090892152c2fc88e301420ab41c6410989fa341c3188e9d02120b8431082550bae1cec37b88750f3600140058d7707b5030e6eb8e9c815b05ac3398e9c81171c6c0fb8c72806f00dc04540a58012315a01bc4fd093a18c42c68449087e042411a8607014a0c0c1f485fd006e0fd201cc0470c623a746eb83ff0071011e6758113050a127401683d10c620f24223860b171a110c6008109018605443238e05099a00045e681db03d619ec0238453081900b6089863119ea00b40568b8d00bd044e089811782120a42089c113012d04560178bac822706d42c38287036a))) (q (q (ReplayFast.packedGroup 6 0x84c035801500ce1b7a035c4f5098a2802033c671006e11ac0588317089a019c202824b04fa024439681370cae04e41db40458056011202fc015051e00ae00e807b03aa0064047806b003e0264061802b00f6055c02f80b710d2070a047c01900d60264054801f018619c4015807b02ae084c17182ef014a017c01b808f0abe2b5c715869903060b5c16d81c3049215dc2ff8de309621b1c06981b10f0101ee015806b003e02640618671003202ac03d81e503c60c140c1808f15ad01ee035801f0132030c02f86710056006405580ad015200dc05280b303b2096412481970bfe068c02c8253021e01ea055c06b003e0264061803d00be19c401583050156079434c85f7016a393442540b590d20262055c09900560294035801f018619c402f81d9049202ac43482c906361b3436581f30c9a05b45bd81c1123902ae00f803d00be00ac74b884a814b01ac00f8099018619c402f802f00320294257801d005602ac18280b5016e1b340c583b31d2e1e3205bc2e302ae2c12052c01d014a12a404c802f003e00f402f802b0a0a03fa055c3cf045a02aa05ac02b03ca078c34c85f70157058c48e40a580d60e4c00f80c30ad219c402f8037003a0f5a04cc01f007a017c040c019181600045e9407b807a00dc63b8c9d0d5a02d469d8d3506ce34da035c05f003e01aa038cb03059101ae01e896280d316c4065405f8cf201ac00f80b705ca0b74034848301fa161c238801d0032075c0ea81830b3e023c038807b051a02042fb82db1dde17fc05d839508a21584033892d00bd01ee035801f00d2161c05b867903ae0b7400c808f00e200742cf82e508e2060c0ea80fd0f4e067c07b8e970bfe09f436a839480e313c4159877f01aa03642ff813b098e01ec480406d9c8635f2034c58700d20074294406980da149c034801f016e0b9416e87a7014a15cc03583ad06e202640388182814b006449281a6813301a43d380b705ca00dc1e7824906c203dc313868480d302dc172801f05ba01ac33c82af056a0acc00c8183049201a42bd89590c52182c05580bb0aba2cf45958653084a24b41204069816e0b9416e82af00d6007c10f82b500320acc1fe8f03051a19e404c8dfd0c4e182c0e087150176154c71b80690481026633c83bb0c16226416d84c9014a026205bc01f00d619e400e8ed90d5e00ac00c836905560acc04d83c71c9e01bc12c83fd03b206fc0dd8959123a0eec04c85ed014b17942bb880c81370074015869911a2060a04cc6790c16226426487fb08ae0daa047cefb1c2901c61bd80f680df0d2404d406b85d62a8c0e88586808b0114019405f84ea02dc450404f80be01363e98e9c80931a6416d4043818e3bbc74b8ac10e223a4c1e38a14807b011400c8049006e010c01e80a5008a0a14026806f021e3032026c049008600f40528045021e01f40678c0c808700f4052804500e20a1401b8019003a15ec021804d009e00bc04f86fd00b21cc4035810f00eb30fc6ab8d5d19460d9c6ac406b8166066c3f180e0809f00f40228019050a029400e804301dd013600c855103e60f7c2564043806e01bc22481f1010e0dac05f849909160fa45e1403d814a011401b80cd007a346400c8bcf006e182c0018c590d7a252a01ec04500920294066803d181a006460a860b0c1e01f435e8c1a807b011400e81010132041401e8ba700061c9c35e8c28807b0264082810119da00f45f481070d7a03aa01ec045014a040c04c8105003a04043d0832f009a2b0c6d581e5009e131401e8671060a084c36e86990bee1b7c1c1844d00d6010c1b5403d820a02940818101008a01346d5804f098a007404c832f15860a0467686db00e200f408e808f0c0604341b58043082e1794245850909662b4c1a581d503a6207409c86370fda038c03a410d808a02941408435089a108420f872f0a72117425985c703a6195a047c0a5009e13140228281011e0dac21a841f08ba074c32a408f882e1794245808e809f099c10e8435089a108420b85390a4a12b201ec04f007a133c0b782670a2e289a082c101008a033400e8c3f0132040c08680a500e20cb453a879b19da35dc2a48d5c813301c402280a5003a040408180cd01320a1401b85ff0c12182c0658d59187e355c08281a30b6104166ae871b020a0436651802f01dd04162a484608207011400c80a5019a35443058bdd0006318c35e8eac819b011400c80cc8203006402240cd821e0112024c04919da0294006860b008a000450140cb83fa331a052c5870089012601b8049008a00640008bce809302940228019008a0124000810f00fa032c5ec40a5814a033408080c3001a35641398d5682031e84022801900022f941398be2819b02640228ccf03f6362433880cd003202b45f480eb800631b2066c01901d50296022801900022f7204cc4bd008b061c04c8045014a32ec0078c5703e2025a052c099008a029404c80450af600dc14280591922340466e8d07065e01c40668c5703e2027c67a8d03000e1c6c5e6801505f61884399817508c2263c29c80b3033603862e68432819b00444598cf4814b00dc142806f005e00e2022c03701320a14600800b1976011403780ae808b3004080800b197600dc66e800d0002002467a8bcd18ae021c30584cf01c209b40228266813303340c38cfb020632ec08280991922) (ReplayFast.packedGroup 6 0x5c01d80130b0e182c714800700620804039802d007a0a0422082bf05661a6454d867b12b2006c02185e50bc61c2c20b836a808700142c3860b000e00c401e8281153619ec4ac8073005a010c3308161043a099c24880f8808700142c3860b000e00f41408a9b006219ec4ac847d0241006e0028507003500f62c3860b00e600b474b82b3008500ee00e8012802f001c00985870062007400b40318c1601cc01684db1051005e009801f000a00c400380130b0e182c7148201002e01cc016861f0d9e1d342c38e290076026a018c0130b0e182c714800700e600b4178803100770afc22040318026161c305801705e200f41778945000e0a7c039802d090e1a6403f80310cc2087424885a310f2115c5af87630bd2109c34e4031800a004c2c382ef053e182c714803d05e2385c00b8073005a035c440803116be00ec2164031800a005c00985870c1638a401e82f11c2e035c17786991d2e0a7c243807f09a6399426b84df0a9a00c412f861f128a001c05c8073005a0304185847d122e00ec00286fd0b0228cc4c48a45136e281449e88c511e20e641848051100100f600280130b0e182c7148201002e0dac133812909ae134c44084df09261a3c01e82ef05e22514281830b000a004c2c3860b1c5201cc016800704ce005c3308e1f057e134c281858306d6101c094829f0d5611f448b803b000a1bf42c08989148a28ac51f8a3b127a23c40d2859101c611da01ec0050026161c1b5801704ce220424984d300e600b4003860b0cc204a47148201007a140c70f86cf0d9a180c32a858703a613bc777403d803e004a00bc0130b0e178c2f2841706d6114c003870a802701cc00b8cbb0c16004c00b800700e600b4026807b00562d7c0198d07065e0e9414e82890fb61f1c60082d51a01004e0398cfb002e004c026807b005600cc65d80218c160082015c04d00e6056c65d402188c6025200bc00700e60232009c0730045001e03980070026161c1798cba8027005c03980070b0e008c03d804d002a0a44010802f192201cc67d802f1a0208540098a130ece341c21a84008027001468180131a0e18ec17687450e1d008e0028cfc8043001422480070b0e00bc2dd86d90c5201342c6843108a6130c44080210bea0fd40b482cb115e13e42ba4013842a04c2003c60b004618ec011815b00e6001c0a18d030c1608ec0178d070e6622cc002802d00b233ec1938b83002600ac6468ce306621502015c005065e118c522871b1a1d004e0028b83064e00b40098cd88047001c0264013805a016402f8a450e3633ba003c0050c1608ec0178073005a38a400f80dd040201241e380130a0e001c459801b03f22a6a00dc00500da016439983270b021bf40838a43148a28fc38d86b11b05004e305823b1c52012400f80dd05de0964182874d03b2180c06840078b0e182c00c81ef003e0fb415986031d2e072470f838710f21a6410e836b04b2134c53d8e650ca900160c38007001e00140058013036a00ac67a8c01179a315c00d891b1a09006e267802b006e33740038d010f42340c0178c910fba00cc77585390036188400b836518e6341c38d84608027004c003c0070056006c148802718ae022400d82910c1600f4013802b008e0114042802b004e182c67d819f0cf22264022863b1a0e1e8410984c5055e00dc02786b705a22b4c6f184e9004600ac00d80270c4232440768c72809f00ac33c87a1009d00f6015803d00360a440138108807b006c148802700561e840238ceb00ce00f2023c01b0522182c3d08007006e22cc031809d008d018e305853c808f1e8400d8291010e137c0158027018a341c01b8007116611d4681802300b2017c023871b1286315c648814b1801001e00d8291004e00ac050800680bf0cbc1998c8e800f001c0224047804e017a003c02b004e3404013802b013e340c0608023003600dc00380a709e21dfc35d8325073a17fc0458cfb008e018c03580651a0e0f044b587ea80cb009c015806480c70c946d8835700c60c346834047804e00ac04f8d030036001c05384f10d760e743bf85ff011633ec338821303423b9435585391bc6085c51b80470d8e0ddc683825303661c6c2a4853f08e601ac017865f151611540c1899714de29cc12f8663073637b453588890c2a26ba045c3250056006c310803704ca229c0bf806b1a0e0d8423383cf0312022c32a8539151a10aa003c02b004e027c6818023006e023c01e88bb0a72001c67d862901520994453806b1a0e144c10c8c00800f009c0158cf5083600f4013802b013e0304006800700ce005c049408f804e00ac6754023805600dc0138cdc8037061c01580231976006c015808d8016300203dc03719b901ae0158c9080cf00ac0268671009d008e00a80450036019c305802b0d7a008a033c01b005620d202fc02b1a01006e00d80458056013200dc01500560114013801b01f600f402f8ceb00d63b9403386df01621a4401a85f680cf00ac022801b007a009c02f8ceb0c1616841578ee50ce202b41c980bd05d20dd202fc0450056009c00a884700be011407d801b004e19c400a8037005e157c033808d1dca0acc06f8745136a104c06d84230305017e02280fb0036009c00a803700be00bc033810b0119019e01e802b1075017e022802b004e0054423404580be19c43d0801b008a)) (q (ReplayFast.packedGroup 6 0x12ec0028027004a340c67e800319f6004c6804009804e3a72000c011003203c40008009005a2f9a008c00f000e009c0408cea800f001c00880170029004600380110c1600540608003006e006c00f83c305ca006412c801d03b20a4c14b828106923c3c3018652803b0014305801f05ca0f1c1e1801b01e2007412c81d90502155c48e802100de0d24301805b0ca5008649c8ed700ba087200fc1ef0dba0abc024401b83de393c4da80488023005400f80110036001a00fc02300220056003801501e2002c6f840178032003c0254007800a001c001802719f633f40058c57002233d400b802519d6118c0204017800a009c67e800319f634040058c57002233d467f80071a0612ec0098ceb00423a42009c60b004e37f468388d5094a0132003c027006e33740078d1701e2252a001c003004a003c009841b000e012a009c00f0016000c0128c5c80070014001802719fa003c00940038006106c0038016802b002c00f4003805e00540788003001631aa001c0f10836001c0018be6802b001401780150056106c0038027179a340c6838d0519fe19cc238803118ae12ec0148d010e66182c38d8cf50826138c2018a568063009c0ad8076805f00b420d80070c1e0c7a016c00b1bd5005600a841b000e2ef400587ae8057005401385cb192203c43d440158836001c00a8017801e002c00b4023801e34c200fc00f18b90056012841b000e00540058260802b106c003801517ca000c0058c68802b009c005801519ea003c698801b81e2165a00ac41b000e0054007801797a6000c62e4015804e182c00d8037002a337462b8d01002e37f4683401b800a106c00384b6802734f4078801e800f061c003801919f5001e00c801b19ea001c62b859d003633d4305800f0026013200dc0110016315a00bc54706660322007c0170036000c007401f800a255a007c00f003e183c47e401f9cda003a00dc005002e003c00d8019094d006e00780190036002c077401b801e161c305863b003e003c00c801b002e14842c3846300062f7200fc00f0b0e182c00c801b00160074011832f003e2b0c3e481ff0422057c03e4023801e00642908016803f36cc00785870c16006400d8017065e0a24152801f1be62f9200fc003002d006e00b800f039600b40018922802f001400b800f039600b42c3800b18ca3164631801f01de006c2318c6c803f0064007401b8016003c2c380ef0c1618ec6f84017801e005600580f50b0e002c00c88b300f9003e00580150c22319c007828b002b00540058038802b001400580171a06315c67e82a50976005467d801b0a72007c64886451a0e18b4004838f1801007e002801519f633f400b8d030016315c0168cdd1a02039468385b50105006e002801519f633f400b8d030016315c25d82a5005a33744d586c11b8e205c4108719064a0cbc19688390fc2341c6488687135218b42b786b30e2a19bc6824015800a33f400b8d030016315c2ce860b002a14e457789ab07f6206c21a8a80802b001400b8285005a33740058d0318ae0a9467e84bb0e4232442ce8079002a0014305814502ca058c1fd83b500e2393200bc00b18ae010403d804d000a33f43038df319f6118c2ce401588ea0512009c0290065002e009800b021e001c0098bd9002a000460640158016007c009800b0b0e00541e682bf02ce387a00ac0150bd6002c00b858700361ce401785e3033a1a6400981cb005a001c01189910dba070c3008211045617dc0d3803b02360c8c4a582d1021e20c447a8ca28047002c2c3801d039600b400382b305720d6c04d82f700560b5c011401b8016005400b85f3005e161c1e283c700360acc01885ff037e199412c86530752076200dc00b0b0e00741e383c5002a17cc01780131c3e199400d86030c02071c0e4806103a600142f58a9b0caa238c0f0401b802a17cc1e3800b0cca006c2ff82590ca600d41d182988077001424382f50316036201ac02f002a002c00b801d0bc6066c2f983c70cca002c1e280131c3e0e2c0e5802d000e2a6c02c810f00471ab403a8c78803700542f983c70016161c3328991002e00bc0e5802d038e075414b83051536256400d40178bd6161c16082c309aa0f0c4c880e8802b00bc009800b0b0e072c016801515ae008c34c801701e607540e988e100b200ec0878034807700143a686670a460ec201ac013000e015c6aa40178016161c017801515ae008c0f281e3000e005c15981bf0063002c009810f000a001c0058587039600b46a98d191a62355463c8ca314ea183c3cd8d5b090e277400e8d5d01ce30fa011c00b0b0e00bc00a8ad7039600b40038e45002e0acc01181d9003a38ac0158d191a62355463c8ca30c1e0cb46ad82ef05ae066439980748057004c087800a8047002c2c38007002a391400b82b915ae075c00582590135005e00280d90e4a035200ac0050026002c2c381b5000e38542c189ad06260bd4087806880270064005c00b0516002c3088007123d002e0028013000e33d467e8033001630040178c9100a631cc0518cf48027001c0c38cf5007e061c00a800b00260a44003809680270094159804d05c200d460082fb0901002e05780078026006403980071802002c009801900e632ec009801900e6182c011804d00f600ac675863b1a0e118c67d84530461004e009801f000a) (q (ReplayFast.packedGroup 1 0x2c1434001800e0004001800f1815000e0038027000230040788c1b0c1e3052000c00d000a009c000800f006633d40128d030c1633f4004858518ae) (ReplayFast.packedGroup 0 0x61c000858700aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32493 : (runProg 6 (evenMask 217) (s32493,get4 s32493 0) p32493).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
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
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h35 h50 h51 h57 h67 h99 h116 h118 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u115 := (R u51 Z2575 51)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s32493 := ⟨⟨⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z3658,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5507,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1832,(R (R Z6962 u35 35) u99 99),Z1832,Z1832⟩,(R u113 Z2508 113)⟩,⟨⟨(R u67 Z333 67),Z3879,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨(R u96 Z1245 96),Z5862,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2045 48),(R (R Z7368 u35 35) u99 99),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z2959⟩,⟨⟨(R Z561 u73 73),Z5058,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u32 Z1419 32),Z6246,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2236 u99 99),(R (R (R Z7600 u35 35) u99 99) u118 118),(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3141⟩,⟨⟨Z741,Z5259,Z741,Z741⟩,⟨(R u96 Z1556 96),(R Z6632 u116 116),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2350 48),(R (R (R Z7786 u35 35) u99 99) u116 116),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3394⟩⟩,⟨⟨⟨(R (R u67 Z139 67) u99 99),Z3706,(R (R u67 Z139 67) u99 99),(R (R u67 Z139 67) u99 99)⟩,⟨Z1122,Z5695,Z1122,Z1122⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z7016 u116 116),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,Z2646⟩,⟨⟨Z366,Z4770,Z366,Z366⟩,⟨Z1315,Z5986,Z1315,Z1315⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7438 u116 116),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z2994⟩,⟨⟨Z614,Z5089,Z614,Z614⟩,⟨(R u96 Z1458 96),(R (R Z6315 u35 35) u99 99),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2261 48),(R (R (R Z7654 u35 35) u99 99) u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3167⟩,⟨⟨Z775,Z5302,Z775,Z775⟩,⟨(R u96 Z1601 96),Z6732,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2388 112),(R Z7841 u116 116),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3452⟩⟩,⟨⟨⟨Z185,Z3810,Z185,Z185⟩,⟨(R Z1173 u55 55),Z5743,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1950,(R (R (R Z7139 u35 35) u99 99) u116 116),Z1950,Z1950⟩,(R (R Z2759 u50 50) u53 53)⟩,⟨⟨Z459,Z4848,Z459,Z459⟩,⟨Z1351,Z6044,Z1351,Z1351⟩,⟨Z2159,(R (R Z7522 u35 35) u99 99),Z2159,Z2159⟩,Z3035⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5145,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1500,(R Z6432 u118 118),Z1500,Z1500⟩,⟨Z2311,(R (R Z7702 u35 35) u99 99),Z2311,Z2311⟩,(R Z3235 u55 55)⟩,⟨⟨Z927,Z5416,Z927,Z927⟩,⟨(R u32 Z1642 32),Z6790,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u112 Z2430 112),Z3515⟩⟩,⟨⟨⟨Z293,Z3860,Z293,Z293⟩,⟨(R u32 Z1206 32),Z5786,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1992,(R (R Z7248 u35 35) u99 99),Z1992,Z1992⟩,Z2866⟩,⟨⟨Z518,Z4929,Z518,Z518⟩,⟨Z1390,Z6164,Z1390,Z1390⟩,⟨Z2185,(R Z7572 u116 116),Z2185,Z2185⟩,Z3101⟩,⟨⟨Z704,Z5208,Z704,Z704⟩,⟨Z1516,(R Z6552 u118 118),Z1516,Z1516⟩,⟨Z2334,(R Z7748 u116 116),Z2334,Z2334⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z1015,Z5454,Z1015,Z1015⟩,⟨(R u96 Z1658 96),(R (R (R Z6850 u35 35) u99 99) u116 116),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u112 Z2472 112),Z3561⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z3666,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨(R Z1090 u81 81),Z5583,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1844,Z6981,Z1844,Z1844⟩,(R u113 Z2557 113)⟩,⟨⟨(R u67 Z343 67),Z3884,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5870,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2058 112),Z7404,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R (R Z2971 u50 50) u57 57)⟩,⟨⟨Z587,Z5062,Z587,Z587⟩,⟨(R u32 Z1430 32),Z6264,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2240 u99 99),Z7605,(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z3150⟩,⟨⟨Z748,Z5263,Z748,Z748⟩,⟨(R u96 Z1560 96),(R Z6665 u116 116),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2360 48),(R (R Z7796 u35 35) u99 99),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3424⟩⟩,⟨⟨⟨(R u2 Z156 2),Z3719,(R u2 Z156 2),(R u2 Z156 2)⟩,⟨Z1129,Z5708,Z1129,Z1129⟩,⟨Z1911,(R (R Z7044 u35 35) u99 99),Z1911,Z1911⟩,(R u119 (R u113 Z2719 113) 119)⟩,⟨⟨Z378,Z4778,Z378,Z378⟩,⟨Z1333,Z5998,Z1333,Z1333⟩,⟨Z2110,(R (R Z7454 u35 35) u99 99),Z2110,Z2110⟩,Z2998⟩,⟨⟨Z621,Z5116,Z621,Z621⟩,⟨Z1477,Z6340,Z1477,Z1477⟩,⟨(R u112 Z2275 112),(R (R Z7659 u35 35) u99 99),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3184⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5306,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1605 96),Z6741,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u48 Z2402 48),Z3458⟩⟩,⟨⟨⟨Z247,Z3827,Z247,Z247⟩,⟨(R u119 Z1181 119),Z5747,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1957,(R Z7160 u116 116),Z1957,Z1957⟩,(R u119 Z2823 119)⟩,⟨⟨Z475,Z4878,Z475,Z475⟩,⟨Z1356,(R Z6080 u116 116),Z1356,Z1356⟩,⟨Z2167,(R (R (R Z7534 u35 35) u99 99) u118 118),Z2167,Z2167⟩,(R Z3046 u115 115)⟩,⟨⟨Z671,Z5160,Z671,Z671⟩,⟨Z1504,(R (R Z6460 u35 35) u99 99),Z1504,Z1504⟩,⟨Z2315,(R Z7712 u116 116),Z2315,Z2315⟩,(R u119 Z3252 119)⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5431,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u96 Z1646 96),Z6807,(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u112 Z2434 112),Z3522⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3864,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1216 32),Z5811,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2007,(R (R Z7262 u35 35) u99 99),Z2007,Z2007⟩,(R u113 Z2924 113)⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4959,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1399,Z6175,Z1399,Z1399⟩,⟨Z2189,Z7578,Z2189,Z2189⟩,Z3108⟩,⟨⟨Z715,Z5217,Z715,Z715⟩,⟨(R u32 Z1520 32),(R (R Z6572 u35 35) u99 99),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2338,(R (R Z7769 u35 35) u99 99),Z2338,Z2338⟩,Z3326⟩,⟨⟨Z1027,Z5463,Z1027,Z1027⟩,⟨(R u2 Z1727 2),(R (R Z6855 u35 35) u99 99),(R u2 Z1727 2),(R u2 Z1727 2)⟩,(R u112 Z2476 112),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z3677,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨Z1095,Z5608,Z1095,Z1095⟩,⟨(R Z1866 u99 99),(R (R Z7001 u35 35) u99 99),(R Z1866 u99 99),(R Z1866 u99 99)⟩,(R u51 (R u49 Z2579 49) 51)⟩,⟨⟨(R Z350 u69 69),Z4737,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1293,Z5887,Z1293,Z1293⟩,⟨(R u112 Z2067 112),(R (R Z7414 u35 35) u99 99),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z2984⟩,⟨⟨Z593,Z5067,Z593,Z593⟩,⟨(R u96 Z1444 96),Z6282,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2247 48),Z7616,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3154⟩,⟨⟨Z763,Z5267,Z763,Z763⟩,⟨(R u32 Z1575 32),(R Z6680 u118 118),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2364 48),(R Z7807 u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3437⟩⟩,⟨⟨⟨Z161,Z3756,Z161,Z161⟩,⟨(R Z1144 u118 118),Z5716,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R Z7086 u35 35) u99 99),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,(R u113 Z2726 113)⟩,⟨⟨Z383,Z4803,Z383,Z383⟩,⟨Z1339,(R Z6012 u118 118),Z1339,Z1339⟩,⟨(R (R Z2134 u73 73) u97 97),(R (R Z7459 u35 35) u99 99),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,(R u51 Z3007 51)⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5133,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1485,(R (R Z6368 u35 35) u99 99),Z1485,Z1485⟩,⟨(R u112 Z2285 112),(R (R Z7688 u35 35) u99 99),(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R Z3205 u118 118)⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5314,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1624,(R (R Z6755 u35 35) u99 99),Z1624,Z1624⟩,(R u48 Z2406 48),Z3464⟩⟩,⟨⟨⟨Z262,Z3831,Z262,Z262⟩,⟨(R u119 Z1187 119),Z5758,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨(R Z1971 u118 118),(R (R Z7193 u35 35) u99 99),(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u119 (R Z2834 u115 115) 119)⟩,⟨⟨Z501,Z4904,Z501,Z501⟩,⟨Z1360,Z6102,Z1360,Z1360⟩,⟨Z2172,Z7539,Z2172,Z2172⟩,(R Z3051 u115 115)⟩,⟨⟨Z679,Z5183,Z679,Z679⟩,⟨Z1508,(R (R Z6500 u35 35) u99 99),Z1508,Z1508⟩,⟨Z2326,(R (R Z7733 u35 35) u99 99),Z2326,Z2326⟩,Z3260⟩,⟨⟨Z967,Z5435,Z967,Z967⟩,⟨(R u96 Z1650 96),Z6829,(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u48 Z2456 48),Z3533⟩⟩,⟨⟨⟨Z309,Z3869,Z309,Z309⟩,⟨(R u96 Z1229 96),Z5815,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2025 u99 99),(R (R Z7311 u35 35) u99 99),(R Z2025 u99 99),(R Z2025 u99 99)⟩,(R u113 Z2933 113)⟩,⟨⟨Z544,Z5007,Z544,Z544⟩,⟨Z1406,Z6182,Z1406,Z1406⟩,⟨Z2212,Z7586,Z2212,Z2212⟩,(R (R Z3126 u53 53) u57 57)⟩,⟨⟨Z723,Z5242,Z723,Z723⟩,⟨(R u32 Z1532 32),(R (R (R Z6584 u35 35) u99 99) u118 118),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2342,(R (R Z7775 u35 35) u99 99),Z2342,Z2342⟩,Z3335⟩,⟨⟨(R Z1038 u116 116),Z5469,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1750,Z6907,Z1750,Z1750⟩,(R u112 Z2480 112),Z3617⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3699,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨Z1105,Z5658,Z1105,Z1105⟩,⟨(R Z1870 u116 116),(R (R Z7006 u35 35) u99 99),(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R u51 Z2635 51)⟩,⟨⟨Z357,Z4751,Z357,Z357⟩,⟨(R (R Z1305 u73 73) u81 81),Z5963,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u112 Z2074 112),Z7424,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z2989⟩,⟨⟨Z606,Z5071,Z606,Z606⟩,⟨(R u96 Z1451 96),Z6294,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2254 48),(R (R Z7643 u35 35) u99 99),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3158⟩,⟨⟨Z771,Z5284,Z771,Z771⟩,⟨(R u32 Z1580 32),Z6714,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2378 112),(R Z7822 u116 116),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3446⟩⟩,⟨⟨⟨(R u67 Z175 67),Z3761,(R u67 Z175 67),(R u67 Z175 67)⟩,⟨Z1148,Z5726,Z1148,Z1148⟩,⟨Z1931,Z7118,Z1931,Z1931⟩,Z2754⟩,⟨⟨Z401,Z4810,Z401,Z401⟩,⟨Z1347,Z6032,Z1347,Z1347⟩,⟨Z2145,Z7491,Z2145,Z2145⟩,Z3026⟩,⟨⟨Z648,Z5141,Z648,Z648⟩,⟨Z1489,Z6400,Z1489,Z1489⟩,⟨Z2295,Z7695,Z2295,Z2295⟩,(R Z3210 u118 118)⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5373,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u32 Z1633 32),Z6776,(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u48 Z2410 48),Z3491⟩⟩,⟨⟨⟨Z267,Z3848,Z267,Z267⟩,⟨(R u119 Z1192 119),Z5778,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R Z1975 u118 118),(R (R Z7229 u35 35) u99 99),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u119 (R Z2839 u115 115) 119)⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4916,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨Z1376,Z6140,Z1376,Z1376⟩,⟨Z2181,Z7567,Z2181,Z2181⟩,Z3075⟩,⟨⟨Z695,Z5187,Z695,Z695⟩,⟨Z1512,Z6532,Z1512,Z1512⟩,⟨Z2330,(R (R Z7738 u35 35) u99 99),Z2330,Z2330⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5439,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u96 Z1654 96),(R (R Z6839 u35 35) u99 99),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u48 Z2461 48),Z3555⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3874,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1238 96),Z5849,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2038 48),(R (R Z7353 u35 35) u99 99),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u113 Z2939 113)⟩,⟨⟨Z548,Z5053,Z548,Z548⟩,⟨Z1410,(R Z6212 u116 116),Z1410,Z1410⟩,⟨Z2225,Z7596,Z2225,Z2225⟩,Z3132⟩,⟨⟨Z737,Z5252,Z737,Z737⟩,⟨(R u96 Z1546 96),(R (R Z6600 u35 35) u99 99),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2346,(R (R Z7781 u35 35) u99 99),Z2346,Z2346⟩,Z3382⟩,⟨⟨Z1042,Z5499,Z1042,Z1042⟩,⟨(R (R Z1762 u66 66) u97 97),Z6916,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,(R u112 Z2484 112),Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z3660,(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨Z1070,Z5508,Z1070,Z1070⟩,⟨Z1834,(R (R Z6973 u35 35) u99 99),Z1834,Z1834⟩,(R u113 Z2515 113)⟩,⟨⟨Z334,Z3880,Z334,Z334⟩,⟨(R u96 Z1247 96),Z5863,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2047 48),(R (R Z7369 u35 35) u99 99),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z2962⟩,⟨⟨Z565,Z5059,Z565,Z565⟩,⟨(R u32 Z1420 32),Z6248,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2237 u99 99),(R (R Z7602 u35 35) u99 99),(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z3143⟩,⟨⟨Z743,Z5260,Z743,Z743⟩,⟨(R u96 Z1557 96),Z6644,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2351 48),(R (R (R Z7789 u35 35) u99 99) u118 118),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3395⟩⟩,⟨⟨⟨Z141,Z3708,Z141,Z141⟩,⟨Z1124,Z5704,Z1124,Z1124⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z7019,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,Z2647⟩,⟨⟨Z372,Z4773,Z372,Z372⟩,⟨Z1316,(R (R Z5994 u35 35) u99 99),Z1316,Z1316⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7444 u35 35) u99 99),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z2995⟩,⟨⟨Z616,Z5091,Z616,Z616⟩,⟨Z1463,Z6320,Z1463,Z1463⟩,⟨(R u112 Z2269 112),(R (R (R Z7655 u35 35) u99 99) u118 118),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3176⟩,⟨⟨Z777,Z5303,Z777,Z777⟩,⟨(R u96 Z1602 96),Z6733,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2389 112),(R Z7842 u116 116),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3454⟩⟩,⟨⟨⟨Z186,Z3813,Z186,Z186⟩,⟨Z1175,Z5744,Z1175,Z1175⟩,⟨Z1951,(R (R Z7143 u35 35) u99 99),Z1951,Z1951⟩,(R u119 Z2815 119)⟩,⟨⟨(R u2 Z470 2),Z4853,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨Z1353,Z6052,Z1353,Z1353⟩,⟨Z2162,(R (R Z7531 u35 35) u99 99),Z2162,Z2162⟩,Z3037⟩,⟨⟨(R Z668 u69 69),Z5146,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1501,Z6444,Z1501,Z1501⟩,⟨Z2312,(R (R Z7703 u35 35) u99 99),Z2312,Z2312⟩,(R Z3236 u55 55)⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5417,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1643 96),Z6793,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u112 Z2431 112),Z3517⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3861,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1209 32),Z5787,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z1998 u35 35) u55 55),(R (R Z7257 u35 35) u99 99),(R (R Z1998 u35 35) u55 55),(R (R Z1998 u35 35) u55 55)⟩,(R u119 Z2876 119)⟩,⟨⟨Z519,Z4932,Z519,Z519⟩,⟨Z1395,Z6168,Z1395,Z1395⟩,⟨Z2186,(R Z7573 u118 118),Z2186,Z2186⟩,(R Z3103 u116 116)⟩,⟨⟨Z705,Z5209,Z705,Z705⟩,⟨Z1517,Z6560,Z1517,Z1517⟩,⟨Z2335,(R (R Z7754 u116 116) u118 118),Z2335,Z2335⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z1016,Z5455,Z1016,Z1016⟩,⟨Z1712,(R (R (R Z6851 u35 35) u99 99) u118 118),Z1712,Z1712⟩,(R u112 Z2473 112),Z3564⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z3668,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨(R (R Z1091 u69 69) u81 81),Z5597,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1857,(R (R Z6983 u35 35) u99 99),Z1857,Z1857⟩,(R u113 Z2558 113)⟩,⟨⟨(R u67 Z344 67),Z3885,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5871,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2061 112),Z7410,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z2978⟩,⟨⟨Z588,Z5064,Z588,Z588⟩,⟨(R u32 Z1431 32),(R Z6272 u116 116),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2241 u99 99),Z7611,(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3151⟩,⟨⟨Z749,Z5264,Z749,Z749⟩,⟨(R u96 Z1561 96),(R Z6668 u116 116),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2361 48),(R Z7797 u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3433⟩⟩,⟨⟨⟨Z158,Z3724,Z158,Z158⟩,⟨Z1133,Z5712,Z1133,Z1133⟩,⟨(R Z1918 u97 97),(R (R Z7059 u35 35) u99 99),(R Z1918 u97 97),(R Z1918 u97 97)⟩,(R u119 (R u113 Z2720 113) 119)⟩,⟨⟨Z379,Z4779,Z379,Z379⟩,⟨Z1335,Z6002,Z1335,Z1335⟩,⟨Z2115,(R (R (R Z7455 u35 35) u99 99) u116 116),Z2115,Z2115⟩,Z2999⟩,⟨⟨Z622,Z5122,Z622,Z622⟩,⟨Z1482,Z6348,Z1482,Z1482⟩,⟨(R u112 Z2279 112),(R Z7661 u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3191⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5307,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1606 96),Z6745,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u48 Z2403 48),Z3460⟩⟩,⟨⟨⟨(R u2 Z258 2),Z3828,(R u2 Z258 2),(R u2 Z258 2)⟩,⟨(R u119 Z1184 119),Z5749,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1959,Z7178,Z1959,Z1959⟩,(R u119 Z2827 119)⟩,⟨⟨Z478,Z4900,Z478,Z478⟩,⟨Z1357,(R Z6084 u118 118),Z1357,Z1357⟩,⟨Z2169,(R (R Z7536 u35 35) u99 99),Z2169,Z2169⟩,(R Z3047 u115 115)⟩,⟨⟨Z676,Z5164,Z676,Z676⟩,⟨Z1505,(R Z6472 u116 116),Z1505,Z1505⟩,⟨Z2317,(R (R Z7718 u116 116) u118 118),Z2317,Z2317⟩,(R u119 Z3254 119)⟩,⟨⟨Z936,Z5432,Z936,Z936⟩,⟨(R u96 Z1647 96),Z6808,(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u112 Z2435 112),Z3524⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3865,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1218 32),Z5812,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u119 Z2013 119),(R (R Z7263 u35 35) u99 99),(R u119 Z2013 119),(R u119 Z2013 119)⟩,(R u113 Z2927 113)⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4971,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1401,Z6176,Z1401,Z1401⟩,⟨Z2192,(R (R Z7579 u35 35) u99 99),Z2192,Z2192⟩,Z3109⟩,⟨⟨Z719,Z5224,Z719,Z719⟩,⟨(R u32 Z1522 32),(R (R Z6576 u35 35) u99 99),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2339,(R (R (R Z7770 u35 35) u99 99) u116 116),Z2339,Z2339⟩,Z3328⟩,⟨⟨Z1029,Z5464,Z1029,Z1029⟩,⟨(R u2 Z1730 2),(R Z6872 u116 116),(R u2 Z1730 2),(R u2 Z1730 2)⟩,(R u112 Z2477 112),Z3614⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z3680,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨Z1101,Z5624,Z1101,Z1101⟩,⟨(R (R Z1867 u99 99) u116 116),(R (R Z7002 u35 35) u99 99),(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,(R u51 (R u49 Z2590 49) 51)⟩,⟨⟨Z353,Z4739,Z353,Z353⟩,⟨(R (R Z1301 u73 73) u81 81),(R Z5930 u116 116),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u112 Z2070 112),Z7415,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z2985⟩,⟨⟨Z594,Z5068,Z594,Z594⟩,⟨(R u96 Z1445 96),Z6284,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2248 48),Z7617,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3155⟩,⟨⟨Z764,Z5272,Z764,Z764⟩,⟨(R u32 Z1576 32),(R Z6684 u118 118),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2375 112),(R (R Z7818 u116 116) u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3439⟩⟩,⟨⟨⟨(R u67 Z172 67),Z3758,(R u67 Z172 67),(R u67 Z172 67)⟩,⟨(R Z1145 u118 118),Z5720,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z7098 u35 35) u99 99),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,Z2748⟩,⟨⟨Z391,Z4807,Z391,Z391⟩,⟨Z1341,Z6020,Z1341,Z1341⟩,⟨(R (R Z2135 u73 73) u97 97),(R (R Z7460 u35 35) u99 99),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,(R u51 Z3008 51)⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5137,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1486,Z6370,Z1486,Z1486⟩,⟨(R u112 Z2286 112),(R Z7691 u116 116),(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R Z3206 u118 118)⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5316,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1628 32),Z6769,(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u48 Z2407 48),Z3465⟩⟩,⟨⟨⟨Z263,Z3832,Z263,Z263⟩,⟨Z1188,Z5759,Z1188,Z1188⟩,⟨Z1972,(R (R Z7206 u35 35) u99 99),Z1972,Z1972⟩,(R u119 (R Z2835 u115 115) 119)⟩,⟨⟨Z504,Z4909,Z504,Z504⟩,⟨Z1371,Z6108,Z1371,Z1371⟩,⟨Z2177,Z7545,Z2177,Z2177⟩,Z3052⟩,⟨⟨Z680,Z5184,Z680,Z680⟩,⟨Z1509,(R Z6512 u116 116),Z1509,Z1509⟩,⟨Z2327,(R (R Z7734 u35 35) u99 99),Z2327,Z2327⟩,Z3264⟩,⟨⟨(R u67 Z968 67),Z5436,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨(R u96 Z1651 96),(R (R Z6830 u35 35) u99 99),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u48 Z2457 48),Z3536⟩⟩,⟨⟨⟨Z310,Z3870,Z310,Z310⟩,⟨(R u96 Z1232 96),Z5816,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2030,(R (R Z7323 u35 35) u99 99),Z2030,Z2030⟩,(R u113 Z2934 113)⟩,⟨⟨Z545,Z5020,Z545,Z545⟩,⟨Z1407,Z6184,Z1407,Z1407⟩,⟨(R Z2214 u35 35),Z7587,(R Z2214 u35 35),(R Z2214 u35 35)⟩,(R (R Z3127 u53 53) u57 57)⟩,⟨⟨Z724,Z5245,Z724,Z724⟩,⟨(R u32 Z1533 32),(R (R Z6592 u35 35) u99 99),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2343,(R (R (R Z7776 u35 35) u99 99) u116 116),Z2343,Z2343⟩,Z3337⟩,⟨⟨(R Z1039 u116 116),Z5470,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1755,(R (R Z6908 u35 35) u99 99),Z1755,Z1755⟩,(R u112 Z2481 112),Z3618⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3701,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨Z1114,Z5671,Z1114,Z1114⟩,⟨Z1871,(R (R Z7007 u35 35) u99 99),Z1871,Z1871⟩,(R u51 Z2636 51)⟩,⟨⟨Z359,Z4754,Z359,Z359⟩,⟨(R (R Z1306 u73 73) u81 81),Z5964,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u112 Z2076 112),(R (R Z7425 u35 35) u99 99),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z2990⟩,⟨⟨Z607,Z5072,Z607,Z607⟩,⟨(R u96 Z1452 96),Z6304,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2255 48),(R Z7646 u116 116),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3163⟩,⟨⟨Z772,Z5287,Z772,Z772⟩,⟨(R u32 Z1582 32),Z6718,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2385 112),(R (R Z7835 u116 116) u118 118),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3447⟩⟩,⟨⟨⟨(R u67 Z176 67),Z3762,(R u67 Z176 67),(R u67 Z176 67)⟩,⟨Z1149,Z5727,Z1149,Z1149⟩,⟨Z1934,(R (R Z7119 u35 35) u99 99),Z1934,Z1934⟩,(R (R Z2755 u50 50) u53 53)⟩,⟨⟨Z403,Z4818,Z403,Z403⟩,⟨Z1348,Z6035,Z1348,Z1348⟩,⟨Z2146,(R (R Z7492 u35 35) u99 99),Z2146,Z2146⟩,Z3028⟩,⟨⟨Z654,Z5142,Z654,Z654⟩,⟨Z1497,(R (R Z6414 u35 35) u99 99),Z1497,Z1497⟩,⟨Z2305,Z7696,Z2305,Z2305⟩,Z3211⟩,⟨⟨Z920,Z5381,Z920,Z920⟩,⟨(R u32 Z1636 32),Z6783,(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u48 Z2411 48),Z3500⟩⟩,⟨⟨⟨Z287,Z3854,Z287,Z287⟩,⟨(R u119 Z1193 119),Z5783,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R Z1976 u118 118),Z7238,(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z2840⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4923,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨Z1380,(R Z6148 u116 116),Z1380,Z1380⟩,⟨Z2182,Z7568,Z2182,Z2182⟩,Z3077⟩,⟨⟨Z697,Z5189,Z697,Z697⟩,⟨Z1513,(R (R Z6534 u35 35) u99 99),Z1513,Z1513⟩,⟨Z2331,(R (R Z7739 u35 35) u99 99),Z2331,Z2331⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z989,Z5440,Z989,Z989⟩,⟨(R u96 Z1655 96),(R Z6842 u116 116),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u48 Z2462 48),Z3557⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3875,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1241 96),Z5851,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2039 48),(R (R (R Z7364 u35 35) u99 99) u116 116),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z2942⟩,⟨⟨(R u67 Z555 67),Z5055,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨Z1411,Z6230,Z1411,Z1411⟩,⟨Z2227,(R (R Z7597 u35 35) u99 99),Z2227,Z2227⟩,Z3133⟩,⟨⟨Z738,Z5253,Z738,Z738⟩,⟨(R u96 Z1547 96),(R Z6612 u118 118),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2347,(R (R (R (R Z7782 u35 35) u99 99) u116 116) u118 118),Z2347,Z2347⟩,Z3384⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5501,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R (R Z1763 u66 66) u97 97),Z6919,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,(R u112 Z2485 112),Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z3661,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨Z1077,Z5537,Z1077,Z1077⟩,⟨(R Z1840 u35 35),(R Z6976 u116 116),(R Z1840 u35 35),(R Z1840 u35 35)⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,⟨⟨Z335,Z3881,Z335,Z335⟩,⟨Z1254,Z5865,Z1254,Z1254⟩,⟨(R u48 Z2048 48),(R (R Z7402 u35 35) u99 99),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z2965⟩,⟨⟨Z567,Z5060,Z567,Z567⟩,⟨(R u32 Z1425 32),Z6250,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2238,(R (R Z7603 u35 35) u99 99),Z2238,Z2238⟩,Z3144⟩,⟨⟨Z746,Z5261,Z746,Z746⟩,⟨(R u96 Z1558 96),(R (R Z6656 u116 116) u118 118),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2352 48),(R (R Z7794 u35 35) u99 99),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3397⟩⟩,⟨⟨⟨(R u2 Z152 2),Z3710,(R u2 Z152 2),(R u2 Z152 2)⟩,⟨Z1126,Z5706,Z1126,Z1126⟩,⟨Z1899,(R Z7024 u116 116),Z1899,Z1899⟩,Z2648⟩,⟨⟨Z375,Z4774,Z375,Z375⟩,⟨Z1317,(R (R Z5995 u35 35) u99 99),Z1317,Z1317⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7452,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z2996⟩,⟨⟨Z617,Z5104,Z617,Z617⟩,⟨Z1466,(R Z6328 u116 116),Z1466,Z1466⟩,⟨(R u112 Z2273 112),(R (R Z7657 u35 35) u99 99),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3181⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5304,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1603 96),Z6737,(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2390 112),Z3455⟩⟩,⟨⟨⟨Z187,Z3814,Z187,Z187⟩,⟨Z1177,Z5745,Z1177,Z1177⟩,⟨Z1954,(R (R Z7144 u35 35) u99 99),Z1954,Z1954⟩,(R u119 Z2821 119)⟩,⟨⟨Z471,Z4854,Z471,Z471⟩,⟨Z1354,Z6063,Z1354,Z1354⟩,⟨Z2164,(R (R Z7532 u35 35) u99 99),Z2164,Z2164⟩,Z3041⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5147,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1502,Z6452,Z1502,Z1502⟩,⟨Z2313,(R (R Z7704 u35 35) u99 99),Z2313,Z2313⟩,(R u119 Z3248 119)⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5418,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u96 Z1644 96),(R (R Z6797 u35 35) u99 99),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u112 Z2432 112),Z3519⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3862,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1210 32),Z5788,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z1999 u35 35),(R (R Z7258 u35 35) u99 99),(R Z1999 u35 35),(R Z1999 u35 35)⟩,(R (R Z2892 u116 116) u118 118)⟩,⟨⟨Z522,Z4951,Z522,Z522⟩,⟨Z1397,Z6170,Z1397,Z1397⟩,⟨Z2187,Z7576,Z2187,Z2187⟩,(R Z3104 u116 116)⟩,⟨⟨Z706,Z5211,Z706,Z706⟩,⟨Z1518,Z6564,Z1518,Z1518⟩,⟨Z2336,(R Z7756 u116 116),Z2336,Z2336⟩,Z3318⟩,⟨⟨Z1017,Z5459,Z1017,Z1017⟩,⟨Z1723,(R (R Z6853 u35 35) u99 99),Z1723,Z1723⟩,(R u112 Z2474 112),Z3566⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z3670,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨(R (R Z1093 u69 69) u81 81),Z5603,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1859,(R (R Z6992 u35 35) u99 99),Z1859,Z1859⟩,(R (R Z2574 u116 116) u118 118)⟩,⟨⟨(R u67 Z345 67),Z3886,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨Z1281,Z5872,Z1281,Z1281⟩,⟨(R u112 Z2064 112),Z7411,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z2979⟩,⟨⟨Z590,Z5065,Z590,Z590⟩,⟨(R u32 Z1432 32),(R Z6274 u118 118),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2242,(R Z7612 u116 116),Z2242,Z2242⟩,Z3152⟩,⟨⟨Z761,Z5265,Z761,Z761⟩,⟨(R u32 Z1573 32),(R Z6670 u116 116),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2362 48),(R (R Z7803 u116 116) u118 118),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3434⟩⟩,⟨⟨⟨Z159,Z3733,Z159,Z159⟩,⟨Z1138,Z5713,Z1138,Z1138⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z7062 u116 116),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,(R u113 Z2724 113)⟩,⟨⟨Z380,Z4800,Z380,Z380⟩,⟨Z1336,(R Z6006 u116 116),Z1336,Z1336⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R (R Z7456 u35 35) u99 99) u118 118),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z3005⟩,⟨⟨Z628,Z5127,Z628,Z628⟩,⟨Z1483,(R (R Z6365 u35 35) u99 99),Z1483,Z1483⟩,⟨(R u112 Z2280 112),(R Z7667 u116 116),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3194⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5309,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1607 96),Z6751,(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u48 Z2404 48),Z3462⟩⟩,⟨⟨⟨(R u2 Z260 2),Z3829,(R u2 Z260 2),(R u2 Z260 2)⟩,⟨Z1185,Z5750,Z1185,Z1185⟩,⟨Z1963,(R (R Z7179 u35 35) u99 99),Z1963,Z1963⟩,(R u119 Z2828 119)⟩,⟨⟨Z497,Z4902,Z497,Z497⟩,⟨Z1358,Z6092,Z1358,Z1358⟩,⟨Z2170,(R (R Z7537 u35 35) u99 99),Z2170,Z2170⟩,(R Z3049 u115 115)⟩,⟨⟨Z677,Z5173,Z677,Z677⟩,⟨Z1506,Z6492,Z1506,Z1506⟩,⟨Z2318,(R Z7721 u116 116),Z2318,Z2318⟩,(R u119 Z3255 119)⟩,⟨⟨(R u51 Z954 51),Z5433,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R u96 Z1648 96),(R (R Z6809 u35 35) u99 99),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u112 Z2436 112),Z3525⟩⟩,⟨⟨⟨Z300,Z3866,Z300,Z300⟩,⟨(R u32 Z1219 32),Z5813,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u119 Z2017 119),(R (R Z7264 u35 35) u99 99),(R u119 Z2017 119),(R u119 Z2017 119)⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5001,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1402,Z6178,Z1402,Z1402⟩,⟨Z2205,(R Z7582 u116 116),Z2205,Z2205⟩,Z3115⟩,⟨⟨Z720,Z5230,Z720,Z720⟩,⟨(R u32 Z1523 32),(R (R (R Z6578 u35 35) u99 99) u116 116),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2340,(R (R Z7773 u35 35) u99 99),Z2340,Z2340⟩,Z3331⟩,⟨⟨Z1036,Z5467,Z1036,Z1036⟩,⟨(R (R Z1733 u33 33) u50 50),Z6902,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R u112 Z2478 112),Z3615⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3684,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨Z1102,Z5649,Z1102,Z1102⟩,⟨(R (R Z1868 u99 99) u116 116),(R (R (R Z7003 u35 35) u99 99) u116 116),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,(R u51 Z2633 51)⟩,⟨⟨Z354,Z4743,Z354,Z354⟩,⟨(R Z1302 u81 81),Z5956,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u112 Z2071 112),Z7416,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z2987⟩,⟨⟨Z595,Z5069,Z595,Z595⟩,⟨(R u96 Z1446 96),Z6288,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2249 48),Z7633,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3156⟩,⟨⟨Z765,Z5280,Z765,Z765⟩,⟨(R u32 Z1578 32),(R Z6686 u118 118),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2376 112),(R Z7820 u116 116),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3443⟩⟩,⟨⟨⟨(R u67 Z173 67),Z3759,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨(R Z1146 u118 118),Z5723,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1924,Z7099,Z1924,Z1924⟩,Z2749⟩,⟨⟨Z392,Z4808,Z392,Z392⟩,⟨Z1342,Z6022,Z1342,Z1342⟩,⟨Z2136,(R Z7468 u116 116),Z2136,Z2136⟩,Z3009⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5138,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1487,(R Z6380 u116 116),Z1487,Z1487⟩,⟨(R u112 Z2287 112),(R Z7692 u118 118),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3207⟩,⟨⟨Z883,Z5362,Z883,Z883⟩,⟨(R u32 Z1629 32),(R (R Z6770 u35 35) u99 99),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u48 Z2408 48),Z3467⟩⟩,⟨⟨⟨(R u2 Z265 2),Z3842,(R u2 Z265 2),(R u2 Z265 2)⟩,⟨(R u119 Z1189 119),Z5760,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨(R Z1973 u118 118),Z7217,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u119 (R Z2836 u115 115) 119)⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4910,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨Z1374,(R (R Z6134 u35 35) u99 99),Z1374,Z1374⟩,⟨Z2178,Z7551,Z2178,Z2178⟩,Z3054⟩,⟨⟨Z692,Z5185,Z692,Z692⟩,⟨Z1510,(R Z6516 u118 118),Z1510,Z1510⟩,⟨Z2328,(R (R (R Z7735 u35 35) u99 99) u116 116),Z2328,Z2328⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u67 Z970 67),Z5437,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨(R u96 Z1652 96),Z6832,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u48 Z2458 48),Z3542⟩⟩,⟨⟨⟨Z320,Z3871,Z320,Z320⟩,⟨(R u96 Z1235 96),Z5834,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2032 48),(R (R Z7334 u35 35) u99 99),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u113 Z2936 113)⟩,⟨⟨(R u67 Z546 67),Z5028,(R u67 Z546 67),(R u67 Z546 67)⟩,⟨Z1408,(R (R Z6198 u35 35) u99 99),Z1408,Z1408⟩,⟨Z2218,(R (R Z7588 u35 35) u99 99),Z2218,Z2218⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨Z735,Z5247,Z735,Z735⟩,⟨(R u32 Z1534 32),(R (R Z6594 u35 35) u99 99),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2344,(R (R (R Z7777 u35 35) u99 99) u118 118),Z2344,Z2344⟩,Z3339⟩,⟨⟨(R Z1040 u116 116),Z5480,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R (R Z1760 u66 66) u97 97),Z6909,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,(R u112 Z2482 112),Z3619⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3703,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1116,Z5679,Z1116,Z1116⟩,⟨Z1873,(R (R Z7008 u35 35) u99 99),Z1873,Z1873⟩,(R u51 Z2637 51)⟩,⟨⟨Z360,Z4757,Z360,Z360⟩,⟨Z1307,Z5970,Z1307,Z1307⟩,⟨Z2083,Z7434,Z2083,Z2083⟩,Z2991⟩,⟨⟨Z612,Z5083,Z612,Z612⟩,⟨(R u96 Z1456 96),Z6308,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2259 48),Z7651,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3165⟩,⟨⟨Z773,Z5293,Z773,Z773⟩,⟨(R u96 Z1599 96),Z6721,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2386 112),(R (R Z7836 u116 116) u118 118),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3449⟩⟩,⟨⟨⟨(R u67 Z177 67),Z3763,(R u67 Z177 67),(R u67 Z177 67)⟩,⟨Z1151,Z5733,Z1151,Z1151⟩,⟨Z1943,(R Z7122 u116 116),Z1943,Z1943⟩,(R (R Z2756 u50 50) u53 53)⟩,⟨⟨Z404,Z4821,Z404,Z404⟩,⟨Z1349,Z6036,Z1349,Z1349⟩,⟨Z2156,(R (R Z7503 u35 35) u99 99),Z2156,Z2156⟩,Z3031⟩,⟨⟨Z660,Z5143,Z660,Z660⟩,⟨Z1498,(R (R Z6416 u35 35) u99 99),Z1498,Z1498⟩,⟨Z2307,(R (R Z7698 u35 35) u99 99),Z2307,Z2307⟩,(R Z3233 u55 55)⟩,⟨⟨Z922,Z5389,Z922,Z922⟩,⟨(R u32 Z1638 32),(R (R Z6784 u35 35) u99 99),(R u32 Z1638 32),(R u32 Z1638 32)⟩,(R u112 Z2428 112),Z3510⟩⟩,⟨⟨⟨Z288,Z3858,Z288,Z288⟩,⟨Z1195,Z5784,Z1195,Z1195⟩,⟨Z1977,(R (R Z7239 u35 35) u99 99),Z1977,Z1977⟩,(R Z2864 u55 55)⟩,⟨⟨(R Z511 u66 66),Z4926,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1388,(R Z6152 u118 118),Z1388,Z1388⟩,⟨Z2183,(R (R Z7569 u35 35) u99 99),Z2183,Z2183⟩,Z3078⟩,⟨⟨Z702,Z5197,Z702,Z702⟩,⟨Z1514,(R (R Z6536 u35 35) u99 99),Z1514,Z1514⟩,⟨Z2332,(R (R Z7740 u35 35) u99 99),Z2332,Z2332⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z992,Z5442,Z992,Z992⟩,⟨(R u96 Z1656 96),(R (R Z6848 u35 35) u99 99),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u48 Z2466 48),Z3559⟩⟩,⟨⟨⟨(R u67 Z331 67),Z3876,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨(R u96 Z1242 96),Z5857,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2041 48),(R (R (R Z7365 u35 35) u99 99) u118 118),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z2946⟩,⟨⟨(R u67 Z556 67),Z5056,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨Z1412,Z6236,Z1412,Z1412⟩,⟨Z2228,(R (R Z7598 u35 35) u99 99),Z2228,Z2228⟩,Z3134⟩,⟨⟨Z739,Z5257,Z739,Z739⟩,⟨(R u96 Z1548 96),Z6620,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2348,(R (R (R Z7784 u35 35) u99 99) u116 116),Z2348,Z2348⟩,Z3388⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5503,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1818,(R (R Z6950 u35 35) u99 99),Z1818,Z1818⟩,(R u112 Z2487 112),Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z3665,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨(R (R Z1089 u69 69) u81 81),Z5561,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R Z1843 u35 35),Z6979,(R Z1843 u35 35),(R Z1843 u35 35)⟩,(R u113 Z2556 113)⟩,⟨⟨Z336,Z3882,Z336,Z336⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5869,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2050 48),Z7403,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R (R Z2970 u50 50) u57 57)⟩,⟨⟨Z581,Z5061,Z581,Z581⟩,⟨(R u32 Z1426 32),(R (R Z6258 u35 35) u99 99),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2239 u99 99),(R (R Z7604 u35 35) u99 99),(R Z2239 u99 99),(R Z2239 u99 99)⟩,Z3147⟩,⟨⟨Z747,Z5262,Z747,Z747⟩,⟨(R u96 Z1559 96),(R Z6664 u116 116),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2359 48),(R (R Z7795 u35 35) u99 99),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3399⟩⟩,⟨⟨⟨(R u2 Z154 2),Z3716,(R u2 Z154 2),(R u2 Z154 2)⟩,⟨Z1127,Z5707,Z1127,Z1127⟩,⟨Z1905,(R Z7026 u116 116),Z1905,Z1905⟩,(R u119 (R u113 Z2718 113) 119)⟩,⟨⟨Z377,Z4775,Z377,Z377⟩,⟨Z1327,(R (R Z5996 u35 35) u99 99),Z1327,Z1327⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7453 u35 35) u99 99),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z2997⟩,⟨⟨Z618,Z5107,Z618,Z618⟩,⟨Z1476,(R Z6332 u118 118),Z1476,Z1476⟩,⟨(R u112 Z2274 112),(R (R Z7658 u35 35) u99 99),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3182⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5305,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1604 96),(R (R Z6739 u35 35) u99 99),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2401,Z3456⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3823,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u119 Z1178 119),Z5746,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨Z1955,(R Z7146 u116 116),Z1955,Z1955⟩,(R u119 Z2822 119)⟩,⟨⟨Z472,Z4875,Z472,Z472⟩,⟨Z1355,(R (R Z6066 u35 35) u99 99),Z1355,Z1355⟩,⟨Z2166,(R (R (R Z7533 u35 35) u99 99) u116 116),Z2166,Z2166⟩,Z3044⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5156,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1503,(R (R Z6458 u35 35) u99 99),Z1503,Z1503⟩,⟨Z2314,(R Z7706 u116 116),Z2314,Z2314⟩,Z3250⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5423,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u96 Z1645 96),Z6806,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u112 Z2433 112),Z3521⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3863,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1215 32),Z5801,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u119 Z2006 119),(R (R (R Z7259 u35 35) u99 99) u116 116),(R u119 Z2006 119),(R u119 Z2006 119)⟩,(R u113 Z2921 113)⟩,⟨⟨Z531,Z4953,Z531,Z531⟩,⟨Z1398,Z6174,Z1398,Z1398⟩,⟨Z2188,Z7577,Z2188,Z2188⟩,Z3105⟩,⟨⟨Z714,Z5214,Z714,Z714⟩,⟨Z1519,(R (R Z6570 u35 35) u99 99),Z1519,Z1519⟩,⟨Z2337,(R Z7758 u116 116),Z2337,Z2337⟩,Z3324⟩,⟨⟨Z1018,Z5460,Z1018,Z1018⟩,⟨(R u2 Z1725 2),(R (R Z6854 u35 35) u99 99),(R u2 Z1725 2),(R u2 Z1725 2)⟩,(R u112 Z2475 112),Z3589⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z3672,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨(R (R Z1094 u69 69) u81 81),Z5606,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R (R Z1865 u99 99) u116 116),(R Z6995 u116 116),(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,(R u51 (R u49 Z2577 49) 51)⟩,⟨⟨Z346,Z4734,Z346,Z346⟩,⟨Z1287,Z5883,Z1287,Z1287⟩,⟨(R u112 Z2065 112),Z7412,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z2982⟩,⟨⟨Z591,Z5066,Z591,Z591⟩,⟨(R u96 Z1440 96),(R Z6276 u118 118),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2243 48),(R Z7613 u118 118),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3153⟩,⟨⟨Z762,Z5266,Z762,Z762⟩,⟨(R u32 Z1574 32),(R Z6672 u116 116),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2363 48),(R Z7805 u116 116),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3436⟩⟩,⟨⟨⟨Z160,Z3735,Z160,Z160⟩,⟨(R Z1143 u118 118),Z5715,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R Z7073 u35 35) u99 99),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,(R u113 Z2725 113)⟩,⟨⟨Z382,Z4802,Z382,Z382⟩,⟨Z1338,(R Z6008 u116 116),Z1338,Z1338⟩,⟨(R (R Z2133 u73 73) u97 97),(R (R Z7458 u35 35) u99 99),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,Z3006⟩,⟨⟨Z634,Z5132,Z634,Z634⟩,⟨Z1484,(R (R Z6366 u35 35) u99 99),Z1484,Z1484⟩,⟨(R u112 Z2281 112),(R Z7677 u116 116),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3203⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5312,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1608 96),Z6754,(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u48 Z2405 48),Z3463⟩⟩,⟨⟨⟨Z261,Z3830,Z261,Z261⟩,⟨Z1186,Z5757,Z1186,Z1186⟩,⟨Z1968,Z7192,Z1968,Z1968⟩,(R u119 Z2833 119)⟩,⟨⟨Z498,Z4903,Z498,Z498⟩,⟨Z1359,Z6100,Z1359,Z1359⟩,⟨Z2171,(R (R Z7538 u35 35) u99 99),Z2171,Z2171⟩,(R Z3050 u115 115)⟩,⟨⟨Z678,Z5178,Z678,Z678⟩,⟨Z1507,(R (R Z6498 u35 35) u99 99),Z1507,Z1507⟩,⟨Z2319,(R Z7722 u116 116),Z2319,Z2319⟩,Z3256⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5434,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u96 Z1649 96),(R (R Z6820 u35 35) u99 99),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u112 Z2437 112),Z3528⟩⟩,⟨⟨⟨Z308,Z3868,Z308,Z308⟩,⟨(R u32 Z1221 32),Z5814,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u119 Z2019 119),(R Z7282 u116 116),(R u119 Z2019 119),(R u119 Z2019 119)⟩,(R u113 Z2930 113)⟩,⟨⟨(R u67 Z543 67),Z5002,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨Z1404,Z6180,Z1404,Z1404⟩,⟨(R Z2211 u35 35),(R Z7583 u118 118),(R Z2211 u35 35),(R Z2211 u35 35)⟩,Z3121⟩,⟨⟨Z721,Z5236,Z721,Z721⟩,⟨(R u32 Z1531 32),(R (R (R Z6580 u35 35) u99 99) u116 116),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2341,(R (R Z7774 u35 35) u99 99),Z2341,Z2341⟩,Z3333⟩,⟨⟨(R Z1037 u116 116),Z5468,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1749,Z6904,Z1749,Z1749⟩,(R u112 Z2479 112),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3697,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨Z1104,Z5657,Z1104,Z1104⟩,⟨(R (R Z1869 u99 99) u116 116),(R (R (R Z7004 u35 35) u99 99) u118 118),(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,(R u51 Z2634 51)⟩,⟨⟨Z356,Z4745,Z356,Z356⟩,⟨(R (R Z1304 u73 73) u81 81),Z5962,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u112 Z2073 112),Z7422,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z2988⟩,⟨⟨Z605,Z5070,Z605,Z605⟩,⟨(R u96 Z1450 96),Z6290,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2253 48),(R (R Z7634 u35 35) u99 99),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3157⟩,⟨⟨Z766,Z5283,Z766,Z766⟩,⟨(R u32 Z1579 32),Z6704,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2377 112),(R Z7821 u116 116),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3445⟩⟩,⟨⟨⟨(R u67 Z174 67),Z3760,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨(R Z1147 u118 118),Z5724,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1930,(R Z7112 u116 116),Z1930,Z1930⟩,Z2750⟩,⟨⟨Z395,Z4809,Z395,Z395⟩,⟨Z1343,Z6024,Z1343,Z1343⟩,⟨Z2144,(R Z7478 u116 116),Z2144,Z2144⟩,Z3018⟩,⟨⟨Z647,Z5140,Z647,Z647⟩,⟨Z1488,Z6398,Z1488,Z1488⟩,⟨Z2292,Z7694,Z2292,Z2292⟩,(R Z3208 u118 118)⟩,⟨⟨(R u2 Z900 2),Z5368,(R u2 Z900 2),(R u2 Z900 2)⟩,⟨(R u32 Z1631 32),Z6772,(R u32 Z1631 32),(R u32 Z1631 32)⟩,(R u48 Z2409 48),Z3488⟩⟩,⟨⟨⟨(R u2 Z266 2),Z3845,(R u2 Z266 2),(R u2 Z266 2)⟩,⟨(R u119 Z1190 119),Z5772,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R Z1974 u118 118),(R (R Z7218 u35 35) u99 99),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u119 (R Z2838 u115 115) 119)⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4915,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨Z1375,(R (R Z6136 u35 35) u99 99),Z1375,Z1375⟩,⟨Z2180,(R (R Z7552 u116 116) u118 118),Z2180,Z2180⟩,Z3073⟩,⟨⟨Z694,Z5186,Z694,Z694⟩,⟨Z1511,Z6528,Z1511,Z1511⟩,⟨Z2329,(R (R (R Z7736 u35 35) u99 99) u118 118),Z2329,Z2329⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u67 Z979 67),Z5438,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R u96 Z1653 96),Z6836,(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u48 Z2459 48),Z3553⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3872,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1236 96),Z5847,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2035 48),Z7343,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u67 Z547 67),Z5051,(R u67 Z547 67),(R u67 Z547 67)⟩,⟨Z1409,Z6202,Z1409,Z1409⟩,⟨Z2219,(R Z7592 u118 118),Z2219,Z2219⟩,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨Z736,Z5249,Z736,Z736⟩,⟨(R u32 Z1535 32),(R (R Z6596 u35 35) u99 99),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2345,(R (R Z7780 u35 35) u99 99),Z2345,Z2345⟩,Z3341⟩,⟨⟨(R Z1041 u116 116),Z5483,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R (R Z1761 u66 66) u97 97),Z6910,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,(R u112 Z2483 112),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3704,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨Z1121,Z5692,Z1121,Z1121⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z7010 u116 116),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,Z2645⟩,⟨⟨Z365,Z4763,Z365,Z365⟩,⟨Z1314,Z5974,Z1314,Z1314⟩,⟨Z2084,(R (R Z7435 u35 35) u99 99),Z2084,Z2084⟩,Z2993⟩,⟨⟨Z613,Z5087,Z613,Z613⟩,⟨(R u96 Z1457 96),(R (R Z6314 u35 35) u99 99),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2260 48),(R (R Z7652 u35 35) u99 99),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3166⟩,⟨⟨Z774,Z5298,Z774,Z774⟩,⟨(R u96 Z1600 96),(R (R Z6722 u35 35) u99 99),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2387 112),(R Z7840 u116 116),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3451⟩⟩,⟨⟨⟨Z184,Z3764,Z184,Z184⟩,⟨Z1160,Z5738,Z1160,Z1160⟩,⟨Z1946,(R (R Z7128 u35 35) u99 99),Z1946,Z1946⟩,(R (R Z2757 u50 50) u53 53)⟩,⟨⟨Z405,Z4843,Z405,Z405⟩,⟨Z1350,Z6040,Z1350,Z1350⟩,⟨Z2158,(R (R Z7513 u35 35) u99 99),Z2158,Z2158⟩,Z3032⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5144,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1499,(R Z6428 u116 116),Z1499,Z1499⟩,⟨Z2309,(R (R (R Z7699 u35 35) u99 99) u116 116),Z2309,Z2309⟩,Z3234⟩,⟨⟨Z924,Z5414,Z924,Z924⟩,⟨(R u32 Z1640 32),Z6786,(R u32 Z1640 32),(R u32 Z1640 32)⟩,(R u112 Z2429 112),Z3512⟩⟩,⟨⟨⟨Z289,Z3859,Z289,Z289⟩,⟨Z1201,Z5785,Z1201,Z1201⟩,⟨Z1981,(R Z7242 u116 116),Z1981,Z1981⟩,(R Z2865 u55 55)⟩,⟨⟨Z512,Z4927,Z512,Z512⟩,⟨Z1389,Z6160,Z1389,Z1389⟩,⟨Z2184,Z7571,Z2184,Z2184⟩,Z3081⟩,⟨⟨Z703,Z5203,Z703,Z703⟩,⟨Z1515,(R Z6548 u116 116),Z1515,Z1515⟩,⟨Z2333,(R Z7742 u116 116),Z2333,Z2333⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z1005,Z5453,Z1005,Z1005⟩,⟨(R u96 Z1657 96),(R (R Z6849 u35 35) u99 99),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u48 Z2471 48),Z3560⟩⟩,⟨⟨⟨(R u67 Z332 67),Z3878,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨(R u96 Z1244 96),Z5859,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2044 48),(R (R Z7367 u35 35) u99 99),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z2958⟩,⟨⟨Z557,Z5057,Z557,Z557⟩,⟨(R u32 Z1414 32),Z6240,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2231,(R (R (R Z7599 u35 35) u99 99) u116 116),Z2231,Z2231⟩,Z3139⟩,⟨⟨Z740,Z5258,Z740,Z740⟩,⟨(R u96 Z1549 96),Z6624,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2349 48),(R (R (R Z7785 u35 35) u99 99) u116 116),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3393⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5505,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1830,Z6961,Z1830,Z1830⟩,(R u113 Z2507 113),Z3656⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32493 ok32493)
