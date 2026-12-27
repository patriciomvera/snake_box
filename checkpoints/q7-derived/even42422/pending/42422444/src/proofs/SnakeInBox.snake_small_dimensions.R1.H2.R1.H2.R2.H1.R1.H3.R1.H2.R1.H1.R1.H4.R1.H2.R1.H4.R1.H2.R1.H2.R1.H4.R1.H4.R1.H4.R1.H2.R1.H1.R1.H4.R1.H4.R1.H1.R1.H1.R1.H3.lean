import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s31118 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3277139) (lf 7453367402570055188518) (lf 1138821)) (node (lf 99517413499013) (lf 7600833264370896437278) (lf 99517413499013) (lf 99517413499013)) (node (lf 99135754527527676485877828) (lf 88519813021704) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15705342146) (lf 8707610875103090622472) (lf 15705342146) (lf 15705342146))) (node (node (lf 1207006484530167821) (lf 3506559) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 1062952877763625100) (lf 8855274917277769089064) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8707854109071898132620) (lf 945844441963970574) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826438094895) (lf 666610812995141646) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 14161240211) (lf 8043699229632225706000) (lf 14161240211) (lf 14161240211)) (node (lf 1499303) (lf 8043618181331607306286) (lf 1499303) (lf 1499303)) (node (lf 12544200349672429731860) (lf 141297579933722) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 8523849851) (lf 891794094777778196) (lf 8523849851) (lf 8523849851))) (node (node (lf 120409073868939) (lf 9297870667660967264284) (lf 120409073868939) (lf 120409073868939)) (node (lf 516153) (lf 8855365006862502707272) (lf 516153) (lf 516153)) (node (lf 8389369947) (lf 1157536168196784198) (lf 8389369947) (lf 8389369947)) (node (lf 3293467) (lf 115456908869654) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13221798021) (lf 3375457) (lf 1044926381203193894) (lf 13221798021)) (node (lf 22542605918217) (lf 8043600158137004769310) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443753096) (lf 1044923633363648520) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1621361844068098088) (lf 8781596009781667708936) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 6346382602072256233604) (lf 1144026468625399884) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1071961176731410598) (lf 8855419032465845207080) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 114912858300559) (lf 1157554856539291668) (lf 114912858300559) (lf 114912858300559)) (node (lf 1144045712696787118) (lf 7748371179367729233934) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 117108525703317) (lf 7379400274593406222360) (lf 117108525703317) (lf 117108525703317)) (node (lf 1531963) (lf 8855392014166615818286) (lf 1531963) (lf 1531963)) (node (lf 52232641470487) (lf 90170759004196) (lf 52232641470487) (lf 52232641470487)) (node (lf 114852675792889672121417788) (lf 891797393312530454) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85837127663781805736280076) (lf 7600842270470639566876) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1515697) (lf 9298113888429124780108) (lf 1515697) (lf 1515697)) (node (lf 16980353181) (lf 1044950573076250706) (lf 16980353181) (lf 16980353181)) (node (lf 3457321) (lf 747682208726433818) (lf 3457321) (lf 3457321)))) (node (node (node (lf 22541666230281) (lf 3285391) (lf 1071972167417741354) (lf 22541666230281)) (node (lf 128104447385737) (lf 8043699237328807100446) (lf 128104447385737) (lf 128104447385737)) (node (lf 8634058124478226456770) (lf 1157515273583230988) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1941613) (lf 945832893064855564) (lf 1941613) (lf 1941613))) (node (node (lf 96216999387275) (lf 8043483056850111528976) (lf 96216999387275) (lf 96216999387275)) (node (lf 16174686383) (lf 9371756731943835041836) (lf 16174686383) (lf 16174686383)) (node (lf 7583965263) (lf 141300800765974) (lf 7583965263) (lf 7583965263)) (node (lf 9445818463007429755056) (lf 891790799732785166) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 3691192343) (lf 7379508360984463310872) (lf 3691192343) (lf 3691192343)) (node (lf 4094074925) (lf 9372026952319524274228) (lf 4094074925) (lf 4094074925)) (node (lf 14564384981) (lf 1157554857747251238) (lf 14564384981) (lf 14564384981)) (node (lf 2105593) (lf 882796790993436694) (lf 2105593) (lf 2105593))) (node (node (lf 52228882915343) (lf 9150422815860589019164) (lf 52228882915343) (lf 52228882915343)) (node (lf 178126521434181) (lf 9298239990318203011150) (lf 178126521434181) (lf 178126521434181)) (node (lf 17114587351) (lf 639585915353808904) (lf 17114587351) (lf 17114587351)) (node (lf 3359035) (lf 7453232293481722200100) (lf 3359035) (lf 3359035)))) (node (node (node (lf 900812294652502148) (lf 3473785) (lf 8707809069770579001418) (lf 900812294652502148)) (node (lf 59926403964941) (lf 9372080983420424912926) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827939109294114897932) (lf 141296640409612) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057823917) (lf 891789696731267084) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 82208726765350394861289480) (lf 7600842263873569800208) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 11363464596172608667668) (lf 9298077842039919706156) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 1728595) (lf 141297579278362) (lf 1728595) (lf 1728595)) (node (lf 16711868599) (lf 81372047917076) (lf 16711868599) (lf 16711868599))) (node (node (lf 1269787) (lf 9298239960631389061144) (lf 1269787) (lf 1269787)) (node (lf 4228341791) (lf 9371873833230728282170) (lf 4228341791) (lf 4228341791)) (node (lf 67626072629275) (lf 130852689133610) (lf 67626072629275) (lf 67626072629275)) (node (lf 3375377) (lf 945863679390810134) (lf 3375377) (lf 3375377))) (node (node (lf 270361) (lf 9371900838335818137628) (lf 270361) (lf 270361)) (node (lf 5839069255) (lf 9372081016405773746266) (lf 5839069255) (lf 5839069255)) (node (lf 1827025) (lf 945830694041600008) (lf 1827025) (lf 1827025)) (node (lf 3457353) (lf 7748542328248197529636) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1597579) (lf 3424597) (lf 7453376409769309945894) (lf 1597579)) (node (lf 1026915284316102788) (lf 9371720695450234617886) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 119310502125765) (lf 747686057956655112) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638241445) (lf 1062924286098227208) (lf 15638241445) (lf 15638241445))) (node (node (lf 112710479093899) (lf 981891931351760920) (lf 112710479093899) (lf 112710479093899)) (node (lf 25841409253391) (lf 7527172394363048755240) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535523139655) (lf 1157554856136638478) (lf 44535523139655) (lf 44535523139655)) (node (lf 1648386740299874350) (lf 78068144324622) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 46731190542357) (lf 9371873810140984098832) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825639449) (lf 7600959373956556062766) (lf 3825639449) (lf 3825639449)) (node (lf 14832804051) (lf 141298250367012) (lf 14832804051) (lf 14832804051)) (node (lf 8389615675) (lf 7748515297854340235284) (lf 8389615675) (lf 8389615675))) (node (node (lf 8043618172539944263818) (lf 8043537106642709839900) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 466993) (lf 9298140907827865796680) (lf 466993) (lf 466993)) (node (lf 8389369933) (lf 1157554859894734918) (lf 8389369933) (lf 8389369933)) (node (lf 3473693) (lf 130850071887894) (lf 3473693) (lf 3473693)))) (node (node (node (lf 581641) (lf 3490145) (lf 945863679390810154) (lf 581641)) (node (lf 57727112224777) (lf 7822257243650597011486) (lf 57727112224777) (lf 57727112224777)) (node (lf 181424653697099) (lf 1157555955245629448) (lf 181424653697099) (lf 181424653697099)) (node (lf 136905372803241) (lf 7748272099076415275020) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 7527046286980775231620) (lf 1144046259834699888) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288719401) (lf 9298239969427482083368) (lf 3288719401) (lf 3288719401)) (node (lf 131405532717255) (lf 90170758299670) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129856913457) (lf 7453232281387094294542) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117108525670533) (lf 6862900447727854010392) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638576050203) (lf 9150666020136072118318) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564384967) (lf 882796797234806822) (lf 14564384967) (lf 14564384967)) (node (lf 1153060608667254972) (lf 84670582833174) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 103914386186381) (lf 7527082315773431414812) (lf 103914386186381) (lf 103914386186381)) (node (lf 2105521) (lf 9298140910026889052236) (lf 2105521) (lf 2105521)) (node (lf 6376087583) (lf 141301338030162) (lf 6376087583) (lf 6376087583)) (node (lf 3195179) (lf 7748515301152875118618) (lf 3195179) (lf 3195179)))) (node (node (node (lf 92918464454789) (lf 3441009) (lf 7748542345840383574084) (lf 92918464454789)) (node (lf 8560081976655523119240) (lf 8855364983772758523934) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8634058124478159274122) (lf 882794047046451212) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68726792233005) (lf 7748326142271943819276) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 113810124955787) (lf 7379409277394614468624) (lf 113810124955787) (lf 113810124955787)) (node (lf 11879653521) (lf 8855274919476792344620) (lf 11879653521) (lf 11879653521)) (node (lf 5436448785) (lf 141302814277654) (lf 5436448785) (lf 5436448785)) (node (lf 16980582581) (lf 8781596013080202592270) (lf 16980582581) (lf 16980582581))) (node (node (lf 5838725143) (lf 8043618169236979400728) (lf 5838725143) (lf 5838725143)) (node (lf 8389107757) (lf 7600959380553625829434) (lf 8389107757) (lf 8389107757)) (node (lf 14564368585) (lf 141298385240102) (lf 14564368585) (lf 14564368585)) (node (lf 3318163) (lf 1044926379994693654) (lf 3318163) (lf 3318163))) (node (node (lf 86441664369572614550798358) (lf 8043681221830785957916) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 112713432342661) (lf 9372081009808703979598) (lf 112713432342661) (lf 112713432342661)) (node (lf 17114587295) (lf 666607513118081032) (lf 17114587295) (lf 17114587295)) (node (lf 3440961) (lf 747687706284572708) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13624254603) (lf 3219847) (lf 8781695129655400267858) (lf 13624254603)) (node (lf 90673421238059478307602444) (lf 9150359772062875484200) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130305886871749) (lf 1157509776159227918) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307497500845) (lf 7748515293456293724172) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 79724190736521) (lf 7527109330774125920272) (lf 79724190736521) (lf 79724190736521)) (node (lf 1482917) (lf 9371873825534146887724) (lf 1482917) (lf 1482917)) (node (lf 120410953392339) (lf 1157533966220705818) (lf 120410953392339) (lf 120410953392339)) (node (lf 16644751542) (lf 7748326146669990330388) (lf 16644751542) (lf 16644751542))) (node (node (lf 50031738740763) (lf 6346391615862070296604) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228243487) (lf 9150566947541339553850) (lf 4228243487) (lf 4228243487)) (node (lf 121510733439179) (lf 891820489163980868) (lf 121510733439179) (lf 121510733439179)) (node (lf 3490065) (lf 945864778902454294) (lf 3490065) (lf 3490065))) (node (node (lf 1319065) (lf 9298140883638609985564) (lf 1319065) (lf 1319065)) (node (lf 113263121064130) (lf 9372081032898448162936) (lf 113263121064130) (lf 113263121064130)) (node (lf 1810641) (lf 6125012661583527231496) (lf 1810641) (lf 1810641)) (node (lf 3195211) (lf 8781596025174830497828) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 10000343173) (lf 3539287) (lf 8781541983078813581350) (lf 10000343173)) (node (lf 3154452519) (lf 8043564129339985739806) (lf 3154452519) (lf 3154452519)) (node (lf 119310502125705) (lf 882794046778015752) (lf 119310502125705) (lf 119310502125705)) (node (lf 1876165) (lf 7453376393276635529224) (lf 1876165) (lf 1876165))) (node (node (lf 112709673787525) (lf 878304192522305566) (lf 112709673787525) (lf 112709673787525)) (node (lf 61026049777679) (lf 9298059825442386935848) (lf 61026049777679) (lf 61026049777679)) (node (lf 52232104534031) (lf 141296774627342) (lf 52232104534031) (lf 52232104534031)) (node (lf 132507191861423) (lf 78073513033742) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1243039678521868309) (lf 9298140877041540218896) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 8120639513) (lf 8855355985369596788782) (lf 8120639513) (lf 8120639513)) (node (lf 14295916693) (lf 1157533966891794468) (lf 14295916693) (lf 14295916693)) (node (lf 69827243499579) (lf 7748542319452104507412) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 15944730714125) (lf 8043555121041219354652) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564857) (lf 9372026963314640552008) (lf 1564857) (lf 1564857)) (node (lf 14832853197) (lf 141300532723782) (lf 14832853197) (lf 14832853197)) (node (lf 3490079) (lf 8560027925209495666714) (lf 3490079) (lf 3490079)))) (node (node (node (lf 319511) (lf 3211625) (lf 1044943972181000234) (lf 319511)) (node (lf 101716168335525) (lf 9150422816960100646942) (lf 101716168335525) (lf 101716168335525)) (node (lf 129206509478091) (lf 1157503178955145228) (lf 129206509478091) (lf 129206509478091)) (node (lf 1117024664621449384) (lf 7748299120674179547148) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 3154255887) (lf 7379382255796850196496) (lf 3154255887) (lf 3154255887)) (node (lf 3288702993) (lf 9372080988917983051816) (lf 3288702993) (lf 3288702993)) (node (lf 131405532717199) (lf 10804871190) (lf 131405532717199) (lf 131405532717199)) (node (lf 111225898279995991730552880) (lf 891790796242894862) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 7822122132367603810436) (lf 7527028270378879615000) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11585104751533025091610) (lf 9372062977818008420398) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 999917878962176198) (lf 891803994342080550) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1153061708313116862) (lf 891802890870751254) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 8117414157133615939732) (lf 8043600157037493141532) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1630403) (lf 9372026965513663807564) (lf 1630403) (lf 1630403)) (node (lf 6375989279) (lf 141302814425192) (lf 6375989279) (lf 6375989279)) (node (lf 3326251) (lf 891797396802551834) (lf 3326251) (lf 3326251)))) (node (node (node (lf 110512261111941) (lf 3539313) (lf 1044942873877610564) (lf 110512261111941)) (node (lf 32438747504683) (lf 8855392005370522796062) (lf 32438747504683) (lf 32438747504683)) (node (lf 59928551710733) (lf 909815644810723340) (lf 59928551710733) (lf 59928551710733)) (node (lf 1639378441399271468) (lf 738667312890281996) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 927828394321764490) (lf 6420241635954756255760) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12282405011) (lf 8043681230626878980140) (lf 12282405011) (lf 12282405011)) (node (lf 14027448525) (lf 141303216979990) (lf 14027448525) (lf 14027448525)) (node (lf 15369674933) (lf 738671705165316116) (lf 15369674933) (lf 15369674933))) (node (node (lf 84628054252200188107210772) (lf 9298059816646293913624) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685107357) (lf 9371846811632964010042) (lf 12685107357) (lf 12685107357)) (node (lf 1794139) (lf 141300532297770) (lf 1794139) (lf 1794139)) (node (lf 3482023) (lf 107756703268886) (lf 3482023) (lf 3482023))) (node (node (lf 122606218076303) (lf 7822338307344378200092) (lf 122606218076303) (lf 122606218076303)) (node (lf 125907840311429) (lf 9372081013107238862932) (lf 125907840311429) (lf 125907840311429)) (node (lf 761945) (lf 7453151213295266594824) (lf 761945) (lf 761945)) (node (lf 3547567) (lf 7748515306650433257508) (lf 3547567) (lf 3547567)))) (node (node (node (lf 909811796654784651) (lf 3441021) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 103915460010125) (lf 8043564134837543878696) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323533) (lf 88520215838734) (lf 130306155323533) (lf 130306155323533)) (node (lf 8855504637150434525356) (lf 8707754992490189996044) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 97316510998665) (lf 7600959357463881646096) (lf 97316510998665) (lf 97316510998665)) (node (lf 12148056213) (lf 9298140892434703007788) (lf 12148056213) (lf 12148056213)) (node (lf 981902380739748034) (lf 1157540563290570778) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 1693423836756508728) (lf 8560027921910960783380) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 1270064576834289691) (lf 7379409283991684235292) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12819325103) (lf 9372026955618059157562) (lf 12819325103) (lf 12819325103)) (node (lf 999920078253867210) (lf 1157540566109143108) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3375385) (lf 108859839004694) (lf 3375385) (lf 3375385))) (node (node (lf 160531650773029) (lf 9372062967922403770396) (lf 160531650773029) (lf 160531650773029)) (node (lf 44535120453701) (lf 88521021857818) (lf 44535120453701) (lf 44535120453701)) (node (lf 2105561) (lf 693629117593239560) (lf 2105561) (lf 2105561)) (node (lf 3342667) (lf 891803990382428198) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 11074117765) (lf 3162463) (lf 8560235097389424853030) (lf 11074117765)) (node (lf 11678318759) (lf 7379508364282998194206) (lf 11678318759) (lf 11678318759)) (node (lf 128107132035209) (lf 909815644542287880) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642313) (lf 7748542312855034740744) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 95118293049477) (lf 981891933633462330) (lf 95118293049477) (lf 95118293049477)) (node (lf 105015105872015) (lf 9371864816135868874792) (lf 105015105872015) (lf 105015105872015)) (node (lf 100948774286038799349235726) (lf 747686058761961492) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1144046262788374734) (lf 738668407033200654) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 99516339626131) (lf 9372062961325334003728) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416622761) (lf 8855364992568851546158) (lf 12416622761) (lf 12416622761)) (node (lf 8117540287063797563540) (lf 1157552658589745188) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 68727732019261) (lf 1062930884108058644) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 51129237069837) (lf 6715398554930970476572) (lf 51129237069837) (lf 51129237069837)) (node (lf 1548473) (lf 8855365009061525962828) (lf 1548473) (lf 1548473)) (node (lf 16980353237) (lf 1157554860163170378) (lf 16980353237) (lf 16980353237)) (node (lf 3326245) (lf 7305658335394219212826) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1677860873) (lf 3309933) (lf 945866977925742634) (lf 1677860873)) (node (lf 101716168335497) (lf 7896107270340352737310) (lf 101716168335497) (lf 101716168335497)) (node (lf 129206375243915) (lf 141296639590412) (lf 129206375243915) (lf 129206375243915)) (node (lf 16040960235) (lf 76968632696844) (lf 16040960235) (lf 16040960235))) (node (node (lf 43433863553039) (lf 6420169578360718196752) (lf 43433863553039) (lf 43433863553039)) (node (lf 7583703057) (lf 7822203208151649861676) (lf 7583703057) (lf 7583703057)) (node (lf 8781650092566125297862) (lf 141300398063638) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9445818464107210014928) (lf 78073513197582) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 7822230220957885309060) (lf 8043555118842196099096) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4094124085) (lf 9371864822732938641460) (lf 4094124085) (lf 4094124085)) (node (lf 5973385241) (lf 945847186716147745) (lf 5973385241) (lf 5973385241)) (node (lf 1056889) (lf 1062939679260966934) (lf 1056889) (lf 1056889))) (node (node (lf 17044242358287) (lf 7822257242551085383708) (lf 17044242358287) (lf 17044242358287)) (node (lf 46734412161093) (lf 8855419053356566134862) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070927) (lf 130852689231982) (lf 14967070927) (lf 14967070927)) (node (lf 3359023) (lf 1062934182642941978) (lf 3359023) (lf 3359023)))) (node (node (node (lf 110512261243017) (lf 3375481) (lf 8707809067571555745862) (lf 110512261243017)) (node (lf 163831125229611) (lf 9298140884738121613342) (lf 163831125229611) (lf 163831125229611)) (node (lf 51132458639373) (lf 1157552656979132428) (lf 51132458639373) (lf 51132458639373)) (node (lf 139104127639757) (lf 7748380185467472363532) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1187857) (lf 8043555114444149587984) (lf 1187857) (lf 1187857)) (node (lf 12483723410) (lf 7600977387255553949740) (lf 12483723410) (lf 12483723410)) (node (lf 14027432081) (lf 1157515274522755098) (lf 14027432081) (lf 14027432081)) (node (lf 136354744402100) (lf 909808493555531796) (lf 136354744402100) (lf 136354744402100))) (node (node (lf 828750302635262088) (lf 9371873814539030609944) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12684992669) (lf 9371864826031473524794) (lf 12684992669) (lf 12684992669)) (node (lf 67626341195803) (lf 127554154201130) (lf 67626341195803) (lf 67626341195803)) (node (lf 3178765) (lf 127550328487958) (lf 3178765) (lf 3178765))) (node (node (lf 999903581619609742) (lf 9371864809538799108124) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 8412670170696942895236) (lf 9298239996915272777818) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 729121) (lf 747672307484508168) (lf 729121) (lf 729121)) (node (lf 3260741) (lf 8560181053094384680996) (lf 3260741) (lf 3260741)))) (node (node (node (lf 42334217707533) (lf 3359103) (lf 42334217707533) (lf 42334217707533)) (node (lf 846773498580074636) (lf 9371729708147047514152) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 130306960629901) (lf 891801246435426318) (lf 130306960629901) (lf 130306960629901)) (node (lf 1957999) (lf 8707809035685718540300) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 9150485859658302554128) (lf 10403094675) (lf 10403094675)) (node (lf 1515703) (lf 9298276000423524368428) (lf 1515703) (lf 1515703)) (node (lf 1744981) (lf 1157554856941944858) (lf 1744981) (lf 1744981)) (node (lf 2040041) (lf 7748380189865518874644) (lf 2040041) (lf 2040041))) (node (node (lf 120407060603027) (lf 7895918118056491204636) (lf 120407060603027) (lf 120407060603027)) (node (lf 17114325175) (lf 8855355999663247949896) (lf 17114325175) (lf 17114325175)) (node (lf 990912328639266970) (lf 1071964474259128388) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3490073) (lf 111058862293014) (lf 3490073) (lf 3490073))) (node (node (lf 95119098552453) (lf 8043537107742221467678) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729259986953) (lf 725156514947497992) (lf 57729259986953) (lf 57729259986953)) (node (lf 9445732885817342951584) (lf 7305658325498614562824) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3359055) (lf 1062940778772643878) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 1204357) (lf 3293523) (lf 7748515307749944885286) (lf 1204357)) (node (lf 125906229502117) (lf 8043555122140730982430) (lf 125906229502117) (lf 125906229502117)) (node (lf 99135754527527676485877768) (lf 141296371154952) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906709733) (lf 747672313121783816) (lf 15906709733) (lf 15906709733))) (node (node (lf 95117487743115) (lf 3539327) (lf 95117487743115) (lf 95117487743115)) (node (lf 8707709976289488437388) (lf 9150422822457658785832) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854107422429315212) (lf 1044923633766301710) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1648386740367253582) (lf 666610818363850766) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 1728659) (lf 8855355968876922372112) (lf 1728659) (lf 1728659)) (node (lf 12819292327) (lf 8855274920576303972398) (lf 12819292327) (lf 12819292327)) (node (lf 12544200349672429617172) (lf 747687708901818404) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 69827377979483) (lf 909808493555695636) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 6862900449933387776138) (lf 9371657643955939688476) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 516145) (lf 9150512912042392404040) (lf 516145) (lf 516145)) (node (lf 6241869853) (lf 945864784204152902) (lf 6241869853) (lf 6241869853)) (node (lf 3326235) (lf 1062977062656868374) (lf 3326235) (lf 3326235)))) (node (node (node (lf 122889) (lf 3408225) (lf 1062940779712708646) (lf 122889)) (node (lf 57727112241189) (lf 7379535385880762466334) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663051) (lf 1157552656710696968) (lf 1663051) (lf 1663051)) (node (lf 1621357445551554600) (lf 945830696726446088) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 7526974222789667537028) (lf 981901280086278228) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1071953480082833550) (lf 9150566937645734903848) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 114912858267791) (lf 88520619147284) (lf 114912858267791) (lf 114912858267791)) (node (lf 1974385) (lf 8707601871202370748430) (lf 1974385) (lf 1974385))) (node (node (lf 117108257235077) (lf 8043483061248158040088) (lf 117108257235077) (lf 117108257235077)) (node (lf 33539064422427) (lf 8855419035764380090414) (lf 33539064422427) (lf 33539064422427)) (node (lf 47834326425623) (lf 141298251022372) (lf 47834326425623) (lf 47834326425623)) (node (lf 14020102025498287898684) (lf 909811792090447894) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 85837127663781805736230924) (lf 8043564128240474112028) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1515681) (lf 9371900864724097204300) (lf 1515681) (lf 1515681)) (node (lf 6376087639) (lf 1157552661676752978) (lf 6376087639) (lf 6376087639)) (node (lf 3506473) (lf 891797393312661530) (lf 3506473) (lf 3506473)))) (node (node (node (lf 40133852274697) (lf 3309935) (lf 129750560243754) (lf 40133852274697)) (node (lf 128104984289417) (lf 8855355976573503766558) (lf 128104984289417) (lf 128104984289417)) (node (lf 8043708269824413548682) (lf 747686058225090572) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 68727060930637) (lf 1062926485121318924) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 113809185431691) (lf 9371648630159615164432) (lf 113809185431691) (lf 113809185431691)) (node (lf 11879686313) (lf 7379535393577343860780) (lf 11879686313) (lf 11879686313)) (node (lf 5436465169) (lf 115459526115350) (lf 5436465169) (lf 5436465169)) (node (lf 1007699) (lf 7748542316153569624078) (lf 1007699) (lf 1007699))) (node (node (lf 5838675991) (lf 7527082313574408159256) (lf 5838675991) (lf 5838675991)) (node (lf 4094074909) (lf 9372080995515052818484) (lf 4094074909) (lf 4094074909)) (node (lf 14564384969) (lf 1071947981584711718) (lf 14564384969) (lf 14564384969)) (node (lf 2105585) (lf 891803990382395414) (lf 2105585) (lf 2105585))) (node (node (lf 52231030431771) (lf 9297996768450533867548) (lf 52231030431771) (lf 52231030431771)) (node (lf 178126521466949) (lf 9372026966613175435342) (lf 178126521466949) (lf 178126521466949)) (node (lf 14967038111) (lf 6124958618387998687240) (lf 14967038111) (lf 14967038111)) (node (lf 3350935) (lf 7748380198661611896868) (lf 3350935) (lf 3350935)))) (node (node (node (lf 900812294652559497) (lf 3506553) (lf 8781596046065551425610) (lf 900812294652559497)) (node (lf 59926403915789) (lf 6420241649148895789096) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323595) (lf 88520215674894) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104396091597) (lf 945832893065019404) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 82209907429036952849072140) (lf 9371729694952907980816) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1515701) (lf 9371864818334892130348) (lf 1515701) (lf 1515701)) (node (lf 6107603027) (lf 882794047985975322) (lf 6107603027) (lf 6107603027)) (node (lf 17114521783) (lf 6125012668180596998164) (lf 17114521783) (lf 17114521783))) (node (node (lf 32437673631771) (lf 9372026936926361485336) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341883) (lf 8043735281518988918842) (lf 8523341883) (lf 8523341883)) (node (lf 104576584825608357357961242) (lf 141303216980010) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3408145) (lf 1062957271447273494) (lf 3408145) (lf 3408145))) (node (node (lf 270353) (lf 8043744272225569259548) (lf 270353) (lf 270353)) (node (lf 5839118407) (lf 9298276037806919712880) (lf 5839118407) (lf 5839118407)) (node (lf 2105567) (lf 1062924286098063368) (lf 2105567) (lf 2105567)) (node (lf 3490121) (lf 909817292870205476) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1597587) (lf 3539285) (lf 7748524314949199642662) (lf 1597587)) (node (lf 1026919682362613892) (lf 6862972508620426952734) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 128106595147973) (lf 1157516372826439688) (lf 128106595147973) (lf 128106595147973)) (node (lf 1941733) (lf 74774978314248) (lf 1941733) (lf 1941733))) (node (node (lf 112711552835723) (lf 878288799225069596) (lf 112711552835723) (lf 112711552835723)) (node (lf 61026049810471) (lf 7600959370658021179432) (lf 61026049810471) (lf 61026049810471)) (node (lf 52232104534087) (lf 1071945231530573838) (lf 52232104534087) (lf 52232104534087)) (node (lf 140203907735787) (lf 891790796242731022) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 46732801155093) (lf 8043735258429244735504) (lf 46732801155093) (lf 46732801155093)) (node (lf 8120639541) (lf 8855337970971087274030) (lf 8120639541) (lf 8120639541)) (node (lf 121510330785941) (lf 882795697723179044) (lf 121510330785941) (lf 121510330785941)) (node (lf 68727731871803) (lf 882786899012911124) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 8043618171440365453450) (lf 9371702679952213475356) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1056825) (lf 9371927884122838220872) (lf 1056825) (lf 1056825)) (node (lf 6241755165) (lf 1071965573770756166) (lf 6241755165) (lf 6241755165)) (node (lf 3490077) (lf 7305649328194964455450) (lf 3490077) (lf 3490077)))) (node (node (node (lf 188431) (lf 3514795) (lf 107760327360554) (lf 188431)) (node (lf 89462576903014139050622984) (lf 7896044219945569435678) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 181425459003467) (lf 88519813840904) (lf 181425459003467) (lf 181425459003467)) (node (lf 132506789159081) (lf 8707502790911056789516) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7527046286980976582788) (lf 1135043458626453624) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 3288719377) (lf 9372026945722454507560) (lf 3288719377) (lf 3288719377)) (node (lf 113813078204559) (lf 141298250317846) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129722695761) (lf 7748380186566983991310) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 117110136348821) (lf 7379409281792660979736) (lf 117110136348821) (lf 117110136348821)) (node (lf 67624193450011) (lf 9298239972726016966702) (lf 67624193450011) (lf 67624193450011)) (node (lf 14967038163) (lf 1157532867514368038) (lf 14967038163) (lf 14967038163)) (node (lf 14093889002893577404478) (lf 747687700647411734) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 121506572230797) (lf 8043591149838238384156) (lf 121506572230797) (lf 121506572230797)) (node (lf 2105505) (lf 9371927886321861476428) (lf 2105505) (lf 2105505)) (node (lf 8523604055) (lf 1157554862176436328) (lf 8523604055) (lf 8523604055)) (node (lf 3244331) (lf 882790197547794458) (lf 3244331) (lf 3244331)))) (node (node (node (lf 110510650499205) (lf 3457393) (lf 909834885056249924) (lf 110510650499205)) (node (lf 8560118005452542083208) (lf 9298086841542593069086) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1679437) (lf 1157532865769537548) (lf 1679437) (lf 1679437)) (node (lf 1639378441600868428) (lf 693631316616495116) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 113811198697611) (lf 7526983229984559317008) (lf 113811198697611) (lf 113811198697611)) (node (lf 16174686377) (lf 9297996777246626889772) (lf 16174686377) (lf 16174686377)) (node (lf 7583965257) (lf 129753177489430) (lf 7583965257) (lf 7583965257)) (node (lf 16711852213) (lf 945833995261329422) (lf 16711852213) (lf 16711852213))) (node (node (lf 47832447049751) (lf 7822320290746845429784) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107741) (lf 8043681238323460374586) (lf 8389107741) (lf 8389107741)) (node (lf 14564368537) (lf 107762944606250) (lf 14564368537) (lf 14564368537)) (node (lf 3350935) (lf 1062940778772611094) (lf 3350935) (lf 3350935))) (node (node (lf 86441664369572614550798350) (lf 9150485866255372320796) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 117111478853765) (lf 9298239993616737894484) (lf 117111478853765) (lf 117111478853765)) (node (lf 778333) (lf 6124985639985762959368) (lf 778333) (lf 778333)) (node (lf 3473729) (lf 891802890870800420) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10403045515) (lf 3375485) (lf 10403045515) (lf 10403045515)) (node (lf 97318390243469) (lf 9371720700947792756776) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713566560397) (lf 738678859104550926) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127393965) (lf 8707745985290935238668) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 97316511015053) (lf 8043618164838932889616) (lf 97316511015053) (lf 97316511015053)) (node (lf 1482901) (lf 9371900847131911159852) (lf 1482901) (lf 1482901)) (node (lf 118211795902611) (lf 909815645750247450) (lf 118211795902611) (lf 118211795902611)) (node (lf 17047404726) (lf 693635714663006228) (lf 17047404726) (lf 17047404726))) (node (node (lf 1270046982769180699) (lf 6420178592157042720796) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 8523341871) (lf 9298140900131284402234) (lf 8523341871) (lf 8523341871)) (node (lf 121510733373595) (lf 1157533969039278148) (lf 121510733373595) (lf 121510733373595)) (node (lf 3522833) (lf 1044943972181000214) (lf 3522833) (lf 3522833))) (node (node (lf 1319057) (lf 9371927859933582409756) (lf 1319057) (lf 1319057)) (node (lf 117661167575234) (lf 141296371245064) (lf 117661167575234) (lf 117661167575234)) (node (lf 2105565) (lf 7305604282303086018568) (lf 2105565) (lf 2105565)) (node (lf 3244363) (lf 945846089889234980) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 11074084997) (lf 3359067) (lf 891803993872318502) (lf 11074084997)) (node (lf 1324087980348211239) (lf 8855220868584682405918) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 128106595147913) (lf 1157532865501102088) (lf 128106595147913) (lf 128106595147913)) (node (lf 1876133) (lf 7748524298456525225992) (lf 1876133) (lf 1876133))) (node (node (lf 95118293082253) (lf 900827138461597726) (lf 95118293082253) (lf 95118293082253)) (node (lf 91277957943850287122137102) (lf 9371846801737359360040) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 61028197556239) (lf 88520618328084) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203773485263) (lf 6051225688587089690638) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1243039680132513813) (lf 9371927853336512643088) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12416639157) (lf 9298077843139431333934) (lf 12416639157) (lf 12416639157)) (node (lf 14564368581) (lf 909817295487451172) (lf 14564368581) (lf 14564368581)) (node (lf 8255135803) (lf 8707809040083765051412) (lf 8255135803) (lf 8255135803))) (node (node (lf 33537051025429) (lf 8855211860285916020764) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564849) (lf 9298276015816687157320) (lf 1564849) (lf 1564849)) (node (lf 16980353243) (lf 1157540566511796298) (lf 16980353243) (lf 16980353243)) (node (lf 3178789) (lf 8781388854094412939290) (lf 3178789) (lf 3178789)))) (node (node (node (lf 581655) (lf 3178861) (lf 1062958370958917674) (lf 581655)) (node (lf 92919941079177) (lf 9297996769550045495326) (lf 92919941079177) (lf 92919941079177)) (node (lf 113813212455051) (lf 725160913262510092) (lf 113813212455051) (lf 113813212455051)) (node (lf 1080992018976014504) (lf 693631310174011404) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 5301739535) (lf 8043465042451602014224) (lf 5301739535) (lf 5301739535)) (node (lf 7583703085) (lf 6862972516317008347180) (lf 7583703085) (lf 7583703085)) (node (lf 122609439662223) (lf 8657387542) (lf 122609439662223) (lf 122609439662223)) (node (lf 111225898279994892218925104) (lf 909805195020812302) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 7822230220957885309074) (lf 9297915701458217795608) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12685107355) (lf 9372080992216517935150) (lf 12685107355) (lf 12685107355)) (node (lf 5973401625) (lf 1157533967026012198) (lf 5973401625) (lf 5973401625)) (node (lf 2105473) (lf 909817289648668694) (lf 2105473) (lf 2105473))) (node (node (lf 8117414157133615939724) (lf 7379535384781250838556) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1663171) (lf 9298276018015710412876) (lf 1663171) (lf 1663171)) (node (lf 8523603999) (lf 1157555961956515948) (lf 8523603999) (lf 8523603999)) (node (lf 3391789) (lf 7748542322750639390746) (lf 3391789) (lf 3391789)))) (node (node (node (lf 92919001391241) (lf 3424627) (lf 7748542346939895201862) (lf 92919001391241)) (node (lf 1342104577880981547) (lf 8043744273325080887326) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 59928820162629) (lf 1157536164304470028) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091627) (lf 747674506776330252) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 927837190414786698) (lf 6862963493724590800912) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12550856851) (lf 9150485875051465343020) (lf 12550856851) (lf 12550856851)) (node (lf 14027448521) (lf 10805526550) (lf 14027448521) (lf 14027448521)) (node (lf 138555109966036) (lf 747678904554274836) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 84628054252200188107210760) (lf 8855355973274968883224) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16980091067) (lf 8043699252721969889338) (lf 16980091067) (lf 16980091067)) (node (lf 67626206978075) (lf 141300800765994) (lf 67626206978075) (lf 67626206978075)) (node (lf 3514795) (lf 108856349114390) (lf 3514795) (lf 3514795))) (node (node (lf 999887088878043278) (lf 8043699236229295472668) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 8412670172896167502018) (lf 9372026971011221946454) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 761937) (lf 7748299118475156291592) (lf 761937) (lf 761937)) (node (lf 3178821) (lf 882795695105933348) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1155085) (lf 3473789) (lf 1155085) (lf 1155085)) (node (lf 130304812884133) (lf 8855220874082240544808) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306960629957) (lf 141296773971982) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298240007368015970476) (lf 891789700221157388) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 7674638256168252850316) (lf 7822320286348798918672) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1499191) (lf 9371927868729675431980) (lf 1499191) (lf 1499191)) (node (lf 963886882651390098) (lf 1044923634571608090) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1693423836756377656) (lf 738671710936793108) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 87421711769747) (lf 7526983236581629083676) (lf 87421711769747) (lf 87421711769747)) (node (lf 17114325179) (lf 9298276008120105762874) (lf 17114325179) (lf 17114325179)) (node (lf 8191345281055680184474) (lf 1157552660737228868) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3408153) (lf 945866977925742614) (lf 3408153) (lf 3408153))) (node (node (lf 160532187643941) (lf 9372080982320913285148) (lf 160532187643941) (lf 160532187643941)) (node (lf 48933166964805) (lf 141300800765985) (lf 48933166964805) (lf 48933166964805)) (node (lf 1777825) (lf 7748371176069194350600) (lf 1777825) (lf 1777825)) (node (lf 3391821) (lf 909818389160345638) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 13221601413) (lf 3293535) (lf 8707809049979369701414) (lf 13221601413)) (node (lf 12215189671) (lf 8043591150937750011934) (lf 12215189671) (lf 12215189671)) (node (lf 8560262142083443769540) (lf 1157536164036034568) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66528037642281) (lf 909801899707416584) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 112710479093893) (lf 1144021520219095098) (lf 112710479093893) (lf 112710479093893)) (node (lf 131404458746023) (lf 8855364989270316662824) (lf 131404458746023) (lf 131404458746023)) (node (lf 100949364644900102929432590) (lf 1157516373631746068) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1144046262788374702) (lf 7231862345302922264590) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 117108525670547) (lf 9372080975723843518480) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416524441) (lf 9150512897748741242926) (lf 12416524441) (lf 12416524441)) (node (lf 1761367) (lf 1157554857613033508) (lf 1761367) (lf 1761367)) (node (lf 14020102025499227553884) (lf 738675003700232214) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 51129237020685) (lf 6862972507520915324956) (lf 51129237020685) (lf 51129237020685)) (node (lf 1548465) (lf 9298086866831360507980) (lf 1548465) (lf 1548465)) (node (lf 14832803997) (lf 1157555959674814538) (lf 14832803997) (lf 14832803997)) (node (lf 3162407) (lf 7453232287984164061210) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2751602697) (lf 3342701) (lf 111058862293034) (lf 2751602697)) (node (lf 128104447402121) (lf 8043681222930297585694) (lf 128104447402121) (lf 128104447402121)) (node (lf 129207314800843) (lf 725164211797442572) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726091) (lf 882782497342144524) (lf 15906726091) (lf 15906726091))) (node (node (lf 3154370575) (lf 6862891436130552741904) (lf 3154370575) (lf 3154370575)) (node (lf 11879702701) (lf 8043564137036567134252) (lf 11879702701) (lf 11879702701)) (node (lf 8191291231262545068174) (lf 108862456250390) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9445818464107210014896) (lf 7748515294555805351950) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 2080579607) (lf 9371720692151699734552) (lf 2080579607) (lf 2080579607)) (node (lf 4094124077) (lf 8043744285419708792884) (lf 4094124077) (lf 4094124077)) (node (lf 8120901705) (lf 945847189870624806) (lf 8120901705) (lf 8120901705)) (node (lf 1056881) (lf 1071946878649925654) (lf 1056881) (lf 1056881))) (node (node (lf 34636696870935) (lf 7896044218846057807900) (lf 34636696870935) (lf 34636696870935)) (node (lf 1459212463857270853) (lf 9298140911126400680014) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 17114587355) (lf 141303217078382) (lf 17114587355) (lf 17114587355)) (node (lf 3391797) (lf 747687700915863588) (lf 3391797) (lf 3391797)))) (node (node (node (lf 756688309946753156) (lf 3408249) (lf 945864781586907206) (lf 756688309946753156)) (node (lf 1417261) (lf 9371927861033094037534) (lf 1417261) (lf 1417261)) (node (lf 59928551661581) (lf 1157554856002420748) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639725) (lf 8560036924712169029644) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9346855575561) (lf 9297933711458680799248) (lf 9346855575561) (lf 9346855575561)) (node (lf 12483739794) (lf 8043699245025388494892) (lf 12483739794) (lf 12483739794)) (node (lf 16174948553) (lf 747686059164614682) (lf 16174948553) (lf 16174948553)) (node (lf 138553767657652) (lf 945837291111366676) (lf 138553767657652) (lf 138553767657652))) (node (node (lf 972878685320454292) (lf 8043744270026546003992) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 16980091053) (lf 8043708259921224646714) (lf 16980091053) (lf 16980091053)) (node (lf 67626072694859) (lf 141302814277674) (lf 67626072694859) (lf 67626072694859)) (node (lf 3244301) (lf 130849266024470) (lf 3244301) (lf 3244301))) (node (node (lf 1318945) (lf 8043708243428550230044) (lf 1318945) (lf 1318945)) (node (lf 8412670172895966150788) (lf 9372026973210245202010) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 106390194915959185433296928) (lf 882780298318888968) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3293509) (lf 8707755005684329529380) (lf 3293509) (lf 3293509)))) (node (node (node (lf 42334217805837) (lf 3383707) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062952877965025444) (lf 9371756729744811786280) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 8707854109071898132676) (lf 1157533965415399438) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826572574799) (lf 1062926486061547532) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1220755) (lf 9298059812248247402512) (lf 1220755) (lf 1220755)) (node (lf 12416639143) (lf 9372062976718496792620) (lf 12416639143) (lf 12416639143)) (node (lf 46734814781461) (lf 1071945232335880218) (lf 46734814781461) (lf 46734814781461)) (node (lf 2040025) (lf 8560036929110215540756) (lf 2040025) (lf 2040025))) (node (node (lf 102814874558603) (lf 8043492070646436053020) (lf 102814874558603) (lf 102814874558603)) (node (lf 12819226783) (lf 9150503904843137646664) (lf 12819226783) (lf 12819226783)) (node (lf 999919527894007962) (lf 1157555959272161348) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3522841) (lf 1044950569250865174) (lf 3522841) (lf 3522841))) (node (node (lf 125905692598437) (lf 6420241643651337650206) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729796874309) (lf 1157502079175065608) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925349) (lf 7453232278088559411208) (lf 1925349) (lf 1925349)) (node (lf 3457359) (lf 1071947978161602598) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 1597573) (lf 3342675) (lf 8707745999584586399782) (lf 1597573)) (node (lf 125906229436549) (lf 8855211861385427648542) (lf 125906229436549) (lf 125906229436549)) (node (lf 99135754527527676485861384) (lf 725164211529007112) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1908965) (lf 891787497708011528) (lf 1908965) (lf 1908965))) (node (node (lf 112709673787531) (lf 900827137522073616) (lf 112709673787531) (lf 112709673787531)) (node (lf 1433647) (lf 9297996775047603634216) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898083468) (lf 1157552657113350158) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1648386740367253550) (lf 738668406630432782) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 1220629) (lf 9298077826646756917264) (lf 1220629) (lf 1220629)) (node (lf 3825655833) (lf 9297996778346138517550) (lf 3825655833) (lf 3825655833)) (node (lf 14564368595) (lf 1157516374705487908) (lf 14564368595) (lf 14564368595)) (node (lf 69827377979451) (lf 1044916484390076436) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 8043492070650799079562) (lf 6862945485923151052828) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 499769) (lf 9371873840927309676616) (lf 499769) (lf 499769)) (node (lf 8389369941) (lf 1044943976006484038) (lf 8389369941) (lf 8389369941)) (node (lf 3391773) (lf 127551536955414) (lf 3391773) (lf 3391773)))) (node (node (node (lf 188425) (lf 3440993) (lf 1071947978967466022) (lf 188425)) (node (lf 57727112241161) (lf 7527109338470707314718) (lf 57727112241161) (lf 57727112241161)) (node (lf 50033081294923) (lf 1157554855733985288) (lf 50033081294923) (lf 50033081294923)) (node (lf 128108474212521) (lf 6051171644292049518604) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7527046280383705464964) (lf 1135026965952036954) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1071961176731410574) (lf 9298140890235679752232) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 131405666967695) (lf 141297177280532) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856946281) (lf 738668412401909774) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117110136316053) (lf 9371648634557661675544) (lf 117110136316053) (lf 117110136316053)) (node (lf 67624059232299) (lf 9298140893534214635566) (lf 67624059232299) (lf 67624059232299)) (node (lf 12617996333166656897046) (lf 91270269976614) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 16980484317) (lf 945840589646282774) (lf 16980484317) (lf 16980484317))) (node (node (lf 86322065875085) (lf 9371729701549977747484) (lf 86322065875085) (lf 86322065875085)) (node (lf 2105529) (lf 8855419052257054507084) (lf 2105529) (lf 2105529)) (node (lf 6376087631) (lf 1157554860700041298) (lf 6376087631) (lf 6376087631)) (node (lf 3522857) (lf 945840589646413850) (lf 3522857) (lf 3522857)))) (node (node (node (lf 40134926016521) (lf 3342703) (lf 7748524331441874059332) (lf 40134926016521)) (node (lf 6789194545579406164104) (lf 9298077834343338311710) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8634004080183119200394) (lf 88520081621004) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727060930605) (lf 76974001405964) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 113810124972175) (lf 6346391609265000529936) (lf 113810124972175) (lf 113810124972175)) (node (lf 11879686289) (lf 7527109346167288709164) (lf 11879686289) (lf 11879686289)) (node (lf 5436448841) (lf 141301337702422) (lf 5436448841) (lf 5436448841)) (node (lf 24831279186) (lf 909805198242299918) (lf 24831279186) (lf 24831279186))) (node (node (lf 47832447000599) (lf 7379517368183718068248) (lf 47832447000599) (lf 47832447000599)) (node (lf 8389107765) (lf 8043618185729653817398) (lf 8389107765) (lf 8389107765)) (node (lf 16711885015) (lf 1157555957258895398) (lf 16711885015) (lf 16711885015)) (node (lf 3187075) (lf 909818389160312854) (lf 3187075) (lf 3187075))) (node (node (lf 52228882882575) (lf 9371783744745506291740) (lf 52228882882575) (lf 52228882882575)) (node (lf 117111747322053) (lf 9298276019115222040654) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587343) (lf 7748272096877392019464) (lf 17114587343) (lf 17114587343)) (node (lf 3375425) (lf 8560036937906308562980) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9597722763) (lf 3539321) (lf 1062960570922008650) (lf 9597722763)) (node (lf 90673421238059478307651620) (lf 7527046293573482151976) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912724082829) (lf 141296773808142) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104396091565) (lf 1044912086343565324) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 82209907429036952849072136) (lf 7379508356586416799760) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12685058213) (lf 8855364991469339918380) (lf 12685058213) (lf 12685058213)) (node (lf 6107619411) (lf 1157532866709061658) (lf 6107619411) (lf 6107619411)) (node (lf 17047683286) (lf 693635709294297108) (lf 17047683286) (lf 17047683286))) (node (node (lf 50029859676187) (lf 9298275989428408090648) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228309023) (lf 8043744288718243676218) (lf 4228309023) (lf 4228309023)) (node (lf 104576584825608357357895706) (lf 10805526570) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3440913) (lf 107760327360534) (lf 3440913) (lf 3440913))) (node (node (lf 1319071) (lf 8855419025868775440412) (lf 1319071) (lf 1319071)) (node (lf 1468220762757857351) (lf 9372063014101892137072) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1826977) (lf 74774978150408) (lf 1826977) (lf 1826977)) (node (lf 3539273) (lf 8560235096289913225252) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 106662426919044) (lf 3359063) (lf 8560181054193896308774) (lf 106662426919044)) (node (lf 1026919682631049348) (lf 7379481342685233922078) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 110514274869385) (lf 88519813185544) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676933) (lf 7305793433487435923464) (lf 15906676933) (lf 15906676933))) (node (node (lf 86321394720901) (lf 878304192388087836) (lf 86321394720901) (lf 86321394720901)) (node (lf 61027123585067) (lf 8043681228427855724584) (lf 61027123585067) (lf 61027123585067)) (node (lf 61028197556295) (lf 1157555955648282638) (lf 61028197556295) (lf 61028197556295)) (node (lf 140203907735759) (lf 945833992576483342) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 46732801187861) (lf 8855391997673941401616) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825541145) (lf 9150485876150976970798) (lf 3825541145) (lf 3825541145)) (node (lf 14295916741) (lf 1157532867380150308) (lf 14295916741) (lf 14295916741)) (node (lf 8523833435) (lf 7748524305053594992660) (lf 8523833435) (lf 8523833435))) (node (node (lf 8043618172539877081226) (lf 6862963500321660567580) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 96718788214909369626001440) (lf 9150666034429723279432) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369885) (lf 1157555959406379078) (lf 8389369885) (lf 8389369885)) (node (lf 3359007) (lf 7453223280784909303834) (lf 3359007) (lf 3359007)))) (node (node (node (lf 319503) (lf 3539297) (lf 909835981346619434) (lf 319503)) (node (lf 89464347826477860678582280) (lf 8043618172535514284062) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 181425459019851) (lf 141296371974152) (lf 181425459019851) (lf 181425459019851)) (node (lf 136904835670185) (lf 639588121087950860) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1171471) (lf 1144052856904466556) (lf 1171471) (lf 1171471)) (node (lf 7583703087) (lf 9298275998224501112872) (lf 7583703087) (lf 7583703087)) (node (lf 131406606491851) (lf 91270269943830) (lf 131406606491851) (lf 131406606491851)) (node (lf 62129722695729) (lf 8707610878401625505806) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 117110136283269) (lf 8043492068447412797464) (lf 117110136283269) (lf 117110136283269)) (node (lf 67623924883483) (lf 9372026949020989390894) (lf 67623924883483) (lf 67623924883483)) (node (lf 14430134471) (lf 891803990382395425) (lf 14430134471) (lf 14430134471)) (node (lf 14093889002893577273406) (lf 90162772344854) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 103914386137229) (lf 6863008536317934354460) (lf 103914386137229) (lf 103914386137229)) (node (lf 9445588753034933305504) (lf 9150666036628746534988) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376054815) (lf 1157555961688080488) (lf 6376054815) (lf 6376054815)) (node (lf 3260715) (lf 7453376403172240179226) (lf 3260715) (lf 3260715)))) (node (node (node (lf 92919001325701) (lf 3482023) (lf 8560235113882099269700) (lf 92919001325701)) (node (lf 8560118009301034123400) (lf 9371873817837565493278) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 59928551710789) (lf 891801246301208588) (lf 59928551710789) (lf 59928551710789)) (node (lf 1639378441600868396) (lf 7305649320498383061004) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 113811198828687) (lf 8043492064049366286352) (lf 113811198828687) (lf 113811198828687)) (node (lf 16174686353) (lf 9371783753541599313964) (lf 16174686353) (lf 16174686353)) (node (lf 5436416017) (lf 141303082745878) (lf 5436416017) (lf 5436416017)) (node (lf 16980418773) (lf 1062927585573175310) (lf 16980418773) (lf 16980418773))) (node (node (lf 1253401) (lf 7896107267041817853976) (lf 1253401) (lf 1253401)) (node (lf 12685107381) (lf 8855337977568157040698) (lf 12685107381) (lf 12685107381)) (node (lf 14564270233) (lf 141300398063658) (lf 14564270233) (lf 14564270233)) (node (lf 3416479) (lf 1071947978161569814) (lf 3416479) (lf 3416479))) (node (node (lf 86441664369572614550765582) (lf 9371846795140289593372) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 125908377247941) (lf 9372026969911710318676) (lf 125908377247941) (lf 125908377247941)) (node (lf 778329) (lf 666607514460258312) (lf 778329) (lf 778329)) (node (lf 3506497) (lf 945846087204552740) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13624270987) (lf 3391869) (lf 13624270987) (lf 13624270987)) (node (lf 130304007577765) (lf 7379481348182792060968) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306960629963) (lf 747686058359308302) (lf 130306960629963) (lf 130306960629963)) (node (lf 9298240007368016167116) (lf 7453376395475658784780) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 114908697059469) (lf 9297996761853464100880) (lf 114908697059469) (lf 114908697059469)) (node (lf 12416622757) (lf 8043744281021662281772) (lf 12416622757) (lf 12416622757)) (node (lf 120410819158163) (lf 1157536165243994138) (lf 120410819158163) (lf 120410819158163)) (node (lf 2039929) (lf 7453223277486374420500) (lf 2039929) (lf 2039929))) (node (node (lf 1270064574955225115) (lf 6641539521041959993372) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 8523341855) (lf 9371927876426256826426) (lf 8523341855) (lf 8523341855)) (node (lf 122610245066955) (lf 909834887673495620) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293461) (lf 1062958370958917654) (lf 3293461) (lf 3293461))) (node (node (lf 1351717) (lf 9298239962830412316700) (lf 1351717) (lf 1351717)) (node (lf 117661570228418) (lf 88520082333708) (lf 117661570228418) (lf 117661570228418)) (node (lf 1810593) (lf 7748326140072920563720) (lf 1810593) (lf 1810593)) (node (lf 3260747) (lf 1062939680201080868) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 13221568645) (lf 3391835) (lf 7748542329347709157414) (lf 13221568645)) (node (lf 100617059377319) (lf 9297942726354516951070) (lf 100617059377319) (lf 100617059377319)) (node (lf 128107132035269) (lf 891801246032773128) (lf 128107132035269) (lf 128107132035269)) (node (lf 15369543845) (lf 8707754990291166740488) (lf 15369543845) (lf 15369543845))) (node (node (lf 112710479126669) (lf 981891931754414110) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318524477583) (lf 8855355982071061905448) (lf 97318524477583) (lf 97318524477583)) (node (lf 61028197523471) (lf 725164212334313492) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203773485231) (lf 7748326143371455447054) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 99516071190675) (lf 9372026932528314974224) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416639145) (lf 9371864819434403758126) (lf 12416639145) (lf 12416639145)) (node (lf 14832804037) (lf 1157536165915082788) (lf 14832804037) (lf 14832804037)) (node (lf 2072701) (lf 8781596016378737475604) (lf 2072701) (lf 2072701))) (node (node (lf 51129237069845) (lf 9297933718055750565916) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564833) (lf 9372062992111659581512) (lf 1564833) (lf 1564833)) (node (lf 14832853149) (lf 1044946175029739594) (lf 14832853149) (lf 14832853149)) (node (lf 3227941) (lf 738675009471676442) (lf 3227941) (lf 3227941)))) (node (node (node (lf 581671) (lf 3195245) (lf 1071965570347876394) (lf 581671)) (node (lf 128104447402149) (lf 9371783745845017919518) (lf 128104447402149) (lf 128104447402149)) (node (lf 129207314784459) (lf 1157506477490077708) (lf 129207314784459) (lf 129207314784459)) (node (lf 1117020815994978472) (lf 738667307118805004) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 25840603766799) (lf 9371630615761105649680) (lf 25840603766799) (lf 25840603766799)) (node (lf 3288670225) (lf 7527055302971760164908) (lf 3288670225) (lf 3288670225)) (node (lf 131405532684431) (lf 17247322134) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507192107241) (lf 945833992576647182) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7822230218758660702340) (lf 6862963498122637312024) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819325083) (lf 8043618184630142189620) (lf 12819325083) (lf 12819325083)) (node (lf 5973385289) (lf 909818394999078950) (lf 5973385289) (lf 5973385289)) (node (lf 1056895) (lf 945846087204503574) (lf 1056895) (lf 1056895))) (node (node (lf 8117414157133615890572) (lf 7527109337371195686940) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1728707) (lf 9372062994310682837068) (lf 1728707) (lf 1728707)) (node (lf 105785658223678075989245982) (lf 129753177604204) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3457325) (lf 909811795312066586) (lf 3457325) (lf 3457325)))) (node (node (node (lf 110511187435657) (lf 3539315) (lf 909835984567877702) (lf 110511187435657)) (node (lf 163830319906859) (lf 8855419026968287068190) (lf 163830319906859) (lf 163830319906859)) (node (lf 44535388872717) (lf 945844441829752844) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057873101) (lf 7305658327697637818380) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 927837191354318991) (lf 7527046280379342618640) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12483739828) (lf 9298059827641410191404) (lf 12483739828) (lf 12483739828)) (node (lf 16174948559) (lf 17247977494) (lf 16174948559) (lf 16174948559)) (node (lf 138555109966004) (lf 81366679207956) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 84628054252200188107194376) (lf 9298077831044803428376) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12685058221) (lf 8855355991966666555450) (lf 12685058221) (lf 12685058221)) (node (lf 52232909905995) (lf 115459526115370) (lf 52232909905995) (lf 52232909905995)) (node (lf 3547567) (lf 111055640805398) (lf 3547567) (lf 3547567))) (node (node (lf 999903581619609754) (lf 8855355975473992138780) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 7822338331541218279556) (lf 9372081014206750490710) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 729169) (lf 666607519828967432) (lf 729169) (lf 729169)) (node (lf 3195205) (lf 7453376408669798318116) (lf 3195205) (lf 3195205)))) (node (node (node (lf 24740957921293) (lf 3506557) (lf 24740957921293) (lf 24740957921293)) (node (lf 130303739076749) (lf 9150368779262130241576) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793800333) (lf 882794047180668942) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298226494919463764140) (lf 7748542315054057996300) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7674638256168252850312) (lf 7896107262643771342864) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1396149973103861782) (lf 9298239971626505338924) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 981901281160872082) (lf 1157552657918656538) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 13872528070709319761976) (lf 7305658332095684329492) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 102815008792731) (lf 7600770212876601507868) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819292335) (lf 9372062984415078187066) (lf 12819292335) (lf 12819292335)) (node (lf 999920078253867162) (lf 1062957275004371012) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3424537) (lf 1044946171204288534) (lf 3424537) (lf 3424537))) (node (node (lf 160532187676709) (lf 6862945487022662680606) (lf 160532187676709) (lf 160532187676709)) (node (lf 57729259987013) (lf 141303082745889) (lf 57729259987013) (lf 57729259987013)) (node (lf 2105553) (lf 747672307753074696) (lf 2105553) (lf 2105553)) (node (lf 3457357) (lf 945847186716180518) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 11074183301) (lf 3318163) (lf 8781596026274342125606) (lf 11074183301)) (node (lf 12215238823) (lf 6863008537417445982238) (lf 12215238823) (lf 12215238823)) (node (lf 7969930299079227113608) (lf 945844441561317384) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129453998121) (lf 8560235080896750436360) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 112711552835717) (lf 927851487487967304) (lf 112711552835717) (lf 112711552835717)) (node (lf 131403384938639) (lf 9150512894450206359592) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912858300615) (lf 909815645347594260) (lf 114912858300615) (lf 114912858300615)) (node (lf 1080995317913600174) (lf 7305649321597894688782) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 86321931657349) (lf 5829873772398985314328) (lf 86321931657349) (lf 86321931657349)) (node (lf 16711622825) (lf 9298086850338686091310) (lf 16711622825) (lf 16711622825)) (node (lf 48934106587207) (lf 1071946882073083940) (lf 48934106587207) (lf 48934106587207)) (node (lf 14020102025499227553852) (lf 747682203089190934) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 85837127537679366701088780) (lf 7379481341585722294300) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1548449) (lf 9371873843126332932172) (lf 1548449) (lf 1548449)) (node (lf 16980353229) (lf 111061479931978) (lf 16980353229) (lf 16980353229)) (node (lf 3309863) (lf 7748380193164053757978) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4899086345) (lf 3162479) (lf 1044950569250865194) (lf 4899086345)) (node (lf 97318121808009) (lf 9298059819944828796958) (lf 97318121808009) (lf 97318121808009)) (node (lf 120410416439435) (lf 1157509776025010188) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943819) (lf 891789696731103244) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301985295) (lf 7379400270195359711248) (lf 5301985295) (lf 5301985295)) (node (lf 11879702697) (lf 8855220876281263800364) (lf 11879702697) (lf 11879702697)) (node (lf 8781650092566125297806) (lf 141300532297750) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9445818464107209818288) (lf 882783600478027790) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 30238650343447) (lf 7379481339386699038744) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094124061) (lf 9371927873127721943092) (lf 4094124061) (lf 4094124061)) (node (lf 5973286937) (lf 1157540564095877158) (lf 5973286937) (lf 5973286937)) (node (lf 2105599) (lf 90168141053974) (lf 2105599) (lf 2105599))) (node (node (lf 52228882915351) (lf 8043618171436002656284) (lf 52228882915351) (lf 52228882915351)) (node (lf 1459212463857270853) (lf 9371927887421373104206) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967070879) (lf 6124949611188743929864) (lf 14967070879) (lf 14967070879)) (node (lf 3424565) (lf 7231871364596804927524) (lf 3424565) (lf 3424565)))) (node (node (node (lf 900803498022609028) (lf 3424633) (lf 1062958371898753094) (lf 900803498022609028)) (node (lf 24741897609229) (lf 9298239963929923944478) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344237589254090412032012) (lf 1157555955514064908) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130307900154029) (lf 8707610877302113878028) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 44531361882121) (lf 9371720687753653223440) (lf 44531361882121) (lf 44531361882121)) (node (lf 1482805) (lf 8855355984270085161004) (lf 1482805) (lf 1482805)) (node (lf 14027399313) (lf 1157516374034399258) (lf 14027399313) (lf 14027399313)) (node (lf 17114800343) (lf 1044916484389912596) (lf 17114800343) (lf 17114800343))) (node (node (lf 972878685320454280) (lf 9371927857734559154200) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4228341815) (lf 8855364999165921312826) (lf 4228341815) (lf 4228341815)) (node (lf 50033349713947) (lf 129753177489450) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293453) (lf 8187625494) (lf 3293453) (lf 3293453))) (node (node (lf 270367) (lf 9371873816738053865500) (lf 270367) (lf 270367)) (node (lf 1630279) (lf 9298276025712291807322) (lf 1630279) (lf 1630279)) (node (lf 1827037) (lf 891787497707847688) (lf 1827037) (lf 1827037)) (node (lf 3342661) (lf 8781541981979301953572) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1206988891270283277) (lf 3408255) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 1062946280693858444) (lf 7379535391378320605224) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8117504253868195217548) (lf 909815644944941070) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826572574767) (lf 6051198666989325418510) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14161191059) (lf 9371846788543219826704) (lf 14161191059) (lf 14161191059)) (node (lf 12819292327) (lf 9372080991117006307372) (lf 12819292327) (lf 12819292327)) (node (lf 48933972254741) (lf 1157555956453589018) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712016057) (lf 8707610881700160389140) (lf 16712016057) (lf 16712016057))) (node (node (lf 120409073885339) (lf 8855148809891132719132) (lf 120409073885339) (lf 120409073885339)) (node (lf 17114325167) (lf 9298077857433082495048) (lf 17114325167) (lf 17114325167)) (node (lf 6241869909) (lf 141300398506052) (lf 6241869909) (lf 6241869909)) (node (lf 3244315) (lf 1062964968028782614) (lf 3244315) (lf 3244315))) (node (node (lf 99517145063557) (lf 6862963501421172195358) (lf 99517145063557) (lf 99517145063557)) (node (lf 57730333745221) (lf 725157614459142152) (lf 57730333745221) (lf 57730333745221)) (node (lf 1876163) (lf 7748380183268449107976) (lf 1876163) (lf 1876163)) (node (lf 3162451) (lf 91267652730918) (lf 3162451) (lf 3162451)))))) (node (node (node (node (node (lf 1204363) (lf 3391829) (lf 882796794617561126) (lf 1204363)) (node (lf 810742502202318980) (lf 9297933719155262193694) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 114912455614661) (lf 738678858701897736) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241477) (lf 945830694041763848) (lf 15638241477) (lf 15638241477))) (node (node (lf 95118293049483) (lf 981891930814890000) (lf 95118293049483) (lf 95118293049483)) (node (lf 61026184060971) (lf 9371783751342576058408) (lf 61026184060971) (lf 61026184060971)) (node (lf 1695823) (lf 1062938032275816462) (lf 1695823) (lf 1695823)) (node (lf 1648379043718479918) (lf 747675606019391502) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 29139004497941) (lf 9371864802941729341456) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825639465) (lf 9371783754641110941742) (lf 3825639465) (lf 3825639465)) (node (lf 119311307530389) (lf 90170758348836) (lf 119311307530389) (lf 119311307530389)) (node (lf 8389615707) (lf 81372048080916) (lf 8389615707) (lf 8389615707))) (node (node (lf 8043618172539944263826) (lf 7379454319987958022172) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 499761) (lf 8855419050058031251528) (lf 499761) (lf 499761)) (node (lf 6241820701) (lf 1157552660871446598) (lf 6241820701) (lf 6241820701)) (node (lf 3440925) (lf 129750560243734) (lf 3440925) (lf 3440925)))) (node (node (node (lf 319497) (lf 3473761) (lf 891820483057057834) (lf 319497)) (node (lf 57727649128485) (lf 7600896314765679738910) (lf 57727649128485) (lf 57727649128485)) (node (lf 1486237360290627659) (lf 1071945231127920648) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 136905372803273) (lf 639588115719241740) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7527046286980976582794) (lf 1144034165206794330) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1071961176664227982) (lf 9371927866530652176424) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 122609439695047) (lf 88521021014038) (lf 122609439695047) (lf 122609439695047)) (node (lf 62129856946257) (lf 7305658328797149446158) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 99516339626117) (lf 6346391613663047041048) (lf 99516339626117) (lf 99516339626117)) (node (lf 67624059232283) (lf 9371927869829187059758) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564384979) (lf 141298384584742) (lf 14564384979) (lf 14564384979)) (node (lf 16980484285) (lf 1062934181702746134) (lf 16980484285) (lf 16980484285))) (node (node (lf 121506572230805) (lf 6862999529118679597084) (lf 121506572230805) (lf 121506572230805)) (node (lf 1450145) (lf 9150566957436944203852) (lf 1450145) (lf 1450145)) (node (lf 8523604059) (lf 1157555960211685458) (lf 8523604059) (lf 8523604059)) (node (lf 3162411) (lf 84670582964250) (lf 3162411) (lf 3162411)))) (node (node (node (lf 40134926082057) (lf 3408241) (lf 8707755023276515573828) (lf 40134926082057)) (node (lf 8560118009301034123428) (lf 8043708244528061857822) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8634058123378647646346) (lf 141296639754252) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129722466349) (lf 6125012663782550487052) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 113811198713999) (lf 6862900443329807499280) (lf 113811198713999) (lf 113811198713999)) (node (lf 16174686381) (lf 8043618180232095678508) (lf 16174686381) (lf 16174686381)) (node (lf 7583965261) (lf 127554154201110) (lf 7583965261) (lf 7583965261)) (node (lf 16980582613) (lf 8707809036785230168078) (lf 16980582613) (lf 16980582613))) (node (node (lf 3691241495) (lf 7379535382582227583000) (lf 3691241495) (lf 3691241495)) (node (lf 4094009373) (lf 8043744286519220420662) (lf 4094009373) (lf 4094009373)) (node (lf 14564384921) (lf 91270270631974) (lf 14564384921) (lf 14564384921)) (node (lf 3252619) (lf 945847186716147734) (lf 3252619) (lf 3252619))) (node (node (lf 86440483642843358226989070) (lf 7527172387765978988572) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 125907840344261) (lf 9372062995410194464846) (lf 125907840344261) (lf 125907840344261)) (node (lf 14966972575) (lf 639585922064695304) (lf 14966972575) (lf 14966972575)) (node (lf 3408193) (lf 8707610890496253411364) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10403029131) (lf 3187075) (lf 8707908153360427843666) (lf 10403029131)) (node (lf 90673421238059478307651596) (lf 8855211866882985787432) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121509793849541) (lf 725164211931660302) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507057627309) (lf 76974001569804) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 82209907429036952849055752) (lf 8043591143241168617488) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1548469) (lf 9298086849239174463532) (lf 1548469) (lf 1548469)) (node (lf 1522266157846528083) (lf 891801247240732698) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 17047683254) (lf 7305604288900155785236) (lf 17047683254) (lf 17047683254))) (node (node (lf 50031738724379) (lf 9372080980121890029592) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341879) (lf 8855419042361449857082) (lf 8523341879) (lf 8523341879)) (node (lf 104576584816600607743361050) (lf 17247977514) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3457297) (lf 909835981346619414) (lf 3457297) (lf 3457297))) (node (node (lf 1319069) (lf 9150566931048665137180) (lf 1319069) (lf 1319069)) (node (lf 118211393167559) (lf 9372081028500401651824) (lf 118211393167559) (lf 118211393167559)) (node (lf 1810649) (lf 6051225685288554807304) (lf 1810649) (lf 1810649)) (node (lf 3162443) (lf 8707809048879858073636) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 9463472261) (lf 3424599) (lf 8707755006783841157158) (lf 9463472261)) (node (lf 1368103) (lf 7600842271570151194654) (lf 1368103) (lf 1368103)) (node (lf 114912455614601) (lf 141296371318792) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676901) (lf 7748515291257270468616) (lf 15906676901) (lf 15906676901))) (node (node (lf 95117487743109) (lf 981891931620196380) (lf 95117487743109) (lf 95117487743109)) (node (lf 61026049810447) (lf 8855337967672552390696) (lf 61026049810447) (lf 61026049810447)) (node (lf 43435743043599) (lf 88520216494094) (lf 43435743043599) (lf 43435743043599)) (node (lf 140203907735727) (lf 1062927584632946702) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1243022086335823893) (lf 8043744265628499492880) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 8120639529) (lf 9371846805035894243374) (lf 8120639529) (lf 8120639529)) (node (lf 117112149942421) (lf 891802896977936420) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523833403) (lf 891794098267668500) (lf 8523833403) (lf 8523833403))) (node (node (lf 1286173) (lf 7527046286976412385308) (lf 1286173) (lf 1286173)) (node (lf 1564861) (lf 9298239987019668127816) (lf 1564861) (lf 1564861)) (node (lf 14832853205) (lf 108862456676422) (lf 14832853205) (lf 14832853205)) (node (lf 3408159) (lf 7748371185964799000602) (lf 3408159) (lf 3408159)))) (node (node (node (lf 581647) (lf 3178857) (lf 945864778902454314) (lf 581647)) (node (lf 89464347826477860678565896) (lf 8855274911780210950174) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 120410416455883) (lf 725157614727577612) (lf 120410416455883) (lf 120410416455883)) (node (lf 1117024664621449416) (lf 666609713483513868) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 2080514063) (lf 5829855753602429288464) (lf 2080514063) (lf 2080514063)) (node (lf 3288703017) (lf 9372062974519473537064) (lf 3288703017) (lf 3288703017)) (node (lf 122609439694991) (lf 141298384551958) (lf 122609439694991) (lf 122609439694991)) (node (lf 111225898279995991998988336) (lf 747675611656667150) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 6641530511650192507012) (lf 7379454317788934766616) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11585104751533025091626) (lf 9298276001523035996206) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 14967038151) (lf 891803996489564198) (lf 14967038151) (lf 14967038151)) (node (lf 115457138711704186097745982) (lf 882795691481792534) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 121508719730829) (lf 7379517370382741323804) (lf 121508719730829) (lf 121508719730829)) (node (lf 1614019) (lf 9298239989218691383372) (lf 1614019) (lf 1614019)) (node (lf 8523604047) (lf 127554154348648) (lf 8523604047) (lf 8523604047)) (node (lf 3309867) (lf 7748524308352129875994) (lf 3309867) (lf 3309867)))) (node (node (node (lf 110511187370117) (lf 3506545) (lf 945863682075279428) (lf 110511187370117)) (node (lf 8560118009301034107016) (lf 8043735266125826129950) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 42336231399437) (lf 1157533965281181708) (lf 42336231399437) (lf 42336231399437)) (node (lf 1639371844329504812) (lf 7748371178268217606156) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 783713206245908618) (lf 9297870661063897497616) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12550856885) (lf 7527172396562072010796) (lf 12550856885) (lf 12550856885)) (node (lf 7583965201) (lf 130852689133590) (lf 7583965201) (lf 7583965201)) (node (lf 16980287669) (lf 693635708220522516) (lf 16980287669) (lf 16980287669))) (node (node (lf 13745439023113) (lf 8043681219631762702360) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685107373) (lf 9150485882748046737466) (lf 12685107373) (lf 12685107373)) (node (lf 16711884953) (lf 108862456250410) (lf 16711884953) (lf 16711884953)) (node (lf 3449251) (lf 91267652698134) (lf 3449251) (lf 3449251))) (node (node (lf 105014032031887) (lf 7600977378459460927516) (lf 105014032031887) (lf 105014032031887)) (node (lf 117111747289221) (lf 9298276022413756923988) (lf 117111747289221) (lf 117111747289221)) (node (lf 778321) (lf 7305577260705321746440) (lf 778321) (lf 778321)) (node (lf 3522881) (lf 90168141103140) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13624369291) (lf 3416479) (lf 13624369291) (lf 13624369291)) (node (lf 130304007577741) (lf 7600842277067709333544) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886871693) (lf 1157516373229092878) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298240007368016167084) (lf 7748524300655548481548) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 114908697059465) (lf 9371783738148436525072) (lf 114908697059465) (lf 114908697059465)) (node (lf 12685058213) (lf 8855419034664868462636) (lf 12685058213) (lf 12685058213)) (node (lf 120410953375891) (lf 945844442769276954) (lf 120410953375891) (lf 120410953375891)) (node (lf 1693423836756508760) (lf 7748371182666264117268) (lf 1693423836756508760) (lf 1693423836756508760))) (node (node (lf 1270064576834273307) (lf 6862900449926877265948) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12819325111) (lf 9298239979323086733370) (lf 12819325111) (lf 12819325111)) (node (lf 120410684874907) (lf 1157536168062566468) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326229) (lf 1071965570347876374) (lf 3326229) (lf 3326229))) (node (node (lf 29140078370853) (lf 9372026939125384740892) (lf 29140078370853) (lf 29140078370853)) (node (lf 1646665) (lf 88520216551438) (lf 1646665) (lf 1646665)) (node (lf 1777873) (lf 8781343808202534502408) (lf 1777873) (lf 1777873)) (node (lf 3293515) (lf 882796790993469478) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 10000375941) (lf 3539291) (lf 909818392381833254) (lf 10000375941)) (node (lf 100067236446375) (lf 6862999530218191224862) (lf 100067236446375) (lf 100067236446375)) (node (lf 128106595131529) (lf 1157533965012746248) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908841) (lf 891787501197901832) (lf 1908841) (lf 1908841))) (node (node (lf 112711552868493) (lf 981891932828155950) (lf 112711552868493) (lf 112711552868493)) (node (lf 131403519221903) (lf 9298077839840896450600) (lf 131403519221903) (lf 131403519221903)) (node (lf 61029271330831) (lf 1157509776561881108) (lf 61029271330831) (lf 61029271330831)) (node (lf 140203773255855) (lf 693632416128122894) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 117108257235091) (lf 9298275985030361579536) (lf 117108257235091) (lf 117108257235091)) (node (lf 12416639129) (lf 8043708253324154880046) (lf 12416639129) (lf 12416639129)) (node (lf 14295802005) (lf 1157540563961659428) (lf 14295802005) (lf 14295802005)) (node (lf 68727732019293) (lf 945837293796212756) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 33537051025421) (lf 9371720694350722990108) (lf 33537051025421) (lf 33537051025421)) (node (lf 2105535) (lf 9372081006510169096264) (lf 2105535) (lf 2105535)) (node (lf 14832804045) (lf 1157552661139882058) (lf 14832804045) (lf 14832804045)) (node (lf 3309861) (lf 7231871359099246788634) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1122313) (lf 3244397) (lf 108859839004714) (lf 1122313)) (node (lf 97318121824393) (lf 7822320294045380313118) (lf 97318121824393) (lf 97318121824393)) (node (lf 120410282221707) (lf 88520081457164) (lf 120410282221707) (lf 120410282221707)) (node (lf 1117024664621220008) (lf 747674506507763724) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 43432789811215) (lf 5829873768000938803216) (lf 43432789811215) (lf 43432789811215)) (node (lf 7583703081) (lf 7600842279266732589100) (lf 7583703081) (lf 7583703081)) (node (lf 131406606491791) (lf 107762944606230) (lf 131406606491791) (lf 131406606491791)) (node (lf 132507192107185) (lf 1062927584633110542) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7822230220957683957892) (lf 7527046284777389129752) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 104466222637210) (lf 8855355988668131672116) (lf 104466222637210) (lf 104466222637210)) (node (lf 8120901717) (lf 1157536166049300518) (lf 8120901717) (lf 8120901717)) (node (lf 1056893) (lf 1044925280483049494) (lf 1056893) (lf 1056893))) (node (node (lf 1302559) (lf 7600896313666168111132) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 9372081008709192351820) (lf 1613893) (lf 1613893)) (node (lf 14967070935) (lf 141303082860652) (lf 14967070935) (lf 14967070935)) (node (lf 3506477) (lf 8707809043382299934746) (lf 3506477) (lf 3506477)))) (node (node (node (lf 110512261177481) (lf 3252619) (lf 8560235114981610897478) (lf 110512261177481)) (node (lf 163831125213227) (lf 9150566932148176764958) (lf 163831125213227) (lf 163831125213227)) (node (lf 59929625468997) (lf 1157540562351046668) (lf 59929625468997) (lf 59929625468997)) (node (lf 132507057873069) (lf 7453232280287582666764) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 927837191354310794) (lf 7600833256674315042832) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12215287954) (lf 9371846803936382615596) (lf 12215287954) (lf 12215287954)) (node (lf 14027432137) (lf 738678859909857306) (lf 14027432137) (lf 14027432137)) (node (lf 138555109834932) (lf 891794094777614356) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 119309428007049) (lf 9371864807339775852568) (lf 119309428007049) (lf 119309428007049)) (node (lf 16980091061) (lf 9298077849736501100602) (lf 16980091061) (lf 16980091061)) (node (lf 67626341195851) (lf 141301337702442) (lf 67626341195851) (lf 67626341195851)) (node (lf 3383707) (lf 115454224187414) (lf 3383707) (lf 3383707))) (node (node (lf 8191210140627843104910) (lf 9298077833243826683932) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8412634141899923931268) (lf 9150666044325327929434) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1056857) (lf 693629111150755848) (lf 1056857) (lf 1056857)) (node (lf 3227973) (lf 7748524313849688014884) (lf 3227973) (lf 3227973)))) (node (node (node (lf 42333143965709) (lf 3539325) (lf 42333143965709) (lf 42333143965709)) (node (lf 130304812884109) (lf 9297942731852075089960) (lf 130304812884109) (lf 130304812884109)) (node (lf 130305886822541) (lf 1157532865903755278) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007367613317292) (lf 909804098730672140) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 7674638256168252833928) (lf 8043681215233716191248) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416639143) (lf 9372026947921477763116) (lf 12416639143) (lf 12416639143)) (node (lf 981902380672499858) (lf 1062938033081122842) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13872528070709319761976) (lf 7453232284685629177876) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 102814874558611) (lf 7822131141761518780444) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819292319) (lf 9372080998813587701818) (lf 12819292319) (lf 12819292319)) (node (lf 999920078253801626) (lf 1157554859760517188) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3473689) (lf 1062960569982205974) (lf 3473689) (lf 3473689))) (node (node (lf 99517413531813) (lf 7379454321087469649950) (lf 99517413531813) (lf 99517413531813)) (node (lf 40136939708425) (lf 10805583994) (lf 40136939708425) (lf 40136939708425)) (node (lf 1712289) (lf 7231871349203642138632) (lf 1712289) (lf 1712289)) (node (lf 3490125) (lf 1044926379994726438) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 13221666949) (lf 3342687) (lf 945847189400862758) (lf 13221666949)) (node (lf 1384489) (lf 7379517371482252951582) (lf 1384489) (lf 1384489)) (node (lf 8560262142083443769480) (lf 1157540562082611208) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66527500509225) (lf 8707809033486695284744) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 112711552966797) (lf 1080973874818842696) (lf 112711552966797) (lf 112711552966797)) (node (lf 855780697969049742) (lf 9371873823335123632168) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 131405666967755) (lf 1157552657516003348) (lf 131405666967755) (lf 131405666967755)) (node (lf 1144046262788145326) (lf 7453223274187839537166) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 99516339658901) (lf 6862891440528599253016) (lf 99516339658901) (lf 99516339658901)) (node (lf 16711622809) (lf 9371873826633658515502) (lf 16711622809) (lf 16711622809)) (node (lf 48934106587159) (lf 1157555957124677668) (lf 48934106587159) (lf 48934106587159)) (node (lf 14020102025499227422780) (lf 84665214124054) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 85837127663781805736280084) (lf 7527055294175667142684) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 2105533) (lf 8855392030659290234956) (lf 2105533) (lf 2105533)) (node (lf 14832738461) (lf 141300801159242) (lf 14832738461) (lf 14832738461)) (node (lf 3408169) (lf 8707610884998695272474) (lf 3408169) (lf 3408169)))) (node (node (node (lf 4899282953) (lf 3211631) (lf 1062964968028782634) (lf 4899282953)) (node (lf 101716168319113) (lf 7600977379558972555294) (lf 101716168319113) (lf 101716168319113)) (node (lf 129206509461643) (lf 738678858970333196) (lf 129206509461643) (lf 129206509461643)) (node (lf 130857723322570) (lf 909804095509020684) (lf 130857723322570) (lf 130857723322570))) (node (node (lf 43433863667727) (lf 7600761199080276983824) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879702673) (lf 9371729710346070769708) (lf 11879702673) (lf 11879702673)) (node (lf 8781650092566125265038) (lf 111061479538710) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9445818464106941382832) (lf 7748524301755060109326) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 47830836387863) (lf 7600842268271616311320) (lf 47830836387863) (lf 47830836387863)) (node (lf 8389107771) (lf 9298239976024551850036) (lf 8389107771) (lf 8389107771)) (node (lf 8120901657) (lf 1157552658723962918) (lf 8120901657) (lf 8120901657)) (node (lf 2105597) (lf 91262283989014) (lf 2105597) (lf 2105597))) (node (node (lf 34636696870927) (lf 8855274910680699322396) (lf 34636696870927) (lf 34636696870927)) (node (lf 178125984563269) (lf 9150666037728258162766) (lf 178125984563269) (lf 178125984563269)) (node (lf 14967038159) (lf 630578722809937928) (lf 14967038159) (lf 14967038159)) (node (lf 3359031) (lf 7305658340891777351716) (lf 3359031) (lf 3359031)))) (node (node (node (lf 900812294115631236) (lf 3449251) (lf 8560235117180634153034) (lf 900812294115631236)) (node (lf 59926403964965) (lf 9372026940224896368670) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344827939109294114947084) (lf 88520082276364) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057823949) (lf 747674512145039372) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 44533509398537) (lf 7527055287578597376016) (lf 44533509398537) (lf 44533509398537)) (node (lf 1387141674337476628) (lf 9150503889449974857772) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 16174948497) (lf 88521021145114) (lf 16174948497) (lf 16174948497)) (node (lf 17114800311) (lf 1062930883167830036) (lf 17114800311) (lf 17114800311))) (node (node (lf 7969822190145161560200) (lf 9150666008041444212760) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4228341807) (lf 9298086856935755857978) (lf 4228341807) (lf 4228341807)) (node (lf 67626072694811) (lf 141303082745898) (lf 67626072694811) (lf 67626072694811)) (node (lf 3326221) (lf 891820483057057814) (lf 3326221) (lf 3326221))) (node (node (lf 270365) (lf 8043735265026314502172) (lf 270365) (lf 270365)) (node (lf 5302198343) (lf 9372063002007264231514) (lf 5302198343) (lf 5302198343)) (node (lf 1827033) (lf 909801896485765128) (lf 1827033) (lf 1827033)) (node (lf 3211591) (lf 891802894360690724) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1207006484530069517) (lf 3441023) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 1062952877965025420) (lf 8043618178033072422952) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8707800064226900869260) (lf 1157536164438687758) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856700463) (lf 6124985643284297842702) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1269907) (lf 7600977371862391160848) (lf 1269907) (lf 1269907)) (node (lf 1564855) (lf 7600896323561772761134) (lf 1564855) (lf 1564855)) (node (lf 51132995510293) (lf 88521021800474) (lf 51132995510293) (lf 51132995510293)) (node (lf 16711884985) (lf 747678910191550484) (lf 16711884985) (lf 16711884985))) (node (node (lf 120407194820755) (lf 9150296715071022415900) (lf 120407194820755) (lf 120407194820755)) (node (lf 17114325151) (lf 9371864833728054919240) (lf 17114325151) (lf 17114325151)) (node (lf 6241869901) (lf 909835987185123398) (lf 6241869901) (lf 6241869901)) (node (lf 3277083) (lf 1071972167417741334) (lf 3277083) (lf 3277083))) (node (node (lf 125906229469349) (lf 7527046288075924013086) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729259970569) (lf 725160912994074632) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925315) (lf 8560036922513145774088) (lf 1925315) (lf 1925315)) (node (lf 3227987) (lf 7305793449980110340134) (lf 3227987) (lf 3227987)))))))
set_option maxRecDepth 524288 in
private def p31118 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19de8ac81f08127024c2eac7410e7e182c36a409380e61cfc3a186730baa00dc320873d17621d0439985f50bd6178c1d583a9073e0e5c305866d227a18ec369867713b2024c09589070362078c15c84cf01fe039c8448769054a12f43a98b15173a213c33f86ae96b31e1443787728bab1cfc3a1867304ea1d0439e8bb517620ea41d28b59049e2a6430d860b0cda18ec36a8db10baa019c59c4b598e7e1d0c33980730c821cf45d887330bea178c1d483970c2e180c336913d0c7619dc4ec8093120e078c15c84cf0d66213c3a9876901c602b415284bd162a02e45ce46778e7a1cfc5db87330bd6178c1cf839703be16341a5872310ea1d4c3c581a102c20cdc2bb8b5902ce2eaa2eac73f0e8619cc32087410e7a2ed45db8bb10e660c3c15b861b0cee024c4ec858d0696459439185d510e61acc425c751109519de3a0873d176a1d0c5d8861b056e0c3c33b86410e6617c41d583a5120e028c26786b310921d3c42e86f70a6e14fc5d189570256057a59cc73d0e7e2edc2f585e3073e0e5c19b857716b21c2c5d546778e7e1d0c33986410e821cf45da8bb70e6617c41d583a51672026400b89d90cee003c0af89570a7e462e18891648cef1d0439e8bb50e862ec430b861922722dfa339c6770bf619ca59cc6410e821cf45da873f176e1d0c5d887330be217ac1d583a5073e462c009820103f2007459c8a9902be06d4185861b12ae276429f9164a3170ea41cf8278a30f0ea41cf9187040246260078282a30f0ea41cf800d230a07dc02f808304fd46161d49183873e09ea609cc1718260fd461151818dee101443087e1909a1f828bfc02122fb0054127517b87520e94123824d002600323d2c7550f4945e62f883ab074a056a8bbc7410e7e45d630886d2a2e7181431851718e821cfc369516f836645b6037800ca2d7022c00651698572133c07351678572133c35951658696163437b872322c7216c8b0c86f10d9457e8ad83c2a2bb0b7436a515b8fba1e640fa51598f2e455e40e87daa2ab182c30051538f7a217c438477b8eaa1dea8a8c7410e7a1b9a8a7c5170da545360b3914b8e1634028a4c0ff066d451e1e286d2a28b357c62d825d1a35450e2f583ab073e06d407c81b2a283357c6d9828b1a8144fe6c8848d1b75428e30990a2974f1d0c3a08ba70c862f5a89ec7430e7e18e4336513b8d8636da89cc5f50be2006c0078420a26f0404035800ca26b1b0c6d35133a2660cfc19d8994a26726341a489c287db0ec41f6418989ae0622885c5e30e7a442a0bdc3970bc6075a0bbc17b02ee0032898c5db0e5a21e4410512f876a14c2896c1e706a20dbc1d6512b8c12082a0c4c3c50839061e0c48007030d443e1d784d30b72448488785f9085e15241ed46c18e86136c3604c4b9892312c1d651298bc617941d65127878a165c23e51258c4a1802891c7430d8144862c7859107b5447e21784baa23b1f1c1c6511b8d4a1a1a887c4d3221e17e288cc21d0489445e1d783d8a22b1cb487bd0f70719444e0fb824ea22318b4373510f881212ea886c3b10019442e25d84bf0c7a1a6a884c0670141441e3aa882ca20b1bd4881c74f10b944062ed878510de208a3d9c86f0f6543fe31e8600a1fb079c2cf809f036543ee437880690531d4c41485daa1f31624324826908c21edc3fbc82b0fed43de3e2887990f621e287acfeb0aba3f8a879c86f0f7543c63a6885b0de51df642b877c9a17343468583aca1df14dc2814c3f988230fc1d650ed85860d540fb82789a43348469183aca1d707a40ae85f1075943a63018600a1cf0d5416183ac82b307a40ac4c9b9932326c1d650e59a4a349c1d647ad82e21eb412b50e385d20b523d6c77f10821eb284ec429213a095a290c2e905ad05760f4815c8a3f148428f85da9ddf144427a47c190f61f0222ec10301f63bba212c42508b9438639b858d071a068c3e390df90de1e1286ec73b0d62436e1c6884b109a1f2a86cc7370e76193286bc6130c01203643d880c8ff321ec3fc50d58f4e20ce4338832a1a7427421550d184aa1e9c3a288330ca1433e178820ca19b1d0c39f873d179219f45e050cb85160a4463950c98bc60eac1cb817f03a9431e2f585e3020603fc2ba50c587520e5c31e82a09507003c2424a8187520e7c010801b050529f63a18741150629f430c8a808f630a2412c474b8e961ec2861c42d2183427412c50bf802a00323f5c01d00191eae42b87ea8e8f1eac0f887470f291e663a58798a17b0ecc00d846b07b542ee3a2879303e942e60fa90b7a1561e9a3fec7d30ff942d60c8816e90072074401480190822002859c01b001942c60c88112a15f00b401a8c7aa15b143436950ab90ce1e4a3acc8670eb142a63a0873f0a221b4a853c0e900ca034a852c0351b01428e3a0873f05d21b52850d09b0859427e84883bea13b1ebc84dc81d0fdd4266226842aa12f006c8425095889a424e21583c321231f9c3e9c8670fa5423e3a0873d0a5a1b92846c26308a2422e0c88080a113003c2ff9084a10f097c68f508580ca0032841c44d078542063a0873f0da941fe16786d48fbf21a43ef507d90ae1eaa83dc5310dc941e6323864917b132f60188035197941de668828b196941d61458258a0e7356c1458daca0e30c04373506f9b4e0a2c69e506d89960adc30e86b0a0d70ea41d28215048d) (q (ReplayFast.packedGroup 6 0x2f6a601cc030e7a1d0c1158963115217d42f885e307560ea41d28397015a076452f813f03722f4c8a88cb519ba003400c800f0036091407a8bb5122a107405b83e7178533760338ce123ba337265ac7430e7a17ac1d5839f05a203ec07f8b410362325c08389ee995f181c3174c03a3b632bc3a1873d196a47746328c03165a41dc65cc4b50d3d300e6578cb523ba319439e874311520ea41d28397054212d41f486990c72431465c840b081a33241268c03044a2aaa65cccc1199a17d42f58cb908f6113404651dd8e861cf41d48397015a0a2414f8b2ca3b732f465751d98e861cf42fa910b0d3d2ce659c80e6a3af185c37a51d583c2055407391d38eea217c3b251d18bea17c41d483a5049a107c5da50a98bea17ac53590a90c16473e308847aa39b182431751c9851e35123dfc87b0f7d0abe2f883ab074a005c007815e84570ea41d2839f072e43ac00787430e7a22a4115800d07560e942f8815b0e7e1d0408b81150dad08ae1d583a50be2056c082873d0e86178c1cb806503b2297c115811f13dd08ae0ee8065006e01cc39f873d0e862f9c3a08be50e660ea41cb858d069646c43c2874d0f3e1f1c8e68af723922aac18782af071a0da41b08b2d22a22dc414f820f059e08ac0f78b40a3931cf43a1805900a62e4448a82b12391473639f873d0e862f9c2c681dd00e646c43c5875310ea1e143a687630696019401b873307520e7c1cb80830116245404684c901ce0aac15a8b2d15560a7c119827b2397190439151c98e861cf426681df0ec617c41d280e7006e010c0ae8962a2031cfc39e874317ce1ccc2f585e3075631a4039808b01120194033808500d22bdc4f7817b122a0d242c68a5f099a44048e3c57717b547161278763006e039a880c1df02ca16a488081a098d31d0c39e85f50bd60eac1d4839f08fa10dc036806f08662f6c07981b302f62f0c48a89ef14be02dc0b28c68a38320ac3bc5073a382470c1fa90731a7d470e6998d51051636328e0cd4d1af60a2c69551bf80da00328d0c61d234146f63a1873d053a1a6a8ddcd871b2e12346d651b18696068a882c0fd09e5304e8828c131ad60fe46b951a38e8246c2549c7430e7a2a4c30c91a295271d0c39e8a931721444e1d483a522252fd630d8bf4a3731d0c39f91b78c1619ba8dad1af104145be2f583ab073e45bc09851b38bb61dd442f88248ecf1d443b351b18e7e182c36951af90f61e328d6c5f10bc603f4298479385d61b5a3a2c7450f2607c28a9c233232d29ae53582eb01f629ee18082d694d7041404687410e7e1cf439983a9074a428c17587db0baa46143028bb1048e36ac6a08d1b04462abc5588a7b14d616241a0830b0e46454c16f519b8e821cfc8cd51ab80ce05ea83dc7410e7a17c42f1907aa33b020c006510598260ffc8824bb18e861cfc39e8bb1233a2f9a3edc7410e7e0bac36a4749a2e213e41e087db0e921e5c8d4d15d03e5469e17585d4a34b03dc48a51a38c3e2aaa023cab10c32011a549c61b1525047e3a0873f0242047c36b51a1808a308a0e2c73f0e7a178c1cb83ab03b229843a08be90e6617d42f8841b190a35cc6c38cc9172e07141f9919f8bb61bdc8818824a33b191c57e519b85e2466630986d4a2b31d0c39f83a9073e09e43394bb18e861cf45d8510587ee361a5dac7430e8218dc39e8be512c62aac5c8861f008f011c6114bb18c86192457b4a998e821cfc08d81190dad241e3a187410bea17c420e862e8127145c8bb408da146024c39e874317621cfc5db808d0c8a461457148a18c0a1b52046c0932146346c0468a990e7a22843a0873f120e181436a86d305ba13e45da821f220a35dc20b83d6a20b0f0c5f5d15903e52ed654c860513b31d043a1863092af1d0c3a0823b0c61241e0498c252322023439e88a107520e941cf8397199a43ac483895700ca053c00680fb1941241e54c86170e861cf45d885f507520eac07a890705721ccc26786b310921d3c42e8741176a0e941cf839721d6255c29f83110ded023654c90a301261cf439f8bb70e862ec43a085eb07560ea41cf808d17d60a0c571864518b6309400881b513b201d44838049009618da5f5c08d1532185c04987410e7a2ed439f8bb70e862ec439985f107560e94039800f002e30945f5815f0c8a255c571853f0622023c37b890710ca0ae426780e70eab1d543b5408d9532185c3a0873d176a1cfc5db874317621ccc2f883ab074a00dc8c8801702be255c29f8311220a241c047808d15c627643229164a20b1d0439e8bb507560e9401b85f12322005c0af8957062214fc54c86170e7e2edc3a18bb10572133c8828ae3073e024c1d490a304f5441639986450d66441442451918752428c39e80930e7e2edc3a18bb1073e0a0c571864522892fd60208c2296ff06e46424a99a1462a640499184967346443b24a99a146024c39e8741176a1cfc5db874317620ea41d28ae30c8a36ac30c861b16fe2a64127803700ae01448a287430e7a2ec448384cf01261cfc5db8ae30c8a2fd41a482b30e6601cc05280e700d2019c3b18b390e9a21b438e51978c26082a8cac5f507560ea405580a900ca03d28c9c38d0f9246463a7918f90ba1bca8c6c5f507560ea402b80f6a27b18243a18741046a18c25d1c1010019024e3a1873f07520e7c3398093173b428c13c4b15877e) (ReplayFast.packedGroup 6 0x2f9c1a5858d03be08ac3a08be50e6617d42f885eb07560ea41d2839f02b604940828b41033e1e1c3c5874f0ea61ef443a82e10e4607b432082830615173604987430e7a17c42f585e307560e941cb816103aa297c0b28bdb0ae6475c4b190a902b5140e049873d0e8617ac2f183ab072e140c0b081d514be05948e345038e7a1d043a18be50a6e1cfc5f38093069616340ef822b0bea17c42f583ab074a1e4c4b1815b020a067c3c3874f1012140c1db847d14d5024e39f873d0e862f9c1a5858d0e822f942f883ab074a024c0b08757006e17345e6879312c630e40ad47938a6e077c188810902aa2d640cf4773802200322e6c75701261d0c39e85cd17b615bc037816102461cfc5f3834b0b1a077c11587330bea17c42f587730f2614640828a6b033e12143c586410ea621d439147938e861cf445490be8ee715bc3a1873d115217c42f585e307560e9400180f92192056c28c8a5f12c6184409f8bd30a621804206843507ad1d5e04987430e7a17345ed856f00de058411588a90bea17c42f583ab07520e7c07b89150ee62f343ab80f92192146452f86110c0218ec21d843504fe2f0c068808d176202dc64447578e861cf404981610ee61d5c5e647738e7a1d043a18be507520e5c1cf83a521d6258c188853f0bea0eac11580f7122a1cfc5f3834b0b1a077c39985f10212201c0cf874d0f0e1dcc42d874f02aa1bdc40480430c2e140c5c883b708411d5e39e8743012601bc454800d0e7a1d0c1d48397073e0e9487589630bea0eac11580f7122a024c2e68bdb0ade1d5c5c88043185a1b0c60f47578e821cfc2fa85f10bd60f2c2108519025a22822e6c09300de1cfc39e874317ce0d2c0c788a90e822f9439985f10bc60eac1d483a5073e0e5c2a887570b9a173c2d285a90b462f0c52f8bd303b202b406280cd095624545968531055604040c5800d23be1e4c875896323a20c4430b86f50dce216c167874d16821eec08382de8f27077c39e87410e862f9439985f107560e9401b801101ca056c3b289630e9e0c448c747578e7e1cf43a18be70f262dc438587568f27024c0b087430e7a17c41d583a5192e056c3c98963020e2d041679150992f024c61cc06f01fe058439f873d0e862f9c1a5858d03be08ac45485f50bd60ea41cf8105033e1e2c3a98875187209fc57b800d003a007c2428caa98731cfc39e874317ce0d2c2c6873323951e4e11587430e7a17c41d583a502b630d461c89628eaf024c0b084230e7e1cf43a18be706961634399856510261d5c435871e812708ac3a1873d0bc60eac1cb81d514be1e4c5ed81650b5230f4049896322a230e40838b411a021cfc39e874317ce1c2c1678b7098731cf43a0874317ca0c4429f873f17ce0d2c2c681df04561ccc2fa83ab0752067c3c2874d0ee6208c0aa85db006e03748d240938e7a1d0c1cb85e30756075452f81650e7e2f9c1a5858d03be08ac39985f50be217ac1d2815b020a067c3c58a6b0ea621d43918641012612123c9c73f0e7a1d0c5f3834b0b1a077c11587330bea17c42f583ab074a47943c9896302b604140cf878b14d61d4c43a8c390e451e4e39e87430e82479439f91d7179a04243c98c96a3cb1cf43a183970bc60eac0ea8a5f073e058c19b8b70a3af1cf43a183970bc6048c1d581d514be17ac8eb51e18696163438f90f1a1e221b28ebc13f17a613a42ba517589d21462655c39f075209e43a1873f011a19cc5d891449873190424285eb0bc61844856857482471cfc39e874317ce0d2c2c6873302461d3443691cb187245d439e874304560e7c1d490a305062bdc1318caaa2eb1cf43a181230e9a21b439f8be7069616343998722a203040c0064c39845630e287cc61507b12aae32085f50bd60ea41cf806f04fe0c2e2408bb101190b8618582e0900f1cf43a185f507520eac11580f7122a21b440387850e7e2f9c1a5858d03be1d045f287330bd614dc3918641155646c42818077076e12148c84aab8e861cf42f883ab074a0414084815f12c5048e39f873d0e862f9c1a581df04561d045f287330bea17c41d583a90ee6216c0918b412202258c29f831102a6054401b810901ee2f3448a804100862aac5c8917503da07dc57b807521f2475c21050f985620edc1e2808d099243e28bac73307520e948eb824ea2031cf43a181231682216c454874117ca1cfc2f883ab07520e941cf839702b643ac08a8011024a2f34535853723c20c3c5558059172200348ba9100a3c31cf43a0874323c62f92091c7730e7a1d0c3a08be523c2258c8f28537179a045c11587430e7a22a42f883ab074a056c0918a6b18d3145c634800c822f17c41d583a5022e056a8f2c73d0e861d045f2830b10b6478e39986f2a3c30c2c0ef853f020e0542115d1df0455452e0b2914aa3bf1d0439e90708f4321343d050ad8e821cfc85651dd80ce00323e4c38d02a61f243bac85f0ee9476e2fa83ab0752031c07a51ab8bc60eac1cb80ff03a945ce28c86d6a0ef005c07c800c99bb1f241c64cb5875601948d54c038bd60eac1cf8173036108ae39e8743180632d4454822b001a2ed607d8bb50e821cfc2f885eb0dae1b5430881030a312ed6168915084571d0c115874107520e9400c800f048a2ed48b99138996b1cfc39e874317ce17ac2f1839f072e01940338069066e15dc6488b710e16))) (q (q (ReplayFast.packedGroup 6 0x3f42b981d517c229842c18165033a33d43c2861b10de471455842b394d601c400b807307621cfc39e812305c2001c0348089010a0acc57e874d0e9e140c1e78d5b04be34623a7c613219d1d3630287da8a070f3c8d38daa879f1cfc39e874117d2024c1d483a50c3618645588b97049e0164175812e8567024c3a0873d0e660ea41d283cf13e2265c46182b3069219140f184cf0f7621b4439874d0ea21d8c42387b501ce459c13480370c2e186c0f6824f13150f3e535810501261d0439e87330bea17ac0ef858d0696068c09387870c8219143a7847b15f620241db851721de2baa170c3b100e2005c07d800c824f16348d888070e45048e033907680e31d0439f850300e229ac48c8611229d032e3a1873f05c20232038c39f0bd60eac0da8503019601c41d88123024e246430887410e7e03fc36983cf0019049e1d583a50be2056c1cf85eb036a1d0c39f873d0bea0ea40468673176232846668c5b024e258c308898301ee30940a788b493070ec400a840d07ad258e5d88da519421cf42f885eb0a3235dc27d89e100f62baa091c503019601c43a1873f0bc60eac1cb810111fa246404686731762316c6bb844f1b3215bc0c2812303b124662fa85eb08fa121431d91b891fb184485648a989f21b4a3f5c0f90fd522862c6834b0e46067c403c8750f1720ac3c547c7881a0182065c39f072e0cdc06547bd879e12123c9c5f50bd646e43008611090919be33789eb138a05a44c1466f8cde28d40b28b6c84cb33f43528cf484570ea41cf86130c160a0a095cc5919ea064464f40cb819601c41d8839f0752428c13c85eb075606cc3a1873f0e7a178c2bb8575218e003416c82eb025602343398cab17621e4c4cb412b8bea17ac21a91b9090a0f4485640cb8bd60e7c1d581b30e7a178c1cb90a3025608ac5b680cb138908ae1cf83a9214609e42f583ab036601c41d880930e7e1cf42fa822b17c227ac579866f0c8a32ac0bd91ab228a048c00691a3079e11f2115c39f075209e439f873d074a0e5c0b389f3132e1c2c6b38c6104ba3482095c39f075209e439f873d187a33846808cd904ba2bf4579870b1599048e1d887410e7e17d42f584ab088611242fd863b07d21b4c08fc3c50909032e0b281d5146901c61d4839f173a01c2064c1691a0103062f585e30aed01c6038806d023e17ac1cf83ab024606cc00083b10e861d0439f873d0bea178c1cb80c10bf61b4c09586410ce611f48938577066e42b41f480c30192032c11582650f8e1ef46298c47187a315c128855d16d91ef604987410e7e1cf439985f107560e943de815f00ea246448d88fd116a186429d918a8f8f1cfc39e8afd14122bcc8a58acc8f7b17c41d583a502b60172132c73d132e099412889c4825701b41d885f50bd60eac1d48481011a04ac5d880f70186366462d83e9089e10346bb40c180da047c2f5839f075606cc39e85f523721204046812b17621e4c06180c1134a024c39e830b1b6619fc4ee40718bd60e7c1d5812303661d0c39f85f507520e5c079850300e204ac21b843308720c2c15287c7236e1ef23e3c5eb073e0eac0d980930e7e1cf43e389f30c8a265a3e3c3ab02f617d41d480f301261cfc39e87c70c8a246c5998bc900ea02e461847c781261cf45748abf14122bcc33f816519f91ef61d48397054a17d41d580f30e7a357c62d8c891b660a3c47189a500ea2afa095c7430e7e02343398bb102551e4e67c8c5b03223282132c0930e821cfc39e873307520e944f889f31186265c4e289832266078c26782b90c8a0d843c9898b0f7621b4439874d0ea21f1c42387b5071a1acc13283110c2e18640f68925049e01644e647bb8e7e1cf44f987330bd6178c39185810aee27aa3c9c61b061e1d5e86d86b28ea7024c3a0873d16ea186c543466f82ce058c52d422b8e7a08ac4d245cd865a095a281c3a9073e2e72185c7430e7a1a62115c73f0e7a2ccc593914d160d048e2fa85eb07560ea41cf8aab00de01ac079811f036a048c046812b21464562095c73d07520e7c62d827f0253049c461807b11b9049e03b8079132d048e2f5806f0bea01ac3a1873f0902182c09191270252049c3374129876217d42f18639097a0fa2093c60b0762197430041238bd617d4093411f8bea17ac535848108fa145c8d14093824608ac39e8743012627bc8a1839f0bd60eac0da873f11521d04092811f18d21b5a08fc73d0e86024c4f7839f045617ac1d581b5024a047c0919143115217d4095916f024f468c24041258e821cfc09381290dad048e39e8743075608ac2f5839f012627bc53581b4812708ac39e87430bea0eac1d483a5073e0e5c091812501ee43ac48a89630126023403b8bfb029e29ac61a42e18ce62ec462d40938bea08ac04985eb0902190439e87410e862f941d48397073e0e9409290eb12c60c4429f873f17ce0d2c2c6873306150496049873f0e7a1d0c5f3834b0b1a08ac3a08be50e6617d42f580370a062f3409289630a7e0c4417091910ea61202170c1df0e7e1cf43a18be70b1a0d2c01b8503179a173417081a104560ea41cf807b15ee09fc39e87430e7e2f9c2c6834b006e140c5e6812512c61d045f2853f06221ccc3a9c641061743c439142e18f0a1d3442d873d0e8600dc2818bcd024a258c3a08be50a7e0c448f141258b9a024c39f873d0e86) (ReplayFast.packedGroup 6 0x246a026c74100aa014402980470e86015c318404980aa00dc0288617008e067439f873d0e822fa445680930e861ccc1d585eb073e000c0079081036a27cc0ef804f172e18dc265853b009a01244b3891b06220ae437b885d10be1d9442480e722ce01d4320918715f9013e39f873d073e06742f583ab001e06d44f981df002600dc02886170e822fa404987330752013c025896712360c4429f82b9099e1bdc42e885f0eca21240739167019701d4320828315f9015602985f50be20154065841d02570f2c8bb40cb80aa0e940288047075201c44ec8019010b477c122405580a61cfc39e874117d20eac1d2819d0be2057c4b3831100a2185c399853f0dee217442f882503c2011c45680930bd60e7c0428071081601541f38bc909821b4c28c84e909d62f8400685a500ce176c0d8858313e5021602985f10bea178c20e88fd010714c402ac7410e7a1b92029c74100a2011c3a1862e80a3067439f873d0e822fa404983ab0be20e94029815f12ce020c39f873d0e822fa41d583a5033a17c4029815f12ce14fc188839f0bd601440da80730362019c02388ad01261ccc2fa8421083e44e41db800d02f22f8437986d30dca216c1e283e710de2edc5e487f3098e15fc2124053873e06742f583ab00a206d40d8806702c2011c39f873d0e822fa445680930e6617c42f183a5006e003c00681770202300c0bc8b7714c22f840ad836103ba16a44b383110a7e1bcc36988590a3221ec1db878d00a607245cb813f081a032a028c73d0e7e06743a08be901260eac2fa85f1074a014402a815f0842259c041cb970c321d3202ac0510e7a1cfc4f981df0e822fa404987330bea17c401b851f062214fc02a86190c362e5c558841b00ae01c448d80730572133c59c40558e7e1cf43a08be90a3e14fc188803700a227cc0ef819d115a1ccc1d585e3072e327c02a86f70212218c5e8882b0ef2054c041800f010a003408084ed03aa33d45f0816514c1021639f873d196a019c0328a6116fe33d2041c0830e7e1cf43a08be90a3e0c444f981df033a014402a8d73193e22b42fa85f100e204ac62c841b1b0e04040cd8b9707e20714035907122f5020e39f873d0e822fa428f83110a7e1ccc37b885d10be21240ce805100aa35cc0a680930bea17c42f58ab1056e040c041807118b2106c6c38b9707e21acc320845b090a2eda041c73f0e7a22b43a1800f00b60034041808515fa19cc115451f8e7e1cf40ce83ab0be20e94159c15b12cd015639f873d0be217ac28c82b317a1014639e873f033a1d045f480930e660edc0288b970996186429d8055006e10143f1882b10c61bba02ac0930e7e1cf43a08be90c32327c1d585f1074a057c61186f112cd014639e873f00a22d0c4f9819d0e822fa404983ab0bea17c41d2805502be107c4b380710036147c8ca91131562186c3a6cc9f18461bc60a78cc88a3f011c3a0873f228d015639f873d0e822fa402a830f06222ac402c896680ab00dc39f873d0e822fa4049873300aa259c29f851f0c362ac402b891b0de6024c26782b90e7e1cf43a08be90a7e077c42e886310be20ac3b2877901ce055403b8109176e0f145e8451f8e7e1cf43a08be900aa259c29f840d006e23f40ef819d01261ccc2f885e3193e368c37b810910ba218c5e8885f10560f144128779176e054c263858b0a3e032e2988bd480ab00dc0ef80470e7e1cf43a08be901261ccc02a805912362ac415c84cf0c361bc442e86d310be0f143b28bb700ee039a029c4cb0c3214ec8c04051808e1d0439f915c808f1cfc39e86130c16011c8c28afc808f1cf439f874d0da22d0c30986050196011c0288611033a22b41d585eb073e1d4402981b10f0b019c5d147518e7e1cf43a08be90bea17c41d483a5049e10845588a930ea1014e06586130c0a011c12d860b0c2217d42f5822b08f601a4050873f0e7a27cc3a686d1168606743a08be901261e145cb86191a32327c0f781071562014c4b3474d8c26181406580470e991e1630986050196011c39f873d0e822fa404980570e9a2ac4368861b16861d460f78d188457096c39f873d0e822fa40498bb7232a02ac3238dab0c32186c5cb80571561032e308819d0e7e1cf41d585eb073e08ac48c81b515fa2edc065807b13e5011e39f873d0e822fa404983a9074a44e4157800f172e259c12780468e9b0144309873f0e82040c302860b0c221cf45f488ad012617d42f89185001a2bf43a6841b172e186468c8dab04be356a3a6c0510e7e1cf4456810309ea17ac2f180710a4701a4033857680a31814308819d0e7e1cf43a08be9012617d42f885eb0a322f4415986190c362e5c558841b0842016402b803712ce246c02882b90126133c39f873d0e822fa41888537033a22b41d585eb073e01c403991d5021227cc0d8850380ce0f3e07f800c8567327c6b984fb1b45067639f873d0e822fa445680930bea17c42f58a6b033a0acc3ed85fb0c22182c302879308f6106c00b8069172e003430c80fd235a361c6d18cc90a462f520cec19d04561f6a0ceca6b07520e7c0ce846f233609ea170c6050c01067639e873f14d6025c48d809f13e6022c00b8073115a0b8483b874d03390b863a0873f0bea17ac13a82f108f6145c36b419d8126133c15c81e3020a1cfc39e874117d222b41d585eb0bc60ea41d28397001a)) (q (ReplayFast.packedGroup 6 0x1bca38ec7370e39039e0f180e681c7078c07146b38e761aca0aac1e102a905460f0815082a707840a9471f8e6e1c7a391c7370e451c6e39b871a8e431cdc39046af8e761aba3e1c82b0fc51e4641587908f071f0c3c1476f8f861dba3afc7c30ebd1f3640e87cc8f0320743c0476d903a1db23aec81d0eb91fee42687fa8feb21343fa47b5909a1ed2412c85f1049203e42f880e902b21bc40a47f390de1fca409c87b10251dfe420877e905f215c41b475b90ae1d6a416c8691061209e433882e8d8b2154362482590a61b122edc82d0bb5208e41385da904320942ed481f9046176a40dc8210bb516d640f85b4903320642da47cd903616d21c6c7cd07191f2e3e5838c970b0ebc84b41cb83ba072a0e3c1dd038d03960f180e4839b07740e6451f8b72147a029c01b00a513061da84c0839307a40e44b83804243e2212c3af084908ae1d9822a880b0ebc202474f803a1d3a024c1e300912e0639d916696ff004c8a94b77876a44125bac3af224106262a4818896e3135c8934b618cfe433207bc1eb01ed03d60f580f48363079c0d843d7875e0f5a079c1eb01e506ce0f381b2888b0ecc22241d983ca07620eac1e503a91afe3a186be8d7b1d0c35e46bb8e861aea35cc7430d710f6e1d783da89e70ed427944f1876a13c25afc73b20d90f4e1d783d287d70ec41f543e987620fa227ac3b509e913de1da84f688830ecc2204449876611220adc1e902b5110e1d98442888f0ecc22341d383ca074a0ebc1e503ad1cc639e87308e531cfc3944b5d86b243f23e7c38d0bb6441c3e74b598b3e11ea3e2c7c507191f461c687d10f9d2d5e25a83ec854f019407480a485470a8c1c982a6969f13e41e0490792ae241a3dcc87b0f712d0e1d982e09683007c0064b398e821cf40498bc70c322e12599ca71091a31fa596c5f10bc614c2593c67b16d9238e471898b12c52c363618d929613024c3a1873f1611258e39f873d12c52c265ae870517812bf68438d6295f735446ad83f51a99293652680b512112bde1d585f5075203d400780f293e31d0c4f88af70c3e186c5c04af78e861d045df861d17052bae2b78448957b1d0c3a08a6f1636186c58c4a9f81262f1c30d8a9e95172aac6d841b58e8206d24f8c7430e8227c253ec741151629f2546c74115192a8e3618dba94eb0e7c1cb833694e3125455e8d8c94db186c6d841b5836a29c453a861914d92a365498aa30c322a32566cacd05120a446b14acda392349a24ac493092a360255ec48f1b352ade5b4861b14fd2a9e3a0873d01262f7c30d8aa6956317ac2f18577020215c2557c7430e7e024c5ec870516cd2aae3618da295431c0c4d246f18e861cf437847bd8bea17ac3de4a9d8c86023254dc5610859047615783ab0bd60e7c08e4a938e861d045c38bd70c3e2a820dac7430e8206d2545c61b169d2a1e12e8256934b1d0c3a0873f134927be3a0873d01262a4c4f7861d172929de361906e94e3186c30e8b0c94d71cfc39e8a7914ee1c0c53841b5965229cc30f8b0a823b04740da4a5f8cfe1d0c39e8b5d0cfa2d82524c73f0e7a2c7c58e8a0f8e0a1c0c86149f3806a35124f8ca9b153a186454549ef8e821cf45498aae938b1d0c3a08b1b1632186458447ef8fde20743d7896704b120fe434883e934b2f8c554861f171d262e388870b008d259e3878709008d258e4718bbd0e0a2eea48ccba717b924566d9848d1b11238e39f873d16b62d843818b5e91bf1c045b548cb8e7e02345ab870316a522d62268ce48ed31cf40238b270e162c1a0bdcabd0cf62ada064c3a9015a0e5c15284230bd6178c1cf83370aee03240bd8aff16b60a3c3c9417b884617ac2f18577075602b40bd84930f2628b405f8b008193108c2f585e30aee0eac056817b0e7e1cf43c6828f09261da458f8b1d162e1c1406448ad91fa364a436c26115b9217622882610f7521261fa83be901331741308db28fcb31842288db68fb70c842a887bba1a6095a33fc6810cfe024a3c9ccfd0ac236ea3c6ccfd065a36ea3bcc8df11fe02fc465476b816e02e450847698e861cf45268a490cfa283a3a8c6c31aad1d365d48ba50c8a2b6a37bc08d0e861cfc5cc867b15b219145cd46f196122e1433e8b808ddf077c084830d02a91b3636686008d631a1c214909b108506361da818d09ee170c0ec451f89a2447a276c4d70b2217e2265c73b0d61131e0f381b48983040c27b413986961c82099c139000604ca212c60d07ad101630683da87b3176c8da81cc87ab0f5447182ad12290f5615c82ab16590f2e00e912a8567077c1a38075034508be1da80fd1ddd08ae03484428393151c0ad41c59b5a0a2c69f419d87aa0f64306848083371d0c3a0840b195d05e633b83c082bf09e423e867281970c3c11740558e861d048e6405388d601a405140518a7e133c15c81e30c32010c07384050ed61f443f2404f909e0136415876880930ae426780e2808f014430b8047033a1cfc39e874117d21d0c39983ab0bd60e7c02a804900a601340da89f3009e259c188853f0dee217442f87651092032c8c686308197077c01b861701261cfc39e873307520e7c48d805b0572133c8b382410196039a027c19d22f101360ce873f0e7a0eac2f883a5056601cc02a803700a2185c39f873d0e822fa4049873303c20c4429f86f710ba217c3b2804d22d2) (ReplayFast.packedGroup 6 0x17d48b785e322d212e45b085f116161bc420f87490e821cf41438219038a35243808a9e850f0a3c143828d0bea45bc2f1916909722d8401b83b70c821cf402b805911c21c040498909127e133c039847701ca02343b185890fe6118249fc7410e7a1ccc2f5839f01262f1c484895903c6133c07283110a7e1d940268775071a05541a58105098e2772470c28b051e00dc39e83a9073e2cc46488d490cfa429c1198c6104f2348c12e8ae88d531d242fa85f122de178c8b484b916161bc420f8015075e19043a187410e7e1cf43998b1f16322c7458d8b29157a1aa402b805911c224fc0f18311162e313c57f833f06c61f4443b871c989f359c1d7839f072e0c8419b825902ee03fc3d789a11776426c630807708512c5e39f8b1d0e7a2c7c1cf83970e0a1c0c57f8b1716730cdc558818100192ca62fa916f0bc645a425c8b38961745a42fa916f0bc612e41f78b29091a2c2c4e28b399ab629246d84b0ba2de2c2c6ad91df03892c2e2fa916f0bc645a425c8b61165212341f78b0b07f22ce433e870116631d0c1d4839f1ace30b4147828b19223524853823318c209e4691825d15c92ca61f785f522de178c8b484b91b0e2ca44e291df23852ca63a1873f0cfe2bec30c809316561c046c84afb8cfe1d0c3a0873d165219ec59847498bea45bc2f19169097217c420d87490de22bec587cd971b020fd46b74afb8e923164627848d15f635cc5878db095f717c42fa841b22de178c8b484b90e921bc46098b0b138a41cc8c08afa989f17c42fa841b22de178c8b484b90e921bc46098d871ad6462c4e2844f0926313c8538c7a98b317c42fa841b22de178c8b484b90e921bc462c918e95f717c42fa841b22de178c8b484b90e921bc457d85eb051e462c63b83f51909463e6c88d7d07ea36c262cc5f10bea106c8b785e322d212e43a486f115f6304c3a185eb18b22c3c8c58a49092631ec853847d011a19ec588518b8be217d420d916f0bc645a425c87491b0e2c2c3788afb18260a3c8398c7b230308cc8c04b0f8be217d420d916f0bc645a425c87490de22bec609848d07ea29240e28b0f051e08cc6429181a14e057a62cc5f10bea106c6b58d73091a271459c870116c11d268b4916f1af6366c6c68dad07ea1d2468f8c59077e1f5c3d5842b1b7645ee383870d008d31663a1873f0896113c339827518b91d268b78d7b1b1a0fd43a0873f0c1631643a44d458e821cfc8d4415f8e861cfc2fa85eb07520e7c0af4c598446087c10c8d44957f45e40bd8abe989f0ea41d2839f072e316462783f5189545e633f87430e7a2b9433e8ae8a2ef18ec034846f08892c3e10c9072961706d433f89f08de31d0c39e86f10cfe2c2c33d8b0ea2d3182c1d9863b0c0134fe3078600844b30a46d682251a89308e10c8d3f22d2308a69fcd051a32347c684828b0369308e69f8c230446302a69fc221045234fa8b7c7430e7a18e434d5169801e017a8b3c63b088945960b981d4a2bb180c4ec438983c6208c41087670eea03941c48154a2b30d440d951538b1e15da8a7c02107ad453616086bca2970a8c15282bd0435450e00d911698ef31d463b85f8a26f035c068912b857e03da893c02700623772664c48d0851331e6648cc7075944863af87f0a23f03ec77c51138e3e458488e51078c12090420990cf04120fa41638eee97cf096c5f34785876a1e12882c3b5226d43f60ea80d698af0d5415d83ac98ab315c62a83ac99e333c467783ac8a97152c0ad50f9858e1af287bc0ff166543c626a83e8a1df08d410c50e7a1ee1cba870c7ab08550bb61769196a1b7006484250d384c201fa867c6090482104c31950cd87de146c1f54cd999b21fc2864c10305b5431e12a90bf8e962112859c00f001942b61e184f909e902ae1428258814f02ac00080a6a153040c16c509f8f2a41f412b509781460aec1ac827a90d30fbc43450878636091a83bc01b07ad41c630883d6a0db1434279800307b503ae07580a09ddf135435e4da38d4a188a6c9c18503ce06ac2fc4d278ebe1f7267ac3ed07d6121c1f78ce5a13e10a266cc74b04a932d600a840d222d32be18887ce9957101c1f44ca188160fa264fc22103e1325e147825498d31e441c64c3da16e095261cc3af0c0e180261ad091085130c683e8254983f0a2412a4be985ba08325f3c21f04112f965bf823305de086410d837507592f7e38a865097b70bb4118919690cf18544334bd78642095a42dc85b17ab458438f4bd388ea0f6a5e8c0db00fd21a643483e89793113427d83c2978708a40f84bbf8a36121c1f6485384ae07d41908852977b1d743d74bbb80ce42ca5dbc29d04312ec61f483ef077d2e8e10e821b050a087c5cc4b9d87de121c1f44b998e8e09525cbc7970f5e2e425cac7d7105e19425c8c1f1170f095410f828504312cce033801b075e0032575c2dd1143096c106487b90522202437c61500420f6a434c4870851219e010820c90bf103402e485788a210a242ac2dd03e9214e16e82d8831b04040c6419d875e0672426c73723c1049e0ef812690831cdc8b2483783be4382418c679166520ae0ef88a0903b01bc57546ef8a721bba3e3c0150f8d04e639b81388fc70c6487346f58e721bd20d0c1df0341067e0ef819e8347077c0d1472d8e6a1cb2397c7350e5d1cae39a872a81c3078c07046f38e72)))) (q (q (q (ReplayFast.packedGroup 6 0x2cac38180c11645032602c85f522de178c0478071097a0fa407f849507622c5c064915106021da2060d08f0ae1023e02a87430e7e0e7c1cb83370182023c4c5870316de19f4582408f8e7e2abc33e848b160101c624a805907621d0439e80ff00d6003403880d3211e4544372830107ce023c2f585e30ae21254038805522de0ea41d28019001e09148ae8a8b184606d4546867d1541023e851815e80e317d41d4807102be004c07b40718e861cfc047405580b2423c1cb839f0e920cdc8a882cf0bd603fc24a805907621d0439f85f100e201ac006805507d60324091917281931d0c39f85f50be217ac23e815f038a19ca02ac059076203fc035800d07520e9418080c907ce015400c800f048a45743f94055892a1d0c39f85f50bd611f40af867300aa07e43f9c9ef1515032602c83b100d600342fa83a907d203243b4804b01ed01c607f805922de17d42f184bd07d20c043b480708f27458440f476987620ea41d28067001a44e400c800f0c0609144ec47498e821cf43a486e6811f023c04886728e931d248b780590bd6178c84783010ae229dc3b4474980b2423c3a8448b8cfa122a3a2d0a10f5d12563a0873d0dce01648b7908f0602066c54585eb0bc615c424a46a9961a367a24ac4950bab33540188d48892b066c36183a9074a34f46ab90a320de345c123822314d506762fa85eb07520e945c1917d0339122e3828b2482372bfc3a1873d02362c1a1eac3a9074a0e7c1cb90cb091243920e2c1f900264574210411b8cf62c0a064c5e3072e034c06a808380d6075202cc0c922de36344f9916f22d203246cd8d630e821d0c02c86030c6218bc2fa85e3097217ac1d4839f072e44f468f808314e2323408d8c5d231a09e412e80d300d61e4c3c68577066e2b1a08dc0c922de45a40418a71191a016430189070bea178c25c83d4810745bc0648059227a347c301890712ae45a46cd87410e8618c410f85f50bc612e41d4839f023609e423b801b07b60f5407a80828237358c3a1873f0ce6112c23b842918ba1f9c12e87448193016430187430e8218bc8b4873f07520e7c064811b082e071489e82790ce606248d141c580b2180c3a187410c5e45a4064811b082e071401a84258052302a0e2d16f00b2180c3a187410c5e071406491690236105c24585f50bc612e4212448b891a34cc0138c1689130a3c1458c6e884b35448e18a491b21046e3a087430c0618c431785f50be21074120815e81931d043a180590c0618c431791690bea45bc2f184b90192046c85390af00b2180c3a187410c5e18c4064811b0bea45bc2f191690972429c0e283a9074a0e7c1cb8d3321ca1234637828f1492352208dc7430e7e17d42f883a9074a1074122847704ea19ca064c1c500b2180c2fa916f0bc645a425c83a912ae241c23b801b07b60f5407a80c91aa231ec6c88495051e2922064c5f50bc612e424680838192006c1d78083177503262f1839f072e454c19b88e31ace032464840838be217ac2f1839f000e028c08d81b10202020a1eac065170a46ac06b41c5a2d201646c08603006a34dc4ab80291835036e3a1873d157d01663a483af0c1a18043a4805922d2036c629916f1b36354c30685f50bc612e40e2865d07aa0a2c8bc8d3704a2097452f8d15043a0084167820c87ab45a402c8d9f22de366c6cb85f50bc612e43a1873f07aa1bc44e28afb0c32024c3808b2a87ab1d240e283c5234507168b4805901b636040e28219071300d469b41c58e861cfc33990ed0ba9036e8b791690e9201646cd8d531b0218341d785f50bc612e42f8801b08ee0f5c20f8d9f214e31fc418828f162d01668b781c51b5a358c3a483af0bea178c8b484b907aa00040038059191a29c406d80c917760e2410c8acd15790e268b78c5d22d229c46b185f50bc612e439f873d07520e7c6dd8a49159a08cc68f827904ba2b9c3808ae880b30f54003916f038a36b46c68d630e9217d42f1916909721d0439f87330bd60e7c0568b8500d631740d98cfd084a00dc35487f300ae016453a8dbb0f261e342bb8963137a2da45b5894911d6122c244858d032214fc1c447f39ac61d0c3a085eb0bc629d43c9878d0aee2adc5b346a9a2d245bc6b187430e8217ac2f18a750f261e342bb8b6716d218645a54425a2de01ac2fa85e322d212e41d4839701ee075406a42259b5a358c3a18219044a29d4547878d14f9036e6468dad1b1a17d42f883a9083e30a407a842507f211dc47880db18b90f568b781c51b5a1d241d785f50bc645a425c85f107520e941ea8c8d14e21aa400680150042107c12789f08d53358c2fa85e3097203fc06443d5a2de1d2430685f50bc645a425c85f107aa429c00d8477083e0f5a1eac5f522de178c8b484b901ae034c1d783a901ee005435441c58e920ebc8b485f522de178c25c85f116161bc420f8015038a124c33f848d18f60f5406b86a9a35600321eacd5122d245bc2f585e3073e0e5c0358ce9227e15dc19b8561065a2c02143c2330431071635487490bea17c48b785e322d212e458586f1083e00541d787410e7a07146ad8d6707aa0a1c54f43d59ace1bc439e85e3072e015c02c828707aa02b40ec8a4c87ab1d0c39e83d516c200dc1cf839718e6429c069893f00d60d7c19b8a5e850f2d843a1839f072e19f43818b0916722ee20e2c6a90516) (ReplayFast.packedGroup 6 0x8123a9c09114fa29dc2178a5f0e821cf437385fb072e0e7c19b8091096218143a185f5221632446428749042a1d4a53eccd10962319253cca2b143a05144944a77812217ec0fc84ab19a200ac646478d9b761cfc39e8d630f1a28b45198a758e0628d240ec61304f502462fd85fd073e0e5c40e833701210c2e00683e907a2121430291388123184404842058f1a07fa048ca75012207fe4b38d66812329d4854908f0bf617f440e810306161e342fa85f10122181420d40918bfa0154048918703fe01a485941ff8bf60c2c02a85f50bd60ea41cb8485088a000403682a501e6036c02f81ff13e502462f1839703aa17ec18580550bea17c42f583a9074a0e7c0ae8091090a09fc222806d054a036c10289f2812317ec18585fd07520e5c0348445001a02440688605054a304c3784a758bc60e5c2fd85fd103a075418580550e861cf42fa85f10bd60ea453c811b054a01b40688449088a12140748091001a13bc1f6841d14ea29dc5a64a798bf60c2c2708cd111fa297e0198d8c8237297c08d4a77969219ec5a84a758c0a304a539cac91596190c562422580d211ac22242058bf60c2c2fa85f10c1207fc102841b00c2304c378822493b309ec05049cb878a0f1c8b848fda11e369a355c0550d5622b66c4803319991aae0ce861700aa1d0c39f85f50be217ac355907b11fa11ec20d86ad0c8e19245c746ad8e861cfc5bc864516f91aae30b85f50be21aac4f8841a891301541d4839f050a45e413d827f050e429c24446ab833a1d0c3a0873f0d561ab45c988ad171d1ab639e8741033a1b944ec86ad115a190c4e58b7a8d5b01543a185f50bd61ab423d8d6b089a2de2355c19d0e821cfc36a8a750e861aac4568b8f0e021d0c4e58a7316f122b60ce87410e7e1b5402a83a9073e186c53b8ad5115a2a4253bc7410e7e1b5402a83a9073e190c4e58acf115a2a224e5c74100aa1cf42fa85eb08f61b94356c8fd16591aae02a87430e821cfc1d4839f171a2b4c5c986ab0d5a09fc380864300e62dec04f8097139623e42c6834b0e3e21cc3b3802f01c529d602a873d07520e7c4f788ad15ad27666c08033198121563a0873d0dca1cfc2f885e30a6223f43698b4f1add06764ec83ef033a29cc3a0873f07520e941cf839707d2121c53a87e7214642ac6908a6b10aa1b5253ac4291b3d29ce6cf80551b6e112c45590770fc929c62258983115529ae02a83a9074a0e7c1cb8db71a42097c6b34a4d97aa207a4f9d14513e634241308c4093e7097c1318c4693e323f483d49d98c2e06743a0873d0be2178c372918f11fa14c24c5c8790e59258e00989629157367c2268d7c833b06740498701115523c602a85f50bd6445c1e9801b090122d645a8cec915706743a1873f0bd6178c4788571115523c60ce861707de269439f874311e2259c5b748f18e821cf4373805507520e941cf8397066e477c1678247049a004c106878504fd22ae8bd8bd889d71c04049419d87de185c1d483a5033a1c044f790a307f3477c12343b980aa1b0c8478da4833b18641f7861700aa1d0439f85f50bd627644f8825b0772191c5d9847b033a17d42f580550e7e1d045d9847b13ba1d0439f873d07520e9437286e711e22f744c58b73059e477c1068246877327643a0873f0c3222ac1dc83ef0c2e015439e8a4d13e6423c6c486010dca0fd41fc8d77184a06742759089005e32224f9c0550e821cfc2fa85eb0902316c5d9844f13e635da526c0550e821cfc2f585e31b4a15c42ad8bdc93e727741eb49f18e7e1d0457c805507520e7c36a88ad83ee09ea1dcc61907de185c02a87410e7e17d42f588ad161e35bc23d83b107fe306c1f589f117660ee45e788f122f62f724f8c0551b321d0439f86450c862b7c0468703174e2ac447891870dad27761d483a522fd06761d79143033922b636188ac93b30fbc3a0873f134a187430c8aac938b0fbc1f44963846608224accd8707520e941cf83970066331a4abc3bf0fa61e9a49fcb151a11238684785eb0bc615c202ac05507520e5c47086391213477c15048f18bd6178c274857091c323c48ef88e120f523c61da915491c718e430048a999b210a23a9c8a90ea5238602a87430e7a0ea41cb82a1053e18e425a86988ea71d4c4c58aa691531d0c3a0873f1152262c3818b6f16e6186c54248a98e7e2abc454861b154a1c1453f48a98e821cfc5ee870516d120c61cf839722911fce3808b888ed336b41fa8d8c8e931d0c39e83a9072e0a8414f84b10d311d1e66a849580563242245d15b077d0f56255917683f31d0c39e84a90d3101563058054838b477c8724059a3be34f202ac0550c7601640dac3b10c0103261d8915480ab428c02c87430e820ea41d280550c0627643178413048a023e180821c80ab428c02a8d231ace023c02c87430e821cf41d483a51b6203246a482470516088c0da8a7314f219ec55e815f87ce1b92064d0a307520e9410c824f0c161254851815f001e016410c821f00aa348c6b3808f07621d0c39f85e3072e1804064844b0ce6096c0f8879520fa09541478c912112019407480a322ca033a064c055092a35f48518d2301921f743cc8d4481931d0439f88a90785023e02a916f1b7501c63a3825680ab01548b78059211e44d202ac08f00e201548ef83d480ab016402a85e30e861cfc2f580c90cf6)) (q (ReplayFast.packedGroup 6 0x17ac23d8a97061e1bd21d5c0550e7e17d42f585e30802100c1db847b17362c4c54b84bd018e0114482430b83de08140e283dd03f2016402a87430e821cfc39e85f50bd62f8c5e08aa9061e1b941f38637171e269429d8d970dea21843f0830b239e2eba185c4c5089a10020f7c18d03f207bc35286050c8617d402c85eb00aa184423d83ab011907be2198611040a07140fc8613012618142fa80590bd6015423d87430bc6423c2b881ef1ae636c42268703174907be2f580590bc6423c2b8873d0e821b9404985f500aa11ec3a1830b0e0635f44558d23175a2a540f7861f077d0c2e3a1830b177110ce0e28059085f423c354430b87ce2a4a102c611031a016402a87430e7e17d42f5847b040a0234185867b175d081630285f500b217ac02a847b031a08142498487038a07e430985f10bc60ea41d2839f072e11342288c7718960fa40329139084203a48c280a4861706340fc85f500b217ac02a847b0616024c3098487038a1d0c54a83e907de10bc3808d22885f17d402c85eb00aa11ec3a18741175a024c1d4839f03de0efc13d8d4d04be2b720f7c30f0fae20bc3278701069207bc59b86d1173e161429b871f22c61bca1d5c7011b6108160c68487038a07e430980590e861cfc5f98d15040a011c33d85af15520fa41f783ab1ade1d0c39f85f500b217ac02a847b175e114c22b874117c60c3c21784f90da20f0459f87d703de20bc326442f8e7e1d043a18be30e662f2c29b83cd9052218c37943ab80b2181c2068d970452306a102c61103f2063402c80550bea17ac23d8205061719ec54e4205812601643808d9e838b184c1cf83a900aa09ec02c85f50bc612e40fc818d072e071468a8d5304be242406d41c58c260e7c1d4805504f607e40c687430e7e0714246913f1aa2344412f8205008e19ec57a420580b207e40c68605040a46ea0e2c613073e0ea402a827b00b217d42f184b903f206342f581c522f22d8432491cf0ded0716309839f0752015413d80590bea178c25c81f90e861cfc0e28a6b1ace2b9c5728643115107161d483a5073e0e5c8bd89672186354401a81c483f3015402c85f50bc60ea41cb8d9903f212e448a8d5f061636dc4848a48861701541428219228109961f783c084a30a1424390c283f301540bbd08f02ed0636302809180aa36cc02c8d9b0bea17ac30886131af611ec2268091154623f2048cd7b00aa36cc2fa85f107520e7c20d876904f61ab45674059812217ec02c81f920f5016602c8aa3031a0162101c017034a03e409b4059812201640188cc483ff20bc327418d8d8606320ebc0930c86011a0c6c18d03fe080c6b3867900aa178c1d4839f072e01bc03680691a02075c19b8c91054a318413f828f04c227ec55981691575080e2fd81ff0122112483d84ab0e8d07fe04885eb0bc615d4037809101fe477c83d8d4903fe00b464841ff8bfa17ec02a85f50bd612ac1858444836f01b406b418d80aa02440bbd13b1b4902468478055115a0634048908f0d4a18144ac409183fe06dc048839f072e05dc19b8203085e09444b3908f1509094602a87430e7e0ea41cf8b6f16aa192440e8ac8840706dc0bb810309ea0e5c1cf83370da242a20bbc5fb00aa17d42f5806f0ade04041d5818502ee13d41e691df090a1d2404a80ce83ff063433c80910bf601543a185f50be2178c1d483a5072e07fc101825104ca07640ea80c5019a12ac2b781010756441427a83d10f7a003c00c841d0c0a093c6098c23151d09960c685fb0e861cfc52e82650ade295438191df1ace352414584ee84cb1d0c39f8a5d073e0e5c19b8d010e0a28ba128c1ff031a19e4128860504c90946101818d0cfa1a9412885fb00aa1cfc2fa85eb00de15bc08083ab030a13d41e691df090a1d2404f8a150c8a27ea128c18d0cf202442fd80550bea17c42f183a9074a0e5c0ec81d5018a0334255856f02020eac88284f507a21ef404e800f003210743028d5b1a32093c12f8c2314c5080e0ff818d0cf2024402a873d0bea17c42f183970126011c3218645011a10bc219820303b207542558101220a13d41e887bd013a003c20e860518262b5a101c093008e190c046864500aa1cf41d4839f141209ec13f809f0c120994080818483ff015439e85e307520e7c1cb816103aa0cdc0ff8093008e19145048203215107fe2fd8397073e058419b85e303aa063402a87430752423c2758a2f03fe42a42778251140a080e101827a89df1d0c5448a1289d70e5c1cf8161066e178c0ea873f0d4a2a1427586051ab513ae1968701146505de2fd81770755081635284ea831b02440c68a7d0bf61d0c39e82050d3632342558a5e840b17ec544418d840a02443a9843d0bf606341d580ad0f1a17f43a0873d001a13bc372478d80aa17ac1d4839f002e006457b81b104f6029a102c3a9073e015413f85fb072e06341d583370e861cfc39e820523be1d2434d8db31ac6202453947538bf606341d58091073e0e5c223806d066e1d4c2548a8923b11d4e2f1839703aa334467e8c8d03721e321d5c06f0ade111a0c6c0910ea605dc05684ab0962297c53e41778bea17ac02a8091085e040427a83cd090a10cc2fe83ab0bc60e5c0ec818d030a026c0bb4753812217ec3a185f514ee1d4c056910b1513477c3a44a859b2200cc66a42058e861cf48ef87490d36) (ReplayFast.packedGroup 6 0x1cc023873d11860d2c2c681a10f0e100688186f287f317d42f5805502ee023424080730126011c32280850e7a265c1e8c34b079f16340fcc1a103af1e2c43a871e812b17d42f5805502ee023423d83b7090201cc04980470c8a01643a0873f0e7a027c04a893b11ba01448a38ad6823317d42f5805502ee023423d8481003601cc04980470c8a057c1d8873d0e660e7c0b081d7036202245ae8095141224ec46e800d03ba06e40dd83110572012408c804d15820d141c641d782c217ac023808502be081439e85e3211e15cc0eb855d13d62574188853f1099075e0428da882ef01540bb815e811b075c04640c18e861cfc0608adb15e2190c57740c184b61d0c39f907903f102163a0874300b2030431883a90c5e057c20983a5214602121d5c059210103060af908f01810a9e010820881831d448bd815f0bd6178c06080550e7e17d42f582a708f60eac046870117510eae153820502be0eac1dc844d0d8635c2153c15f054e423c1e842a780aa0ea41cf839707f20f3c0fc82a7084a09fa1e7c3cf0802272c02c819d0e7e1fca212c83116660cda200c059079e06743a0873f0e7a02348a38b8a87a3057c1e881d707710f461e883f98772057a1e8c20500b21d0439f873d07520e941cf839708a21b0c62a83d10e021b9c83f8b6a87a30ea41d2839f072e0cb487b8cf0879f2aac1d5d08f02bd0e26196825882bf32f402c86ab12b20e241028d330e821d0c02c8631072e0e941cf83a921ca057c120842482bf01546a080590e861d0431783ef0c62087c1d483a51a0a091412f841702be34aa1c4c05913e2241a187c25f03e1081602c8205085e1aac6cb87430e8218bc02a913d1a2a0fbc318821f1b32354c12f81f10f2e455c42a42059a6e10bc85241ef8e861cf465c409b80aa17d42f5809b090102465b5816313d1016602c81ef0bf61d0c39e80910d32081463f84b5237a0e246c0420580b207bc0158cc083df08142fd873d0e86024434c84870d360a1430981ef115210a43f78a6a83df01640f78611055d07be1cf83a900aa184c13d820503de17ec3a1873d01221a6c1428699090e01643a0873f06161844302830f089a075c45a8d731a1a283c1d5825f22722bd457c861915a90c3e30286110e7a17ec3a180910d32121c34d8285040a0c2c0f780550e7e0ea41d28d771b56346c67c83ab001e44e41878c25049e283c11483ff15210eae2fe8502861f0ea41d2800f2272093c4f7430b8ac20cb486142af80aa22ac6db42058c2607bc3088d4d0bea01642f5805508f608146af85fb0e861cf4048869b0d3217c4185800f055e476c607830f079e19144a989030086010435683ab15290f3e39e85fb0e86024434c869b23b617d402c85eb00aa11ec39f85f112aa241402180410d5a2a5c1d5c62508410c3e607839f0752015413d88d5126e010c020893e861717d402c85eb00aa07bc185861108f6019c10285fd001a1e146ab8d6710622ac42ad82a68617081402a80590bea17ac2f1839f072e33846b38577066e15848e782a78e7e02345d487051195081602a8d5f089a18446a641f98e861cfc3a641ef83f218440f741f980aa184c02c85f50bd61204153820503f10a9e02a839f07520a0c39f89f315c1081602c80550bea17ac2408701011907e62fd87430e7a024434d82850d32121c02a8db71ace318413088a883df0ea41d2839f072e07bc2288c4b089a07ba048c613012107be02a8d77089e316a0c6c06b079d057e2268b1481230ea4048815f074a18941fc409182be02440fd82048123184c02c80911aa601546cc8d9b0bea17ac68a825f03de473c02a8059012236646cd815f07520e943028d97049e1a940bd81f9031a314a0f7c5f50bc60ea41cb84bd054a036a0c6c05500b2366422d86111add05ee00782a68123181402c815f00aa1d0c2fa85eb07520e94308861308f6093c12382050122357c6d98d1b1aee05ec4f98c5b1746113c835808d156a19f456e417b80aa36ac6d985f50bc60ea41cb800f054e063425e82a50de10246309861102f6347c0488d7a82f707bc352817a83df184c3088d19012235ca0bdc15f07520e9430985f500b217ac02a861108f6081412787430bc60e7c1cb809303f211342288d0b1a9a312c12f800f054e12f4152848902f5024630985f500b217ac02a861108f611343a0873f03de1b5c16e8091011a057c10f81f30f2e1e5484d882f06161a9433d842722f636c2185c1f904b6193a0f7c15f0c26087c27c81ef1a3e358c12f8677210507be3088613040a13e422685f500b217ac02a847b03de07e2102c3a900aa460a0fcc15f07520e94127805900aa1d0c2fa85e3072e2b744f9800f054e12f415286f70cfe2c420f7c5f500b217ac02a861108f61134046867b186a420a0e2c7410e7e2ecc3228ade831b01542fa85e307ea0ffc6c48c2507d20a9c25e415f83f20c2c0af818d0d4a10cc22686050c2235ca0afc1ef040a07143a0873f0e7a0c3c1d5815f17350eae02c80550bea17ac1e3847a861f07bc023818d061619f4102805900aa1d0c3a0873f0bea17ac2f18637061e2f145d98aad165e2e4c25e847b07a2031c02f91a1122d0c3e0f7805900aa1cfc2fa85eb061e473c5be430f831a07e418586a503de011c33e86a7040a07141ee80590a760eac3e188630c22016402a873f0bea))) (q (q (ReplayFast.packedGroup 6 0x11c2fc4119808e0eb206dc401034103061458b0680b3024452c405582ca270a023c1190e821cf437386e512ce1b0c8bd8047076601648ef8601218a015485180c080ab477c02a83b91a8200d46c440c1808e01641d98601073e0ea402a827b0e821cfc06080db023a41fc08d411d808e18f457e40db808e01641d986010c7a1d0439f80db1b4e1b4c36a84e9059e2b1a060c047086210ec0604119a3be175204dcbeb078102563118be70c9d0216119821a808f011c0428cd48127006c23d40518b660db4898404780a2112c0238177010a057c1d8820500b201543a0873f0be217ac2f183a5055e1f94538801b02ba30b41ed8093029e3294091850f1a0215dc6d4855d1231024e3a187410e7e257c321896480a3428c023808502be016402a87410bea17ac1d483a5073e024c23d819b04f636c4535819d15a61034127805114d1024e1cf83a900aa05dc02387430e822eb413d81c480a336c461682291a45011e0af80550bea17c42f583a9074a011c049819b003e2a0400d8015004201440ad848101ee025404d8177010a31841318d2281371d0c49b88d515ba2fd45324095808e024c00a801b040a05dc228802517f5024e023815f211e01643a0873f0be217ac36986d5025a1462028c19b13b9011e0238bb500a1021e4e98a4102c62d4a023c047010e02540494099958a263c0b189fe8127024c0428c6100aa08143f285eb0bc615dc68085f5090205dc1d4839f072e09fc6b38337018209840448169158902560428065092902264b48a0302ce27f2043c5eb073e02540d881b30112021c04c40898bd602541cf81b303620214680804702ee1cfc04d8119153201440328089192206e450386471489046604d85eb012a0e7c0d981b1010a340402381770c86191404c8065011232440dc89fe813717ac04a839f036606c40428d01008e05dc3a1873f013201940448c910372297452186491409026654c8050812b011c04980ff00a1024e0bb8085040a01542fa85eb07520e7c033806b1ace09fc24080f30fca3184648826113fe2354046c0b7016a22a2023c15f0762178c1cb81d903aa01ac023808d02e60034042873f0bd60e7c04d811d012a0abc0498955098e32940a7800f185902562f5839f003e006c263408d811a178c1cb81d503b201ac0af83b1012a03e45a04095811a011c2f1839703b202142f883a502b6329404c814f185a005404a411781d2017204cc05902be066c0428db1033a05dc3a1873f07520e944b089510c361a9420689331b76093414e81ee812b178c1cb81d503b201ac8d58050811b023402385e3072e07540ec806b010a015439f85f50be217ac1d2847b012a014407c810102b6329428c82af12aa04245d040958bea17ac02a847b008e178c1cb81d503b201ac0bb80850e7e17c41d282af1afa024c0ad8ca512aa04240a783c3185a1f5c0078013105e318469182630ca1024e0bb808502be0ec439f80170fd602646308d2304c62b82046c047010a015439f85f50bd6023423d82af13ad023602385e3072e07540ec806b23561d0c39f89ed02ee057c1d88055001a024c54089d70c8e2652023c5e3072e07540ec806b02ee01543a18047068a0d241a591ab00a20254049808d1502263c04bc64313250236042805507520e7c157898f1352080413d40478bc60e5c0ea81d900d6011c04691ab00a2024c04a808502be081402c8055012e045c0cd801b025636c43f2819d138d045e0b08177010a1d0c2f885eb055e35f44ea89d30c8a169c2c0898f0e3e21ac409856309c20264652851909f6274204cc15f076201541d4839f002e1fac141409791c2057a04ac5e3072e07640ea806b00a2024c0bb80850e8617ac1cf811d024a131c5c2800f013232941578c2d029e254c3228936812701542fa85eb09022e1423d408d8bc60e5c0ea8161010a17c41d2858d011a024c0ad408d8b1a178c1cb81d502c205dc042820500b201543a187410bea17ac1d4839f011a120404a871f10ea1e2c0cf81a10212043422889531286191449b828303ee18c45368930812b428c2f1839703aa0764035808d00aa17d42f584810b1a0584042815f07620ea41cf82830e3e21d43c5819f03420eac16e80ff001a08140bb8451010a348c13181f5126e1e5c0a79157185a0f0c00a8d7c812704140eb819e811b16342f1839703aa0584042807303f10146886815e808f178c1cb8047022e02540ec81d500a20d2c0d1405180aa17d42f58177011a120409080ad08f60edc00d80730126011c322808502be0ec4102873d0e660f3c04f89250232025c0f0853f02fe04042678051009227ac21787551b5215542ed43cf8e7a265c6018b84834701542fa85eb02ee0234240816100e6011c04283ce824301542fa85eb02ee0234240815f0762048a08bc5f50bd601540bb808d08f6120400d80730126011c322808502be0ec402c873d0be20ea41d2839f072e43ac0ad840d020a23c408b812102320d2c2c681d7034504668b58996812b01542fa85eb02ee02342408073008e021439e8119012a0fe41e8892487f300ac1fc4097932e025c461442f8b1a16144e683c513c10fe604a811907f110960d0804908031d9c3c443f98a7e0c442fa85eb00aa05dc046848100e6024c1fc8097084a01242008764884b14fc18885f50bd601540bb808d0902) (ReplayFast.packedGroup 6 0x79c456866e916303943b387ca915b17b41ce872910aa20c446f48ab827a0c1463481cc90ab07940f387110e0a0162418c1e503ce1c0c02ac055146508966758c3b08a233da091c46b0036089422385d502460f5a404c23b0436018431a83170345043608683c28fe70e9c1ce81e703d627623f7c25d03e11fae0188035004e37720f1c1df03c601f23f2c28f0d0d1f8e2e181d48fc3144c28a811a8f7b11a4223479d87d6134c1f6479ba172095a3c6c44709a21122049c0a7014216440494789881a0faa3c3c01b17a50c4e07f82d906260b6a3c2c46b08850f461b7820d07a2465a3c1c409222d1da631e84488ecb003c842475383c216e4223475185f20b8c16a474d83d6079c1ce85f70bda0e9c23d8749814e1d0c13d47478006028a3a1c1eb03ce006405147418d86363a39fc2e9232d1cf62f685f70bca17cc63b8073001e10845fe83ff00751cce0f581e501a11bde0f581e50de312ac06846d184422c52360c7090ca11ab667383f718091aae1fb803a8d531be436a467f8f56109a109c2e90db507f66a783f71819051e0f581e5019d00ee0f581e503ce07a400080030cfe07f400c8017001e00ec45e88b11192051c084810711e6239436586cf0da223e447d83110a7e0d2c2c686a90426061447b81650342338c6028cd70f0e026c88182290de91aa60f581e5119207a445881e7117a0e8c1ce83a7072a23d409f8ca9180232dc04d821f045218d4663414783fa005c0a38c928d431dd466e4147807607ac0f288c903d204ec458403b83fa005c01d800f17fe0094649414186961c7a01dc1fd0cfe05040f481e51256079c490800f0006000401d8183128e058c0a3403b8002000c00c8017001e07a40f2892b03ce248401d8185129e05940a3cc05004a329a01dc1e903ca24ac0f38921028e0b74086894b04262534350892f029200ec60046a183d2079449583a303d60e9c12282d7042a033c49e80b50d372ff40128c62828f0c841d183a703d2250416781471952300434d821f223207cc142879520fa0964658469b83d224bc110821b1959051e0f4894503ca051c4954677804a32da0a0c1fd001e19fc0a08c11029e32da0a0c00103fa0064007869b028201040fe800f180105060fe80010032005c00786770d42041c08483c10fba1e640fa83470d360ad4020867f03ca04ec0a0802b028628dc50c8a1f01c228e436782cf0ec6084c51e8a2322c228ec2c6870b0e3d1a8600081fd0032003c34d804103ca079c35089708d4f1bd488187648d4304ec600469b8cee0e8c0f281e7074e026c4b88987048a1a6c10a89af027a00e4600469b83ce07944b881eb019e267405a8bfd029e318a33bcc07029e32a20fec1eb03ca1a9c46481e712e207f434d8a1f0cee1a844fb8215141a000406780b1185d1a9e33b813b186d0bce30282f28d4307ac0f4821f0082018c5fc467783d607940f381e91162248449581fd0d3619dc4a2893d042a018c497803b17f11a6e61b814183ca07a40a381411255026e0848107013507f60f581e9188607f4031802717f119de00081eb03ca1a82179c6f90c69084e2f985ed22e907f66218005000617941d183a7072a1a6c619821305e60b5c0fe82470c0a0b8437c86e70c5e1a2c3984213843e00040f581e503d219dc458892b04261a8614280b5019e30ba109c67f18920e8c1ce83a7072a009c5fc8013187e084c3ce879b22ae42ac1e0810d03e519de10f867f18920e8c1ce83a7072a0424083809b187e004c33b8bf88d370e8c1d3801d0022091233fc01500362fe40128c368cef053c61b464987fe0fd460a464786320c4c10d4637803209d4106428188260fa213ec27d07360a02312c3a107320c4c10582070c1e09fa311c06100b6150c26e811a8c3f0ae426784ca8bf30c4429f815323a603922fac0b506d207322f8c315057a085412645eb86221bca139c21d04360b5c16d8371057a0c64173811884e315242a083ea84db09cc136811884d709ac13881188bc718ec69f45d980ca0a6406783770439175603684ab088917161f686e30d3d15ce24490f10d7d158e36090f122450e7e1f483ed0a861082160c2c1073e12241f445558c7a12c4222453b8ede1f7229bc5a10361140e10d83750626011a277c5930e5113b634c86a10582448a275c3e907da04962db812489ab1a9432744c7889e0efa262c75f107512563c187f08913136c35f4483853a087223fc597023511d610483550415119e24185e908fd10ce2e2873088630d44050442f87ee0efa092c54302490fe6233840902350f4618a83b8879f171c2e486a087730b0c1a78118875b32a460083a983d607a41d443ab99b6064464c43a9802608cc02d4131803e04c21d2c5f303d617b40f4805b002a004428c439f89aa1a4416086be872f136c35c42df803617ec2068983222e0fac1f4847509a21504162c5bf02350abe2268428840b0194074800f02f6028c100c359036107e62e885d70bb21c141b1911283df16348b090df0f661c840d0832d04cd020e06a80d30b860ddc04141e188d2459a0ebc35b0cd61ca20e2c2e705a9068e2a7815a833b43cc16f419b84c2434c5de825482ef0d5c394417388ee41da0afc0a901460b1407a4047808e315a096c04717c904ae0238d92824b011c2764123808e443a090c0470fc50476023912c8237)) (q (ReplayFast.packedGroup 6 0xae40e181c1037a0e3402691c110c1052e2eb80cb03d225240f381eb11d6079451680df0eee052c1868305061229fc5a28b35116a1b7c5b3866f099e16cc0f4894903ce26f40f28a2d03b61b2c3648b630122161c29c8a4c8baf037c5fb414b81961e843bb814b03d225240f389bd03d623ac0f28a2d01be076c1c6911d238245843958a7f00821bbc2eb8b628e57032c3d08777029607ac47580df116a1cac2678b668f43079451681e706da0d9433786df16891dde0f380cb137a0794516834306962cd436480908e5707a44a481e7137a079451681db071a44748e091610bae2d8c2c3853902121f3c0de81508e334704026853d1019175e36380910b1a1c7a0a5c1eb11d60ad415c8a7f116a2d9a065c0df03d607940ed88cb0296058c19e88cd0196175c2e885390a7a14fc5278a3b14ae0a0c2d786a70fa20ad415c89f9101e2952353c1e506121b2c50d45af83ca21dc3638810850707940f3835d06c6288436f866e819707940a5816303d6233419e88cb01be076c0f385af13f2010415a830d0e3219bc4268a550e76133c292835d14421b7c52b861b01961a9c07340cb861a0ad402081e503ce0e741d3807300ea0644044815505061ddc0f687a10195149618682b500820e34292804d0e5521360f581e5119a076c2fb83a70d7a1a343508a4701aa2844261876b06be2fbc458471991960c340f581e502c6233415a8041067a076c2fb83a70e6a0d8c29287d1071a0644441804d01ce173c267872f14aa19e435e45af83ca052c0b181eb119a232c06f81db03ce1c642d78381060a0c441848a2114ae286c45a8a55099e1b7c33786e114a616ac396888110521b2446a45af8296058c0f280df03ce16bc1ae8363144219bc4108a5903ca1b7c4268a5690f717941ca873090430e742f687288d4317dc1d3868f0d7916be0a581630e3207ac0f288cd01be076c0f3839d0bee17b41d386a105560ae45088a550d7a203c33c86910d1e28ec523866f099a16bc394872f11aa21ea350c14b02c607943508a1b119607ac46681db0e320cf466e87750fa221dc41086cf10b2293a350c1db0296058c38c833d19ba1dd446581070d42055242cc10900720552410c14b067a058c06f81e511aa204638f8a58901f17dc1d3862b2245203602184cd0f8b0554395c19101cd1c660f2873b0e72295445a8a568d43052c0f28163119607ac01c88cc8a4b010415a86a102a9052e2f6839d03ce052c39489e8829707940f3897b06c2232c19f814b13ce0c4429f85248e2f14fc2f545258e6e079c0f588c101be07940ed85f70a4a185c37a885910ca21e43e882b105560ae44c889a313ca43e434786790e5619ba292c73703ce07ac46081db0bee0e9c891871713c9052e19f873703ca079c4bd836103d6230446580df03b617dc1d3814b0cde36d429291231b5e279435282b90e5621f444191610fa21c7c1848585135616b636589de8a4b037c6da81e703d623040f2852513ca190c32280871322154c61580430082272431689888aa707ac2fb85ed03d2154c31684171506016a2a9c1eb073a0e9c0f4806300ba09048c4452583ce07ac46081e9116a189c4c482f580c60104615414b83ca079c4bd88cb01be1b7c4d88145827a334a06fc1e7115a0bd436f86dd01be149419688cb028a058c4f189b1029632c20a2c1e51442294c0a28cb08a4b07940f485ed073a1ca40f581db03ce17dc1d38a2d11d62dac4de894916ca2d1439b858d069614cc2d6830506ca1be48918b670572133c3e740df8bca0e5439885ed073a1ca40f281db03d2154c2af855911be0c9c02a873701be059445e8a79145614cc410880f0a49037e39b81e503d6076c0f3896f117626b44dd813d060a0d9429985251996204440687190ef61f1440d80df02a5237e0f281e711c10bd645685ed073a1ca40f281e705ea237c470c16902ce1c2c4c048df8bca0e5439881eb03ce232446f88bd02ca22ec26784c3137e1a344db48df864e14fc18885ed073a1ca402a87370ab2154c0ed83cc91bb07ac0f288c7057228ba464c1e503ce28c40b289c080ab07940f38054917b07ac0f288c7099e130c517868d144d0c9e0f281e703d2247c0b2892885eb17b41ce872903d607940ed85f7074e07a417a9123117a0c9c51688eb16d625245b48b670e6e1bce1a583110a7e0ae437987550ef61f440df81bb10c301240c88150864f07ac0f281db064e0cac465816314ae2964466886114a922f60f581db03ce07a44de89e913ce230449189e5064e0cac430c737062214fc38bc2b923251bce43286f285eb17941ca88ad0e6217b41ce872903ca079c30b88bd064e0cac38b82f50f7f279c0b18a5685eb232c0f581db03ce1ce4188853f0dea216443088650f7e212c3e888dd1192237c0b185b10b5a06f446089db13c60bd415586970dc6266246fc67903d60794466861f055629543478a1091bb19e40f581e511ba058c466861f098629543468a4691bb19e40f581e71182187c26189e50d1a276a38bc32d0bda0e7439481e503ce23544f487171ab923560b1858d14b1232e0f281e703d224b40b1892291931ce4461c3110a7e467a45ec67903d607940ed81e703d228b44758b6b137a25245b487370b1a0c4429f86f510c2218c425861f16ce1a345ad85b1098620a245ac5f7074e18a489148ad83ca) (ReplayFast.packedGroup 6 0x319c0468cea86cb07ac1ce85ed0e161ca4482434583ca079c0c3809119fd0c3630286f90c5d0bd630286f90c6107ee3618cf083f30a2445441bb80ca1ccc24380df115105de249828f1151032e04881e503ce061c2f2839519fe05dc0658731023f047c385870514b5047e53a8a2c819707940f38187012233fc67b8177023e19141ce83a7019607e4516889113fa282c38181bb146907e60f2839d074e1c2c38288951406284452d81bb8d2a06ea065c1e503ce061c0488cff19ee05dc08f864503d60e741d381fb0e161c1444a88cd1406296c06581f9148d07ee0f281e7030e024467f8cf702ee047c32281eb073a0e9c5168891118e27f438180cb146a289c0fcc69303772074300417783ca079c0c3809119fe17b41ce872914b21c4c519414b99e2156c67540cb850a07ac0f284870195047e04881e503ce061c0f5839d0bee17b41d3872919fe052c35e817714b228cc467871114c21a84346811f019628520bbc3a70bee07942f6839d0e5202440f3818719fe052c89186bd037628b4448870302ee28d20ddc1e50e161c1444a8a5b02ef1a2c170414b945e29543858a5c828b042464a411f83ca1a344108a4a8197035406540df850a033a065c0b918cd02460a281e70122032c0b481eb03ca059c45b811f12fa133c15c873b03d2247406f81db104226042c0833f0e3e21d441485390a6614fc4bb897912fe1b2c36e896d0cde0c240fc41458122079c0f285e5072a169c337873103ce0244065816702d207942f68145067e0ce44c0817712d90516065809102d2059c0f281e70b4e19bc2d289750d2e25ac1af867903d224742d189790dba25fc18881eb116e047c4be84cf0572037c0ed90dd0c3225c41f386e31b1e087401a8d46823f0244065816702d207940f385f7074e1af408f85a70b4a19bc3468974823f0244065816902ce051408f81e503ce20844c0833f0b021cdc06f81db149905160f281e903ce247429e853f12e2052c4bf411f81960794048816902ce079c2fb83a70d7a20844c0833f0e6e19e40f588b703d2247406f81db0b9e130c266897512e20514348814b0cde25ac4bf836305560c4487340cb8122037c0f581e503b6079c1ce85f70bda0e9c19380cb12de231c2eb811f11920c440dd85cf099e130c5178a270d7a051434887290cf219bc505805506d60aac1a590e6837707940658091064e079c4b7811f119214fc2eb858303b606ec33785a7038720a443185ea83770244193811f119214fc18885d703ca079c065896f0b06076c0dd83cc837f1dec3aa87c48377024408f88c903ca079c065889101be0e742f683a70b4a289c0a28a2f037621ec34987291b6a36bc02a86450c36022430089f503f609ea0ddc617019607940488327023e232429f831103ce25bc2c180df104201541a5830c828b17dc1d3868d0d79047e2eb81e5019602440f381bb023e05142d185a714561b74337411f83ca032c0f3896f01220c9c29c85330a7a28a45158a230dba19bc0a588dd023e1b2c37086c7142e287402a8345020e0c241b38836823f07940f588c703ce25bc2fb85ed00e601dc08f8a24829717dc1d3814a837707940f588c70bee0e9c26784cd145e288c0a5c6272245051604881e503ce032c4b7858303b620a42ed88750ef602440f281e7019625bc2c1832701be07940f588c703ce25bc0a08a330d8e1b245148a1706122162065c39d0bda1ca406581eb03ce02440b288bb029626fc26781e5028a19bc39a85a9064e037c0ed80550b0236d46dc86450c861a944c689b51b5e06ec46188c8837707ac0f388bb0aa630ac0218041136618b44c240cb83d6079c04881651176052c4df84cf03ca05143378735019616a419380df03b60e742f686790e5e220439480550b0220a429f88c910fa458444081db03ce160438f8829068a14e44d386cb1371052e0f281e7028a19bc06581eb0122059445d85a9064e037c2fb83a703d21af489186790c2e1cbc43f91030296232445a862705ea26120a5c3110a7e1bd20a2c1eb03ce02440b288bb01be07942fb83a7028a26fc35e86a10d1a266c06a80b5191d05160f3809102ca0c9c06f814b0376232436f8145135906ee0f581e702ca22ec4cd84cf0e7616a419381db0a7e06ec40d91af027617d20ddc1e7073a17b42c087291385052e06580910bca0e5439881eb03ce059445d84cf0e7616a419381db0cf21a5434b89b7016e06ec0a588c90dbe1b744d689bb027a14cc1ec414b8a7e052a0ddc1e7111a16042be89c30d9a26e20a5c1eb03ce22ec26782b90e7617cc0ed85f71052206c2ed884f0ff21d54265849b01ca185c30c83dd006e107c4d940cb83d6079c048816511760c9c0f2838306da06fc0dd836906ca19bc4cd89ad0d421b7c4df88c9099e00e42fc409183ca079c0658a2d03862d9c048836d06d219bc3508b008123079c06589bd03ca28b42fb83a703862d9c35e882101220d2c2c6867903d225240a58b690a7e0c442eb81eb11d6037c0ed86f30cde16cc3978881110620a43e884c305562d6c3488b008de717dc1d386bd03d623ac0f28a2d03b61a843468b0116b60aac2d884c30f9d0c3642d86f4838707a4065894902962da42eb81e7137a07ac47581e5145a076c1ce85ed0de61ca404841518386133c15c87cf071a06540cc804d238201240dc81508387))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c74200c98b10d50f360f281e903ce247436386c9026625dc4b683c98216328a1b4c1e503ce27940b18a5486cb17dc1d386f9068b238c35f41cb8bca0e540c3c3250e61052e060814b16d1016606081e503ce01620a5c1e503ce1efa06dc0c103ca079c5a28a1d02ca26b2060c1e503ce061c66f81e503ce061c02480db018218e40a5915503d607940048895112e221c06781ca829707940f3818719fe052c02480c1064b18e48aa41cb816a319a060c5e5072a1cc406041a18c7243a2094c4b10ed1036e06080490bca0e9c1ca87310d2a036c14f830105b6002c8aa40db809217940f581e5072a030439886950d2e0d948aa40cb85721aba060c0c10092182c06581e503ce061c09488990396180432a865701b62b1a094c0c10092182c06581e503ce061c67f81e9064a04a438281a10c7218040058889111e229416c82eb0d9e325408488a283430c940f281e7030e04a438280490c1617dc1d3839519f60d1435f86f90dce0c0466d82a10516225c59286530c0104a6024860b03ca079c0c38bf10c820e741d381e912ba229c4f5860102522f842c6882b0e46041c43a8b3d0f160ba40d0807300ea09e45794129809207940f3818703d6196432d8bab014e04a461d43458e1e072e02481e503ce061c5b68b671132180431d863919d633ec33e867b21850306024860b03ca079c0c38cff03960d1438680c082970e8c1ce83a7072a0ecc1da814a86cb002406840c19136238c66d83a7072a33ec15080c0868b07940f381870e2633fa0e5c1e503ce061c0e58cfe844b14fc65741cb8092182c0f281e7030e0e8c1ce83a7072a072c31d8ceb0ab633c40fdc3012191072e0f281e7030e0e8c1ce83a7072a072c678855b19d60ecc30041cb876a18020ddc63b028b01a4237844681b7096c0f581e7014e30ec03c80751369032e1ce81e503ce061c67f81eb01b60da41d183a7072a032c0fd40db83ca079c0c38cff03d607a446088b311d6244c382891101b61b3c17581451215036e0f481eb1166079c46081e5030e239c16c810701f63252065c10321521b3c27a4091876634fa024c1e503ce061c0f5839d0bda024467b8cdf0092036c065825b04be029c1128cd681970e741d380cb04f6072c1b2844b073a0e9c065827b012207940f3818719ee036c3a1806919d61134671886f07460e541a2855b03750d96024809103ca079c0c381eb079223a4480836519fd0f261ce83a7019609ec024809103ca079c0c381eb0bda08963948cff039608941b4c3690e161c0c477436991da1c4448d422584a6072c04881e503ce061c67f85ed073a1ca42f28395044a1cc2129c5f70bda0ecc1d7847a844b02440f281e7030e0e8c1ce85f70bda0e9c1ca86130c0218f4675847b0ab633c428686d30dba13c20e5c09103ca079c0c38cff0bda0e74394804903d623ac48887051226184c17490e30dbe1b520ddc50d19e1032e024809103ca079c0c380ca81b707940f38187012201241d3839d04fe33dc66f8c3b04c2032e0f588d311b207ac1ce85ed0e5233fc38588da809302440f281e7030e032c02480db19d606ec03685648377112c0f581e7073a17b41d38395088e110c31e872919fe10cc3a48cdf19ee07ac0f3839d074e30ec13f807704c204a44c887031329036e2258cf703d6079c211844d044a338c00d80db014501260f281e7030e024467b8cdf019607ac024825b04be098466b8c3b0032028406dc0650ac9012604881e503ce061c66f80cb03d617dc2f68369009233ac240808d0376319a024c36903ca079c0c3809119ee337c06581eb073a0e9c0e5827f00e6022c0298ce301b630141e485a90aca108c05685530dee339c21787d720fa20bc12986510c9e14f40248755102d0f2604881e503ce061c06d8c0519ee07ac1d3839d039609fc0298ce306d2022c03980cb0be617dc0578c670dee339c356841d085e27243eb882f0ca2193c2c68425067a2d2a06dc1e503ce061c0488cf7074e0e740e5827f06d2022c039809d04f6337c0658395006e0ea466d840118ce0a7c05a8c1f0f4e20cc328864f0572133c07383c913462c0419f858d01b50f260f281e7030e024467b8cdf074e0e740e5827f04f60ea466d8369013a022c2008c67183e1e9c4198651006e01cc06583cd079110060f381eb00a617cc2fb81e90dee045c02d824108350f2666d8cdf03ce0e9c1ca8c67053e02d43d8899b0f4e160c41986510c9e0d2c15c84cf0342100407341cb86d207940f38187012233dc66f80cb0bee17b424d84850b46072c1e4856504ae1e9c41981e9082e24d21e4c1e9126a00541e48c0500862b0a2d1ccdf03d224e42b2855304aa1e9c41985a3002a0f24602804315a1168e0f48939082f105c01c8c04882f01b40f581e90e660174258864f082e33ec3528cf2893707ac0f281e700e6014c03480a1001e126c3788565815e319a24dcce30be617dc356841d0075072e06585a906c2108c0f281e7030e024467b8cdf0936319c0e5878f102a14f4868855380da07ac0f280de8a7b16043858564893702440f281e7030e337c0658cf7016a09543d388330ca20f3638583cc87b3090410443cd83ca079c0c38cfe86d302440f281e7030e032c1ce83a706d209fc56d8ac5073a17b43948cff0e162b821b4ccdf03d6079c1ce83a7014e09ec3a1806500d2) (ReplayFast.packedGroup 6 0x182c1e6870f0cdd021e0f3809b03d2248c0f588c10072021a070c1e903ce026c491805901c2052c1888739137a07944bd836103b6337488181e903ce026c49180e10e2e052a070c1e903ce026c49186c90d8e26ac4ef81330791021e0f381eb0136230407080e50ec221e402689bd03ca25ec1b081e912460304043814b0bf204f409f81bd1362278c39686e30cdd021e02c81e7013626f40f2897b06c2076c0738bf7071a0ce404340e783d2079c04d89230612021e36489aa80b3079c04d81e512f60304043866f01ce04242e589bd00b20cfc1b080490c82105a043c1e703ca026c4bd81eb1182047c4ed8087016a268c093c69710f5021e04d81e7023e276c02c80e70b0a277c0f280c10b12021c2e589bd067e1cdc070897b06c207a449181eb1182076c45589b10dbe052c18887cb071a1d9c3c880e5039a00dc021813f1392278c1f38188823f079c04d805901ce16144ef81e50182162404385cb137a0cfc39b80e112f60d840f4892303d623040ed80b7115626c436f814b06221f2c3b387fb01ca038c01b804300e627245b8818908460f7424c410980b207940f3809b137a223c06080490bca0e5438281870cdd039e0f3809b137a016419f873701c207944bd836103d2248c0f588c10182076c07387050cde04244ed80b70b6222ac11289b10dbe052a084c5e5072a07940f380c100b2026c4de87050cde1cc444780490d264552073c1e7013626f419f873701c207944bd836103d2248c06080490c82076c390887510ee1f441828311061226c40a589ab0dbe19bc2d988290a7216b2070c1e7013626f40f281eb1182223c06080490992133c04383690caa455204dc0c1009219040f581e50212232c0b188cd023e064c04d838106560a0c0a5853f01ce016446a813910e221cc3ba8767024e05540a9819100560382093c0c10212058c0f281eb119a232c08f819301360e0402486410656039c46a8059027221d438c8a3b10e6212c1af8a1106ba288401b804113f217c430b862b17020da2073c0c10212232c0b1811f0326026c141814b0a7e07940f383630cde0d7c508835d14420ca40f588cd067a012432085e503b617dc0938369099e039c044866b148201dc2c58151109e01343fb882901c6117c24880ad0846291c34b84bc82a307ac0f288cd099e17941ca81510195039e267807504ce1edc3d9804d108e039c35980370082185c2f889f8824f17941ca8126832707ac0f280c10212058c466804903ce1cec39b836914b2198c3328a41014e01dc5f641278d1e1cc208fc1eb03ca03040848163119a0ae41b4804903ce0ac404486610cae2254300409b83ca03040848163067a232c0ed81e70136174429985390a7e294c527814b0dba1a9c33787d10b5e1b1c42a409b83ca030408481631196012432081e701360c1418883091442052c50d86df0cde1b2402c88d510aa04e443588790e5a16ac3708a52813707ac0f280c10212058c466833d1196012432085f303b6079c2fb87cb0fa244741c687b50fea212c43b90df23821c6451d81270a4a064c04d87cf11aa162c0ca8587010e05545278663006e0f141b484210c2e100204dc0c10212058c0f289f9147607ac466833d009219042fb83a70b96065c35783690c561afc04d80590e42047c346868f0ed6291a04dc1eb03ca03040848163119a0cf446580490c82079c33286630112290403a82690566026c2304197815a0794060810902c617940f385f7072a19e424b8a47097e0f9c52985ab0e6219ba0c9c1db02120cf488e81270fa221dc3e5884b0ece07ac0f280c102c6233402486410bca079c1ca819901c6172c03a80770112021c335866700b20da439080cb023e054633c8730824f07ac0f280c10212058c466833d009219040f384c9099e021c1b486630cce0164044807503dd0426060804903d607940ed81e70bee0e9c0f48899145a252447581930212049c0a587390a7e182c1e6866f06da05445b381970c2e0d120ccc7cb0f9e1d9c0cc80e2832f1ce432088410dea2dac43286650fa20ac4563412781821e84084819303d623ac0f4894903ca28b444c80490c82076c0f3860b079a19bc39a812716ce0ae40a887d10ba214e443b8b630e461b1c5b541278092182c44c83648213064c0f588eb03d225240f28a2d0182012432081db03ce0e2c18283110612036c0a58b350dbe19bc2d986c90d9601645b1858d0a720424391812710ea01d403b8829158e021c267866716cd064e0608049070a0e1c1a381970686064c1a58ac7166a2dac3328b67093607ac47584cf03d225248ea85390a7e2d8c365814a89372b1c024865b166a07ac47581e9129222641d183a7006e01040218a7f169612060fb9125049d109639184c90f25100615c84cf0ead0f362f2839511c61cc20a2c663106103760f281e7018201241e6810b02ca22440e5866f0b4e1cd40f588c70b060c9c0ed81e90d8e1b240998a29142e14e4084830901b9042e06083cd064e012432081eb03ca076c0f381e9111a22ec4b781cb0b5219bc39a84010d8e1b2409989b9134e15f429c83090216037665185610abe3274280863b028a202c87d8c330ef6207c06e8154880307940f3896f06da16a402a88310b02100438d43cd8092030432081e503ce059c0b4888b039619bc38885a706c60f344c0833f082f)) (q (ReplayFast.packedGroup 6 0x40c00385fb080211e47b482fd0892117c1c5c0251c250bf61c580fb0206100423c80ff1ed2000c00384af205e182c82c825f004a00c4709900b01d22e8c17b82fd03aa033c10a815982b2016a22fc00708bd11e6200838b0c16040c01a80331efa3d5c1588f4683ff07fc3eb4461805200cc6f0445f81d20e142de80d088031b0c200838b0c1640dc82e8f7104be0d94223c03120251006200838a870b001c1c244258c9e18740f844018d8600cc200441786021ba2200c60b1f0e3d7412f803507f30d947a743d187861ff427343cd86ca00d47a043c9806a0d9476943a586ca3d32134c30104d10e2e081838b1fae00cc79a438b87160e363618fde87171b0c1c3c0331e790e1607490a701a20e0e1bd81d4870315745e48367889a43843eb436386b60d9c1b1436d9d761b0c75e436782060d9c1b5cebf06d300cc74643678c161b0c76080331d1e0ac4744436586022e8a1b1ce9d00663a121adc35b1d4e0d760188e8a86b700cc01a8e86868f121c224855109cd05660ac815b0a9a017a1a2c5410a310d062ee85e70a610cee05080a50b3e06c2195c119225217cc298432788f2046a188c33705b50c1622484450b6e16442ba40618006104c03042c58a8e0572159c1e703d60282158c3010507097c5d142178602085a13bc82f0f2909be1be86e684d308ec10d420184020292133c36f0491099633980a906a614da125c4490f1a0b12124c371043908962de81d283b30dec0ec412f83d2079c097421386fa1cc20f7c27704de04620eec10314f5076e2ae842a83af12a40e6c44909d611120e5c30101fe0b5a0e1c10305ad07062c78597088d04d600b8134837f01a424f8465088906f68ab82648347104c1f5419d9d6a097c7634199824a11220cbc82f0fad065619f819c80a30774028412b80ce04aa091c0690245064e00d873c8313184c1e84187880e0fe2044c4d10111016615c805882e70c54312416988d21d4a08bc00f022d0596308906c828316340a041638c761ef20aac61304250546308801f0a2e445a0a5c24b074209220a2c06d0de104fe034878482730c5c0ad412784c2095208fc3770fc5042e03686f68213183c31b40e78c1a05ca071c10309e5038618f81a281bb16740eb40db8c2a453a065c3ff0781030618d815a81370d6c2cc87288113134c83840878f861e8a02cc4cf01c6013c06540558af617742bc404985760a7a021c2ad099501062dd8730807307940f380c1008219bc021803902d2059c024888b0395010602080c1008600e40b381e503d2079c0b4891d062214fc0f588b70e72012432081db0e22169c1b180551302160419f872110ea21dc41487d10992133c158897312fa199c044405580720d8c02185a70e220104060816703ca07a40f38169123a0c440f588b70e7201240ed80550afe25cc331866b12fa022415c833b2229015602480c1008600e40b3816900aa0d8c2d38711008207940f481e7123a14fc39c81db226101560f381eb03ca22dc26484cf12e6198c4be4039808607940f380c10092182c02a816511220f3433785a703d6231c2c18041064e14fc39c81db007213240e140398086030402a816503ca079c024860b11220f3433785a70b06010419383110a7e1ce4512803900b21954300405983ca07ac46381db145e23742678086807307940f58039118d01560608043064e07ac0f388bb007207940f380c10092182c44683cd0cde010c4b785a903d622ec0208327062214fc39c864103b6036c06e89bf00b20e1c158898d0cce19944da842500a901660f381db064e07ac45d81e512de16a406e89bf06da0164264809b028a26d206ec2b9099e016206dc1e503ce25bc06080490c1622341e6866f06da010c0f588bb064e010439c81db0b0215fc2be80db00aa26d44dc89bf0cd61b3c15c898d134e0d0409d810881b7079c2c0857f00aa198c4da405980b2176c3aa80e4813707ac0f388bb0c82076c2e984c9136a199c331913300aa1f4443b8720810f06fc2ed40418082010c060808702ca07940b38a311122160c024864103ce17dc1d3860b079a037433780550b4e20c41a5872310d621e404d838311ba1cbc31486790d7d026e04380c10086059c0b281e51462037402a834b0b060124320872310d621e40f3860b11220f3433788310b4e026c1c0872c8137021c060804302ce05940f28a3101ba01541a5858300921904391887703ce182c44883cd0cde1cd402081db0fa2026c1b380da81371cd430581e51122076c1d383950fa20dac505821511c60a82020c0430182021c0b281e502ce28c444881e9125207ac4638583009219040f389f50082182c1e680dd0cde0154418834b0e4630ac43887750dde28a43658a17020e328c11783a4810f010c060810b03ca079c464816912fd010e024809b008603040f389bd03d6230415c8369056226443308657111e180202cc1b9038246cc0a9404383ca079c04d897b03d2248c0f588c1137a223c060804907460e9c02c8087037203841c2833b067226444d5865b0d92052c29f80e702a600dc0208043131212044e440e783ce026c04381e512f607ac46080b5134602dc4ed8127137a030433780e703820d844c58770821314fc18887c881c30384073c1e70136079406089bd111e039c024408783ce026c4de80c103ca223c024808701cf) (ReplayFast.packedGroup 6 0x1f4c40083bb8776433427345cb8bf6001c2d841998c2606642e4c0fb0d863bca116cb57096a14bc1c241998332113411685c9005603ec2e781db0fce00943e98425077e097c13183ef1b9a3a042e58e2e8b9f03fc07d8ee504be00c41b28ee28b93113408885c903b61f9c212825f01f63c02212c7d3077e20cc85584248b9716ec23c45c981fe03ec773419981f60662292c0e9014506662fd80070a4a066477685b10b91066629281990b9600c477b45cb8a4a06641588f02833300c42e585fb000e326401581991cfd172e2fd80070b6200ac1588e808b9300ac73e452582221b0c787422d81f614920cac1950f3e08b2292c5250c0a3c1412f803106ca3bea1b1c25b17bd020e5ab84b5053a120c5db85c906c6020a2e4cb57096a0a742418bb7010616f602b83e88b7714a420883ea8b670dd414f45b18216066208fc00716ae0a7424184b5023e035a2d7c5fb000e12a4182c30507d916b62e481d48b5718147ec45a98006001c25481d7088a17b42fb87f30909169e30290308b4b181480644338dd20de421945a38a520faa2bfc5fb000e070413885188333175425583e903320fb22b2c1031ec114ce2f385ef08f60812248c10301f63c421f1c55d21310446309811083c7040c79a411183c600cc08881030a390d860818532822300cc0f1857f0c16078c0198361076e03fc0888f771e4e0ce424886170ac90ce63eb87d90f56200419c436181f6182c76f433989f6157427383e30859078e08883dd03c6040c07d80ff00663cd47688f331e3615741b0842d0856123c226845101960ce21b0c7e70fa62f241b04599a24210aa0f1c61103c5132616386ba83c700cc0f18103099213963618f64868f040c27241e387ba078c2268103068e16641e68533109200bc3eb80cb0eb64234720459981f611342ae842b0fce1f4c5e488490c0a3b721a3c1e301fe03ec081864107ba13947678bc90fae1f740178f1f0eb641f43cc80cb1c6600d41a341e382220f7408180fb01fe3dcc76c8f2309f618147ba83f507821f743cc802f1eaa032c12f8e3f03c607d22c5c1030b1303fc7d94581889605ea2bfc6110c163d8a2becf4701fa3b4a2bdcf7b01fa3b722b2c60b0ac910c6218833a8af33b4407e8f348acb18147c1453b88b642c429d83c289d700cc7b943d180663d121a1c60520bd0446088834300660d82088c613022203f4080834307a200cc71a8ed11e363cb40c886051e6e13ac3058f388aa70984040453f84c2095a088c111068600cc29f454d8c26182c7f344eb84c213aa29fc6131e6914f630986111fa114e630986051fc914de3098e4e8a6703ec76d434382060d0a275c45b09d612fe6938080868712fc1e8811100660f2412e84c909ca0f343058f7d09d6456c0f1c3f504ba116c2758b150fae0c1c113875b20fa20bc0f1808104ae4364328834303220ca40ca911c8a3b182c7be44bf820612fa272c0ff1e4913263088f60897f00cc0888f5687cb181481e43cd8c0a3dea1e4c1031c810f1e10f84be865f171c0ea416d81f61322088c11100660d84197803302220f440b6861104ba0f321b0c6110c263cba19cce350c2a38ea197c033022218447a8416d8c2238ea043c0870459054e1318424822303ec3028153022200cc309860b01fe0cbc27d833907ea0f043eb87dd0eb641f43cc8035068e3c6c0b68f38868f09743f78255043e0a1410c8f4b06123c7219ccf37006a09741b28f48865f184c0a9811100660f1c12e83c882db0644130816c861306440b6c45b0101054e1e880330222184c3058e351c86097c01a83651c6d044630285fb0a6600cc76a84fb1eb20fd41e087d50fae1f743ec87df0efa1dbc400802902da044407f8f1e822313940c890b1216a044419c830902a505b6003834707c9054e0c886c30a3a13940a9816d216a1dc41b087c1065d14ce1e880331c7114963028ef089233d8c2488f828a2f2e1c3f744f196be08b43d2885089230fd424844eb88b62122265cff904c6394a264c0ff1dd112fe180821a840f0934103449f80663caa1e8c61307ba0f4224dc0331e7512060198f4a88c300a46fe440184be2e5a1e8c02f07a10f1e07d8ed086c70b241b14085860202121c5c0e901410e062fd84ec86cf00a401a80331bb10d8e10c821d062a093a17ec0331e8d0a5e02e805b07de087c58a427784ee193a065c10306c60bf41e882970c0a184430580cb07163da2065c0ff01f60d9c1c080cb004a3b5a065c0ff0196009479040cb8aba00947af8f6b01963db21c0ce0d1b9e37ac1c08e1486cf38440128f66819713ec1b380ca852f0bf407f80fb078e1814308860b052d0f461b182fd01fe03ec0818481078e118407d80ff06c60bf424083c70c22182c24d8033005237246eb8ddb1bc610042ae84fb089a0f8c1e8449b806612663618f78892f00cc799449189f60f021e3c3850bba17842ef820508f20f1c20d860308f511e6074800308f1120617e80ff01f6040c24086050c22182c14b84608903182c24382fd01fe03ec3028611052e00a4200c0331bc6376c6e48ddf1bae2f24226855d0cfe1f5a14bc003000e03a414b80cf0b8e07541c7839304f60cea14bc0e90006117c268847b0bce100420d829d052e045c843805e88f3045c060c0c100bd117e0748003000e425c0bd44018bba17a425c42fd81fe))) (q (q (ReplayFast.packedGroup 6 0xa8e2ae909483b703ec07f8ece80a303ec065805106c21b0c770405180a2032c0e9c0ff068e07363618f28833b0a2c5cc4051833a014430580cb0d863e1a0cec0510206032c28e405180a2073406586c30c0a3e12028c1db020605840ce85af039a032c1e680511eb6097c01683a480a30edc2d781050afe13ec2fd80070d860c1406581db0c2e172c352802d0546190424384a7093a074c35c8a51017602bc590911b121a210c41e8845057e455c855874b054a0fec1fe83c308920df422b8cb300a22f32151c64105463cfc12f828f1572132459044d58d863e221e6c19d0b960734065830f8d863a420bcc22302f106760e6819d019612620e6c10301960f3406585fb000e040c661830f03ae0c9c2e58e8d03b61a940e684871eae097c14790c70fc90c3e081816101960f340ed80cb035e114c3cb810309aa0c9c1878e8d005a3d1c2088f56861f047c7a38f5704460c3a26ac1db019606bc2298839089a040c352864f04be3d5a262c0ff1e450cee07f8f1a83b7076c361861301963cf20edc0cb03b50c9e0818f7e83b7184c0f141af82063dca0cec4fb0b9d032e01880ca82b7040c07f8e948197040c065815b033a0c9c19d81db035d119e07d8f1483b7184c065815b00563a8421183b70a9a14e4320844d0c2e020c7f486a5004a37cc11b846701fe0f940ed85dd0bc211ea233c54d0c8214dc13e839788ce21b211bc0030d760e5c166823700bd11c62438bb0881f435432743e581d20e142ec8487081e0a14358433b833a032c0ad802b0c263f842e58ea0864f032c0ad86131f9906be3098fc2833b032c0ad81110c263f5a0a9c471064d032e018819d02b600ac065842302060edc26281530966175401281af067617d20d7c0ff01f6040c3058e1f0a6604e42d28ba282a7056c081802b033a032c0a984c5084603fc07d844d08a61e5c3d78839004a06bc131864f07ca13547fa43e5823e112482086a507c906be0d78ff504be135612b832d203d06be32081ed076e047c22490411c0e398c30281af207a096c26a44c59d6a3aac3058ec70823114c200415382b600ac0ce80cb01fe040c2d38fa508a600c43cb87af08923e72065c0ff01f6040c0f6811101963ebc7868e6f089e177c2e9908d0eb61d743ca87d71072054c1df419d806206721a1c7010c9906760ad8103082200ac26280ff01f6067476190390686405412f8ba3023e00948318e190d4a04e42ed845b1ce9067632081030b963ad4755819d06c910460ad810301fe00ac20880fb03da04440658f0d1cde0644081815b022200ac0f680cb1cde174c22d826300620204805875b0eba1e543d78449205d10460888faf08223a522fac60b1cf1162e12f82548967182c80d433b84ba0cea208c5cb0b1504e600180e90bb2103c10a805f00b6104409c440f81d2001c85380cf0966075219dc44f0bae2e5a0d7c003000e076c07485330676028423c81af081e11ea2edc4250bb506660cc847888a711342eb43fb87f6114c1df45f18062447a2f5c4b30946046a2f3c52f09660fb22efc60520ad151e2a384788bb71e9c13b84488baf455c84d8869077d1696001800704b6097473c847901d205ec20785a487fb0ff427e83c08bab182c81f45d38c1641622d5c7990e9611222d3c60b1f6d131630590610b963b1a22fc5c301a106f60de83e883330f9c1c2415b8c16184c2d3815b033203fc26280fb005616ac2ae90930896113c01280311d5a380472e82058006001c22f817b040a03a42ee80a3019e0d640ea839304f516ae0188f9e8b4f056c3618fed098a03fc0ad86c303323ee42ae9093089e06640ad84c50d8603fc0158fb90aba424c22585a71d9a39ec1db81db0b56000c003860506020d9410e825b014a031c076839e8b57009470445a78222032c73844c581f6056c27d86c31e31076e00380e908be1764067832f214d05e61f781788333184c0cc802b03b6056c361860b20c9076e0ad86c30c16172c76641998056032c0ad860b02223f6c8198e7104ba0d94018900e82b7184c0ad844d03322f243eb87ab03b6131407f842b0062156c7d045a596b20282262c15b089a06645e487d70f56076c3ee879920fa1f54416802b022203fc26282af004a11242438e931bce3e2c1f4811f05020fbc7c98f91078e368a262c0ff02b611340cc8bc90fae1eac0ed87d9100213ec08884c5084e156c7d3444984be2e420adc613089216ac0ad80311f81056e0cc84fb089203fc01585a50b4e16ac08280250ba6097c2ea84bf0062000c6fd8e570b7603a423c83ef078205e43eb821f20fa016c12b815b06421d422eac0311f35174e0188ff28b5711243618fe308921b0c158903a8b4f3a7c759825f06ca169a213c427177e139a2d3c0311d51169607f81111f5a032c7ea8e6d04c612fa262c0ff1f45112630984490b9600ac36184c51d4912fe22d8191097e0f0a262c44900561b0c262825f0062172c1b28eae898b172c75c444981fe066427d84e1022200ac06586c3089216947c585ab1f9639347ee81910d4a116c13084c48b4b03fc08885a50b4e40d47d18e610d4a064422d8263098b193c26280808b4b044415880310ba61692224c0ff0c820edc08885fb000e3b042588449088a164424285e10ae9174e8088fbf1caa1a9422d82630ba307fc1e145cf889a15740ed87e70fda) (ReplayFast.packedGroup 6 0x3e720edc0ff023d044e08981558df20f9c21986e482271be4186863505963bba070c0fb1da5025604a811301c205543618fc881c30554070809509c219041db81db046a058436183011e7a0d8c0158ea486c7087410d84ab0bce0a641f481d50e62051437380570c5a117211ac1550469076e31e85a882ab03840898095084e0d8c27d815503b605843618e5f1e9e00ac75784ab0bce14ee1c280251c0513262cd815e884f0254070811306c6076c21344718df21b9a0edc16109c2014400183b7025a11c40ed86c3099200940158dc689933a440118de488e3002c001845721de0e541d3810b21fe0a9222ec00702290d8e1b183cd8d8613521b1c05101fe000c09686c31be200941e541db800e12ac08ac3e9073e17a42f084d70aea110a070c113012a038408a8363079a11740ed43cd812a044c070836307c61f9c3e98bc9022a14721b1c115093105560288003099104561e6811506c61134028800302a90d8e3618362884f03ec3618efe879b04540288003072e04b407d80251ba104b61d4812c872f03ec77b41158c8201440018007076e13ec1cb8115089a2f2415187d70fb21eac40084270ab613541e6823301fe11c408f853980563a5a08ac64100a2000c00383b70d86405c1e682330229135607f8fa0877701440018d9d025a04560128e1a81c308d407085c90129038604a84fb05460382089c09500a2002c08a83bb0062044c300863d09a9044e08985378d860f2a089c1130d8614ce0168e90822712ac1f483ed07de146c089851d8d86140e07d8ee082cf112c221411380a2000c27d86c307821f5c3ee87d920fa1dbc40084e71eba0a2c83a825502ce096c5f48112899314ec57584be898b1be436c446781f63c1a1ddc09500620eec0ed84c508bb2f243eb87ab089a13ec3ec8801084e156c1e5c0ff1e510eee0188115012a0f2c028800308ba11340aac55d07c61f9c3f687d3106620041dd84f902a9117607d8ed8879713ec151849886c703ec07f8eea860b03fc7d3415585d205541b1820c846b025436180ff1f29045601880950d863cf2070c6c31fc502560708235020602540288003022a0c141e5857d1986115a1e5c05100060094030851c860b014400183050af504560708235020602543208051000615e47f28fc3004a37cc14084130476045410c86910c650456209823b043218cc02f84df2299038611a803106c101861208413022a038403042d18ac210aa08ac24107960454030423580a2025408182d1046a11741688103012a0c9c7bd802d004e3a342338de0846b078c7bd82351e8d1176281867905a2040c04a864100a2000c22e8f7b09923d1a281c2d10206025422e8f7b0c8219e40019107004e378222ec1e305a3040c04a85030a660b4422e80310c82014400180070a6e075c085802b190114de264901c88bb001c8348da103ad0b4601882d10c8201440018007076e117480e802b004a3aac2338dfc85a3000c0288031060908d6001823504360b44105409b8db2026c36a4533812a040c2998502860b009418245338cf2190402880030062009418291070a3b307422b8dfc860b368480c812d1c39068e0d184130609140e08180951fca0414028800300623f0c27f80251be513fe209880881c3038431a44c9846a115c10485f721f20bd223ac6f90dc911c60128dee88cf12d4140445d846a0f3222bd0ef046a082c2818208889300c479e43fb896a0a742e2848285df0bbc10643cd8416082423a821b0432191c15d827f06ea1d3413543a581fe3e92157c2af089a11c2182c547022d0a1e79a802b1d41075e31e81d6846f01440058600845b113467a40cb85ba1b6a04ac103012a014400586010c7a032c11b8fe881970254028810300060a1c07f83a5060a0f340658cef045a3e721e6ccc31e8e08b6180821b05d22f6c871820d04ce0ee2065c3a500a2000c065832d045a0ba439f820d043e096c01582571d561ea4255882d0799032e80f808501950c16001830507cb00c41a3430585161a940188f81065a0e2418287a90e7e121c416821f079b0fa41f78da2874b01440018d5505d21cfc10683491fea0c045ed821d21c60dc41dc434980623d5a143c1e31f9a3fac07f8f8f00623f0c116c301043a086c142821f07121ea4416883f1b462e7488d40cb804a388a04ac0950922040c22e80cb08ce08b40b640cb889a014400180cb06c200946e980850be1032e35282f10e9e082c12d821f0c9e20d441c882d213621a46d14095850e032c0818003012a03fc11b822d068e00940188ded1f3a08cc39f422d80a21134001822d1f023d5c2b0832d0f760ba4450422d81fe0094018802b045a021408f8dc4845b3fd480f8dfd1d561584196822d10ba396211bc327004a00c471080852039025622686a5012a0fbc1f4848708521fa43f3883f0fa620cc34190830c9e192c27f83490e021c7c41288708197078c143844d0c2e19041db810319ea0094018802b1be63f0c7508083046e3fa435280ff0a5e0f940654287850e040c7b980030e7e00940188e19046640521cbc0510016180432086790c7d0a1e0818fe0825b2f6c096409580a2000c04a412d92c60a1c15d812c860b0a2c83a90bf0d0d0afe0158ec4812b0efc3ea87d7105a20bc04a40cb9f9a190413e83971c9d014608880510196040c7b486c31ee1)) (q (ReplayFast.packedGroup 6 0xc8e88b83d70a8211fa184c46b07ad064e30b8192860b181435441698c7605a215fc01510bd06fe31e81be855f0ec484242a980d2075a151c2cb0ac50a66242844284db12a41f6426989b643e2132c60908ad08e61d991be846f12ac1f641a380da16c20ccc3030532087208fc30d0c6a0b2c35e40a9815203fc361811f033105e631d863d0d79047e0d1803303461b0c0548051206e047c82e80251c2e111c001812d02f1047e36180a9206e03ec78784fb034601440058003004a385c0189013025a18047ef863b06ca047c82a825b04ba00ac8498e730b023b020d1c6c3015214747b884fb046e068c7c382a31ef218f47c482391f0a0fd41e087d5105a00d46d183c71e9d08e601a80291e9e09a46f241a38d8602a47b8851d046e002c192863b1f123de427d855d067212341e0842d0fda0f8440084e683333ec401983ca82f30ac47ef411f8abe157482a40ed8abe4152054c4e101521b0c0768f5d00623ff2076c051012a1b0c07f800b0c02000c1808f5d1f4e119c8218d6509f6238c31d826d20761574849802b089e3ae40cc8e668153047c05486c300a2002c300863b01da05e4018901682f31b0c07f80fb02f2068c11c84fb004a00c40158eaf1c06179c1c285bb090e0abc23c41a38aba1b0c11c84fb034508e636180311dfd068e8498031089e397a0bcc6c300621352076c6c300a2002c300863b000614747bc83cb1e9e13ec2ae90930896113c72282a91e7a009c6f2853301f616ec0bd81a308f2096c0bc8f84815302a418080510016180408f863b11c61b0c07683bb1b3a3f8c1b2825d04b639dc13282be81db1b0c08f80a9060a0edc02880fb0016238c18080ed09f6087400180250aba00ac849844b089e0c2411c819922963a946e3826706fa0d9427f82d50dce096c16086c90ce5066610d821d057a03fc07d85e705321cc437386eb063a1be437d8199049d08e6180821b043a0af40018e5118be36fc716836509fe08e414c825b0582046439386728613000c174812d021236fa182c0ff0602014400588e3000633fc1368f9506ca097412d8e4b0a72099610d821d057a03fc07d8003000e179c14c87310dce0c7437c86fb02320b040a98265038909b6174820d17b6438c133826c81db086c10e82bd194600ac74185e705321cc4373831d0df21bec08c82c105ce1c9c0e286db069e14642cb8672815303ec07f83010436087415e80510016180408f863b11c61b0c1db8003000e14747bc83cb09f61574849844b089e39141548f3d06ca096c05280a901da452c1c7837d03621b9c2f487250df21afc33940ed843a086c2f3817b0532031c076873107d244441cf411f860a047c36180950062408a08fc0ff06020c14361809500a20edc005811f20ca43fc1b1802b1d99047e04a86c300a2002c30084230c7e00ac08f8ecc860b1b0c04a8f86855f0fbc156909107810ab62ae842c855309d413bc2e9041908b617481088423137421040cb89f2032a041c0830d6a0fea102c63b22a9076e0158ec683a709d40a9817a837b06e40b84195889e09743dd41458046380a089c55d202d02560818145012a044c3618348822702540a2810580623d7204ac145020a014400586010c7a0254320825f032a06f419686c304ae1e9c8558031004e07c41118f7b02260a046f041bd828a00c404a8145005a0414028800b0c0218f42818f811f123a4427d8547095606f43d74195828a00c40e94145820a014400586010c7a0edc0a2819502c2076c3618f571fea0c041b1802b1d69076e0828051001618040a2819502c218f41db8ffd1eba0c041b1802b1d7106561d286c30609051608280510016180431e80950c82097c0a28161032a081419686c304ae1e9c012802b06ca37f475581db0956179c80c8385084a116c72c4205812a041412f814502c2065407d8365203e3bfc01584fb1d5e12fc25585e70a76397a0cac3f90d860d947a34145820a014400586010c7a0edc0e981950d8608d4213802b0fba056c0a2830106c50656028810503a6002c300863d076e135401580ff06020d8c74b41058206041209cc27703e104160ca81051ee604e4018901483b7044c1404139832a041481c8105032a3dcc07d8491079a058404a825f080210cc5d1875d004a386409c83091ce9041604a83cd055e1d7c116819502c214a429781db006200b401383611d1a3784082908d03320f220edc095079a06541028f57005601440058601032a190475a8ff503b618fa102c45310720abc3a58799089a097c208864f03e243640fa825704aa0ab4183832906460cb410886c51a721f420cac20500620f340ca8498840b0f340ca86c320760f3404a825f0d8606547bc82a906ca00ac754825f09f612fc72b810502c207b43208025072e37ec2258204872f0f0c3ee85ab202d0aa604a825f06ca0e5a0cac2a309f60654018851c832b02542298839054613ec1f187e7055e1d2c3cc855d0a3a00940ca86c308cd0656226825f0f7607d412a842503e21944154830703290f361e683e5079a00c429b43cd8a9a0f3411a454d812a15342c4841107491536361809501fe3e9c2088fb48a8f0a2c2c5445d8b821cc2219cec3005606ba157c7dd0fe20aba213c0950b560e920a2c007021612ac2f383e907da0fbc2a183bf0896110c2b5817f023613740a2423581fe) (ReplayFast.packedGroup 6 0x143c098409780de060a03dc097132901e6373868b0c5d01de0f581e502aa01dc03c807b118a02fc468407983d607940f388b9017e22da03bc1e503ce01e405b807712d1055623c807702a911e60f581e711ae01ec45f41cb8bca07940f385ed0012002c1da8478813b009460c408b81160274180821b03ee072c065447f8bca07940f385ed019615c407f83ff80d6061211dc44b0f75022e045823b1a5e00cc656423b811607f601a8031197505560f281e7134202d44ba408b8116032e2f2839d0bda0e54065408b81160ec404e839d074e03fc1ff815503fa027412d85f30bca07ac0f281e70bee006403382af014604ac0c18c71047631f21ffc0ff01160ec404e825b0be617940f581e503ce0e742fb83a7005a34d46928d4303f209fc00c8067014604ac0c1823b88961f6a0fec27f03f318e469f419383d6079425a80d082ab07ac0f283a7072a0a8464580bd80d6033a045c5e5073a17b41ca80bd011601ac065c3370aee00e2045c221011502f611083a7072a19e415081eb03ca033c045c08b18d902760f581e7073a0e9c13c809d019600ec00d80bc819707ac0f380070e8d00ee04e83a7073a09e40f581e7007602f623780a280770e9c1ce827904f6096c0008005001e02f4065803b004a32fa01dc491000a0e9c1ce8279001e000405e81930aa2096c13d823b0196068403985e503ca079c2fb85ed0076180432b841b03060c840fc8155097a0fb4296857082ab07ac0f2815501a107e62f281eb03ca17dc1f48633090e12f410f842d019e1f9c14290ab218607c4683403b800217cc2f281eb03ca17dc20e84b9007603441fb81fd18f2362c14784930e8a09520c9c3a7073a016413c40cb8342301c60c8c0d184e064c0fc81f50f2e1e5484d907d019610b20fccc0d05ba0b6419082570f5e426c216855100b1064e0f581e5090e124c0fc40bd874e0e7413c800f047601cc12d85f30bee108401d847f09320ffc6038c19017a0b7416b8c0100620c0460440bd800207ac0f281f50f2e1e5484d907d04ae095419082850072033c2a88193017a10b224cc3a3074e0e741ca8c21004a331a248c3a7073a182c13d447f9ab20ffc606423b813a0e9c1ce827904f6096c11d846f80ce106a11dcd6d1a9607ac0f281e70146000c002860b0c0218e402c841b1af215440c1832104ae1ebc84d842d090e124c11d441b8bca17b42bb80588477034463a409d80920e9c1ce827b04f211dc04e86690cba17cc0f585f703d211bc608847f00ba016c11d81b5083511fe69483a303d60e9c0f4805d00b6091c20980351ad111e62b8818488df01241ce83a704f609e423b86768523008c6314253804a2ff2110c02d005632b20fcc0d117f905de34d802300563002048c02b186d01261ce83a7009209fc32e85ed0bee0edc23e809104f1022e0188c628093012404583b704ea1d340bb825321ad016601c85f30bca07941ce85f7072a01620bbc5f30bca07941ce85f7072a10d401c8059866e03fc0954049813a0124225839d074e09ec237865d0cd2199c23c4049876e096c22585e50bee17b4211847b08fa190413a865d0cd2199c04e808b009206d402c8d071a1e051c0bb8c6b0976123c45482850d39051e2f281eb03ca17dc06780d1053a12e202cc1b500e607ac0f28601052e051c02c829d019d016633c85f7076e17cc20e84230bca07ac0f284bb0d3a0a140fc86330442224c442889f113a02dc02c422183fa19244548c83091e36120fcc21f042a2c545d181fc828f108c2f285f7074e0e5425c8733054a086410f81f1162a1e5c3ca81fd213641f421580cb84ae15441908038809317b42fb83b7084611f4045809d08f6199c33586690cba09d412d844b072a08840a380490d3a121c0658d031a0e07e463540cb84b610a43f390ab0fa607d406583c2828f17b42fb83b7084611f404581eb03ca034422585f70bda0edc211847b08fa09d404e808b0442096c24384b5028e0a144548d0708fe1242110c1eb03ca0e9c1ca82a1019e096c1d183a702ee11fc122822082ef341c68e817718d508862f285f7084612f41d3839505420e8c1ce84991ac230348728c7109260a441108a6e893312640bb8c271a86327c85b8c1e8933322c5fe8c6d051630f464f449187460e741d38395181a43940fe86d088ff096c14b447984b6344c14b8d13036a30641db85f30bee10746bf83f7162a087c1148478852f07ac0f4829688f318cc6ca44678586093222bc373066d0c6e206840b0499072618d81c8846308c410d44478602109a219c2e903b9109e10d82bd04390c5e27783170e51109635f832522450f6630483d881db10947d680ed20a51096212905b0ac23eba212c55d0ab63ec2207c3b322d90fe6034800c859b137c166439785d20e5a0a8c40d02a10c5e28484f4858b0c5c162411d80160b5c16c831502390f96207825484e70c0413943e39d2a3b0c2b08eca879b0f347ca8f8f0ab63e321e6d0f50ac2157c7f043cb8a5613da089c113203e3e742b090148227044c2af855b1f35044e0898fa0878f040c27a424b8382092a1ddc3010dd50e965ba8574873f03fc0ea432f819e0cbc06941b38b4206ca166c2cd01e50e5e0c482d8871f1434279424b8a82092a1b1c58f0a8216dc08d43399e7e00cc7f84125824a445a194c44f085504961ed812509e9)))) (q (q (q (ReplayFast.packedGroup 6 0x2f43f880930e9602aa06ac0ff03d60794243813b07fe03542a8828521820ca209dc25d007631ac0128bfd075200c463640df807607940f48937027627fa05ec1eb03ce23fc56c8075139d024e06581cb03d60794243841f213a098405e85e50bee12f463581f9190d023e12e909f0fdd01ee01d802b00b201ec04780df030212a4049418187660e9c1ca82a5040a01cc1ce83a70301037e039839d074e0e540fe80df0c7a18ec152818184fe321c130845b1569037e2f285ed088a110403780df0ae9023e03d805900e617941ce83a7072a023c0fe80df012e0cdc03784450c7a18ec3988c8b04fe321c130845b15b21a0457140df80760e741ca8131066e4324018830118d9023e06f808e82cb360c0988ce681bf00ec254802b012701ec049803a811f0a1403d80df051e0a2c0478c6c81bf0a146458289011e350a03dc059012207ac0f2806d01be042c036803b0bca0e8c0f581e5073a0e9c1ca82590f4e42ac0c0802509763054067829d07521cc4687825d03ea0eec18082dd03860caa02cc091007607f402c8c2f02ca01ea0c0c033007505960f581e50216032c62880ff014f01ac1ff80d1019e15441284059807617940f581e70bda029c02c8523011601240b2810b04a505962f280590bda148c0248155807602b601984991829024619080972152040c05684db012207f41748c6a81230c8401c8551012e040c0b280010bca17b429180ad0262136c05c808b219242a41da85f303d617dc1d3839503d202446248c751ada09740c0842b085a05542288487091e16cc10a82a51aea35a41f4805b034210820c0c2dd21761f9a048c5e50bda148c16e8181012107f6015803a830304c42a8803b04ba07d43cb909b065200ac63e40b9817200ea056c321007205942f285ed0a4600ec2bb806d087a02e41908097215200ec0c0832d0159060616e8c3b18ce06041748cd683030e741d381ed04ba09e40fa80770f2a0a1461841658642025c86481e503ce040c0c18165060205e66928cdb065a351a0b2c0310075025e01c85e503ca079c2f685750ae203fc04b4091812230ba05cc02b18e102b60158c8e812700cc63c407b80663132026c0df04b100ee01d804d196e02a40818cc2807700ec026c093075900ee03d8cbf009a112c0f581e7196e113c2268c371996029c13a803a812701ec30883af197e013422585e503d607940f385f70116029c61b84511996032c23f806b0a1a05941ed83d3002a034420e83e7034212e203dccd3012602e40568611186e013422580b70a1a04c4649886f194e06446548c37076601340f3839d0bee17b41d38601196209e431d817904ba332c394807a8173024c61b804d196e116c8b48cca815b1b0c661408d8f5e20e43608256809b0134056839d011a32fc31d80b9074e09fc31e8c37072a01b421f843918c60a9403b40ad811a32fc026863b199602e461b8cb104c20e741d3827f0bda1ca431e83950bca1cc466981e503ce02b421a8039066e02ce07f8184815b2b843808ae2809b02e40468cbf076617dc2f6804d18c602b4667818103fa00bc0598cbb000212a42229155090907f60468cbf076607f486b8ca883fb02e461b825d1961060602683ac8263040426a40ad809a318c056828f196102ce01184df0442300414b8cb6815b01346318131017230dc66580ad0f5e049c65840ad9996013463180b9186e1d7405682210166098c03f40ad99960e9c0268c63017230dc1d1839d072a02b4663911b0d4a20f4419864f04c60882056c04d18c600bc65d86050369013605c8c37011a32fc0f581e5073a0e9c056806d021632ec0c08cb1019e0344142829d090e333c0fe802903da097413c82550f521ebc3d3883f0eba455c41986870d12020403f84cf057203943b1804d22c2213c13b8ccb0ca21c040a042778d46023465f86410c161acc338884908d232da0c0c08d197e042c25f4131805e182c0da8cba8173023465f809383d6079c039805300d232dc0248c01017204c404940b983d6079c27f4049801e012423c40939976042c148408d8846022c65881e503ce032c0468059186e03fc0c2800104ee108c065808d007203fc1ff8c630642334c65887bb213a095c2ad8487091e1ebc6618cbb22ae0f1c1f484f90a1a0fbc1de8cb6811b108c0658cb1011617940f581e503ce17b40f485510ae210ac08087e70fe21d643a580930306136c000852318c630dc110825d04aa2f4403f8c01011a02e414b89ff140232dc15f851e8127032c0e5808b196207ac0f283210302095c12c82850126033c631427784ba32a43098276812707ac0f385f7051e333c28c8c37064a024a28cc25d04c232a40fc8cca875b137c63141fd997607f401483ac8443008c11040b781fa02da281c52d077513560f281e709a913fe051804980920aca098cc37196e003c0988c0089b707940f384da875b0eb465644df83d607a4011802f18020afc65d44db80d6060a26ac56f00de0612110c3ad044112ee25d84bf997600d465644bb806200cc6974499804a32ea248c4f901c511e60f581e7001e028a1ffc1e503ce0ffa20fc25d213910762f985f707ce107a05ac50d078d01de0f581e503ce01dc3bc80b5156a01d44cf40b5816a02e451f41558aa210ac216848700ed04c62f985f707ba107435540bf8116029a05bc1e703d2) (ReplayFast.packedGroup 6 0x4d40be859522b10b1e71282611d450afe03680ca829317341968148813b0acc15487651d0e0afc7a0809d005e3d0a154c10305510276159809d21ad0afe00c8205007202a47a342b3876a0aa67a386c31e9d0a9e30e84f084ff178431e827e85330194074832e852f0694884413b881604ea148c0d10706034a098c007000218440984247843a091a145c441088a01bc2ba42899fa21b0c7e9427f895a13b2058cfbd1f8a0fd47df403d807a0aac05880e484ef03fc01c42738bc217bc298426b8fae1eac66442458df217ec186863505960912132c7270da5094e12990c8839715b42f085dd0396130431d85bf0531078624e8caa8093012403680bf0942078212ac6e90dce0dcc22e4253884e0874323816884a3116c1318b95078505f6274817d0265092e20380748493134c26e80d083b31284222413b8c0e0fac1f4813b0c0e07e2066c5c7019a0762118c2eb05ad08860cc842700d5085607d803881d701940754205820600e20fec2f7046104861f68cab024107ee1f6879d0b72163c138807483670d440be81b281670dc405941f98b7e04a20f7c45b04c219420f5c4f509e615a4293807483d3116c21741e788d23d820f2c5512159075e22d82630915074e2b784f70bf615bc037812309e9072e2608123078d011e07f82d90626011a0d0c37f0b59067e165831500d5064e20683e8809f187c0278124807300e4290418d8a222dda0c4c2cb0c5612220aec31f0a9e05720c3c59709ae01d20c0c00f00ca05ec1ac80a2824b133c0924177830205dc81982631cc106067ed8e4d04c23f2a0bcd03120661a9481a417784be09747384169869a0dc4035413f849202ca090d0bd024204fa0b2c52f07d9058e3618dd482ab14442794153900e067a0a7c51507b505263d7878102dd051e12e8e5c824b0ae4072401f81fa007c287812482871f743cc87d720fa097428b413d8222180209dc4d1082a0f5a098c50d024904be1d8800f00f618241208061233a037e209805e816b007405a40b781be02dc2de80d0824b04942794005800a1802095c2db05ae099c1a6806a807300e41cb412580720492094c0390645048e01c824a824300e41b1411b807209ca08cc03903a5042e01c8152820f00e413240df807217aa06ac0390551032e01c81d6819300e40f740bf80721f8205ec039024502e601c826a816f00e431140b580720622059c0390771027601c82de811700e40c340478072011a03bc039024101d601c811a80d700e408c4063807211a4306840507a600042058409080e05a40eb81630236164c3368675058e122202cc4ab03c1014e0368128809301b40b4403b801e477201cc039009200ec0f581e90066016201cc03b00a601ac0318551006600e2031c05303ca079c059404d8c2a0a9a01cc03900a6012401d81eb03ca079c0f480250292050c48e88af009a0afc0bb8c0d021601ac06880cf1832022c24382852186249c190807509b601dc5fc404d807600ac0298049075e055463c8015031900e60298161007201343a08164809b00e402481eb03d2013202cc02b02ee0afc63c4039807600e402c81e9009207ac15f81768073014c03580b900a600e40808063009100e60f4804903d617942f980390a620afc2f6857100a603fc1ff8176807317942f6857103d2256c01d81e514a604f45a381e713c607ac487803900a617cc2f285f705a60b3c095809d1676022c0838aed00ea30ca056c0150471025e2478428809b0afc0264053873a0e5402980968157123454d4053809202d4081839d072a014c180831080a702ac2f280490bda15dc0f381eb00a602dc01d8031072a0e7419b803b0746079c1d381e91886326c60483ab02f2053c48f40ab809207ac0f482bf09750276024801f025d0246296826c80c714b41c74059805631e2026c10b02ed012602680490c7603240484049809a0244085805900c617dc2f6848500d201240bb4091809a0164031803b0bee17b4048848500d201240564091a2d2013203dc01307b10136048803b013a02ac03d855100b2112c21580ab0bda17dc02c847d00ce01dc0f281e703060c8404887f10e9600ec0f581e5004a30340268176815717dc2f68059083611f2048c5ed0bee016423e806308de012203dc0590be617940f581e503ce17dc2f6847d011604ac001910880c700ec0488c4903fa31d40328063011601ec15940918bda17dc04880588127144417586da812301cc23e806380c600ea03dc00f00f501de0f581e70006022c884405980b201dc04881eb03ce02fc62240778122032c04880590bca17dc1d38395011602ac0498731017a31c415284bd00ed02f62f281eb03ca17dc1d3839500d61ccc25c80cf0a060a82049c091012601ac0c980b9828e12ea055c47f0171024602c8091026235943618d54812302ac048839d072a0cdc0fd40ab873a0e5404bc337012d029e036855481230244049c0590171024608584ba80f70094608405980b202440f581e500f6032c6b680ff03fa029c63a407b80760164031c063005631d2031c03b021600cc6b44059812207ac0f2805900f6032c0e581fd012631f423f806b031a0344067828504b21ebc3d391572156018c0558c1880c700ec0f581e90026344c3f7821f00c600cc1f78d7f07820f9c24840ab804a00ea049c0cb0116113c06f80d50852)) (q (ReplayFast.packedGroup 6 0x1b0c7d540918d860a0c75e406f812201bc0654091857e024404c85391e510266361806281230a8c03184e107460e5c254863d057e0ecc0488441044a0fa413683ef0b6e15d4192863d0882154428d86c30b1e165404c84e709f602ec2c9858f0bd218f41d982e109da1b7436b82dd0056041a05dce8305d604da04cc27d100a02ec190812b1d9a38b4163845b013104ae015802d1e7a39141c28f4e81771ffc83e877d02e2096412b80bb05a5024603184a90c7a0afc1d980910bd211b42ce859707d209b41f782e10c7a13b437186dd05f61b5c16e86c3020e00ac018812b1d5d041e79e8f8703ae3912048c4a901220fa42a1826c81230edc254863d07660fa413684d7075201d4157865f0c01018e254863d0766018c1db81930ed2110403483e904da135c2a180910b2e0c941d4409181220afc0838eb500563d5a083c3b30c7a180430984a903261da41f4826d0a8618f422084d707de01a40318091057e041c1d2844b076e121427682870b3a0e7416e86dd0dad041e2548107057e0a0406341078952064c3b483e904da150c31e844109ae0fbc225806f00d2018c04883b7057e041c2108143046604b410d860f0dc60e020a1c3bf0fae41f417383090606050c7c7430380563b2c18185cc8613050c79a42e79c5200ac72041078952064c3b483e907de18f4220844b00d2018c0488397057e0e540838287077e455c0a184011cf1064e0c982a38c7a0ecc86b42798c560a8a132c45b074d06e622d81b883ff0b6c1a682d68327032c037809104da16dc2ba85930b1e17a425483e9086e01a431e83b30326182c33686750d6e09e418482648327064c04880cb00de09b42db85750bd20e8c254863d09da1b8c16b82db05ce115a0f3c26304be398a0dcc1ff077d064e31e8b4280c7024403140718ada0c42031c1b9095218f40f3844104da16dc145858f00e2018c7b04071895218f40f38441088a09b42db828b0b1e01bc03481b91f023d847be8f571c823c941c7819310de09841968f7b1bc201c479a41e784da079c0dc8397095218f47b081e1071e076c27685c10c2204a20f3c1b903cd0e96297827e837306e41d9832484ff11b423180748373024425482bf03720fa413681db00563aea0edc38f0116170413f41b983b612a431e82bf088a1104034806f0aa20e947d48ebb209e40a473481b9065a09843d643a5895218f4220844504da16dc03783970c220e92038c22900e1076e15f81da875301d424285b708810e9e4ab81268747001c065439d8916097c12e8e7885a70b1c71382d31d310e5e00080ca872b180c1d988e2871f12a4650438584ba1e643a58b90830303a40c0404988d201241ed43838786457c3eb82dd20fa2f5c854437f85d60b62022c7af0f4e1d748ab90ab00fe0efc02281f086e7077c2c68a4c8413004c104432f86e60cba1bcc1d305f5092600780a28387182c08182eb045e063428881c305b2092437086d686330ec48974169863205a21b9c3150632070a11dc5430a6108461c9821081470ecc1fc40a18142028c12d823a84e309841f2422b860204ae21380510256191c16b412188a206442a940bd80a2000c003846b217a0bdc05e822b130609c420384ab094e132403a40bd80a202f421d812086b312bc03a432f848601aa0b2c34100a2000c00383e902ca022c03a8b7508850146308805084230b2419740c7842200c4063421184223a1c0138dc0842300b40158210868310242d1421180463762063c02b004a370a028c0c706b20144108802b0ac90a0e0158f648423014427280c700560d62063c0c700a2040c29e86c30c263f4a063c0c700a20dcc081832a818f040c02880c7022340a4361902a818f182c07d83410c2e044407f80510bce0c040cc8447043a0a0c5d1815504b6097416a8e6b06a2031c108437386e601441ab437380a20dc6361836380623d92108c3e907da0c7c1c285430421044602881111ebe182c82380311ffe0c04141902686b30144081836c86af00c42b243518006001c21843418c0a01441a0810320990d0602886c320a10cae80183238d86401a18fc00707da117c14843118ad201d2020c6f908ea1ba41bc804083ab0ddc0ea43098736189c21243039c520974750417d852a05f411042f1802a1e2420681f9811207e41f44089811232aa03cc5fb00f109963058264826703f4099403d899a00f214bc017052d04f6005813c816b0bc405a40638c76018a02cc06d00b10bee1d990fe85ef006c184412d802604b2030c60900c10b0630284c484eb12d41f4424986a613ba0e9c10103a5061e2a4818683131be430286d306ae1312084c6e90b821b9a026c47704ea013408440db85820862026c04d0042185420280db0d9e19cc33a8639031107de1d78b408277000c09d40d78006001c06b80d1049207dc89542e38dd61b9c1a082730b86151403a42df8d863c2a124c007049244da163c2c704ba097c71542d384ba098c75b41b1873606c2027c3f707ea013a167c45b03350abe2df85c10d3109be1ba826e8307034425b818282a70d2c0a0858d02a507de26c83d68307129403a409f86aa01dc0fb800b00120e4c1b9837f04f2027c0c1425382061fc43a587e72156097c42941dd83ba0c04129417d86060bec035415585c60b9c0354135801e0aba099c2eb05b20554288822f0266) (ReplayFast.packedGroup 6 0x2ac82d904520a603b4173832d032a39bc1808365043a096c14283890f5e009484d8e130b020b42055c17d06020874142838107121ebc84d80ab09d5039e08d80b7070a014400580e70c020d9431d825f20b1039e028800b060218045d1863b04be00cc7be40498236076c0ea80b7017a02dc1c28049023603fc04c80fb070e05fc78680ed01aa39bc158905901ce11dc0c0417f8602087414283890f5e426c27580ab02f9012605b8049017b3d5c019902e8093046c05b8003009205fc1c2805106ca02f4235818105ed05f60198326816f05f4041811b000e04ac0f382110167179c0cc811506021cc431f86e70dd60664180821b063a01ac2a280fb039208742f3839f0106014400180070df205540e2872701b6093c05986730db6165c05b41e7825605f4041811b00af001c2558057063d076e07f810882fb0754361811b01f60d7407f81db206e111c180821b043a079c18e817d038a094c1a7824f05ea39cc12e836483b71b0c110811b01fe03ec01981db1eba0664223830106ca055412d825d05aa0bd4722422186ba07561808482836f16042154181888e0c040f3821b063a18b41108181049d05fe14e848300a612c431e81b702fe0f3c0ea43878702416a1c2c0791fad0d361a6835306090e060198f8086ff03a4007815880b703a4007805a83b700a40198de481ab097406a41438286010208ac3b103b5028e255806d015a028c05d405789560fa411b81090602066410d845d00ae1b9c37c811481af12ac05680a301ad0d7603c838d1fad0b2e0158f3081b7036c165857286771584144c329092a42d2056c2f100a202b2125d10d00a2445c3c187870bce092a0b0c46500dd01e61bf810306fe01e4054838080f301e4144413d876618ec874407989360d7403c813d06fe058419d8098870300cc0f1433b891a00cc0df8301043a0a141858f3c82c30584019833a86ff046c0df435d80663cb209ec49700f30f741ae81bf027a181c61c863b00f104f609e81be86e73f3c3618fcc86bb07740dfc035093d04f61c3812b03ba0c0408d813d043a086c0f3863b050a087c37681bf0d863f920dfc6c31fd23f347f38f8f0d4a0e2431088270f4d04ae07f811a825318f403481bf025204ac03843598a0e041a164c6c31d4906c63618fce82f705ec0d8803502f509fe31d806d01ee09fc222417b893e3efa0a8cdfd004a3d1a079ce07004a3d5a041c08302f5017600a840d02a2144c02e84d901e60e84164854b0f8d0d460188f80834f00440d38136869700c47b942718d4a09c214ac0650b221654292427581c609d210cc0311ef9064e081819284230a541088218852309841318fba847b1214077829083ef03f40fb4209847a08220d1c63b0345082e105846704190d160188e9086333abc0158f4e8187006401c406180c20ec400980c300190ade1a5837281bf014406f4211857a084206bc05101ad0a9e15b82a68093183402441438b1e050a049c1c3012508c607d8230862303ec1bf4169857a05a2184c4a319550c0e0138e1885eb03a41a84297852e0562173c1031ed10b4e01881ae84d30bcc13482f4859b009c0188de0858f138c1e142bf80623d820fcc7af0f2e07e20e6c0271c1d064e0e6819306521f9c3f890ab0e9607e2157c03504d90a8e0158f68803f183400f428b876a0b82143c5bf0631088e111906685070bc40634213805a084a13cc0271c0906767b5819d1edd06c60188f3081eb057c0d880f484eb00c4720427381f61dca136c0311ea509ae0188f5e84ab00c47b44233805a0d72109c0311d1907e612e8852839b09742278382813302640fc81cd0d86084a0fcc1f9046602640fc81dd00663eba129c6f903cd08ce0ee8f24813302640fc8109821204ec08d411f84ba07d204cc11f0132047c054811b03f107ee054811a82f709d41fd8279176d047e0fd8fa903f2047c7d2817b1f5e00cc792417b9f1e10447db83011746096c12e8e491e4a00946f6817b00563a520bdc5bb0bce042c0bd422b84d621220fdc1dd03f307ec7d086c31f3a038c0fc8f98844b1844178420584aa0b6a0fdc20503f5084e0198fb0840b1b0c0188f2883f707ec0718204833b088c0ce420580623c920fdc031006a3c820fcc0331e3907ae22785d6812f113404b41c184be113412983830856064e27c8551078d047e0c986c31f690426180822b0436111c178824f0732191c18e81c105a901e637c8301082e0424139823b00f2047a0f3c6e70212084c10e41db84561802097c15505b1037e00181f907d5030e0098241050204bc86780df01860b320ecc0130071075e009820483273c8c0c980331f59074600a8131876a04c20e0c4570dcd064e7d980e38a5a038c0fd84c082e30ec404a800c826304c488040c184ba1e6a02ec0c100b9050e274834482730744068412b8a0a041a094c4f5024613da083c1eb0ada13d207bc4a106b103560c88148818b031402e40bd817a39e412e8fe6817b09840f38e4e814702f400d80a2819701d40e081ea81770a4407b912b072643f2045c223027101be03681d880c701bc03182bf011600ac048c6c31d71022e031806f0d863d72037c0d500c601bc0458091095209b41f4863d088211a40ed408b80c613841cb84a90c7a02ec0f0861116ea09b42db812901160a2a05dc06f00c6024615f80908133))) (q (q (ReplayFast.packedGroup 6 0x1941d887650159019607181fa8077005402580ad01c60ec4009803b01320d2c1a8804d81d2003c0328561065a0282025c015009a03dc098804b01520ec409b806d04e604cc0fc91570956038c0d183e907de0f041df84fb08b6037209bc6c3015204cc0fc9157213600c47bc844f058e0ca2099c6c300623912025c01501ee04c400a804d01c604cc255828104ea068c1f481fb07de01b411c81f90096455c06983bf050a116c11180ee82670054071804d002604cc09b80ff013200c41b081af01063e0209bc0e303f200c40f58f72826709d400a413183fe02b2095c14f032d03de00a80f703fe08941b840f7802a03dc0718225057d03de00a80ad81c60b32026c0ad00261b0c2244011802208e200bc0170406013409b40ef84ba2e62026c1ad066d005601a80d7002a00d407b804d03320ed408187650fd501360cc80310256024c08183b70fd638f412e81f922ae0134077819c825700c47b381931c7903de27080ac812708c40498133031a004416240ef8c0a01b41db813d01da13e42828509028603dc0b383c281270c4417580fb0126144411781b3026d037678c86c31e25005600a803501af035c12a40a18142063c0b781490efe096c3f681b680ab01540aa80670ae1029e1da80a6817301d40778182815b004c01a803102b5029e28882eb038604cc139815d0db1013603681cb076a014c25880a706f20c9406e4015809a05cc00a87ea809b04c40b940198032013430980b905de076a02ec983196a02b402e40dd8ad208f205fc0650137179c05f801a80cf019c07484b70271013611f82ec804f01941c540138136009c02680dd0026079a06ec03901520d8a06bc6c3006a074a051c0a3032a035a04ac3b30bc50136361802783c60724107804d004e03740f28013007200b404a80311efa068c74640dd83c60372088c7090a7d009e088813b015200e4009812b0d86009c705413b8256078c1a4411183c604ac04d81108257026c095813b02be02a401c8013004e05fa0afc1e302be004c181415f85a600e209dc1e320921b0c825412b8136071409d815f025602a401c8013004e058a095c15f03c6071478b81bd003208b4095844d1e2506f60f181c51c62113c0958013004e374a095c2e90c2600e4106812b04b606f20afc1e3038a057a09dc13b039a02a401c801303ff1b0c0f341cd8276078c0e68019045a00e401a825503f7025410c41cd8276073400981e583c60b320e6c1e3007200c41e48f81068e0cb419d41c983c600d412a413b81360dc409d4173806a09aa09dc1e30136037606e8013039903761ab8038807703fc01d404d80421cfc1748867058600e430a804c813700d40fd81c8809b04ec0f2919901360374026898302e507ee30a81fb05e21b0c0e941fb80421cfc1748867058600e430a820f224e04ec0f28173009a026a0b9c2e9004209dc30a81730415079e01380311bc9072601a80210c2a078c10780390e7e0ba443382c30392013404d825503cb0c7418d80de839318540f181c905e209520e4c0210e7e0ba443382c3007209dc1079127027609340b9c39102e6072487141e383ae00d4018802701c637720e4c33707320cdc17281c883b701ac05c820883ab0cd416d41d380623dc203dc24104d201ea0b2c4ab02ca08e20a7c473029d010602084f683930e6c1a78206838b007410a41bd865a15843dd41a7a2ae426c22781e50651066601a8232832f179c1a0830900e906562e1823681470784051401b8036092a0bec737056d05b6032852481f303e40d3416583c205920aac00f052904ae081816c822b01247e140b383da02ca024c04902010236130808c8213049c86a81ee8203040405981dd05923a82080c109020202cc08a8079059504560ee80b306e602cc08481dd060204041d7812b022a0144223821b043a180417d828505361a541e680990dce0eec18e851b00d605540e2832106a6096436d87af09f21e0440181bd09ce078a084c109016605f40ee8ea082fb0424059802f0056056e79a80e31e610426059810903f63a6a08ac30103fe0b6c22b83370dce0eec1c883930536151410b8531048e16fc314869e821300ac0fd8f2e81b70c8418840b383ba05f40cb8e8d0066065c0be8ecb032a3b0c0598ebf0602045408d821d01fe056c04a828507c6015476386391d9204248a58eb501b6099c1be832d06162c9c5b34197805e05f4151817d032a02cc0cc81c90056045431c81968393045408d8639012a41820ccc17d032a00ac7b9830102363e047bf821d068e124c142830b1ead065e7ab84111ef906560be819506d606540be80b3022a046c31d80951d8d0656017802b02fa0ecc0598f690236014404a86010c763df20c0c0251c0905f60fd80b3816605f4017836882ff1b0c70d417d816600bc019830e82bf0b7c78440b38166057c75f86c31d81057e059810106d904261808447043a0a941be84708167042415186c30165042608d8101005613942b241018256042207ac63b000b03d40e9800481eb040420740ed8df21b4c0c4831681cf07a40cb81ee817b03d4100815e816f098c22d807e816700ac7b840ab88b60a3c138404584ba011464b40838ac2035202bc44d0455012608d8007009203fc108808301660124041811b01fe015a024c1d5016e02f405b83850092046c07f80e70132) (ReplayFast.packedGroup 6 0x36001800c8013000c004403980060b6201bc0e302f5008e361801c8043395422d900e803b0264008c09100221844178809a8023407c00e900700223bfc27d802103da016a010c0a31f91004680380a10021007605080671cbe404c071901f0042401c01c84f909f63bfc0118e03006e00747e48ffd04ba02543cb811f17860b741609020806f000c11c80650047404c071901f0042401c01c84fb1dfe019c72f80511ffa3f2412e809500c10086033802100ba380a010c023000600dc0f08063204a019c72f8239095601640108ca120463f24810814b0d72098c11486a504fa299a05ac003025102a60018248812b455c80980e3203e004477f84fb078600e422780268023004480940618f5e3ff406d82568073404c01c901300c640940338e5f22d2408c22d826304a217448af87150d4a0b7418290208073000c7e480e3203e018c8128039003a3bfc03080952045016e0338e5f00b6009a008c311046202d47e48ffd00063d3c0338e5f03f20c6401281eb1c06004401340a380a2026e70180251e9d0176308805c811300b407b407b800600e2033c0031e9e0c6401280091c05018627d800307623d3c18c802521b6380c72f80611ffa04e4810405b8006113c1e1915700cd014600181d8809b000c0614047813e3fba00dc07b020d002e0718338800f00940198dfd05e2402a001c0f1019e000c00380470015001e06780330551000e04d805100060bc40264003800e01441418051000604aa003c01b0016033c07f80071e7e38dc0708f4b0112016c2ae812108a21662044c0510505001e067800700a20bc4041405b8146009a003c05105e2016c00d800b019e03ec07f8003000e05942f38089004e02ec2438025055a372c7008dbd0fce1d64090405b819e016a026c0cf01fe013478e401b801602a406780510006006c7a082f1011202fc063401b80a2006c178809b801602a406783228037002c05480cf003600946fb4083804a37d200dc00701be020c1e2801b0285020e028800307b603ec04480ff000e145404d80bc809b033c07f80251bd1002e067810301f603c477c8f47046a034407f80510016000c0038143004a00cc6fe900b0c02179c17885bb009a400c08a8171203618ec08c901f0226009c72c832d051101360288003000e050c0128dfd05e2400c0b8901b0c76407c0138083009a3962078c10301d70124074c2e9027d034608180cf1fea01247ab82e916fe009470340cf820600541a48015019b1b0c08240cb815a3ffa064c3232006038c0198ffe818b04dc05ccf430206002408340b1822a038c7df40a5806638da04fc1030236027c0e88366813f0744071809f002a04c204fcf5300623fc204ec027002a40b204cc0e301230284809407780663cfa035c325201d019e7fe81f91f91017e0f581f88047008c07e40558996097c0a34027804e006480a40278d86405a00cc0e307a24022004c7650032002401380e900be033c0e7805480bf009c074801900120342013c3b5028a009c00981430139006600c802680b700ac07e4055876a0ec400480e90532033c02a81a105c5009e0138035004e00541d8826c808f1b0c80940278766009c04c83b5028a011c159805f00b6050a02ac00900a9017e1da81450195016e1da814507623fc4026901280ab0dd41bb80ce808f0ec41d983b5028a032c8044027876a0514013804701fa0ec407b4047802a009c1da802d01223ad2013c047076a05141d783b100120ecc00780e9214e033c24385c7039e009c1d08055064205d40b680eb0896134412d82c30192017c1bf847b07de061c07c82dd0076016c84e8fef091604ca02dcfc10916400202ac0270742011c00480e9019e073c8538487076a0514005800f05b20b7402a818f034a056410f807704860294225805b07de03140a683af076200ec15980b103e61e5c3b6810f00663bd202dc3b5075e0ec41d9803b05660cac6728033201101561d0800b075e00241d9800f031605b4075859109a2032423d4027808e002407480cf039e002c007805505b20c4c03581a906aa009a02ac047001203a406781cf214e171c1da83b1001e0ccc0ba806b02da009c13d810b02ae045c17c86ff04761ba2023c5ff076a051400580090766003c09d804707420e6414f82a100ce0154078827b017205b40c2810b0cce03340ab869900b6027c18a82d6817304ec1da814507420a7c1508067062600240d580b881e304ec1da814507420a7c150806701d20c4c004800f014a44242cf80b982ea02e40ab805b02d20472023c13b076a051400780f1053e01ac19981a9008e009a078c00f057a03c415d829682770dd409d41458bfa04b402441359bfa04d472c4143805600c407e413f83fa0c0416b821b05aa000c028813f041903f607e8eab0d863aba080c10101fa00540718eb1020200d407e41018866040209dc0ff03a903f607180fc82731a94130845b0ba104de07b8ea6826701247dd41319e86041e0128df881fb3a9c0198e8681ef00bc0158f4281bb03f408383590a1601d403883ca81a30dd41bd837d04de034437586fb050d032e01982b2815b00cc7a040a180663d3a032c1451d5d012e0838505019500ee15780158076005401686c30689005601d801501c6084a01dc0f7002a012c01d83b101521d940ff403b802a012c07b803b07aa)) (q (ReplayFast.packedGroup 6 0x7e0008055003e00860118ff4803f0f7422d801f005e01b42558021050a034c06c80b70eba023400e4021938a099200fc45b051e325c055804501de066c13287af0f4e0ad4266915721560f0c0fa8535060e021c201401b9bfa0024017401780020bf2005c0010036012400b800a8037006c00980050261005e00a8001002d006e00080d700160004042804880331b0c0084017a05e1b0c81b400f85ba003619080388017000402f400581d600060ee80e30112038c01d80050032032400081dd00163f1c0068e5d1ff20014013801d00a601b42b78551002e3e7c06a81f71df9002e04f81dd001a002c051800e80170034007801f04c203240ee800501c6138422d800b013602c404e806100da0de43ae801b2116029c77a401f801a077407180a51ca9003e0ee80e3001e3fc200dc1dd01c6391c7cb800b1f31005e0ee800101c6403c72e9005002e3e7a00cc42300d5003605a8005800a00d40064005800200340ee8481013e00340ee80ad03ba003400c8005001600cc0548e36803307741b3800c800b0014000863f0515003e0008ff91fde002c729400d83ba038c0068ff10026001400083b5012a3d4c30282e10df2010402e80590a56150428482ff00ea003c1798245065e090c1a6805a801f038c20c8180801b038c00a8f43001a02e40158100801b005407180050002027c05d8605201e138472a802104c20034058838309f20172006c01501c63d0c00280010035001604f81dd001a0054002800101c602ec8069011201e1a940078e550042098409c864f09f220e441d83c700c61d2c04e801d0b9a15bc7cc400f81c6005405c8015020201340719011051e000480786a509c202c42c5825f0f521e9c41f883300ce0d0c342400d800a038c006810103ba00b47f8400d800a038c0068e610012003c0ee8ff0801f038c13c400d800a038c8139031000240cc0bc807308b607747f880131f9605dc045400583ba0014006809f0159003600a800503ba00d40234005801a00140ee80351fed00160078005009a01e2002c015001a077400780050382006401480a91bfd003e00f800d1cca00540ee8e5a801b003400f803303ba003c00a8e36801f00d40ee8e52801b00dc03483b5007a003c006403d83ba0d9a01bc005006e00d40ee801900ae3fea01bc005009a005403c81c103ba009a017c0b301f900160ee8004803f0774002800b8016116c00b8261003e00bc040875d107207bc2c287af024e14fc1af833f011a1c7c43587c1066100be00f84f908b6005c27081df0b0e00dc073810903de20d441c883b107e1d748ab874b21a60efc29f82ab07e60fc419e835f006600bc01a80e507be0f843b08767235e1ee43e081c705260f1c2a8803d0d061c3c198403d8e7619f43e68822806f161c130845b006e054c0a084fd10e600a43b3803d077e06e43eb802f0eb60494869403d828221cc425876710d6204c8d7845b005209841f883f502fa00f416790d30eba1d643d788390fce00bc01983df07c214fc327885706be010c2b381c70cfa206201ec261007a1e9c0178833024a193a01ec03d024d00de130845b0096434c01b864f10761d2c088404b8eba1ebc08840378e6e161c0ef845b0572133c01b81e9077e0fcc384853f0f521d2c41f8033005e0f7c1f080e5009e1d843b387070e0246bc41186890b6a0a340e340378fae41f4088401f84c2116c1e185d10fae1d6c83e882f21a6020429f81ef0572133c384814110e61d9c017802901c9005e0ee80170016005400e4005800a002e01a81dd0015005e0ee80c3065a005403984e1000a098422d853f0f5e1e9c3ae91571066434c845808103d20f0c1df864f0b0e14d4280880b01261d54769802b0249001600a8481000300140ee8000800b005c0494001803e00540008027013e02640eb83670009000631d80050002118c0378076800301f401b863b013e01ec00081cb009500de07a801f002a01f400e8005006e01c428283c70aa200cc71b8ed301aa3c72038c63b01c601c41e384c1024601b4044407d837615b4034863b01c6012c0b0808880ef00bc080401f83ba001403b8035000b001400a80e304d9005e18882eb046214441b78016800b077407184e11fe202f405880051dea007c05d807d1caa064c04e80dd0bd217842f7827f011101f607180c4800b038c00280c51ca9001627080bd0162038c7f88d311a5a404c12e809f0176064c030809d0eba1e048ab863b000a04f47cc900d065a064484590b507fa023c0b5807d08aa11642ac8823044e08a4057876701c902f60718f4301c6075c083409981c6022404c809a816b02d403540bb81c6409c00a8ffe80d7027c1da80bf0176005406380cb03ba01ac0198f2b064a02f2035c01501c60ed427080b1038201aa065c0150193038c0eb80e9026203a40eb8366818f02ec00a809f01c6077406540bb83ba02ea061c03500ed02fe07181dd0076009a05ec0151e8207047a5408981120d6a05dc00b01c60aba051c015014303247a0409b81c613840588ff101723ffc0c98e54813300d40df83670066002479f8f41032638da04ac2f90dfa0162048ce59005e03f4004846080bf008c80540038006017a032c0030269018e00181a68097000c02540178006005a030c00303f10106001804080bb000c076405b800604ba02cc0030409) (ReplayFast.packedGroup 4 0x1c0028003000a000400480130022000400480130d8601440a84009800e000408a80490031001e00a8009000e002c00981b08017001401040098002001c7e680131fea184c096800101e5001e003800103da0124001803100023d5a003c00103da012406680038046000400580032036001c013863b0011002e00b800a800f00047a3800320360034801860d000d00360008ff5001a003c005400d80023fd400e800d0121003e00e8001001a3d1c015802f004a0192006c0011a7234ec12e844f00c21d748ab909b010201fc1e184c7065210a42c184c30a6a155c40f90fb0b0601848ab85010e2604340604009896606d2001c00900060282004c0230c2200040038f468007000c0068e531e7e020c0048142801b008c00080031cb2003401380a902a1003600080031cb2097c226800d22ae426c229800b012e10bc00d400d8f2e1ebc0fa800f04ad000e0398641001a00a400f802700060082006c021001a41f44178a8703de1c2400e400d83da0a44016883b0e9607b4148879503ea0b740068a86805b1e540fa81f1060e116c3eb83bf0c9e00fc153402980420004005845b0cf201848ab8849077e0f0c1f784f9003a1b0c80c86f903120bcc186805905fe067a010c0010041))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31118 : (runProg 6 (evenMask 217) (s31118,get4 s31118 0) p31118).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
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
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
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
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  intro h3 h9 h50 h57 h75 h85 h89 h115 h122 h123 h125
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s31118 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3703,Z7589,(R u65 Z20 65)⟩,⟨Z926,Z5214,Z926,Z926⟩,⟨Z1839,(R Z5966 u75 75),Z1839,Z1839⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),Z6813,(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z3885,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R Z1146 u85 85),Z5369,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1974,Z6142,Z1974,Z1974⟩,⟨Z2807,(R Z7041 u85 85),Z2807,Z2807⟩⟩,⟨⟨(R u65 Z450 65),Z4871,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u123 (R u89 Z1401 89) 123),Z5537,(R u123 (R u89 Z1401 89) 123),(R u123 (R u89 Z1401 89) 123)⟩,⟨(R Z2159 u58 58),(R Z6348 u125 125),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u57 Z3106 57),(R Z7229 u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z664,Z5071,Z664,Z664⟩,⟨(R u32 Z1628 32),Z5764,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2351 48),Z6572,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3447,(R (R Z7382 u75 75) u125 125),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3758,(R Z7622 u125 125),(R u65 Z71 65)⟩,⟨Z992,Z5253,Z992,Z992⟩,⟨Z1870,Z6006,Z1870,Z1870⟩,⟨(R (R Z2650 u50 50) u51 51),Z6865,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z294,Z4620,Z294,Z294⟩,⟨(R Z1196 u85 85),Z5408,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2007,Z6216,Z2007,Z2007⟩,⟨(R Z2839 u115 115),Z7088,(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z498,Z4911,Z498,Z498⟩,⟨Z1466,Z5568,Z1466,Z1466⟩,⟨Z2202,(R Z6398 u125 125),Z2202,Z2202⟩,⟨Z3182,(R Z7298 u75 75),Z3182,Z3182⟩⟩,⟨⟨Z695,Z5107,Z695,Z695⟩,⟨(R u96 Z1652 96),Z5800,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2390 112),Z6630,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3512,(R Z7422 u125 125),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z158,Z3823,(R Z7669 u85 85),Z158⟩,⟨Z1031,Z5280,Z1031,Z1031⟩,⟨Z1918,Z6048,Z1918,Z1918⟩,⟨Z2734,(R Z6925 u75 75),Z2734,Z2734⟩⟩,⟨⟨Z329,Z4763,Z329,Z329⟩,⟨(R u96 Z1236 96),Z5442,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2038 48),(R Z6264 u75 75),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2892,(R Z7144 u125 125),Z2892,Z2892⟩⟩,⟨⟨(R u3 Z520 3),Z4981,(R u3 Z520 3),(R u3 Z520 3)⟩,⟨(R u32 Z1530 32),Z5649,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2269 112),Z6432,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7322 u75 75),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z739,Z5145,Z739,Z739⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5833,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2433 112),(R Z6732 u75 75),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3589,Z7493,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3862,Z7798,(R Z191 u67 67)⟩,⟨Z1105,Z5312,Z1105,Z1105⟩,⟨Z1950,(R Z6100 u125 125),Z1950,Z1950⟩,⟨Z2773,(R Z6973 u85 85),Z2773,Z2773⟩⟩,⟨⟨Z374,Z4818,Z374,Z374⟩,⟨(R Z1333 u58 58),Z5479,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨Z2083,(R Z6304 u85 85),Z2083,Z2083⟩,⟨(R u123 Z3035 123),(R (R Z7187 u75 75) u125 125),(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨Z618,Z5052,Z618,Z618⟩,⟨(R u32 Z1575 32),Z5731,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2315,(R Z6478 u85 85),Z2315,Z2315⟩,⟨Z3392,(R Z7355 u75 75),Z3392,Z3392⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5177,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u3 Z1774 3),Z5868,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u112 Z2474 112),(R Z6772 u75 75),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3656,Z7539,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3710,Z7597,(R u65 Z30 65)⟩,⟨(R Z932 u81 81),Z5221,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1846,Z5978,Z1846,Z1846⟩,⟨(R u113 Z2552 113),(R Z6824 u85 85),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z282,Z4104,Z282,Z282⟩,⟨Z1160,Z5373,Z1160,Z1160⟩,⟨Z1978,Z6152,Z1978,Z1978⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z7056 u75 75) u85 85),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z472,Z4882,Z472,Z472⟩,⟨(R u32 Z1425 32),Z5543,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u122 Z2168 122),(R Z6356 u85 85),(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u57 Z3112 57),Z7250,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z668,Z5083,Z668,Z668⟩,⟨(R u32 Z1636 32),Z5781,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2362 48),Z6584,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3455,(R (R Z7394 u75 75) u125 125),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z3762,(R Z7645 u85 85),(R u3 (R u1 Z92 1) 3)⟩,⟨Z1005,Z5261,Z1005,Z1005⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6016,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2672,Z6894,Z2672,Z2672⟩⟩,⟨⟨Z298,Z4720,Z298,Z298⟩,⟨(R u32 Z1206 32),Z5413,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2015,(R Z6238 u75 75),Z2015,Z2015⟩,⟨Z2847,Z7099,Z2847,Z2847⟩⟩,⟨⟨Z503,Z4926,Z503,Z503⟩,⟨Z1480,Z5581,Z1480,Z1480⟩,⟨(R u123 Z2223 123),Z6410,(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨(R Z3208 u125 125),(R (R Z7306 u75 75) u125 125),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨Z705,Z5118,Z705,Z705⟩,⟨(R u96 Z1656 96),Z5809,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2405 48),(R Z6652 u125 125),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3519,Z7446,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z179,Z3828,Z7741,Z179⟩,⟨Z1038,Z5288,Z1038,Z1038⟩,⟨Z1923,Z6062,Z1923,Z1923⟩,⟨Z2754,Z6939,Z2754,Z2754⟩⟩,⟨⟨Z341,Z4774,Z341,Z341⟩,⟨(R u96 Z1244 96),Z5460,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2045 48),(R Z6272 u75 75),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u122 Z2985 122),Z7154,(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨(R u3 Z530 3),Z5007,(R u3 Z530 3),(R u3 Z530 3)⟩,⟨(R u32 Z1534 32),Z5709,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2279 112),(R Z6448 u125 125),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3326,(R Z7326 u75 75),Z3326,Z3326⟩⟩,⟨⟨Z747,Z5152,Z747,Z747⟩,⟨Z1751,Z5837,Z1751,Z1751⟩,⟨(R u112 Z2437 112),(R Z6748 u75 75),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3616,(R Z7500 u125 125),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3868,Z7819,(R u65 Z227 65)⟩,⟨Z1121,Z5324,Z1121,Z1121⟩,⟨Z1956,Z6112,Z1956,Z1956⟩,⟨Z2779,Z6994,Z2779,Z2779⟩⟩,⟨⟨Z380,Z4850,Z380,Z380⟩,⟨(R u122 (R u89 Z1342 89) 122),Z5487,(R u122 (R u89 Z1342 89) 122),(R u122 (R u89 Z1342 89) 122)⟩,⟨Z2110,Z6316,Z2110,Z2110⟩,⟨(R u123 (R (R Z3049 u115 115) u121 121) 123),Z7195,(R u123 (R (R Z3049 u115 115) u121 121) 123),(R u123 (R (R Z3049 u115 115) u121 121) 123)⟩⟩,⟨⟨Z634,Z5058,Z634,Z634⟩,⟨(R u32 Z1580 32),Z5744,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2326,Z6534,Z2326,Z2326⟩,⟨Z3397,(R Z7363 u75 75),Z3397,Z3397⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5185,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5872,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2478 112),Z6780,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3663,Z7548,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3724,Z7601,(R u65 Z63 65)⟩,⟨(R u3 Z942 3),Z5230,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨Z1853,Z5990,Z1853,Z1853⟩,⟨(R u122 (R u113 Z2556 113) 122),Z6848,(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩⟩,⟨⟨Z286,Z4212,Z286,Z286⟩,⟨Z1167,Z5380,Z1167,Z1167⟩,⟨Z1992,(R Z6168 u125 125),Z1992,Z1992⟩,⟨Z2823,(R (R Z7067 u75 75) u125 125),Z2823,Z2823⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4896,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1432 32),Z5555,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u122 Z2172 122),Z6368,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨Z3121,Z7265,Z3121,Z3121⟩⟩,⟨⟨Z676,Z5097,Z676,Z676⟩,⟨(R u96 Z1644 96),Z5785,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2376 112),(R Z6600 u125 125),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3465,Z7405,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z3794,(R Z7654 u85 85),(R u3 (R u1 Z102 1) 3)⟩,⟨Z1017,Z5265,Z1017,Z1017⟩,⟨Z1900,Z6032,Z1900,Z1900⟩,⟨(R Z2676 u115 115),Z6910,(R Z2676 u115 115),(R Z2676 u115 115)⟩⟩,⟨⟨(R u3 Z306 3),Z4741,(R u3 Z306 3),(R u3 Z306 3)⟩,⟨(R u32 Z1215 32),Z5417,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2019,(R (R Z6246 u75 75) u85 85),Z2019,Z2019⟩,⟨Z2865,(R Z7109 u85 85),Z2865,Z2865⟩⟩,⟨⟨Z507,Z4943,Z507,Z507⟩,⟨(R Z1489 u25 25),Z5585,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R Z2237 u75 75),Z6415,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R Z3261 u125 125),(R Z7311 u75 75),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z720,Z5133,Z720,Z720⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5813,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2410 48),(R Z6672 u125 125),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3525,(R Z7460 u125 125),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z183,Z3832,(R Z7758 u125 125),Z183⟩,⟨Z1044,Z5294,Z1044,Z1044⟩,⟨Z1934,Z6070,Z1934,Z1934⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6958 u125 125),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R Z348 u67 67),Z4799,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u89 Z1283 89),Z5468,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨(R u112 Z2058 112),(R Z6280 u75 75),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u122 Z2992 122),(R Z7174 u75 75),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z588,Z5019,Z588,Z588⟩,⟨(R u96 Z1548 96),Z5716,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2295,(R Z6460 u85 85),Z2295,Z2295⟩,⟨Z3335,(R (R Z7333 u75 75) u85 85),Z3335,Z3335⟩⟩,⟨⟨Z765,Z5158,Z765,Z765⟩,⟨Z1757,Z5852,Z1757,Z1757⟩,⟨(R u48 Z2461 48),Z6756,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3620,Z7524,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3876,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨Z1138,Z5335,Z1138,Z1138⟩,⟨Z1966,(R Z6122 u85 85),Z1966,Z1966⟩,⟨Z2783,Z7004,Z2783,Z2783⟩⟩,⟨⟨Z391,Z4860,Z391,Z391⟩,⟨(R u122 Z1353 122),Z5501,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R Z2130 u121 121),Z6324,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R (R Z3074 u58 58) u59 59),Z7209,(R (R Z3074 u58 58) u59 59),(R (R Z3074 u58 58) u59 59)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5063,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1600 96),Z5749,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2342 u125 125),Z6544,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3432,(R (R Z7369 u75 75) u125 125),Z3432,Z3432⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5191,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1819,Z5895,Z1819,Z1819⟩,⟨(R u112 Z2482 112),(R Z6792 u125 125),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3670,(R Z7569 u85 85),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3750,Z7612,(R u65 Z67 65)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5237,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1863,Z5998,Z1863,Z1863⟩,⟨Z2645,Z6856,Z2645,Z2645⟩⟩,⟨⟨Z290,Z4536,Z290,Z290⟩,⟨Z1191,Z5389,Z1191,Z1191⟩,⟨Z1999,Z6182,Z1999,Z1999⟩,⟨(R Z2834 u115 115),(R Z7083 u85 85),(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z491,Z4902,Z491,Z491⟩,⟨(R u96 Z1450 96),Z5562,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2184,Z6380,Z2184,Z2184⟩,⟨Z3167,(R Z7286 u125 125),Z3167,Z3167⟩⟩,⟨⟨Z680,Z5103,Z680,Z680⟩,⟨(R u96 Z1648 96),Z5792,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2386 112),Z6612,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3496,Z7414,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u3 Z146 3),Z3816,(R Z7660 u85 85),(R u3 Z146 3)⟩,⟨Z1023,Z5271,Z1023,Z1023⟩,⟨Z1907,(R Z6040 u75 75),Z1907,Z1907⟩,⟨(R u113 Z2708 113),(R (R Z6920 u75 75) u85 85),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z310,Z4754,Z310,Z310⟩,⟨(R u32 Z1221 32),Z5424,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2024,(R Z6256 u75 75),Z2024,Z2024⟩,⟨Z2887,(R (R Z7117 u85 85) u125 125),Z2887,Z2887⟩⟩,⟨⟨Z511,Z4961,Z511,Z511⟩,⟨(R u32 Z1520 32),Z5624,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2255 48),Z6421,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7315 u75 75),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z735,Z5141,Z735,Z735⟩,⟨Z1723,Z5828,Z1723,Z1723⟩,⟨(R u112 Z2429 112),(R Z6698 u125 125),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3536,(R Z7482 u125 125),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z187,Z3858,Z7777,Z187⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5305,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1942,Z6080,Z1942,Z1942⟩,⟨Z2768,Z6964,Z2768,Z2768⟩⟩,⟨⟨Z353,Z4808,Z353,Z353⟩,⟨(R (R u89 (R Z1305 u81 81) 89) u121 121),Z5473,(R (R u89 (R Z1305 u81 81) 89) u121 121),(R (R u89 (R Z1305 u81 81) 89) u121 121)⟩,⟨(R u112 Z2071 112),Z6296,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u122 (R Z2996 u121 121) 122),(R Z7180 u75 75),(R u122 (R Z2996 u121 121) 122),(R u122 (R Z2996 u121 121) 122)⟩⟩,⟨⟨(R Z612 u75 75),Z5035,(R Z612 u75 75),(R Z612 u75 75)⟩,⟨(R u96 Z1559 96),Z5724,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2311,(R Z6470 u85 85),Z2311,Z2311⟩,⟨Z3372,(R (R Z7337 u75 75) u85 85),Z3372,Z3372⟩⟩,⟨⟨(R Z775 u75 75),Z5164,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1762,Z5864,Z1762,Z1762⟩,⟨(R u48 Z2467 48),(R Z6766 u75 75),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3637,Z7533,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z263,Z3880,Z263,Z263⟩,⟨(R Z1142 u85 85),Z5339,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1970,Z6134,Z1970,Z1970⟩,⟨Z2787,Z7017,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z437 65),Z4865,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u123 (R u89 Z1390 89) 123),Z5506,(R u123 (R u89 Z1390 89) 123),(R u123 (R u89 Z1390 89) 123)⟩,⟨Z2136,Z6332,Z2136,Z2136⟩,⟨(R u123 (R u122 Z3080 122) 123),Z7220,(R u123 (R u122 Z3080 122) 123),(R u123 (R u122 Z3080 122) 123)⟩⟩,⟨⟨Z651,Z5067,Z651,Z651⟩,⟨(R u96 Z1605 96),Z5757,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R Z2346 u125 125),Z6554,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3437,(R (R Z7376 u75 75) u125 125),Z3437,Z3437⟩⟩,⟨⟨Z921,Z5203,Z921,Z921⟩,⟨Z1828,Z5954,Z1828,Z1828⟩,⟨(R u112 Z2487 112),Z6809,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3680,(R Z7573 u85 85),Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3704,Z7590,(R u65 Z21 65)⟩,⟨Z927,Z5217,Z927,Z927⟩,⟨Z1843,(R Z5968 u75 75),Z1843,Z1843⟩,⟨(R u113 Z2549 113),(R Z6817 u125 125),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z276,Z3886,Z276,Z276⟩,⟨Z1147,Z5370,Z1147,Z1147⟩,⟨Z1975,Z6146,Z1975,Z1975⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z7052 u125 125),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z4872,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u123 Z1404 123),Z5538,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨(R Z2162 u58 58),Z6350,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3108,(R Z7230 u85 85),Z3108,Z3108⟩⟩,⟨⟨Z665,Z5072,Z665,Z665⟩,⟨(R u32 Z1629 32),Z5765,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2352 48),Z6574,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3449,(R Z7383 u75 75),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z3759,(R Z7626 u125 125),(R u3 (R u1 Z89 1) 3)⟩,⟨Z993,Z5258,Z993,Z993⟩,⟨Z1871,Z6008,Z1871,Z1871⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6868 u125 125),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z295,Z4656,Z295,Z295⟩,⟨(R Z1197 u85 85),Z5409,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2010,(R Z6230 u125 125),Z2010,Z2010⟩,⟨Z2840,Z7090,Z2840,Z2840⟩⟩,⟨⟨Z500,Z4916,Z500,Z500⟩,⟨Z1474,Z5577,Z1474,Z1474⟩,⟨Z2204,(R Z6400 u125 125),Z2204,Z2204⟩,⟨(R Z3184 u58 58),(R Z7299 u75 75),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨Z697,Z5110,Z697,Z697⟩,⟨(R u96 Z1653 96),Z5801,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2402 48),Z6632,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3514,(R Z7425 u85 85),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z159,Z3824,(R (R Z7681 u85 85) u125 125),Z159⟩,⟨Z1034,Z5281,Z1034,Z1034⟩,⟨Z1919,Z6050,Z1919,Z1919⟩,⟨Z2748,(R Z6927 u75 75),Z2748,Z2748⟩⟩,⟨⟨Z330,Z4767,Z330,Z330⟩,⟨(R u96 Z1238 96),Z5454,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2039 48),(R Z6266 u75 75),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u57 (R u49 Z2910 49) 57),Z7145,(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨(R u3 Z521 3),Z4982,(R u3 Z521 3),(R u3 Z521 3)⟩,⟨(R u32 Z1531 32),Z5652,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2273 112),Z6434,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7323 u75 75),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z740,Z5146,Z740,Z740⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5834,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2434 112),Z6735,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3613,Z7494,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3863,Z7799,(R Z192 u67 67)⟩,⟨Z1114,Z5313,Z1114,Z1114⟩,⟨Z1953,(R Z6106 u75 75),Z1953,Z1953⟩,⟨Z2774,(R Z6975 u85 85),Z2774,Z2774⟩⟩,⟨⟨Z377,Z4825,Z377,Z377⟩,⟨(R u122 (R u89 Z1337 89) 122),Z5480,(R u122 (R u89 Z1337 89) 122),(R u122 (R u89 Z1337 89) 122)⟩,⟨(R u57 Z2089 57),Z6310,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u123 Z3044 123),Z7189,(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨Z621,Z5053,Z621,Z621⟩,⟨(R u32 Z1576 32),Z5733,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2318,(R Z6480 u85 85),Z2318,Z2318⟩,⟨Z3393,(R Z7357 u75 75),Z3393,Z3393⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5178,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u3 Z1783 3),Z5869,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u112 Z2475 112),(R Z6774 u75 75),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3658,(R Z7545 u125 125),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3715,Z7598,(R u65 Z32 65)⟩,⟨(R Z933 u81 81),Z5224,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1847,Z5980,Z1847,Z1847⟩,⟨(R u122 (R u113 Z2553 113) 122),(R (R Z6828 u85 85) u125 125),(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩⟩,⟨⟨Z283,Z4124,Z283,Z283⟩,⟨Z1161,Z5374,Z1161,Z1161⟩,⟨Z1988,Z6154,Z1988,Z1988⟩,⟨Z2815,(R Z7059 u75 75),Z2815,Z2815⟩⟩,⟨⟨Z475,Z4884,Z475,Z475⟩,⟨(R u32 Z1426 32),Z5547,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2169,Z6362,Z2169,Z2169⟩,⟨Z3115,(R Z7256 u125 125),Z3115,Z3115⟩⟩,⟨⟨Z669,Z5087,Z669,Z669⟩,⟨(R u32 Z1638 32),Z5782,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2363 48),Z6586,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3456,Z7402,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z3763,(R (R Z7651 u85 85) u125 125),(R u3 (R u1 Z99 1) 3)⟩,⟨Z1010,Z5262,Z1010,Z1010⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6026 u125 125),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2673,Z6896,Z2673,Z2673⟩⟩,⟨⟨Z299,Z4724,Z299,Z299⟩,⟨(R u32 Z1209 32),Z5414,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2016,(R Z6240 u75 75),Z2016,Z2016⟩,⟨Z2852,Z7100,Z2852,Z2852⟩⟩,⟨⟨Z504,Z4927,Z504,Z504⟩,⟨Z1482,Z5582,Z1482,Z1482⟩,⟨(R u123 Z2227 123),Z6412,(R u123 Z2227 123),(R u123 Z2227 123)⟩,⟨(R Z3233 u59 59),(R Z7307 u75 75),(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩,⟨⟨Z706,Z5122,Z706,Z706⟩,⟨(R u96 Z1657 96),Z5810,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2407 48),Z6656,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3521,(R Z7452 u125 125),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z180,Z3829,(R Z7747 u125 125),Z180⟩,⟨Z1039,Z5290,Z1039,Z1039⟩,⟨Z1924,Z6064,Z1924,Z1924⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6945 u125 125),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z342,Z4775,Z342,Z342⟩,⟨(R u96 Z1245 96),Z5462,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2047 48),(R Z6274 u75 75),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u122 Z2988 122),(R Z7157 u125 125),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z531,Z5014,Z531,Z531⟩,⟨(R u32 Z1535 32),Z5712,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2281 112),(R Z6454 u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3328,(R Z7327 u75 75),Z3328,Z3328⟩⟩,⟨⟨Z748,Z5154,Z748,Z748⟩,⟨Z1753,Z5848,Z1753,Z1753⟩,⟨(R u48 Z2456 48),Z6751,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3617,(R Z7503 u85 85),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3873,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1133,Z5326,Z1133,Z1133⟩,⟨Z1957,Z6114,Z1957,Z1957⟩,⟨Z2780,Z6996,Z2780,Z2780⟩⟩,⟨⟨Z382,Z4854,Z382,Z382⟩,⟨(R u122 (R u89 Z1343 89) 122),Z5493,(R u122 (R u89 Z1343 89) 122),(R u122 (R u89 Z1343 89) 122)⟩,⟨Z2113,Z6318,Z2113,Z2113⟩,⟨(R u123 (R (R Z3051 u115 115) u121 121) 123),(R Z7201 u125 125),(R u123 (R (R Z3051 u115 115) u121 121) 123),(R u123 (R (R Z3051 u115 115) u121 121) 123)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5059,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1581 32),Z5745,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2330,Z6536,Z2330,Z2330⟩,⟨Z3399,(R Z7364 u75 75),Z3399,Z3399⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5186,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5874,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2479 112),Z6784,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3665,(R Z7551 u125 125),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3733,(R Z7604 u125 125),(R u65 Z64 65)⟩,⟨(R (R Z958 u17 17) u51 51),Z5231,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1854,Z5992,Z1854,Z1854⟩,⟨(R u122 (R u113 Z2557 113) 122),Z6849,(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩⟩,⟨⟨Z287,Z4216,Z287,Z287⟩,⟨Z1173,Z5381,Z1173,Z1173⟩,⟨Z1993,(R Z6170 u75 75),Z1993,Z1993⟩,⟨Z2827,Z7068,Z2827,Z2827⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4897,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1440 96),Z5557,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u122 Z2176 122),Z6370,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R u57 Z3124 57),Z7273,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z677,Z5098,Z677,Z677⟩,⟨(R u96 Z1645 96),Z5786,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2377 112),Z6604,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3488,Z7407,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z3810,(R Z7655 u85 85),(R u3 (R u1 Z103 1) 3)⟩,⟨Z1018,Z5266,Z1018,Z1018⟩,⟨Z1901,Z6034,Z1901,Z1901⟩,⟨(R Z2677 u115 115),(R Z6917 u75 75),(R Z2677 u115 115),(R Z2677 u115 115)⟩⟩,⟨⟨(R u3 Z307 3),Z4746,(R u3 Z307 3),(R u3 Z307 3)⟩,⟨(R u32 Z1216 32),Z5420,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2021,(R (R Z6247 u75 75) u85 85),Z2021,Z2021⟩,⟨Z2866,(R Z7110 u85 85),Z2866,Z2866⟩⟩,⟨⟨Z508,Z4950,Z508,Z508⟩,⟨(R u89 Z1498 89),Z5586,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u48 Z2249 48),Z6416,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3264,(R Z7312 u75 75),Z3264,Z3264⟩⟩,⟨⟨Z721,Z5138,Z721,Z721⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5814,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2411 48),Z6676,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3528,Z7461,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z184,Z3837,Z7769,Z184⟩,⟨(R (R Z1064 u17 17) u53 53),Z5298,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1936,Z6072,Z1936,Z1936⟩,⟨Z2762,(R Z6959 u85 85),Z2762,Z2762⟩⟩,⟨⟨(R Z349 u67 67),Z4802,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u89 Z1292 89),Z5470,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨(R u112 Z2061 112),(R (R Z6290 u75 75) u125 125),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u122 (R Z2993 u121 121) 122),(R Z7175 u75 75),(R u122 (R Z2993 u121 121) 122),(R u122 (R Z2993 u121 121) 122)⟩⟩,⟨⟨Z590,Z5025,Z590,Z590⟩,⟨(R u96 Z1549 96),Z5720,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2305,(R Z6464 u85 85),Z2305,Z2305⟩,⟨Z3337,(R (R Z7334 u75 75) u85 85),Z3337,Z3337⟩⟩,⟨⟨(R Z772 u75 75),Z5160,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1759,Z5859,Z1759,Z1759⟩,⟨(R u48 Z2462 48),Z6757,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3632,(R Z7530 u125 125),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z247,Z3877,Z247,Z247⟩,⟨Z1139,Z5336,Z1139,Z1139⟩,⟨Z1967,(R Z6124 u85 85),Z1967,Z1967⟩,⟨Z2784,(R Z7008 u125 125),Z2784,Z2784⟩⟩,⟨⟨Z403,Z4861,Z403,Z403⟩,⟨Z1360,Z5502,Z1360,Z1360⟩,⟨(R Z2133 u121 121),Z6326,(R Z2133 u121 121),(R Z2133 u121 121)⟩,⟨(R (R Z3075 u58 58) u59 59),(R Z7214 u125 125),(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩⟩,⟨⟨Z645,Z5064,Z645,Z645⟩,⟨(R u96 Z1602 96),Z5750,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2343,Z6548,Z2343,Z2343⟩,⟨Z3433,(R Z7370 u75 75),Z3433,Z3433⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5192,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1820,Z5922,Z1820,Z1820⟩,⟨(R u112 Z2483 112),Z6799,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3672,(R Z7570 u85 85),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3755,Z7613,(R u65 Z68 65)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5242,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1865,Z6000,Z1865,Z1865⟩,⟨Z2646,(R Z6862 u125 125),Z2646,Z2646⟩⟩,⟨⟨Z291,Z4552,Z291,Z291⟩,⟨Z1192,Z5393,Z1192,Z1192⟩,⟨Z2002,Z6184,Z2002,Z2002⟩,⟨(R Z2835 u115 115),Z7085,(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z492,Z4903,Z492,Z492⟩,⟨(R u96 Z1456 96),Z5563,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2189,Z6384,Z2189,Z2189⟩,⟨(R Z3179 u58 58),(R Z7293 u75 75),(R Z3179 u58 58),(R Z3179 u58 58)⟩⟩,⟨⟨Z689,Z5104,Z689,Z689⟩,⟨(R u96 Z1649 96),Z5794,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2387 112),Z6616,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3498,Z7415,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u3 Z147 3),Z3817,(R (R Z7666 u85 85) u125 125),(R u3 Z147 3)⟩,⟨Z1025,Z5272,Z1025,Z1025⟩,⟨Z1911,Z6042,Z1911,Z1911⟩,⟨(R u113 Z2713 113),(R Z6922 u75 75),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u3 Z317 3),Z4757,(R u3 Z317 3),(R u3 Z317 3)⟩,⟨(R u96 Z1229 96),Z5426,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2025,(R Z6258 u75 75),Z2025,Z2025⟩,⟨Z2888,Z7130,Z2888,Z2888⟩⟩,⟨⟨(R u3 Z517 3),Z4965,(R u3 Z517 3),(R u3 Z517 3)⟩,⟨(R u32 Z1521 32),Z5638,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2259 48),Z6423,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7316 u75 75),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z736,Z5142,Z736,Z736⟩,⟨(R (R Z1733 u33 33) u50 50),Z5830,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2430 112),(R Z6700 u125 125),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3564,(R Z7489 u85 85),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3859,(R Z7781 u125 125),(R Z188 u67 67)⟩,⟨Z1095,Z5306,Z1095,Z1095⟩,⟨Z1943,Z6084,Z1943,Z1943⟩,⟨Z2769,Z6965,Z2769,Z2769⟩⟩,⟨⟨Z354,Z4811,Z354,Z354⟩,⟨(R (R u89 (R Z1306 u81 81) 89) u121 121),Z5476,(R (R u89 (R Z1306 u81 81) 89) u121 121),(R (R u89 (R Z1306 u81 81) 89) u121 121)⟩,⟨(R u112 Z2073 112),Z6298,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u122 (R Z2997 u121 121) 122),(R Z7181 u75 75),(R u122 (R Z2997 u121 121) 122),(R u122 (R Z2997 u121 121) 122)⟩⟩,⟨⟨(R Z614 u75 75),Z5042,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1560 96),Z5727,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2312,(R Z6472 u85 85),Z2312,Z2312⟩,⟨Z3375,(R (R Z7339 u75 75) u85 85),Z3375,Z3375⟩⟩,⟨⟨Z777,Z5167,Z777,Z777⟩,⟨Z1763,Z5865,Z1763,Z1763⟩,⟨(R u48 Z2471 48),(R Z6769 u75 75),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3639,Z7534,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z267,Z3881,Z267,Z267⟩,⟨(R Z1143 u85 85),Z5351,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1971,Z6136,Z1971,Z1971⟩,⟨Z2795,(R Z7030 u125 125),Z2795,Z2795⟩⟩,⟨⟨(R u89 (R u65 Z440 65) 89),Z4866,(R u89 (R u65 Z440 65) 89),(R u89 (R u65 Z440 65) 89)⟩,⟨(R u123 Z1395 123),Z5507,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨Z2145,Z6334,Z2145,Z2145⟩,⟨(R u123 (R u122 Z3081 122) 123),Z7221,(R u123 (R u122 Z3081 122) 123),(R u123 (R u122 Z3081 122) 123)⟩⟩,⟨⟨Z652,Z5068,Z652,Z652⟩,⟨(R u96 Z1606 96),Z5758,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R Z2347 u125 125),Z6556,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3439,(R Z7377 u75 75),Z3439,Z3439⟩⟩,⟨⟨Z922,Z5208,Z922,Z922⟩,⟨Z1830,Z5956,Z1830,Z1830⟩,⟨(R u113 Z2507 113),Z6810,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3684,(R Z7574 u85 85),Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3706,Z7592,(R u65 Z23 65)⟩,⟨Z929,Z5218,Z929,Z929⟩,⟨Z1844,Z5970,Z1844,Z1844⟩,⟨(R u122 (R u113 Z2550 113) 122),(R Z6820 u85 85),(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩⟩,⟨⟨Z277,Z4012,Z277,Z277⟩,⟨Z1148,Z5371,Z1148,Z1148⟩,⟨Z1976,Z6148,Z1976,Z1976⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z7054 u75 75),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z459,Z4874,Z459,Z459⟩,⟨(R u32 Z1419 32),Z5540,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u122 Z2165 122),Z6352,(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨Z3109,(R Z7232 u85 85),Z3109,Z3109⟩⟩,⟨⟨Z666,Z5077,Z666,Z666⟩,⟨(R u32 Z1632 32),Z5767,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2360 48),Z6578,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3452,(R (R Z7387 u75 75) u125 125),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z3760,(R Z7629 u125 125),(R u3 (R u1 Z90 1) 3)⟩,⟨Z999,Z5259,Z999,Z999⟩,⟨Z1873,Z6012,Z1873,Z1873⟩,⟨Z2670,Z6887,Z2670,Z2670⟩⟩,⟨⟨Z296,Z4704,Z296,Z296⟩,⟨(R Z1198 u85 85),Z5410,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2013,(R Z6232 u125 125),Z2013,Z2013⟩,⟨Z2841,(R Z7094 u125 125),Z2841,Z2841⟩⟩,⟨⟨Z501,Z4920,Z501,Z501⟩,⟨Z1475,Z5579,Z1475,Z1475⟩,⟨(R Z2212 u59 59),(R Z6402 u85 85),(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R u122 Z3201 122),(R Z7300 u75 75),(R u122 Z3201 122),(R u122 Z3201 122)⟩⟩,⟨⟨Z702,Z5114,Z702,Z702⟩,⟨(R u96 Z1654 96),Z5807,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2403 48),Z6636,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3515,(R Z7427 u85 85),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z160,Z3825,Z7734,Z160⟩,⟨Z1036,Z5283,Z1036,Z1036⟩,⟨Z1920,(R Z6054 u85 85),Z1920,Z1920⟩,⟨Z2749,(R (R Z6931 u75 75) u125 125),Z2749,Z2749⟩⟩,⟨⟨Z335,Z4769,Z335,Z335⟩,⟨(R u96 Z1241 96),Z5455,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2041 48),(R Z6268 u75 75),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R (R u57 (R Z2916 u25 25) 57) u58 58) u59 59),(R Z7151 u125 125),(R (R (R u57 (R Z2916 u25 25) 57) u58 58) u59 59),(R (R (R u57 (R Z2916 u25 25) 57) u58 58) u59 59)⟩⟩,⟨⟨Z522,Z4992,Z522,Z522⟩,⟨(R u32 Z1532 32),Z5658,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2274 112),Z6436,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3318,(R Z7324 u75 75),Z3318,Z3318⟩⟩,⟨⟨Z742,Z5147,Z742,Z742⟩,⟨Z1749,Z5835,Z1749,Z1749⟩,⟨(R u112 Z2435 112),Z6741,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3614,Z7495,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3864,(R Z7811 u125 125),(R u65 Z221 65)⟩,⟨Z1117,Z5318,Z1117,Z1117⟩,⟨Z1954,(R Z6108 u75 75),Z1954,Z1954⟩,⟨Z2775,(R Z6976 u85 85),Z2775,Z2775⟩⟩,⟨⟨Z378,Z4828,Z378,Z378⟩,⟨(R u89 Z1338 89),Z5484,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u57 Z2095 57),Z6312,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u123 (R (R Z3046 u115 115) u121 121) 123),(R Z7190 u85 85),(R u123 (R (R Z3046 u115 115) u121 121) 123),(R u123 (R (R Z3046 u115 115) u121 121) 123)⟩⟩,⟨⟨Z622,Z5054,Z622,Z622⟩,⟨(R u32 Z1578 32),Z5738,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2319,(R (R Z6490 u85 85) u125 125),Z2319,Z2319⟩,⟨Z3394,(R (R Z7361 u75 75) u125 125),Z3394,Z3394⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5183,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5870,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2476 112),(R (R Z6778 u75 75) u125 125),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3660,Z7546,Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z3716,Z7599,(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨(R Z934 u81 81),Z5225,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1848,(R Z5982 u85 85),Z1848,Z1848⟩,⟨(R u113 Z2554 113),Z6839,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z284,Z4148,Z284,Z284⟩,⟨Z1163,Z5377,Z1163,Z1163⟩,⟨Z1989,Z6156,Z1989,Z1989⟩,⟨Z2821,(R Z7061 u75 75),Z2821,Z2821⟩⟩,⟨⟨Z478,Z4885,Z478,Z478⟩,⟨(R u32 Z1430 32),Z5548,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u122 Z2170 122),Z6364,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u57 Z3117 57),Z7258,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z670,Z5091,Z670,Z670⟩,⟨(R u32 Z1642 32),Z5783,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2364 48),Z6588,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3460,Z7403,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3764,(R Z7652 u85 85),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1014,Z5263,Z1014,Z1014⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6028 u125 125),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2674,(R Z6900 u125 125),Z2674,Z2674⟩⟩,⟨⟨Z300,Z4732,Z300,Z300⟩,⟨(R u32 Z1210 32),Z5415,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2017,(R Z6242 u75 75),Z2017,Z2017⟩,⟨Z2853,Z7102,Z2853,Z2853⟩⟩,⟨⟨Z505,Z4932,Z505,Z505⟩,⟨Z1486,Z5583,Z1486,Z1486⟩,⟨(R u123 Z2229 123),Z6413,(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨(R Z3234 u59 59),(R (R Z7308 u75 75) u85 85),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨Z714,Z5127,Z714,Z714⟩,⟨(R u96 Z1658 96),Z5811,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2408 48),Z6660,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3522,Z7453,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z181,Z3830,Z7748,Z181⟩,⟨Z1040,Z5291,Z1040,Z1040⟩,⟨Z1930,Z6066,Z1930,Z1930⟩,⟨(R (R Z2756 u50 50) u53 53),Z6950,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z346,Z4779,Z346,Z346⟩,⟨(R u96 Z1247 96),Z5463,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2048 48),(R Z6276 u75 75),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u122 Z2989 122),(R Z7166 u125 125),(R u122 Z2989 122),(R u122 Z2989 122)⟩⟩,⟨⟨Z565,Z5015,Z565,Z565⟩,⟨(R u96 Z1546 96),Z5713,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2286 112),(R Z6456 u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3331,(R Z7328 u75 75),Z3331,Z3331⟩⟩,⟨⟨Z749,Z5156,Z749,Z749⟩,⟨Z1755,Z5849,Z1755,Z1755⟩,⟨(R u48 Z2457 48),(R Z6752 u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3618,(R Z7505 u85 85),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3874,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1134,Z5330,Z1134,Z1134⟩,⟨Z1958,Z6118,Z1958,Z1958⟩,⟨Z2781,Z7001,Z2781,Z2781⟩⟩,⟨⟨Z383,Z4857,Z383,Z383⟩,⟨(R u122 Z1348 122),Z5494,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨Z2116,Z6320,Z2116,Z2116⟩,⟨Z3052,Z7207,Z3052,Z3052⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5060,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1582 32),Z5746,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2332,Z6538,Z2332,Z2332⟩,⟨Z3418,(R Z7365 u75 75),Z3418,Z3418⟩⟩,⟨⟨Z883,Z5188,Z883,Z883⟩,⟨(R (R Z1817 u67 67) u115 115),Z5879,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2480 112),Z6786,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3666,(R Z7560 u125 125),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3735,Z7605,(R u65 Z65 65)⟩,⟨Z967,Z5233,Z967,Z967⟩,⟨Z1856,Z5994,Z1856,Z1856⟩,⟨(R u113 Z2558 113),Z6851,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z288,Z4236,Z288,Z288⟩,⟨Z1180,Z5386,Z1180,Z1180⟩,⟨Z1996,Z6174,Z1996,Z1996⟩,⟨Z2828,Z7075,Z2828,Z2828⟩⟩,⟨⟨Z488,Z4900,Z488,Z488⟩,⟨(R u96 Z1444 96),Z5558,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u122 Z2179 122),Z6372,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨Z3158,Z7274,Z3158,Z3158⟩⟩,⟨⟨Z678,Z5100,Z678,Z678⟩,⟨(R u96 Z1646 96),Z5787,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2378 112),Z6606,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3491,(R Z7410 u125 125),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3811,(R Z7656 u85 85),(R u3 (R u1 Z104 1) 3)⟩,⟨Z1019,Z5267,Z1019,Z1019⟩,⟨Z1905,Z6036,Z1905,Z1905⟩,⟨(R Z2678 u115 115),(R Z6918 u75 75),(R Z2678 u115 115),(R Z2678 u115 115)⟩⟩,⟨⟨Z308,Z4750,Z308,Z308⟩,⟨(R u32 Z1218 32),Z5422,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2022,(R (R Z6248 u75 75) u85 85),Z2022,Z2022⟩,⟨Z2867,(R Z7111 u85 85),Z2867,Z2867⟩⟩,⟨⟨Z509,Z4955,Z509,Z509⟩,⟨(R u89 Z1504 89),Z5603,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u48 Z2253 48),Z6418,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7313 u75 75),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z723,Z5139,Z723,Z723⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5815,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2427,(R Z6686 u125 125),Z2427,Z2427⟩,⟨Z3531,(R Z7467 u125 125),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z185,Z3841,(R Z7775 u125 125),Z185⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5303,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1937,Z6074,Z1937,Z1937⟩,⟨Z2763,Z6962,Z2763,Z2763⟩⟩,⟨⟨(R Z351 u67 67),Z4804,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5471,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R u112 Z2064 112),(R (R Z6292 u75 75) u125 125),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u122 (R Z2994 u121 121) 122),(R (R Z7176 u75 75) u85 85),(R u122 (R Z2994 u121 121) 122),(R u122 (R Z2994 u121 121) 122)⟩⟩,⟨⟨Z591,Z5027,Z591,Z591⟩,⟨(R u96 Z1556 96),Z5721,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2306,(R Z6466 u85 85),Z2306,Z2306⟩,⟨Z3339,(R (R Z7335 u75 75) u85 85),Z3339,Z3339⟩⟩,⟨⟨(R Z773 u75 75),Z5161,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1760,Z5862,Z1760,Z1760⟩,⟨(R u48 Z2465 48),(R Z6763 u125 125),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3633,Z7531,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z261,Z3878,Z261,Z261⟩,⟨Z1140,Z5337,Z1140,Z1140⟩,⟨Z1968,Z6130,Z1968,Z1968⟩,⟨Z2785,Z7009,Z2785,Z2785⟩⟩,⟨⟨Z404,Z4862,Z404,Z404⟩,⟨(R (R Z1383 u25 25) u59 59),Z5504,(R (R Z1383 u25 25) u59 59),(R (R Z1383 u25 25) u59 59)⟩,⟨(R Z2134 u121 121),Z6328,(R Z2134 u121 121),(R Z2134 u121 121)⟩,⟨(R Z3077 u59 59),Z7218,(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨Z647,Z5065,Z647,Z647⟩,⟨(R u96 Z1603 96),Z5751,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R Z2344 u125 125),Z6550,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3434,(R Z7371 u75 75),Z3434,Z3434⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5197,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1821,Z5934,Z1821,Z1821⟩,⟨(R u112 Z2484 112),(R Z6806 u85 85),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3675,(R Z7571 u85 85),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3756,Z7614,(R u65 Z69 65)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5247,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1866,Z6002,Z1866,Z1866⟩,⟨Z2647,Z6863,Z2647,Z2647⟩⟩,⟨⟨Z292,Z4560,Z292,Z292⟩,⟨Z1193,Z5394,Z1193,Z1193⟩,⟨Z2004,Z6202,Z2004,Z2004⟩,⟨(R Z2836 u115 115),Z7086,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z496,Z4904,Z496,Z496⟩,⟨(R u96 Z1457 96),Z5564,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2191,Z6386,Z2191,Z2191⟩,⟨(R Z3180 u58 58),(R Z7294 u75 75),(R Z3180 u58 58),(R Z3180 u58 58)⟩⟩,⟨⟨Z693,Z5105,Z693,Z693⟩,⟨(R u96 Z1650 96),Z5795,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2388 112),(R Z6626 u125 125),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3505,Z7416,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u3 Z148 3),Z3818,(R Z7667 u85 85),(R u3 Z148 3)⟩,⟨Z1027,Z5275,Z1027,Z1027⟩,⟨Z1912,Z6044,Z1912,Z1912⟩,⟨(R u113 Z2719 113),(R Z6923 u75 75),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u3 Z319 3),Z4758,(R u3 Z319 3),(R u3 Z319 3)⟩,⟨(R u96 Z1232 96),Z5427,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2027,(R Z6260 u75 75),Z2027,Z2027⟩,⟨Z2890,(R Z7136 u125 125),Z2890,Z2890⟩⟩,⟨⟨Z518,Z4969,Z518,Z518⟩,⟨(R u32 Z1522 32),Z5646,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2260 48),Z6424,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7319 u75 75) u125 125),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z737,Z5143,Z737,Z737⟩,⟨(R (R Z1734 u2 2) u33 33),Z5831,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2431 112),Z6718,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3566,Z7491,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3860,(R Z7790 u125 125),(R Z189 u67 67)⟩,⟨Z1101,Z5308,Z1101,Z1101⟩,⟨Z1946,Z6088,Z1946,Z1946⟩,⟨Z2770,Z6966,Z2770,Z2770⟩⟩,⟨⟨Z366,Z4812,Z366,Z366⟩,⟨Z1307,Z5477,Z1307,Z1307⟩,⟨(R u112 Z2074 112),Z6300,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u123 Z3031 123),(R Z7182 u75 75),(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨(R Z616 u75 75),Z5050,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1573 32),Z5728,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2313,(R Z6474 u85 85),Z2313,Z2313⟩,⟨Z3378,(R (R (R Z7342 u75 75) u85 85) u125 125),Z3378,Z3378⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5171,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1765,Z5866,Z1765,Z1765⟩,⟨(R u112 Z2472 112),(R Z6770 u75 75),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3641,Z7535,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3882,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R Z1144 u85 85),Z5363,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1972,Z6138,Z1972,Z1972⟩,⟨Z2796,Z7039,Z2796,Z2796⟩⟩,⟨⟨(R u65 Z441 65),Z4867,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u89 Z1397 89),Z5508,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2151,Z6336,Z2151,Z2151⟩,⟨(R u123 Z3087 123),Z7222,(R u123 Z3087 123),(R u123 Z3087 123)⟩⟩,⟨⟨Z654,Z5069,Z654,Z654⟩,⟨(R u96 Z1607 96),Z5759,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2349 48),(R Z6568 u125 125),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3445,(R Z7378 u75 75),Z3445,Z3445⟩⟩,⟨⟨Z923,Z5211,Z923,Z923⟩,⟨Z1832,Z5958,Z1832,Z1832⟩,⟨(R u113 Z2509 113),Z6811,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3697,(R (R Z7577 u85 85) u125 125),Z3697,Z3697⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3708,(R Z7596 u125 125),(R u65 Z28 65)⟩,⟨(R Z930 u81 81),Z5220,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1845,Z5974,Z1845,Z1845⟩,⟨(R u113 Z2551 113),(R Z6822 u85 85),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z281,Z4032,Z281,Z281⟩,⟨Z1152,Z5372,Z1152,Z1152⟩,⟨Z1977,Z6150,Z1977,Z1977⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7055 u75 75),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z471,Z4875,Z471,Z471⟩,⟨(R u32 Z1424 32),Z5541,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2166,(R Z6354 u85 85),Z2166,Z2166⟩,⟨(R u57 Z3111 57),(R (R Z7237 u85 85) u125 125),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z667,Z5078,Z667,Z667⟩,⟨(R u32 Z1633 32),Z5779,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2361 48),Z6580,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3454,(R (R Z7391 u75 75) u125 125),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z3761,(R Z7643 u85 85),(R u3 (R u1 Z91 1) 3)⟩,⟨Z1002,Z5260,Z1002,Z1002⟩,⟨(R (R Z1892 u33 33) u53 53),Z6014,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2671,(R Z6889 u85 85),Z2671,Z2671⟩⟩,⟨⟨Z297,Z4708,Z297,Z297⟩,⟨(R Z1200 u85 85),Z5411,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2014,(R Z6234 u75 75),Z2014,Z2014⟩,⟨Z2843,Z7098,Z2843,Z2843⟩⟩,⟨⟨Z502,Z4922,Z502,Z502⟩,⟨Z1476,Z5580,Z1476,Z1476⟩,⟨(R u123 Z2218 123),(R Z6404 u85 85),(R u123 Z2218 123),(R u123 Z2218 123)⟩,⟨(R u122 Z3202 122),(R Z7302 u75 75),(R u122 Z3202 122),(R u122 Z3202 122)⟩⟩,⟨⟨Z704,Z5116,Z704,Z704⟩,⟨(R u96 Z1655 96),Z5808,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2404 48),Z6640,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3517,(R (R Z7433 u85 85) u125 125),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z161,Z3827,Z7736,Z161⟩,⟨Z1037,Z5287,Z1037,Z1037⟩,⟨Z1922,(R Z6056 u85 85),Z1922,Z1922⟩,⟨Z2750,Z6933,Z2750,Z2750⟩⟩,⟨⟨Z336,Z4773,Z336,Z336⟩,⟨(R u96 Z1242 96),Z5459,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2044 48),(R Z6270 u75 75),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u122 Z2984 122),Z7153,(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨(R u3 Z529 3),Z5002,(R u3 Z529 3),(R u3 Z529 3)⟩,⟨(R u32 Z1533 32),Z5693,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2275 112),(R Z6446 u125 125),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3322,(R Z7325 u75 75),Z3322,Z3322⟩⟩,⟨⟨Z745,Z5148,Z745,Z745⟩,⟨Z1750,Z5836,Z1750,Z1750⟩,⟨(R u112 Z2436 112),(R Z6747 u125 125),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3615,Z7496,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3866,Z7818,(R u65 Z225 65)⟩,⟨Z1119,Z5323,Z1119,Z1119⟩,⟨Z1955,Z6110,Z1955,Z1955⟩,⟨Z2776,(R (R Z6981 u85 85) u125 125),Z2776,Z2776⟩⟩,⟨⟨Z379,Z4833,Z379,Z379⟩,⟨(R u122 (R u89 Z1340 89) 122),Z5486,(R u122 (R u89 Z1340 89) 122),(R u122 (R u89 Z1340 89) 122)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6314,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u123 (R (R Z3047 u115 115) u121 121) 123),Z7193,(R u123 (R (R Z3047 u115 115) u121 121) 123),(R u123 (R (R Z3047 u115 115) u121 121) 123)⟩⟩,⟨⟨Z628,Z5056,Z628,Z628⟩,⟨(R u32 Z1579 32),Z5743,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2320,(R (R Z6492 u85 85) u125 125),Z2320,Z2320⟩,⟨Z3395,(R Z7362 u75 75),Z3395,Z3395⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5184,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1796,Z5871,Z1796,Z1796⟩,⟨(R u112 Z2477 112),Z6779,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3661,Z7547,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3719,Z7600,(R u65 Z62 65)⟩,⟨Z936,Z5227,Z936,Z936⟩,⟨Z1851,(R Z5984 u85 85),Z1851,Z1851⟩,⟨(R u113 Z2555 113),Z6841,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z285,Z4172,Z285,Z285⟩,⟨Z1164,Z5378,Z1164,Z1164⟩,⟨Z1990,(R Z6166 u125 125),Z1990,Z1990⟩,⟨Z2822,(R Z7063 u75 75),Z2822,Z2822⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4889,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1431 32),Z5550,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2171,Z6366,Z2171,Z2171⟩,⟨(R u57 Z3118 57),(R Z7264 u125 125),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z671,Z5093,Z671,Z671⟩,⟨(R u96 Z1643 96),Z5784,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2375 112),(R Z6598 u125 125),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3462,Z7404,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3793,(R Z7653 u85 85),(R u3 (R u1 Z101 1) 3)⟩,⟨Z1015,Z5264,Z1015,Z1015⟩,⟨Z1899,Z6030,Z1899,Z1899⟩,⟨(R Z2675 u115 115),(R Z6905 u85 85),(R Z2675 u115 115),(R Z2675 u115 115)⟩⟩,⟨⟨(R u3 Z305 3),Z4734,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨(R u32 Z1212 32),Z5416,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2018,(R Z6244 u75 75),Z2018,Z2018⟩,⟨Z2864,(R Z7106 u125 125),Z2864,Z2864⟩⟩,⟨⟨Z506,Z4942,Z506,Z506⟩,⟨(R Z1488 u25 25),Z5584,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨(R u123 Z2232 123),Z6414,(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨Z3235,(R Z7310 u75 75),Z3235,Z3235⟩⟩,⟨⟨Z717,Z5128,Z717,Z717⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5812,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2409 48),(R Z6670 u125 125),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3524,Z7454,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z182,Z3831,(R Z7753 u125 125),Z182⟩,⟨Z1041,Z5293,Z1041,Z1041⟩,⟨Z1931,Z6068,Z1931,Z1931⟩,⟨(R (R Z2757 u50 50) u53 53),Z6952,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R Z347 u67 67),Z4782,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u89 Z1281 89),Z5464,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2050 48),(R Z6278 u75 75),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u122 Z2991 122),(R Z7173 u75 75),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z567,Z5016,Z567,Z567⟩,⟨(R u96 Z1547 96),Z5714,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2287 112),(R Z6458 u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3333,(R (R Z7331 u75 75) u125 125),Z3333,Z3333⟩⟩,⟨⟨Z764,Z5157,Z764,Z764⟩,⟨Z1756,Z5850,Z1756,Z1756⟩,⟨(R u48 Z2458 48),Z6755,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3619,(R (R Z7511 u85 85) u125 125),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3875,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1137,Z5332,Z1137,Z1137⟩,⟨Z1960,Z6120,Z1960,Z1960⟩,⟨Z2782,Z7002,Z2782,Z2782⟩⟩,⟨⟨Z386,Z4858,Z386,Z386⟩,⟨(R u122 Z1351 122),Z5499,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨Z2122,Z6322,Z2122,Z2122⟩,⟨(R (R Z3073 u58 58) u59 59),Z7208,(R (R Z3073 u58 58) u59 59),(R (R Z3073 u58 58) u59 59)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5062,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1599 96),Z5748,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2339,Z6540,Z2339,Z2339⟩,⟨Z3420,(R Z7366 u75 75),Z3420,Z3420⟩⟩,⟨⟨Z894,Z5189,Z894,Z894⟩,⟨Z1818,Z5883,Z1818,Z1818⟩,⟨(R u112 Z2481 112),Z6789,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3668,(R Z7568 u85 85),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3741,(R Z7611 u125 125),(R u65 Z66 65)⟩,⟨(R (R Z984 u81 81) u115 115),Z5236,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1860,Z5996,Z1860,Z1860⟩,⟨Z2628,(R Z6855 u125 125),Z2628,Z2628⟩⟩,⟨⟨Z289,Z4404,Z289,Z289⟩,⟨Z1184,Z5388,Z1184,Z1184⟩,⟨Z1997,Z6176,Z1997,Z1997⟩,⟨Z2833,(R Z7081 u125 125),Z2833,Z2833⟩⟩,⟨⟨Z489,Z4901,Z489,Z489⟩,⟨(R u96 Z1445 96),Z5561,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u122 Z2182 122),Z6376,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨Z3166,(R Z7277 u125 125),Z3166,Z3166⟩⟩,⟨⟨Z679,Z5101,Z679,Z679⟩,⟨(R u96 Z1647 96),Z5788,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2385 112),Z6608,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3495,Z7413,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z141,Z3813,(R (R Z7659 u85 85) u125 125),Z141⟩,⟨Z1021,Z5270,Z1021,Z1021⟩,⟨Z1906,(R Z6038 u75 75),Z1906,Z1906⟩,⟨(R Z2679 u115 115),(R Z6919 u75 75),(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨Z309,Z4751,Z309,Z309⟩,⟨(R u32 Z1219 32),Z5423,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2023,(R Z6254 u75 75),Z2023,Z2023⟩,⟨Z2870,(R Z7113 u85 85),Z2870,Z2870⟩⟩,⟨⟨Z510,Z4957,Z510,Z510⟩,⟨(R (R Z1516 u85 85) u125 125),Z5621,(R (R Z1516 u85 85) u125 125),(R (R Z1516 u85 85) u125 125)⟩,⟨(R u48 Z2254 48),Z6420,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7314 u75 75),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z724,Z5140,Z724,Z724⟩,⟨Z1712,Z5816,Z1712,Z1712⟩,⟨(R u112 Z2428 112),(R Z6688 u125 125),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3533,Z7469,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z186,Z3854,Z7776,Z186⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5304,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1941,Z6076,Z1941,Z1941⟩,⟨Z2764,Z6963,Z2764,Z2764⟩⟩,⟨⟨(R Z352 u67 67),Z4805,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R (R u89 (R Z1304 u81 81) 89) u121 121),Z5472,(R (R u89 (R Z1304 u81 81) 89) u121 121),(R (R u89 (R Z1304 u81 81) 89) u121 121)⟩,⟨(R u112 Z2067 112),Z6294,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u122 (R Z2995 u121 121) 122),(R Z7179 u75 75),(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨Z611,Z5028,Z611,Z611⟩,⟨(R u96 Z1558 96),Z5723,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2309,(R Z6468 u85 85),Z2309,Z2309⟩,⟨Z3341,(R (R Z7336 u75 75) u85 85),Z3341,Z3341⟩⟩,⟨⟨Z774,Z5163,Z774,Z774⟩,⟨Z1761,Z5863,Z1761,Z1761⟩,⟨(R u48 Z2466 48),(R Z6764 u75 75),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3635,Z7532,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z262,Z3879,Z262,Z262⟩,⟨Z1141,Z5338,Z1141,Z1141⟩,⟨Z1969,Z6132,Z1969,Z1969⟩,⟨Z2786,(R Z7015 u125 125),Z2786,Z2786⟩⟩,⟨⟨Z405,Z4863,Z405,Z405⟩,⟨(R u89 Z1388 89),Z5505,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R Z2135 u121 121),Z6330,(R Z2135 u121 121),(R Z2135 u121 121)⟩,⟨(R Z3078 u58 58),Z7219,(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z650,Z5066,Z650,Z650⟩,⟨(R u96 Z1604 96),Z5752,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R Z2345 u125 125),Z6552,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3436,(R Z7372 u75 75),Z3436,Z3436⟩⟩,⟨⟨Z920,Z5198,Z920,Z920⟩,⟨Z1822,(R Z5951 u125 125),Z1822,Z1822⟩,⟨(R u112 Z2485 112),Z6808,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3677,(R Z7572 u85 85),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3757,(R Z7617 u125 125),(R u65 Z70 65)⟩,⟨Z989,Z5248,Z989,Z989⟩,⟨Z1869,Z6004,Z1869,Z1869⟩,⟨Z2648,Z6864,Z2648,Z2648⟩⟩,⟨⟨Z293,Z4576,Z293,Z293⟩,⟨(R Z1195 u85 85),Z5396,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2006,Z6212,Z2006,Z2006⟩,⟨(R Z2838 u115 115),Z7087,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z497,Z4910,Z497,Z497⟩,⟨(R u96 Z1458 96),Z5565,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2193,Z6388,Z2193,Z2193⟩,⟨(R Z3181 u58 58),(R (R Z7295 u75 75) u85 85),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨Z694,Z5106,Z694,Z694⟩,⟨(R u96 Z1651 96),Z5798,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2389 112),(R Z6628 u125 125),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3509,Z7418,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u3 Z151 3),Z3820,(R Z7668 u85 85),(R u3 Z151 3)⟩,⟨Z1029,Z5277,Z1029,Z1029⟩,⟨Z1913,Z6046,Z1913,Z1913⟩,⟨(R (R Z2731 u85 85) u125 125),(R Z6924 u75 75),(R (R Z2731 u85 85) u125 125),(R (R Z2731 u85 85) u125 125)⟩⟩,⟨⟨Z320,Z4760,Z320,Z320⟩,⟨(R u96 Z1235 96),Z5430,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2028,(R Z6262 u75 75),Z2028,Z2028⟩,⟨Z2891,Z7138,Z2891,Z2891⟩⟩,⟨⟨Z519,Z4971,Z519,Z519⟩,⟨(R u32 Z1523 32),Z5648,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2261 48),Z6428,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7320 u75 75) u85 85),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z738,Z5144,Z738,Z738⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5832,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2432 112),(R Z6730 u125 125),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3572,Z7492,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3861,Z7797,(R Z190 u67 67)⟩,⟨Z1102,Z5309,Z1102,Z1102⟩,⟨Z1948,(R Z6098 u125 125),Z1948,Z1948⟩,⟨Z2772,(R Z6970 u125 125),Z2772,Z2772⟩⟩,⟨⟨Z372,Z4817,Z372,Z372⟩,⟨(R (R Z1330 u25 25) u58 58),Z5478,(R (R Z1330 u25 25) u58 58),(R (R Z1330 u25 25) u58 58)⟩,⟨(R u112 Z2076 112),(R Z6302 u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u123 Z3032 123),(R Z7183 u75 75),(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨Z617,Z5051,Z617,Z617⟩,⟨(R u32 Z1574 32),Z5730,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2314,(R Z6476 u85 85),Z2314,Z2314⟩,⟨Z3380,(R Z7353 u75 75),Z3380,Z3380⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5173,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u3 Z1772 3),Z5867,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R u112 Z2473 112),(R Z6771 u75 75),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3644,(R Z7538 u125 125),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3883,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R Z1145 u85 85),Z5368,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1973,Z6140,Z1973,Z1973⟩,⟨Z2797,Z7040,Z2797,Z2797⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z4868,(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨(R u123 (R u89 Z1399 89) 123),Z5534,(R u123 (R u89 Z1399 89) 123),(R u123 (R u89 Z1399 89) 123)⟩,⟨Z2154,(R Z6346 u125 125),Z2154,Z2154⟩,⟨(R u123 Z3088 123),(R Z7226 u125 125),(R u123 Z3088 123),(R u123 Z3088 123)⟩⟩,⟨⟨Z657,Z5070,Z657,Z657⟩,⟨(R u96 Z1608 96),Z5760,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2350 48),Z6570,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3446,(R Z7379 u75 75),Z3446,Z3446⟩⟩,⟨⟨Z924,Z5213,Z924,Z924⟩,⟨Z1834,Z5962,Z1834,Z1834⟩,⟨(R u113 Z2516 113),Z6812,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3701,Z7588,Z3701,Z3701⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31118 ok31118)
