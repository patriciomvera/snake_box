import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s33856 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3391773) (lf 765686706262425608) (lf 1138821)) (node (lf 999903581619609742) (lf 7822122127965194256400) (lf 1126030756914511894) (lf 999903581619609742)) (node (lf 178126521466949) (lf 6862999530218191224862) (lf 178126521466949) (lf 178126521466949)) (node (lf 6376087639) (lf 891801246032773128) (lf 6376087639) (lf 6376087639))) (node (node (lf 1207006484530069517) (lf 3162451) (lf 8781388846397831544844) (lf 1207006484530069517)) (node (lf 103915460059301) (lf 6715326495137909162008) (lf 9224443983734231646244) (lf 103915460059301)) (node (lf 51132458688581) (lf 9297969755648862617644) (lf 51132458688581) (lf 51132458688581)) (node (lf 909387) (lf 1125988427059118094) (lf 909387) (lf 909387))) (node (node (lf 14161191059) (lf 878304191582781456) (lf 909805195020877838) (lf 14161191059)) (node (lf 65424633258007) (lf 7896134288639582126104) (lf 9076870052035007725642) (lf 65424633258007)) (node (lf 16174948559) (lf 8043735278220454035508) (lf 16174948559) (lf 16174948559)) (node (lf 2023543) (lf 891801247240732698) (lf 2023543) (lf 2023543))) (node (node (lf 1270064574955225115) (lf 900827140072210486) (lf 8781541973183208931348) (lf 1270064574955225115)) (node (lf 12685058205) (lf 7822239228152575868956) (lf 12685058205) (lf 12685058205)) (node (lf 8120901719) (lf 9298122893429356281928) (lf 8120901719) (lf 8120901719)) (node (lf 16980598973) (lf 909834887673495620) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 13221798021) (lf 3522857) (lf 7748371176069194350600) (lf 13221798021)) (node (lf 95119098552453) (lf 8855148803294062952464) (lf 9224137733462011756570) (lf 95119098552453)) (node (lf 963883583378350274) (lf 9150422816960100646942) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 14967038111) (lf 76968028717068) (lf 14967038111) (lf 14967038111))) (node (node (lf 7527046280383705464964) (lf 3408225) (lf 666610813532012558) (lf 7527046280383705464964)) (node (lf 11879702699) (lf 7527046284777389129752) (lf 9224263843047671382058) (lf 11879702699)) (node (lf 14027432133) (lf 9372062976718496792620) (lf 14027432133) (lf 14027432133)) (node (lf 7584211023) (lf 909815645347594260) (lf 7584211023) (lf 7584211023))) (node (node (lf 117108525670547) (lf 963877532842246168) (lf 8781559984283183562766) (lf 117108525670547)) (node (lf 12416639145) (lf 6346391615862070296604) (lf 12416639145) (lf 12416639145)) (node (lf 133605361344659) (lf 9298077847537477845046) (lf 133605361344659) (lf 133605361344659)) (node (lf 1144050661371822262) (lf 891802890870751265) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 120409073901723) (lf 1144024269602144328) (lf 84665750994966) (lf 120409073901723)) (node (lf 12819325103) (lf 7896107269240841109532) (lf 12819325103) (lf 12819325103)) (node (lf 14564270233) (lf 9150548944137946316878) (lf 14564270233) (lf 14564270233)) (node (lf 9445881521099734106302) (lf 1071965573770756166) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 84122371432581) (lf 3309875) (lf 8560172030501967134728) (lf 84122371432581)) (node (lf 10920940896786848227336) (lf 9150485859658302554128) (lf 8781596019677272358938) (lf 10920940896786848227336)) (node (lf 114912455614661) (lf 9150566932148176764958) (lf 114912455614661) (lf 114912455614661)) (node (lf 1827033) (lf 1071933684510367756) (lf 1827033) (lf 1827033))) (node (node (lf 96217938927759) (lf 3211639) (lf 1071934784021905422) (lf 96217938927759)) (node (lf 3288719377) (lf 7379508360984463310872) (lf 1044943972181000242) (lf 3288719377)) (node (lf 114912858300615) (lf 9298122879135705120814) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577380161132323209296) (lf 93461307203606) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 7822230220957683957892) (lf 878296495940796446) (lf 945837291111366676) (lf 7822230220957683957892)) (node (lf 67623924949019) (lf 6862945485923151052828) (lf 67623924949019) (lf 67623924949019)) (node (lf 119311307415701) (lf 8855337977568157040698) (lf 119311307415701) (lf 119311307415701)) (node (lf 69827377979483) (lf 1157532867782803498) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 85837127537679366701088780) (lf 1135026965952036954) (lf 93461844148246) (lf 85837127537679366701088780)) (node (lf 499761) (lf 9298122869240100470812) (lf 499761) (lf 499761)) (node (lf 138003676356763) (lf 9150566962934502342742) (lf 138003676356763) (lf 138003676356763)) (node (lf 3449251) (lf 1157562556744679498) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10403029131) (lf 3178821) (lf 6272532573176966791180) (lf 10403029131)) (node (lf 1342104577880981547) (lf 6715317487938654404632) (lf 7305793448880598712356) (lf 1342104577880981547)) (node (lf 8560262142083443769480) (lf 9371900844932887904296) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1908841) (lf 882794047180668942) (lf 1908841) (lf 1908841))) (node (node (lf 44533509398537) (lf 3473789) (lf 7453223274187839537166) (lf 44533509398537)) (node (lf 16174686377) (lf 7822257240352062128152) (lf 9224317900536851087428) (lf 16174686377)) (node (lf 8191291231262545068174) (lf 9297996781644673400884) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846315731) (lf 127554154201110) (lf 16846315731) (lf 16846315731))) (node (node (lf 84628054252200188107210772) (lf 900827139401121836) (lf 8781415872393642328084) (lf 84628054252200188107210772)) (node (lf 1548349) (lf 8043564128240474112028) (lf 1548349) (lf 1548349)) (node (lf 103366625961301253300994070) (lf 8855419042361449857082) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140204578660539) (lf 1125993373989027882) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 8117414157133615939724) (lf 7822104113566684741648) (lf 1071964470836232214) (lf 8117414157133615939724)) (node (lf 1515697) (lf 6862963501421172195358) (lf 1515697) (lf 1515697)) (node (lf 6241820749) (lf 137449759055994) (lf 6241820749) (lf 6241820749)) (node (lf 3178773) (lf 6272523563778688778248) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1597579) (lf 3359007) (lf 945830694041600008) (lf 1597579)) (node (lf 270361) (lf 9150287701274697891856) (lf 7453223280784909303834) (lf 270361)) (node (lf 117111747289221) (lf 7896017198347805163550) (lf 117111747289221) (lf 117111747289221)) (node (lf 6376054863) (lf 945844441561317384) (lf 6376054863) (lf 6376054863))) (node (node (lf 95118293049483) (lf 3293523) (lf 8781532961585907662860) (lf 95118293049483)) (node (lf 11611234445) (lf 7600770210677578252312) (lf 945849385739501610) (lf 11611234445)) (node (lf 100344237589254090412032012) (lf 9298059827641410191404) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 614443) (lf 725164212334313492) (lf 614443) (lf 614443))) (node (node (lf 29139004497941) (lf 981891930814890000) (lf 7453367389375915655182) (lf 29139004497941)) (node (lf 16577454263) (lf 8043735262827291246616) (lf 9224444021117626990696) (lf 16577454263)) (node (lf 14027432081) (lf 9298122882434240004148) (lf 14027432081) (lf 14027432081)) (node (lf 69826975031351) (lf 1157540563290570778) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 87421711769739) (lf 900827140340645946) (lf 8781559987581718446100) (lf 87421711769739)) (node (lf 16980091037) (lf 9371765730346996776988) (lf 16980091037) (lf 16980091037)) (node (lf 5973385241) (lf 9298239987019668127816) (lf 5973385241) (lf 5973385241)) (node (lf 69827243729007) (lf 1157552660737228868) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 581641) (lf 3440941) (lf 7231889363602151653384) (lf 581641)) (node (lf 94569275629700) (lf 7379472327789397770256) (lf 1125984577425653786) (lf 94569275629700)) (node (lf 1646665) (lf 7822320294045380313118) (lf 1646665) (lf 1646665)) (node (lf 778333) (lf 1157515273583230988) (lf 778333) (lf 778333))) (node (node (lf 1171471) (lf 3514795) (lf 7748299121773691174926) (lf 1171471)) (node (lf 12819226795) (lf 9297933715856727310360) (lf 9224281857446180896810) (lf 12819226795)) (node (lf 14832738445) (lf 9297969756748374245422) (lf 14832738445) (lf 14832738445)) (node (lf 8523735119) (lf 1044916484390002708) (lf 8523735119) (lf 8523735119))) (node (node (lf 117108525703317) (lf 878301993364799516) (lf 9076743918260092289038) (lf 117108525703317)) (node (lf 12416622745) (lf 6862900449926877265948) (lf 12416622745) (lf 12416622745)) (node (lf 8929206032956583854226) (lf 9298086854736732602422) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13872528070710259417144) (lf 909817295487451172) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 8043492070650799079562) (lf 1135019269370642508) (lf 945840589646282774) (lf 8043492070650799079562)) (node (lf 12819292319) (lf 7822338307344378200092) (lf 12819292319) (lf 12819292319)) (node (lf 50033349713947) (lf 9371927887421373104206) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105473) (lf 1126008766681628705) (lf 2105473) (lf 2105473)))) (node (node (node (lf 110511187370117) (lf 3506485) (lf 8781541966586139164680) (lf 110511187370117)) (node (lf 11342749833) (lf 9371873810140984098832) (lf 7231889378995314442276) (lf 11342749833)) (node (lf 128107132035271) (lf 9372062969021915398174) (lf 128107132035271) (lf 128107132035271)) (node (lf 1810649) (lf 725160913396727822) (lf 1810649) (lf 1810649))) (node (node (lf 113810124955787) (lf 3424633) (lf 6272586617472006963214) (lf 113810124955787)) (node (lf 7583703085) (lf 8043591147639215128600) (lf 1126010965704917042) (lf 7583703085)) (node (lf 114912858267791) (lf 9372026949020989390894) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577380161131920359472) (lf 17247387670) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 47830836387863) (lf 918841536971112478) (lf 6272586620770541846548) (lf 47830836387863)) (node (lf 138001394393259) (lf 6641602571436743295004) (lf 138001394393259) (lf 138001394393259)) (node (lf 14295802005) (lf 8043699252721969889338) (lf 14295802005) (lf 14295802005)) (node (lf 68727731871803) (lf 909820588183601185) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 86322065875085) (lf 1144050657881211000) (lf 945849385739436054) (lf 86322065875085)) (node (lf 1056825) (lf 9298140883638609985564) (lf 1056825) (lf 1056825)) (node (lf 138003407790235) (lf 9372062999808240975958) (lf 138003407790235) (lf 138003407790235)) (node (lf 3383707) (lf 1157560358258262098) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11476787339) (lf 3342661) (lf 9224011624975863758860) (lf 11476787339)) (node (lf 102266259734699) (lf 7600761203478323494936) (lf 9224254832549881741348) (lf 102266259734699)) (node (lf 6107537483) (lf 9298239969427482083368) (lf 6107537483) (lf 6107537483)) (node (lf 66527500509225) (lf 1157533965415399438) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 82209907429036952849055752) (lf 3383707) (lf 9224110705267177717774) (lf 82209907429036952849055752)) (node (lf 168229171789875) (lf 9371783742546483036184) (lf 8781560015069509140550) (lf 168229171789875)) (node (lf 8781650092016033906830) (lf 9298059832039456702516) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980533461) (lf 141303753916438) (lf 16980533461) (lf 16980533461))) (node (node (lf 119307280490633) (lf 878300895061114926) (lf 891794094777843732) (lf 119307280490633)) (node (lf 8389107771) (lf 6862999529118679597084) (lf 8389107771) (lf 8389107771)) (node (lf 122609976631495) (lf 9150666026733141884986) (lf 122609976631495) (lf 122609976631495)) (node (lf 1144052860663316666) (lf 141300532297778) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 52228882915351) (lf 9150269686876188377104) (lf 1044943972181000214) (lf 52228882915351)) (node (lf 2105521) (lf 7822194193255813709854) (lf 2105521) (lf 2105521)) (node (lf 6241755165) (lf 725160912994074632) (lf 6241755165) (lf 6241755165)) (node (lf 3211543) (lf 6272532570977943535624) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 10000343173) (lf 3195173) (lf 7453178234893030866952) (lf 10000343173)) (node (lf 1319065) (lf 6420178585559972954128) (lf 9224110711864247484442) (lf 1319065)) (node (lf 954873085387358340) (lf 7822239229252087496734) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 6375989279) (lf 1157555955245629448) (lf 6375989279) (lf 6375989279))) (node (node (lf 95118293082253) (lf 3539285) (lf 8781541968785162420236) (lf 95118293082253)) (node (lf 11611185293) (lf 8855148807692109463576) (lf 7453367404769078444074) (lf 11611185293)) (node (lf 14027432139) (lf 7896161321232462676012) (lf 14027432139) (lf 14027432139)) (node (lf 16980222125) (lf 1157518572655034388) (lf 16980222125) (lf 16980222125))) (node (node (lf 1243022086335823893) (lf 878288798956634136) (lf 9224254820455253835790) (lf 1243022086335823893)) (node (lf 8120639543) (lf 9298122867041077215256) (lf 8120639543) (lf 8120639543)) (node (lf 1728595) (lf 9372026952319524274228) (lf 1728595) (lf 1728595)) (node (lf 140204444672215) (lf 1125988427864424474) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 120407060603027) (lf 1135014320964337722) (lf 9076743921558627172372) (lf 120407060603027)) (node (lf 4228341791) (lf 7822257242551085383708) (lf 4228341791) (lf 4228341791)) (node (lf 14564384981) (lf 9298113888429124780108) (lf 14564384981) (lf 14564384981)) (node (lf 115457138711701987074490430) (lf 909835987185123398) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 1122313) (lf 3359023) (lf 8781415865796572561416) (lf 1122313)) (node (lf 12215238824) (lf 8043591143241168617488) (lf 9224254827052323602458) (lf 12215238824)) (node (lf 40136939708425) (lf 8043699237328807100446) (lf 40136939708425) (lf 40136939708425)) (node (lf 761945) (lf 891789696731193356) (lf 761945) (lf 761945))) (node (node (lf 43432789811215) (lf 3375473) (lf 693632409685639182) (lf 43432789811215)) (node (lf 12819226767) (lf 7379481339386699038744) (lf 9224416965435002257450) (lf 12819226767)) (node (lf 43435743043599) (lf 7600959373956556062766) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507191861423) (lf 1157560354097512468) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 99516339626117) (lf 927848736091652124) (lf 9076870019049658892302) (lf 99516339626117)) (node (lf 16711622809) (lf 7822131141761518780444) (lf 16711622809) (lf 16711622809)) (node (lf 46734814781461) (lf 9298122883533751631926) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130793) (lf 1044925280483049505) (lf 16712130793) (lf 16712130793))) (node (node (lf 8043618172539877081226) (lf 1144027568137027662) (lf 882795691481792534) (lf 8043618172539877081226)) (node (lf 17114325151) (lf 9371864809538799108124) (lf 17114325151) (lf 17114325151)) (node (lf 104576584825608357357895706) (lf 8043744303011894837332) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056881) (lf 945866983227408458) (lf 1056881) (lf 1056881)))) (node (node (node (lf 110512261177481) (lf 3350935) (lf 8560199052099731406856) (lf 110512261177481)) (node (lf 12416524425) (lf 9372026932528314974224) (lf 8781415881189735350308) (lf 12416524425)) (node (lf 128107132035269) (lf 8043618178033072422952) (lf 128107132035269) (lf 128107132035269)) (node (lf 1777873) (lf 1157509776159227918) (lf 1777873) (lf 1777873))) (node (node (lf 927828394321764490) (lf 3539321) (lf 8559982882616152113166) (lf 927828394321764490)) (node (lf 11879702701) (lf 7527091320773662916632) (lf 8560181070686570725444) (lf 11879702701)) (node (lf 113813078204559) (lf 7600878312461798129716) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175145169) (lf 108856349040662) (lf 16175145169) (lf 16175145169))) (node (node (lf 3691241495) (lf 1135014319085289502) (lf 9076491719979493965844) (lf 3691241495)) (node (lf 138001528610971) (lf 7895981168451274506268) (lf 138001528610971) (lf 138001528610971)) (node (lf 48934106587159) (lf 9371873833230728282170) (lf 48934106587159) (lf 48934106587159)) (node (lf 8255135803) (lf 945849391041364010) (lf 8255135803) (lf 8255135803))) (node (node (lf 121506572230797) (lf 6198790635077291409424) (lf 107756703334422) (lf 121506572230797)) (node (lf 1564857) (lf 9372080982320913285148) (lf 1564857) (lf 1564857)) (node (lf 9224371956933029609626) (lf 9298276025712291807322) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293453) (lf 1157560359734657128) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13624500363) (lf 3293515) (lf 765688905285681164) (lf 13624500363)) (node (lf 1417261) (lf 8855139800492854706200) (lf 9076689887159191650340) (lf 1417261)) (node (lf 120410282221707) (lf 9372080988917983051816) (lf 120410282221707) (lf 120410282221707)) (node (lf 132506789159081) (lf 1157536164438687758) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 97316510998665) (lf 3539327) (lf 7453250295785603809294) (lf 97316510998665)) (node (lf 93089501971846011145191444) (lf 9298059816646293913624) (lf 8781596043866528170054) (lf 93089501971846011145191444)) (node (lf 5436448841) (lf 8043699249423435006004) (lf 5436448841) (lf 5436448841)) (node (lf 16980582581) (lf 738678859909857306) (lf 16980582581) (lf 16980582581))) (node (node (lf 972878685320454280) (lf 878304193998700596) (lf 1125981278890770452) (lf 972878685320454280)) (node (lf 4094009373) (lf 7896017197248293535772) (lf 4094009373) (lf 4094009373)) (node (lf 999917878962176198) (lf 9372062984415078187066) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1711438235534573660) (lf 127550328553505) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 86441664369572614550798350) (lf 6198808649475800924176) (lf 945866977925742614) (lf 86441664369572614550798350)) (node (lf 1630403) (lf 6641611579735509680158) (lf 1630403) (lf 1630403)) (node (lf 16980353243) (lf 738678858701897736) (lf 16980353243) (lf 16980353243)) (node (lf 3424537) (lf 7453124191697502322696) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 11074117765) (lf 3408169) (lf 738665109035188232) (lf 11074117765)) (node (lf 160531650773029) (lf 7526983229984559317008) (lf 7453250302382673575962) (lf 160531650773029)) (node (lf 5302198343) (lf 7527109338470707314718) (lf 5302198343) (lf 5302198343)) (node (lf 17114587355) (lf 639588115115261964) (lf 17114587355) (lf 17114587355))) (node (node (lf 112711552835717) (lf 3391835) (lf 9224317869750525509644) (lf 112711552835717)) (node (lf 11142328850567662002218) (lf 7379454317788934766616) (lf 9224254835848416624682) (lf 11142328850567662002218)) (node (lf 112713566560397) (lf 8043744281021662281772) (lf 112713566560397) (lf 112713566560397)) (node (lf 138554572898476) (lf 882786899482673172) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 86321931657363) (lf 878300893584719896) (lf 9076689875064563744782) (lf 86321931657363)) (node (lf 3825541145) (lf 9372026936926361485336) (lf 3825541145) (lf 3825541145)) (node (lf 185823505596499) (lf 9371783759039157452854) (lf 185823505596499) (lf 185823505596499)) (node (lf 140204310421687) (lf 1157518573728776228) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 102815008776339) (lf 963880284506996808) (lf 9224443974938138624020) (lf 102815008776339)) (node (lf 4228243487) (lf 9150422815860589019164) (lf 4228243487) (lf 4228243487)) (node (lf 14564368585) (lf 7896161339924160348238) (lf 14564368585) (lf 14564368585)) (node (lf 140204578824415) (lf 1157540566243360838) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 4899151881) (lf 3162419) (lf 891787497708077064) (lf 4899151881)) (node (lf 1384489) (lf 9371783738148436525072) (lf 9224263834251578359834) (lf 1384489)) (node (lf 44535120437257) (lf 9298113863140357341214) (lf 44535120437257) (lf 44535120437257)) (node (lf 1056849) (lf 945844441829752844) (lf 1056849) (lf 1056849))) (node (node (lf 43433863667727) (lf 3482023) (lf 882783596853772302) (lf 43433863667727)) (node (lf 8781505959783715651726) (lf 8043564126041450856472) (lf 891820483057057842) (lf 8781505959783715651726)) (node (lf 61029271330831) (lf 7896161322331974303790) (lf 61029271330831) (lf 61029271330831)) (node (lf 131957436039342) (lf 88521021014038) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 6641530511650192507012) (lf 1080971123422527516) (lf 81367216078868) (lf 6641530511650192507012)) (node (lf 34638576050203) (lf 9150296715071022415900) (lf 34638576050203) (lf 34638576050203)) (node (lf 12544200349672429617172) (lf 9372026953419035902006) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 16711884985) (lf 93469293297706) (lf 16711884985) (lf 16711884985))) (node (node (lf 51129237069845) (lf 981902379597906006) (lf 1044925280483049494) (lf 51129237069845)) (node (lf 516145) (lf 8043735265026314502172) (lf 516145) (lf 516145)) (node (lf 121510733373595) (lf 9371927890719907987540) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105585) (lf 1071967769371164705) (lf 2105585) (lf 2105585)))) (node (node (node (lf 900812294115631236) (lf 3473729) (lf 8560235080896750436360) (lf 900812294115631236)) (node (lf 8560118009301034107016) (lf 6198808653873847435288) (lf 909817289648783396) (lf 8560118009301034107016)) (node (lf 128107132035209) (lf 9371783751342576058408) (lf 128107132035209) (lf 128107132035209)) (node (lf 1712289) (lf 765700456868823054) (lf 1712289) (lf 1712289))) (node (node (lf 9346855575561) (lf 3375485) (lf 6272631653468280750094) (lf 9346855575561)) (node (lf 11879686313) (lf 9297978751853001097240) (lf 8781560013969997512772) (lf 11879686313)) (node (lf 122609439662223) (lf 9371765743541136310324) (lf 122609439662223) (lf 122609439662223)) (node (lf 2056435) (lf 111061479538710) (lf 2056435) (lf 2056435))) (node (node (lf 10256777044239291973655) (lf 918841537642201128) (lf 765693303869227028) (lf 10256777044239291973655)) (node (lf 1126004373065261210) (lf 6862972507520915324956) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 47834326425623) (lf 9371900854828492554298) (lf 47834326425623) (lf 47834326425623)) (node (lf 139105067229371) (lf 1071950180607967274) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 121508719730837) (lf 6862873421732043227152) (lf 137447141163030) (lf 121508719730837)) (node (lf 1548473) (lf 7600815249972386922526) (lf 1548473) (lf 1548473)) (node (lf 6241869909) (lf 9372063014101892137072) (lf 6241869909) (lf 6241869909)) (node (lf 3440913) (lf 1157562559160598638) (lf 3440913) (lf 3440913)))) (node (node (node (lf 42333143965709) (lf 3539277) (lf 6272586616372495335436) (lf 42333143965709)) (node (lf 11068316686594672459788) (lf 6198817661073102192664) (lf 9224281854147646013476) (lf 11068316686594672459788)) (node (lf 981896882577490058) (lf 6862999537914772619308) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 131957033337000) (lf 1071934784021995534) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 7674638256168252850316) (lf 878294295977984016) (lf 9076563774274997141518) (lf 7674638256168252850316)) (node (lf 12685058197) (lf 8043699234030272217112) (lf 9224444002425929318470) (lf 12685058197)) (node (lf 5436416017) (lf 7896134304032744914996) (lf 5436416017) (lf 5436416017)) (node (lf 138555110080692) (lf 88521021210650) (lf 138555110080692) (lf 138555110080692))) (node (node (lf 50029859676187) (lf 954870335466537012) (lf 9224254823753788719124) (lf 50029859676187)) (node (lf 12685107373) (lf 9371756723147742019612) (lf 12685107373) (lf 12685107373)) (node (lf 1108007568553951430) (lf 9371873840927309676616) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1711438235534327868) (lf 891820483057057825) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 855771900802187406) (lf 6862891436130552741904) (lf 1071972167417741334) (lf 855771900802187406)) (node (lf 46734412161093) (lf 7822203200455068467230) (lf 46734412161093) (lf 46734412161093)) (node (lf 16980353229) (lf 88519813251080) (lf 16980353229) (lf 16980353229)) (node (lf 3244315) (lf 9224011622776840503304) (lf 3244315) (lf 3244315)))))) (node (node (node (node (node (lf 1204357) (lf 3440925) (lf 74770146312200) (lf 1204357)) (node (lf 1318945) (lf 7895909104260166680592) (lf 6272631660065350516762) (lf 1318945)) (node (lf 117111747322053) (lf 7379508364282998194206) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376087631) (lf 1157533965012746248) (lf 6376087631) (lf 6376087631))) (node (node (lf 1207006484530167821) (lf 3195219) (lf 7231889365801174908940) (lf 1207006484530167821)) (node (lf 11611234469) (lf 6862900447727854010392) (lf 882798990016790570) (lf 11611234469)) (node (lf 42336231399437) (lf 8043618180232095678508) (lf 42336231399437) (lf 42336231399437)) (node (lf 909355) (lf 1157562552718147598) (lf 909355) (lf 909355))) (node (node (lf 14161240211) (lf 900827137522073616) (lf 1071934784022134798) (lf 14161240211)) (node (lf 11437512784544570728498) (lf 9298086838244058185752) (lf 9224444004624952574026) (lf 11437512784544570728498)) (node (lf 14027448465) (lf 9298113875234985246772) (lf 14027448465) (lf 14027448465)) (node (lf 69827109511255) (lf 909811792090505242) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1270064576834273307) (lf 981891933365026870) (lf 9076689878363098628116) (lf 1270064576834273307)) (node (lf 16980091061) (lf 7896026204447548293148) (lf 16980091061) (lf 16980091061)) (node (lf 5973401625) (lf 9371909869724328706120) (lf 5973401625) (lf 5973401625)) (node (lf 2072797) (lf 1157536168062566468) (lf 2072797) (lf 2072797)))) (node (node (node (lf 7231862348606289805445) (lf 3244331) (lf 8560027915313891016712) (lf 7231862348606289805445)) (node (lf 99517413499013) (lf 9297870661063897497616) (lf 882790193923768346) (lf 99517413499013)) (node (lf 113263121064130) (lf 9297996769550045495326) (lf 113263121064130) (lf 113263121064130)) (node (lf 17114587343) (lf 88520081457164) (lf 17114587343) (lf 17114587343))) (node (node (lf 7527046286980976582794) (lf 3440993) (lf 7231790287708884205582) (lf 7527046286980976582794)) (node (lf 97318524510351) (lf 7822194189957278826520) (lf 7748542331546732412970) (lf 97318524510351)) (node (lf 14027432077) (lf 9372080991117006307372) (lf 14027432077) (lf 14027432077)) (node (lf 69826572574799) (lf 1157536164841340948) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 117110136283283) (lf 878288799225069596) (lf 9076707889463073259534) (lf 117110136283283)) (node (lf 12416639129) (lf 6420178592157042720796) (lf 12416639129) (lf 12416639129)) (node (lf 8929206034056162730178) (lf 7822347328837284118582) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1117028513516011702) (lf 891802896977936420) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 120409073868947) (lf 954875284275494988) (lf 882790193923571734) (lf 120409073868947)) (node (lf 12819325087) (lf 8043681221830785957916) (lf 12819325087) (lf 12819325087)) (node (lf 16711884953) (lf 9298122896727891165262) (lf 16711884953) (lf 16711884953)) (node (lf 9445881521099733975230) (lf 1157555959406379078) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 92918464454789) (lf 3326259) (lf 8781532959386884407304) (lf 92918464454789)) (node (lf 89464347826477860678565896) (lf 9298059812248247402512) (lf 9224317877447106904090) (lf 89464347826477860678565896)) (node (lf 119310502125765) (lf 9298140884738121613342) (lf 119310502125765) (lf 119310502125765)) (node (lf 1827025) (lf 1157555955514064908) (lf 1827025) (lf 1827025))) (node (node (lf 113810124972175) (lf 3252619) (lf 1107963581577740302) (lf 113810124972175)) (node (lf 7583703087) (lf 7527082313574408159256) (lf 1071965570347876402) (lf 7583703087)) (node (lf 131405666967755) (lf 9371909855430677545006) (lf 131405666967755) (lf 131405666967755)) (node (lf 13577380161132323209264) (lf 93469293232150) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 7822230220957885309060) (lf 878300893987373086) (lf 1071938082556788756) (lf 7822230220957885309060)) (node (lf 67623924883483) (lf 7379454319987958022172) (lf 67623924883483) (lf 67623924883483)) (node (lf 14564368533) (lf 9298059835337991585850) (lf 14564368533) (lf 14564368533)) (node (lf 69827377979451) (lf 891806189405683745) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 85837127663781805736280084) (lf 1144034165206794330) (lf 882798990016725014) (lf 85837127663781805736280084)) (node (lf 499745) (lf 9371909845535072895004) (lf 499745) (lf 499745)) (node (lf 138003407855819) (lf 9298140915524447191126) (lf 138003407855819) (lf 138003407855819)) (node (lf 3482023) (lf 1044950569250865185) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11476770955) (lf 3227973) (lf 7305550241306580729868) (lf 11476770955)) (node (lf 102816082665643) (lf 6862891440528599253016) (lf 7453367401470543560740) (lf 102816082665643)) (node (lf 8560262142083443753096) (lf 9371909852132142661672) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66528037642313) (lf 1157532865903755278) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 82208726765350394861289480) (lf 3506557) (lf 7748371179367729233934) (lf 82208726765350394861289480)) (node (lf 16174686353) (lf 8043618169236979400728) (lf 9224416979728653418564) (lf 16174686353)) (node (lf 8781587041621250719886) (lf 7822320306140008218676) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16980582643) (lf 141302814277654) (lf 16980582643) (lf 16980582643))) (node (node (lf 84628054252200188107210760) (lf 918841537910636588) (lf 9076563777573532024852) (lf 84628054252200188107210760)) (node (lf 4094124085) (lf 8855220867485170778140) (lf 4094124085) (lf 4094124085)) (node (lf 103367511432038939215151126) (lf 9150566947541339553850) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 138005018534075) (lf 1157562554597195818) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 8117414157133615890572) (lf 7895891089861657165840) (lf 1126007667169984534) (lf 8117414157133615890572)) (node (lf 1515681) (lf 7379472335485979164702) (lf 1515681) (lf 1515681)) (node (lf 8389369941) (lf 725156514947497992) (lf 8389369941) (lf 8389369941)) (node (lf 3277077) (lf 7305541231908302716936) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597587) (lf 3490079) (lf 1071931485487022088) (lf 1597587)) (node (lf 270353) (lf 9371648630159615164432) (lf 7748371185964799000602) (lf 270353)) (node (lf 954875284611965122) (lf 8043591150937750011934) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 8523604055) (lf 1157540562082611208) (lf 8523604055) (lf 8523604055))) (node (node (lf 112710479093899) (lf 3342675) (lf 9224254819355742208012) (lf 112710479093899)) (node (lf 11879686309) (lf 7822131139562495524888) (lf 1071950177184923690) (lf 11879686309)) (node (lf 12249052440094493458444) (lf 7822347323339725979692) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16980517069) (lf 738671705165406228) (lf 16980517069) (lf 16980517069))) (node (node (lf 46731190542357) (lf 1135014318145765392) (lf 7748515294555805351950) (lf 46731190542357)) (node (lf 135252682408119) (lf 9298113859841822457880) (lf 9224480053213180903534) (lf 135252682408119)) (node (lf 16174948553) (lf 9371909858729212428340) (lf 16174948553) (lf 16174948553)) (node (lf 1684412239320891446) (lf 1071945232335880218) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 102815008792731) (lf 918841538850160698) (lf 9224281845351552991252) (lf 102815008792731)) (node (lf 1564735) (lf 7379535384781250838556) (lf 1564735) (lf 1564735)) (node (lf 8120901705) (lf 9372026963314640552008) (lf 8120901705) (lf 8120901705)) (node (lf 69826975227999) (lf 1157560357318737988) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 188431) (lf 3457325) (lf 7305676339897124077576) (lf 188431)) (node (lf 98967322140804) (lf 9150359758868735950864) (lf 7305793443383040573466) (lf 98967322140804)) (node (lf 44535120453701) (lf 7896107270340352737310) (lf 44535120453701) (lf 44535120453701)) (node (lf 778329) (lf 88520081686540) (lf 778329) (lf 778329))) (node (node (lf 2080514063) (lf 3539297) (lf 8781316789903305113614) (lf 2080514063)) (node (lf 11745452175) (lf 9371720692151699734552) (lf 8781596028473365381162) (lf 11745452175)) (node (lf 8117504253868195217548) (lf 7822257252446690033710) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826438094895) (lf 1157552657516003348) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 99516071190661) (lf 878304192388087836) (lf 9224317870850037137422) (lf 99516071190661)) (node (lf 16711622837) (lf 7379409283991684235292) (lf 16711622837) (lf 16711622837)) (node (lf 8929206034056095482002) (lf 7896161326730020814902) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710259286072) (lf 1157536165915082788) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 8043618172539944263826) (lf 963883583041880142) (lf 1071941381091704854) (lf 8043618172539944263826)) (node (lf 17114325175) (lf 7896125283639350624284) (lf 17114325175) (lf 17114325175)) (node (lf 67626072694811) (lf 9372026966613175435342) (lf 67626072694811) (lf 67626072694811)) (node (lf 1056895) (lf 1126008769299300422) (lf 1056895) (lf 1056895)))) (node (node (node (lf 110512261111941) (lf 3522871) (lf 9076689871766028861448) (lf 110512261111941)) (node (lf 15637749925) (lf 7896161305839299887120) (lf 7305676355290286866468) (lf 15637749925)) (node (lf 128107668906183) (lf 9372080983420424912926) (lf 128107668906183) (lf 128107668906183)) (node (lf 1810641) (lf 88520215674894) (lf 1810641) (lf 1810641))) (node (node (lf 113811198697611) (lf 3449251) (lf 693632411296284686) (lf 113811198697611)) (node (lf 3288670225) (lf 9297969744653746339864) (lf 1126030756914511922) (lf 3288670225)) (node (lf 131405666967695) (lf 9372080992216517935150) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175194345) (lf 107756703195158) (lf 16175194345) (lf 16175194345))) (node (node (lf 3691192343) (lf 954870333990141982) (lf 7305604288900155785236) (lf 3691192343)) (node (lf 138001394393243) (lf 6862963500321660567580) (lf 138001394393243) (lf 138001394393243)) (node (lf 8117540287063797563540) (lf 9298077849736501100602) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8523833435) (lf 909820594022334506) (lf 8523833435) (lf 8523833435))) (node (node (lf 103914386186389) (lf 1144052856904466556) (lf 1071950177184858134) (lf 103914386186389)) (node (lf 401441) (lf 9371927859933582409756) (lf 401441) (lf 401441)) (node (lf 9224371956933029675210) (lf 9372081014206750490710) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195149) (lf 1126015363751493665) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13624270987) (lf 3424585) (lf 7305577262904345001996) (lf 13624270987)) (node (lf 95669055742090) (lf 7822122132363240767512) (lf 7453376408669798318116) (lf 95669055742090)) (node (lf 1486237360290627659) (lf 9372026945722454507560) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 13282196226605859799080) (lf 909805195020738574) (lf 13282196226605859799080) (lf 13282196226605859799080))) (node (node (lf 79724190736521) (lf 3408255) (lf 765690005334343694) (lf 79724190736521)) (node (lf 168229171806259) (lf 7822320290746845429784) (lf 9076707920249398837318) (lf 168229171806259)) (node (lf 5436465225) (lf 9371846808334429126708) (lf 5436465225) (lf 5436465225)) (node (lf 16980533429) (lf 137449758998550) (lf 16980533429) (lf 16980533429))) (node (node (lf 119309428007049) (lf 900827139535339566) (lf 909808493555761172) (lf 119309428007049)) (node (lf 4094074925) (lf 7379508363183486566428) (lf 4094074925) (lf 4094074925)) (node (lf 135804116164807) (lf 9298239979323086733370) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135045111048782010) (lf 111055640870945) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 52228882915343) (lf 9297843639466133225488) (lf 1071965570347876374) (lf 52228882915343)) (node (lf 2105505) (lf 7895981169550786134046) (lf 2105505) (lf 2105505)) (node (lf 8389369885) (lf 1157506477221642248) (lf 8389369885) (lf 8389369885)) (node (lf 3227927) (lf 639585917232857096) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 11074084997) (lf 3260709) (lf 8781343808202534502408) (lf 11074084997)) (node (lf 1319057) (lf 6641539514444890226704) (lf 765696602404110362) (lf 1319057)) (node (lf 954875284410613892) (lf 8043600158137004769310) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 8523603999) (lf 1107974028146950152) (lf 8523603999) (lf 8523603999))) (node (node (lf 112710479126669) (lf 3359063) (lf 9076689873965052117004) (lf 112710479126669)) (node (lf 12684992653) (lf 9150296712871999160344) (lf 7748515309948968140842) (lf 12684992653)) (node (lf 114912724082829) (lf 8043735273822407524396) (lf 114912724082829) (lf 114912724082829)) (node (lf 16913400012) (lf 88520618557460) (lf 16913400012) (lf 16913400012))) (node (node (lf 1243039680132481045) (lf 878294296514854936) (lf 7453376396575170412558) (lf 1243039680132481045)) (node (lf 3825639465) (lf 9371909843336049639448) (lf 3825639465) (lf 3825639465)) (node (lf 50033618231379) (lf 9372080995515052818484) (lf 50033618231379) (lf 50033618231379)) (node (lf 140204444672183) (lf 1157562553523453978) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 102814874558603) (lf 918844288233209928) (lf 9224317874148572020756) (lf 102814874558603)) (node (lf 8523341883) (lf 7896044218846057807900) (lf 8523341883) (lf 8523341883)) (node (lf 14564384969) (lf 9298122895628379537484) (lf 14564384969) (lf 14564384969)) (node (lf 140204578889967) (lf 1157536168196784198) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 1677860873) (lf 3457327) (lf 9076563770976462258184) (lf 1677860873)) (node (lf 1425576) (lf 9371765723749927010320) (lf 7453376403172240179226) (lf 1425576)) (node (lf 57729796874311) (lf 8043708244528061857822) (lf 57729796874311) (lf 57729796874311)) (node (lf 761937) (lf 891801246301208588) (lf 761937) (lf 761937))) (node (node (lf 43433863553039) (lf 3408241) (lf 738668406630432782) (lf 43433863553039)) (node (lf 16040583343) (lf 7527055291976643887128) (lf 9076870034442821681194) (lf 16040583343)) (node (lf 52232104534031) (lf 8855337970971087274030) (lf 52232104534031) (lf 52232104534031)) (node (lf 140203773255855) (lf 1125981278890631188) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 117108525670533) (lf 954870333855924252) (lf 9224443971639603740686) (lf 117108525670533)) (node (lf 1531963) (lf 7895918118056491204636) (lf 1531963) (lf 1531963)) (node (lf 12544200349672429731908) (lf 9371909859828724056118) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16712130777) (lf 1071946878649925665) (lf 16712130777) (lf 16712130777))) (node (node (lf 1286173) (lf 963886881576763476) (lf 891802890870751254) (lf 1286173)) (node (lf 9371806279240076607646) (lf 8043708243428550230044) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 104576584816600607743361050) (lf 9298122900026426048596) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2105599) (lf 1157540566511796298) (lf 2105599) (lf 2105599)))) (node (node (node (lf 110512261243017) (lf 3375425) (lf 8781559980984648679432) (lf 110512261243017)) (node (lf 15637881001) (lf 9372062961325334003728) (lf 9076563786369625047076) (lf 15637881001)) (node (lf 114912455598217) (lf 8855274917277769089064) (lf 114912455598217) (lf 114912455598217)) (node (lf 2105561) (lf 738668406630522894) (lf 2105561) (lf 2105561))) (node (node (lf 927837190414786698) (lf 3187075) (lf 8781343811501069385742) (lf 927837190414786698)) (node (lf 11879702697) (lf 7600878297068635340824) (lf 8781541999571487998020) (lf 11879702697)) (node (lf 131406606491851) (lf 7822239241346715402292) (lf 131406606491851) (lf 131406606491851)) (node (lf 16175145137) (lf 108862456250390) (lf 16175145137) (lf 16175145137))) (node (node (lf 5838725143) (lf 878300894658461736) (lf 9224065672569438814228) (lf 5838725143)) (node (lf 138001260044443) (lf 8043555121041219354652) (lf 138001260044443) (lf 138001260044443)) (node (lf 65427317907539) (lf 7896161328929044070458) (lf 65427317907539) (lf 65427317907539)) (node (lf 13946306041455445753914) (lf 1157540564364312618) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 121508719730843) (lf 6346364587667236257808) (lf 108856349179926) (lf 121508719730843)) (node (lf 1564849) (lf 6420223629252828135454) (lf 1564849) (lf 1564849)) (node (lf 9224362949183415074970) (lf 9372063002007264231514) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326221) (lf 1157562558757945448) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7453250302387237781643) (lf 3391821) (lf 891789696731103244) (lf 7453250302387237781643)) (node (lf 24741897609229) (lf 9150287705672744402968) (lf 9224263839749136498724) (lf 24741897609229)) (node (lf 981897982156300482) (lf 7600842279266732589100) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 136904835670185) (lf 945844441963970574) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 114908697043081) (lf 878285499884830736) (lf 7748398200965493506062) (lf 114908697043081)) (node (lf 11363464596172608782372) (lf 9371846792941266337816) (lf 9076743949046417866822) (lf 11363464596172608782372)) (node (lf 7583965261) (lf 9298077846437966217268) (lf 7583965261) (lf 7583965261)) (node (lf 16711852213) (lf 765696601867165722) (lf 16711852213) (lf 16711852213))) (node (node (lf 7969822190145161560200) (lf 900827139937992756) (lf 7305793440084505690132) (lf 7969822190145161560200)) (node (lf 8389107757) (lf 8043591149838238384156) (lf 8389107757) (lf 8389107757)) (node (lf 1108007568621101266) (lf 9372080998813587701818) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1711438235534573628) (lf 141303216980018) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 86441664369572614550765582) (lf 6346382602065745772560) (lf 1044946171204288534) (lf 86441664369572614550765582)) (node (lf 1663171) (lf 6862972508620426952734) (lf 1663171) (lf 1663171)) (node (lf 14832853149) (lf 1157515273314795528) (lf 14832853149) (lf 14832853149)) (node (lf 3473689) (lf 7748272096877392019464) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 13221601413) (lf 3424553) (lf 7231862342004387381256) (lf 13221601413)) (node (lf 160532187643941) (lf 7822131135164449013776) (lf 7748398207562563272730) (lf 160532187643941)) (node (lf 5839069255) (lf 7822257243650597011486) (lf 5839069255) (lf 5839069255)) (node (lf 14967070879) (lf 725157614727577612) (lf 14967070879) (lf 14967070879))) (node (node (lf 112711552966797) (lf 3490139) (lf 666610811652964366) (lf 112711552966797)) (node (lf 91277957943850287122169870) (lf 9371702677753190219800) (lf 7453376411968333201450) (lf 91277957943850287122169870)) (node (lf 14832738507) (lf 9298122878036193493036) (lf 14832738507) (lf 14832738507)) (node (lf 16913105068) (lf 891801246838079508) (lf 16913105068) (lf 16913105068))) (node (node (lf 99516071190675) (lf 878304192119652376) (lf 9224263827654508593166) (lf 99516071190675)) (node (lf 8120639529) (lf 9372062965723380514840) (lf 8120639529) (lf 8120639529)) (node (lf 120410953392339) (lf 7822320307239519846454) (lf 120410953392339) (lf 120410953392339)) (node (lf 135805995245751) (lf 90163309215777) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 120407194820755) (lf 981894683016511560) (lf 9224480003735157653524) (lf 120407194820755)) (node (lf 8523341871) (lf 9297996768450533867548) (lf 8523341871) (lf 8523341871)) (node (lf 16711885013) (lf 9371900865823608832078) (lf 16711885013) (lf 16711885013)) (node (lf 140204578824383) (lf 1044943972181000225) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 22541666230281) (lf 3195187) (lf 1044909887320375304) (lf 22541666230281)) (node (lf 57728185999397) (lf 7822320286348798918672) (lf 7748542322750639390746) (lf 57728185999397)) (node (lf 57729259970569) (lf 8043744273325080887326) (lf 57729259970569) (lf 57729259970569)) (node (lf 663585) (lf 1157540562351046668) (lf 663585) (lf 663585))) (node (node (lf 87420906365067) (lf 3506545) (lf 891790796242731022) (lf 87420906365067)) (node (lf 1450033) (lf 9297942723055982067736) (lf 909834881834975282) (lf 1450033)) (node (lf 100949364644900102929465414) (lf 8043735274921919152174) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1144046262788145326) (lf 90162369667094) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 7822122132367603810436) (lf 1135014318951071772) (lf 882786895388655636) (lf 7822122132367603810436)) (node (lf 67624193450011) (lf 9297870667660967264284) (lf 67624193450011) (lf 67624193450011)) (node (lf 14295916741) (lf 9372062982216054931510) (lf 14295916741) (lf 14295916741)) (node (lf 9445854497302006923448) (lf 141298653085738) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 33537051025421) (lf 1135024766928781398) (lf 1071946878649925654) (lf 33537051025421)) (node (lf 516129) (lf 9298113862040845713436) (lf 516129) (lf 516129)) (node (lf 138003542139035) (lf 9372026969911710318676) (lf 138003542139035) (lf 138003542139035)) (node (lf 3187075) (lf 1157555959674814538) (lf 3187075) (lf 3187075)))) (node (node (node (lf 900812294652502148) (lf 3506497) (lf 8781596009781667708936) (lf 900812294652502148)) (node (lf 1400875) (lf 6346382606463792283672) (lf 945846087204618276) (lf 1400875)) (node (lf 128107668906121) (lf 9371846801737359360040) (lf 128107668906121) (lf 128107668906121)) (node (lf 9445732885817342951584) (lf 1157518572252381198) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 26939175854089) (lf 3391869) (lf 738668407570071566) (lf 26939175854089)) (node (lf 11879686289) (lf 9371765728147973521432) (lf 9224281871739832057924) (lf 11879686289)) (node (lf 131405532684431) (lf 7527109350565335220276) (lf 131405532684431) (lf 131405532684431)) (node (lf 1990867) (lf 141300800765974) (lf 1990867) (lf 1990867))) (node (node (lf 1253401) (lf 954870334661230632) (lf 7305676346494193844244) (lf 1253401)) (node (lf 9224227824150619963546) (lf 7379481341585722294300) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 65426781003799) (lf 8043744288718243676218) (lf 65426781003799) (lf 65426781003799)) (node (lf 139105067032763) (lf 1157555957527330858) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 6936696433977169445004) (lf 7379382255796850196496) (lf 891820483057057814) (lf 6936696433977169445004)) (node (lf 1548465) (lf 7895963155152276619294) (lf 1548465) (lf 1548465)) (node (lf 6241869901) (lf 9372081028500401651824) (lf 6241869901) (lf 6241869901)) (node (lf 3457297) (lf 1126035157578367094) (lf 3457297) (lf 3457297)))) (node (node (node (lf 42334217707533) (lf 3359055) (lf 693631311784656908) (lf 42334217707533)) (node (lf 97318390292645) (lf 6346391613663047041048) (lf 8781596025174830497828) (lf 97318390292645)) (node (lf 981897982089117834) (lf 7822230229749414133804) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136355079848104) (lf 1157555955648282638) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 7674638256168252850312) (lf 878296495001272336) (lf 9224137726864941989902) (lf 7674638256168252850312)) (node (lf 12148056213) (lf 9298077831044803428376) (lf 9224480031222948347974) (lf 12148056213)) (node (lf 7583965201) (lf 9298086853637220974644) (lf 7583965201) (lf 7583965201)) (node (lf 136355683926196) (lf 141297579343898) (lf 136355683926196) (lf 136355683926196))) (node (node (lf 50031738724379) (lf 981891933230809140) (lf 7453376399873705295892) (lf 50031738724379)) (node (lf 12685107357) (lf 6863008536317934354460) (lf 12685107357) (lf 12685107357)) (node (lf 1777753) (lf 7896161336625625464904) (lf 1777753) (lf 1777753)) (node (lf 2072827) (lf 891820489163980868) (lf 2072827) (lf 2072827))) (node (node (lf 999887088878043278) (lf 7379400270195359711248) (lf 1126015363751493654) (lf 999887088878043278)) (node (lf 1459212463857270853) (lf 8043564129339985739806) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14832738461) (lf 141296371384328) (lf 14832738461) (lf 14832738461)) (node (lf 3277083) (lf 6272559592575707807752) (lf 3277083) (lf 3277083)))))) (node (node (node (node (node (lf 1597573) (lf 3490077) (lf 891787497707847688) (lf 1597573)) (node (lf 270367) (lf 8043483056850111528976) (lf 738675004639838234) (lf 270367)) (node (lf 112713432342661) (lf 7527082316872943042590) (lf 112713432342661) (lf 112713432342661)) (node (lf 8523604059) (lf 909815644542287880) (lf 8523604059) (lf 8523604059))) (node (node (lf 86321394720907) (lf 3227987) (lf 7748398199865981878284) (lf 86321394720907)) (node (lf 103915460059277) (lf 7379409281792660979736) (lf 891806189405749290) (lf 103915460059277)) (node (lf 44535388872717) (lf 9297996777246626889772) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007691) (lf 88520618328084) (lf 1007691) (lf 1007691))) (node (node (lf 115459056894099) (lf 954870333050617872) (lf 1125977980355887118) (lf 115459056894099)) (node (lf 11437512784544570728470) (lf 9371873814539030609944) (lf 9224416987425234813010) (lf 11437512784544570728470)) (node (lf 14027432137) (lf 9371900851529957670964) (lf 14027432137) (lf 14027432137)) (node (lf 69827109511223) (lf 1157536165243994138) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1270064576834289691) (lf 1135014320695902262) (lf 9224263830953043476500) (lf 1270064576834289691)) (node (lf 12684992669) (lf 8043600157037493141532) (lf 12684992669) (lf 12684992669)) (node (lf 5973385289) (lf 9298140907827865796680) (lf 5973385289) (lf 5973385289)) (node (lf 2072765) (lf 945863679390810145) (lf 2072765) (lf 2072765)))) (node (node (node (lf 122889) (lf 3309867) (lf 8781388844198808289288) (lf 122889)) (node (lf 810742502202318980) (lf 6346436645261274316816) (lf 909811792090644506) (lf 810742502202318980)) (node (lf 117661167575234) (lf 9371783745845017919518) (lf 117661167575234) (lf 117661167575234)) (node (lf 14966972575) (lf 693631310643806220) (lf 14966972575) (lf 14966972575))) (node (node (lf 7527046286980775231620) (lf 3473761) (lf 7305577264003856629774) (lf 7527046286980775231620)) (node (lf 11879702671) (lf 7895981166252251250712) (lf 8781559999676346351658) (lf 11879702671)) (node (lf 14832738501) (lf 7896017207143898185774) (lf 14832738501) (lf 14832738501)) (node (lf 69826572574767) (lf 945844442366623764) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 86321931657349) (lf 878297595318222876) (lf 9224281842053018107918) (lf 86321931657349)) (node (lf 16711622839) (lf 6641539521041959993372) (lf 16711622839) (lf 16711622839)) (node (lf 8043744303020015894674) (lf 7896134305132256542774) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1144050111280234678) (lf 1157533966891794468) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 120409073868939) (lf 963882483530252364) (lf 891797393312530454) (lf 120409073868939)) (node (lf 17114325179) (lf 9298059818845317169180) (lf 17114325179) (lf 17114325179)) (node (lf 1794139) (lf 9371909873022863589454) (lf 1794139) (lf 1794139)) (node (lf 9445881521099197104318) (lf 1107994370789785670) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 110510650499205) (lf 3391797) (lf 7453376393276635529224) (lf 110510650499205)) (node (lf 11879653541) (lf 9371846788543219826704) (lf 9224443978236673507354) (lf 11879653541)) (node (lf 128106595147973) (lf 9371927861033094037534) (lf 128106595147973) (lf 128106595147973)) (node (lf 2105567) (lf 1125976880844120076) (lf 2105567) (lf 2105567))) (node (node (lf 113811198713999) (lf 3375481) (lf 1125977980355657742) (lf 113811198713999)) (node (lf 3288703017) (lf 7822230218754297856024) (lf 1126008766681628722) (lf 3288703017)) (node (lf 114912858300559) (lf 9298140893534214635566) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577380161132323012656) (lf 141298653020182) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 2080579607) (lf 878304192522305566) (lf 1107966880112623636) (lf 2080579607)) (node (lf 94905178124558541550600218) (lf 8043537106642709839900) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14832804037) (lf 9371846811632964010042) (lf 14832804037) (lf 14832804037)) (node (lf 8389615707) (lf 891806195512819754) (lf 8389615707) (lf 8389615707))) (node (node (lf 85837127663781805736280076) (lf 1135039060579942512) (lf 891806189405683734) (lf 85837127663781805736280076)) (node (lf 466993) (lf 8855419025868775440412) (lf 466993) (lf 466993)) (node (lf 120410684874907) (lf 9371927891819419615318) (lf 120410684874907) (lf 120410684874907)) (node (lf 3514795) (lf 1157552661676752978) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13624254603) (lf 3260741) (lf 8781289767206029213708) (lf 13624254603)) (node (lf 96218878664843) (lf 7379400274593406222360) (lf 8560172045895129923620) (lf 96218878664843)) (node (lf 1663051) (lf 9298140890235679752232) (lf 1663051) (lf 1663051)) (node (lf 66528037642281) (lf 891790796242821134) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 82209907429036952849072140) (lf 3539325) (lf 8781388847497343172622) (lf 82209907429036952849072140)) (node (lf 32439284441139) (lf 8855274908481676066840) (lf 9224444001326417690692) (lf 32439284441139)) (node (lf 8781650092566125297806) (lf 7896107282434980642868) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16712098005) (lf 130852689133590) (lf 16712098005) (lf 16712098005))) (node (node (lf 84628054252200188107194376) (lf 954870334929666092) (lf 9224137730163476873236) (lf 84628054252200188107194376)) (node (lf 4094124077) (lf 9371729701549977747484) (lf 4094124077) (lf 4094124077)) (node (lf 119311441748167) (lf 9298140900131284402234) (lf 119311441748167) (lf 119311441748167)) (node (lf 1144052860663513306) (lf 107756703334433) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 17044242358287) (lf 8043465042451602014224) (lf 909835981346619414) (lf 17044242358287)) (node (lf 2105529) (lf 7527046288075924013086) (lf 2105529) (lf 2105529)) (node (lf 6241820701) (lf 1157502079175065608) (lf 6241820701) (lf 6241820701)) (node (lf 3293461) (lf 639585915353808904) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 106662426919044) (lf 3522847) (lf 1125974681820774408) (lf 106662426919044)) (node (lf 1319071) (lf 6198817656675055681552) (lf 8781388854094412939290) (lf 1319071)) (node (lf 7822338331541218279556) (lf 6863008537417445982238) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6376054815) (lf 1157552656710696968) (lf 6376054815) (lf 6376054815))) (node (node (lf 112711552835723) (lf 3391829) (lf 7453376395475658784780) (lf 112711552835723)) (node (lf 11879686285) (lf 7895918115857467949080) (lf 1125993373518676010) (lf 11879686285)) (node (lf 12249052440094493409292) (lf 8855364991469339918380) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16980517037) (lf 738678859507204116) (lf 16980517037) (lf 16980517037))) (node (node (lf 46732801155093) (lf 1144021517400522768) (lf 8781532962685419290638) (lf 46732801155093)) (node (lf 3825655861) (lf 9371900836136794882072) (lf 3825655861) (lf 3825655861)) (node (lf 14027399313) (lf 9298140896832749518900) (lf 14027399313) (lf 14027399313)) (node (lf 1684415537855774774) (lf 1157555956453589018) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 120407194837147) (lf 954870335869190202) (lf 8560235087493820203028) (lf 120407194837147)) (node (lf 4228341815) (lf 7527109337371195686940) (lf 4228341815) (lf 4228341815)) (node (lf 5973286937) (lf 9372062992111659581512) (lf 5973286937) (lf 5973286937)) (node (lf 115457138711704186634616894) (lf 1126007667169984545) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 581647) (lf 3506477) (lf 7453250292487068925960) (lf 581647)) (node (lf 98967590576260) (lf 9297933711458680799248) (lf 7453367395972985421850) (lf 98967590576260)) (node (lf 48933166964805) (lf 8043681222930297585694) (lf 48933166964805) (lf 48933166964805)) (node (lf 778321) (lf 882782497342234636) (lf 778321) (lf 778321))) (node (node (lf 3154255887) (lf 3309929) (lf 9076464695083194810382) (lf 3154255887)) (node (lf 16040452267) (lf 6641611576436974796824) (lf 9224317886243199926314) (lf 16040452267)) (node (lf 1695823) (lf 8043618181331607306286) (lf 1695823) (lf 1695823)) (node (lf 140203907735759) (lf 1157555956050935828) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 117108257235077) (lf 900827138327379996) (lf 8781695092272004923406) (lf 117108257235077)) (node (lf 12416524441) (lf 7526983236581629083676) (lf 12416524441) (lf 12416524441)) (node (lf 1744981) (lf 9298113876334496874550) (lf 1744981) (lf 1744981)) (node (lf 113643749955258445145505848) (lf 945846087204503585) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 8043618172539944263818) (lf 981897981551394894) (lf 1125984577425457174) (lf 8043618172539944263818)) (node (lf 12819226783) (lf 8043699236229295472668) (lf 12819226783) (lf 12819226783)) (node (lf 67626072629275) (lf 9372062995410194464846) (lf 67626072629275) (lf 67626072629275)) (node (lf 1056893) (lf 1157562556476244038) (lf 1056893) (lf 1056893)))) (node (node (node (lf 92919001391241) (lf 3359035) (lf 9224263824355973709832) (lf 92919001391241)) (node (lf 11879653513) (lf 9298113855443775946768) (lf 7453250307880231714852) (lf 11879653513)) (node (lf 119310502125705) (lf 9371765736944066543656) (lf 119310502125705) (lf 119310502125705)) (node (lf 2105565) (lf 141296773808142) (lf 2105565) (lf 2105565))) (node (node (lf 113811198828687) (lf 3473785) (lf 7305604285601620901902) (lf 113811198828687)) (node (lf 7583703081) (lf 9371756720948718764056) (lf 7453376426261984362564) (lf 7583703081)) (node (lf 122609439695047) (lf 7379517383576880857140) (lf 122609439695047) (lf 122609439695047)) (node (lf 16175194321) (lf 107762944606230) (lf 16175194321) (lf 16175194321))) (node (node (lf 5838675991) (lf 963877533244899358) (lf 7453178241490100633620) (lf 5838675991)) (node (lf 105015911211163) (lf 7379472334386467536924) (lf 105015911211163) (lf 105015911211163)) (node (lf 1761367) (lf 8043708259921224646714) (lf 1761367) (lf 1761367)) (node (lf 8523833403) (lf 1157536166317735978) (lf 8523833403) (lf 8523833403))) (node (node (lf 121506572230805) (lf 5756068777307456864272) (lf 1107978974740693014) (lf 121506572230805)) (node (lf 96718788214909369626001440) (lf 9372026939125384740892) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8191345281055680184474) (lf 9298239996915272777818) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3244301) (lf 1126015366369067090) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11476885643) (lf 3457353) (lf 8781316788803793485836) (lf 11476885643)) (node (lf 102266125508746) (lf 7895909108658213191704) (lf 7748524313849688014884) (lf 102266125508746)) (node (lf 120410416455883) (lf 9298275998224501112872) (lf 120410416455883) (lf 120410416455883)) (node (lf 136905372803273) (lf 909815644944941070) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 97316511015049) (lf 3441023) (lf 7231889366900686536718) (lf 97316511015049)) (node (lf 1482805) (lf 7896107267041817853976) (lf 9224281872839343685702) (lf 1482805)) (node (lf 7583965263) (lf 7822338320538517733428) (lf 7583965263) (lf 7583965263)) (node (lf 16309199029) (lf 141304022384662) (lf 16309199029) (lf 16309199029))) (node (node (lf 828750302635262088) (lf 981891932828155950) (lf 945837291111596052) (lf 828750302635262088)) (node (lf 4094074909) (lf 7527082315773431414812) (lf 4094074909) (lf 4094074909)) (node (lf 135804653068487) (lf 9372026955618059157562) (lf 135804653068487) (lf 135804653068487)) (node (lf 1144052310303523002) (lf 141300800766002) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 52231030431771) (lf 9371630615761105649680) (lf 1107994367903711254) (lf 52231030431771)) (node (lf 9445588753034933305504) (lf 8043555122140730982430) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832853205) (lf 88519813021704) (lf 14832853205) (lf 14832853205)) (node (lf 3375385) (lf 7231763262812585050120) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 13221568645) (lf 3309861) (lf 9224065665972369047560) (lf 13221568645)) (node (lf 1351717) (lf 6862900443329807499280) (lf 7231889373497756303386) (lf 1351717)) (node (lf 1630279) (lf 9297978755151535980574) (lf 1630279) (lf 1630279)) (node (lf 14967070935) (lf 1125988426656464904) (lf 14967070935) (lf 14967070935))) (node (node (lf 112711552868493) (lf 3424599) (lf 9224281840953506480140) (lf 112711552868493)) (node (lf 6936768500368374268044) (lf 9297870665461944008728) (lf 8560172049193664806954) (lf 6936768500368374268044)) (node (lf 121509793849541) (lf 9298113870836938735660) (lf 121509793849541) (lf 121509793849541)) (node (lf 16913399980) (lf 141297176690708) (lf 16913399980) (lf 16913399980))) (node (node (lf 1243039680132513813) (lf 878296495538143256) (lf 7748524301755060109326) (lf 1243039680132513813)) (node (lf 3825639449) (lf 9298140881439586730008) (lf 3825639449) (lf 3825639449)) (node (lf 185823237144659) (lf 7822257256844736544822) (lf 185823237144659) (lf 185823237144659)) (node (lf 136905775308983) (lf 765702099425329185) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 120407060603019) (lf 927851487487967304) (lf 9076843000750429503508) (lf 120407060603019)) (node (lf 4228309023) (lf 8043618171436002656284) (lf 4228309023) (lf 4228309023)) (node (lf 16711885015) (lf 9298140910026889052236) (lf 16711885015) (lf 16711885015)) (node (lf 140204578889951) (lf 945864778902454305) (lf 140204578889951) (lf 140204578889951)))) (node (node (node (lf 2751602697) (lf 3506479) (lf 9224137723566407106568) (lf 2751602697)) (node (lf 1491112) (lf 8043618164838932889616) (lf 7748524308352129875994) (lf 1491112)) (node (lf 57729259986953) (lf 7896161313535881281566) (lf 57729259986953) (lf 57729259986953)) (node (lf 761889) (lf 1157533965281181708) (lf 761889) (lf 761889))) (node (node (lf 5301854223) (lf 3441009) (lf 765690004797308942) (lf 5301854223)) (node (lf 16040452239) (lf 7600842268271616311320) (lf 9224443987032766529578) (lf 16040452239)) (node (lf 61028197556239) (lf 9371846805035894243374) (lf 61028197556239) (lf 61028197556239)) (node (lf 139654084813006) (lf 1125988427461771284) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 117110136348821) (lf 963877533110681628) (lf 9224480000436622770190) (lf 117110136348821)) (node (lf 67624059232283) (lf 8043492070646436053020) (lf 67624059232283) (lf 67624059232283)) (node (lf 102762089264516544363790356) (lf 9298140897932261146678) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16712016089) (lf 1125990074983677985) (lf 16712016089) (lf 16712016089))) (node (node (lf 15944730714125) (lf 981901280086278228) (lf 909817289648668694) (lf 15944730714125)) (node (lf 516157) (lf 9371873816738053865500) (lf 516157) (lf 516157)) (node (lf 121510733439179) (lf 9371909876321398472788) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105597) (lf 1044946175029739594) (lf 2105597) (lf 2105597)))) (node (node (node (lf 756688309946753156) (lf 3408193) (lf 9076707886164538376200) (lf 756688309946753156)) (node (lf 15637749897) (lf 9372080975723843518480) (lf 9224137738959569895460) (lf 15637749897)) (node (lf 128107668906181) (lf 9150422822457658785832) (lf 128107668906181) (lf 128107668906181)) (node (lf 1777825) (lf 738678859104550926) (lf 1777825) (lf 1777825))) (node (node (lf 927837191354318991) (lf 3219847) (lf 9076491716680959082510) (lf 927837191354318991)) (node (lf 11879702673) (lf 7822239225953552613400) (lf 9224263857341322543172) (lf 11879702673)) (node (lf 122609439694991) (lf 7896026217641687826484) (lf 122609439694991) (lf 122609439694991)) (node (lf 9445818464106941382832) (lf 141300532297750) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 47832447049751) (lf 878304193193394216) (lf 7305649324896429572116) (lf 47832447049751)) (node (lf 855787295844155546) (lf 8855211860285916020764) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 52232641470487) (lf 8043735281518988918842) (lf 52232641470487) (lf 52232641470487)) (node (lf 140204713140467) (lf 1157552658992398378) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 103914386137229) (lf 6420151563962208682000) (lf 111055640870934) (lf 103914386137229)) (node (lf 1564833) (lf 6862945487022662680606) (lf 1564833) (lf 1564833)) (node (lf 9224371956382669815962) (lf 9372081016405773746266) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3375377) (lf 1157560360137310318) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1155085) (lf 3457357) (lf 1044912086343401484) (lf 1155085)) (node (lf 11068316686594672508964) (lf 9297861658262689251352) (lf 7748542328248197529636) (lf 11068316686594672508964)) (node (lf 8043708269824413548682) (lf 8855220876281263800364) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136355549880520) (lf 1044923633766301710) (lf 136355549880520) (lf 136355549880520))) (node (node (lf 6493974569610265067656) (lf 878287698908119056) (lf 8560054940210190172174) (lf 6493974569610265067656)) (node (lf 11363464596172608782356) (lf 7822338305145354944536) (lf 9224317901636362715206) (lf 11363464596172608782356)) (node (lf 5436448785) (lf 9371864822732938641460) (lf 5436448785) (lf 5436448785)) (node (lf 16980287669) (lf 765700457674129434) (lf 16980287669) (lf 16980287669))) (node (node (lf 1269787) (lf 918841538447507508) (lf 7748515297854340235284) (lf 1269787)) (node (lf 8389107741) (lf 8855247889082935050268) (lf 8389107741) (lf 8389107741)) (node (lf 1108004270019068102) (lf 9298077857433082495048) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 14020102025499227422780) (lf 137449758998578) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 105014032031887) (lf 6420169578360718196752) (lf 1071967769371164694) (lf 105014032031887)) (node (lf 1728707) (lf 7379481342685233922078) (lf 1728707) (lf 1728707)) (node (lf 14832804045) (lf 765700456466169864) (lf 14832804045) (lf 14832804045)) (node (lf 3490073) (lf 8781289765007005958152) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 11074183301) (lf 3457321) (lf 7305649318299359805448) (lf 11074183301)) (node (lf 160532187676709) (lf 7895918111459421437968) (lf 8781415875692177211418) (lf 160532187676709)) (node (lf 5839118407) (lf 8043618172535514284062) (lf 5839118407) (lf 5839118407)) (node (lf 14967038159) (lf 725160913262510092) (lf 14967038159) (lf 14967038159))) (node (node (lf 6346382602072256233604) (lf 3318163) (lf 5682263785514463297550) (lf 6346382602072256233604)) (node (lf 11142328850567662002190) (lf 6641602569237720039448) (lf 8781541985277836836906) (lf 11142328850567662002190)) (node (lf 121509793849485) (lf 9298140892434703007788) (lf 121509793849485) (lf 121509793849485)) (node (lf 1957999) (lf 1157533965818052628) (lf 1957999) (lf 1957999))) (node (node (lf 117108257235091) (lf 900827138058944536) (lf 7748542316153569624078) (lf 117108257235091)) (node (lf 8120639513) (lf 9372080980121890029592) (lf 8120639513) (lf 8120639513)) (node (lf 133605361361107) (lf 9298059833138968330294) (lf 133605361361107) (lf 133605361361107)) (node (lf 140204310192311) (lf 90168610930724) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 102815008776331) (lf 1080973874818842696) (lf 738675003700232214) (lf 102815008776331)) (node (lf 8523341855) (lf 9371783744745506291740) (lf 8523341855) (lf 8523341855)) (node (lf 14564368537) (lf 8043744299713359953998) (lf 14564368537) (lf 14564368537)) (node (lf 140204578693311) (lf 1157552660871446598) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 40133852274697) (lf 3227955) (lf 7305793433487435923464) (lf 40133852274697)) (node (lf 57727112224777) (lf 7896107262643771342864) (lf 8781559990880253329434) (lf 57727112224777)) (node (lf 99135754527527676485877768) (lf 9298122870339612098590) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 106390194915959185433296928) (lf 1044912086343491596) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 96216999387275) (lf 3539313) (lf 909805195020648462) (lf 96216999387275)) (node (lf 3288719405) (lf 6715425574329711493144) (lf 1044942872669356082) (lf 3288719405)) (node (lf 100948774286038799349235726) (lf 9298113871936450363438) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139654017433774) (lf 90170758299670) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 7822230220957885309074) (lf 1144021518205829148) (lf 891794094777614356) (lf 7822230220957885309074)) (node (lf 32439015923739) (lf 9371657643955939688476) (lf 32439015923739) (lf 32439015923739)) (node (lf 14295916693) (lf 9372080996614564446262) (lf 14295916693) (lf 14295916693)) (node (lf 2056315) (lf 882798990016725025) (lf 2056315) (lf 2056315))) (node (node (lf 51129237069837) (lf 1144031966183538774) (lf 1107975676205760534) (lf 51129237069837)) (node (lf 1056831) (lf 9371900838335818137628) (lf 1056831) (lf 1056831)) (node (lf 138003676356811) (lf 9372062998708729348180) (lf 138003676356811) (lf 138003676356811)) (node (lf 3350935) (lf 1157560357721391178) (lf 3350935) (lf 3350935)))) (node (node (node (lf 900812294652559497) (lf 3522881) (lf 9224443968341068857352) (lf 900812294652559497)) (node (lf 32438747504683) (lf 6420169582758764707864) (lf 1071946878650040356) (lf 32438747504683)) (node (lf 8560262142083443769540) (lf 7896134297435675148328) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1990851) (lf 88520215904270) (lf 1990851) (lf 1990851))) (node (node (lf 26939175837705) (lf 3416479) (lf 7231862345302922264590) (lf 26939175837705)) (node (lf 16174686381) (lf 7527109335172172431384) (lf 8781596042767016542276) (lf 16174686381)) (node (lf 131406606491791) (lf 7896044232040197341236) (lf 131406606491791) (lf 131406606491791)) (node (lf 16846348531) (lf 115459526115350) (lf 16846348531) (lf 16846348531))) (node (node (lf 13745439023113) (lf 981891932425502760) (lf 7453250299084138692628) (lf 13745439023113)) (node (lf 1126003273486385306) (lf 7600842270470639566876) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 65427317907479) (lf 9298122885732774887482) (lf 65427317907479) (lf 65427317907479)) (node (lf 140204578857179) (lf 1125993373518610465) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 8117288054694580748428) (lf 7526956208386795044880) (lf 909834881834975254) (lf 8117288054694580748428)) (node (lf 1548449) (lf 8043537107742221467678) (lf 1548449) (lf 1548449)) (node (lf 8389369947) (lf 9372081032898448162936) (lf 8389369947) (lf 8389369947)) (node (lf 3490065) (lf 1157562559697469558) (lf 3490065) (lf 3490065)))) (node (node (node (lf 42334217805837) (lf 3457359) (lf 9224065668171392303116) (lf 42334217805837)) (node (lf 97318390292621) (lf 6420178589958019465240) (lf 9224317882944665042980) (lf 97318390292621)) (node (lf 1679437) (lf 7896017206044386557996) (lf 1679437) (lf 1679437)) (node (lf 1117024664621220008) (lf 1107974028549603342) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 7674638256168252833928) (lf 878297594512916496) (lf 882783596854001678) (lf 7674638256168252833928)) (node (lf 846777897163456660) (lf 9371864807339775852568) (lf 8781596046065551425610) (lf 846777897163456660)) (node (lf 14027448525) (lf 9371873829932193398836) (lf 14027448525) (lf 14027448525)) (node (lf 138554707181748) (lf 882790193923629082) (lf 138554707181748) (lf 138554707181748))) (node (node (lf 50031738740763) (lf 1135014320561684532) (lf 7748524305053594992660) (lf 50031738740763)) (node (lf 16980091067) (lf 7379517370382741323804) (lf 16980091067) (lf 16980091067)) (node (lf 5973401685) (lf 9298113886230101524552) (lf 5973401685) (lf 5973401685)) (node (lf 16980599005) (lf 891820487016497220) (lf 16980599005) (lf 16980599005))) (node (node (lf 999903581619609754) (lf 7526974222785304559632) (lf 1126027458379579414) (lf 999903581619609754)) (node (lf 178125984563269) (lf 9297942726354516951070) (lf 178125984563269) (lf 178125984563269)) (node (lf 16980353181) (lf 882794046778015752) (lf 16980353181) (lf 16980353181)) (node (lf 3293467) (lf 7305577260705321746440) (lf 3293467) (lf 3293467)))))) (node (node (node (node (node (lf 1204363) (lf 3522845) (lf 909801896485765128) (lf 1204363)) (node (lf 270365) (lf 8855139796094808195088) (lf 7305649328194964455450) (lf 270365)) (node (lf 117111478853765) (lf 7600869293167915466782) (lf 117111478853765) (lf 117111478853765)) (node (lf 6376087583) (lf 1157536164036034568) (lf 6376087583) (lf 6376087583))) (node (node (lf 112709673787531) (lf 3277139) (lf 7305793435686459179020) (lf 112709673787531)) (node (lf 12684992683) (lf 7526983234382605828120) (lf 909820588183666730) (lf 12684992683)) (node (lf 12249052440094493458500) (lf 7822320301741961707564) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1007659) (lf 141297176461332) (lf 1007659) (lf 1007659))) (node (node (lf 1220629) (lf 963877532305375248) (lf 7305793436785970806798) (lf 1220629)) (node (lf 16577405111) (lf 7896161310237346398232) (lf 9224444009022999085138) (lf 16577405111)) (node (lf 16174948557) (lf 8043744285419708792884) (lf 16174948557) (lf 16174948557)) (node (lf 66528440148023) (lf 945844442769276954) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 87421711769747) (lf 1144021519950659638) (lf 7748542319452104507412) (lf 87421711769747)) (node (lf 16980091053) (lf 9297978754052024352796) (lf 16980091053) (lf 16980091053)) (node (lf 8120901717) (lf 9371927884122838220872) (lf 8120901717) (lf 8120901717)) (node (lf 2089087) (lf 945863682545041476) (lf 2089087) (lf 2089087)))) (node (node (node (lf 188425) (lf 3391789) (lf 9224110701968642834440) (lf 188425)) (node (lf 98967590600869) (lf 9371702673355143708688) (lf 1107970178647736346) (lf 98967590600869)) (node (lf 117661570228418) (lf 7600959365160463040542) (lf 117661570228418) (lf 117661570228418)) (node (lf 17114587295) (lf 738678858970333196) (lf 17114587295) (lf 17114587295))) (node (node (lf 7527046286980976582788) (lf 3490145) (lf 7453151216593801478158) (lf 7527046286980976582788)) (node (lf 16040468655) (lf 8043555118842196099096) (lf 9076707904856236048426) (lf 16040468655)) (node (lf 13758931085) (lf 8043591159733843034158) (lf 13758931085) (lf 13758931085)) (node (lf 62129856700463) (lf 1157540562887917588) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 99516339658901) (lf 878300893853155356) (lf 8781596013080202592270) (lf 99516339658901)) (node (lf 12416622761) (lf 6715326497336932417564) (lf 12416622761) (lf 12416622761)) (node (lf 8929188018558074372242) (lf 9150512902146787754038) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2039929) (lf 909817289648668705) (lf 2039929) (lf 2039929))) (node (node (lf 6862900449933387776138) (lf 981896882039767116) (lf 909811792090447894) (lf 6862900449933387776138)) (node (lf 12819292335) (lf 9371846795140289593372) (lf 12819292335) (lf 12819292335)) (node (lf 67626072694859) (lf 9298140911126400680014) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445881518900173848766) (lf 1157560357452955718) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 92919001325701) (lf 3424565) (lf 7748524298456525225992) (lf 92919001325701)) (node (lf 12416524453) (lf 7822347307946563190800) (lf 765702099962249252) (lf 12416524453)) (node (lf 110514274869385) (lf 9372026940224896368670) (lf 110514274869385) (lf 110514274869385)) (node (lf 1826977) (lf 1125988426924900364) (lf 1826977) (lf 1826977))) (node (node (lf 96217938911371) (lf 3408249) (lf 6051225688587089690638) (lf 96217938911371)) (node (lf 3288702993) (lf 7896017195049270280216) (lf 1071967769371164722) (lf 3288702993)) (node (lf 131405666967751) (lf 9371927869829187059758) (lf 131405666967751) (lf 131405666967751)) (node (lf 111225898279995991730552880) (lf 10804936726) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 30238650343447) (lf 900827138461597726) (lf 1125981278890541076) (lf 30238650343447)) (node (lf 103916399583387) (lf 9371702679952213475356) (lf 103916399583387) (lf 103916399583387)) (node (lf 121510330671253) (lf 7822338323837052616762) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389615675) (lf 1157533967294447658) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127663781805736230924) (lf 1144046259834699888) (lf 909820588183601174) (lf 85837127663781805736230924)) (node (lf 466977) (lf 9150566931048665137180) (lf 466977) (lf 466977)) (node (lf 138003407855771) (lf 9372026971011221946454) (lf 138003407855771) (lf 138003407855771)) (node (lf 3547567) (lf 1157555960211685458) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10403045515) (lf 3293509) (lf 9076437672385918910476) (lf 10403045515)) (node (lf 102815948431499) (lf 7526974227183351070744) (lf 8781532974780047196196) (lf 102815948431499)) (node (lf 50033081294923) (lf 9371927866530652176424) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129453998121) (lf 891801246435426318) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 82209907429036952849072136) (lf 3359103) (lf 9076536752677232869390) (lf 82209907429036952849072136)) (node (lf 168228903354419) (lf 9297996766251510611992) (lf 7748542346939895201862) (lf 168228903354419)) (node (lf 8781650092566125265038) (lf 8043681235024925491252) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16712097973) (lf 141303216979990) (lf 16712097973) (lf 16712097973))) (node (node (lf 101715094446217) (lf 981891932693938220) (lf 882786895388885012) (lf 101715094446217)) (node (lf 4094124061) (lf 6715425576528734748700) (lf 4094124061) (lf 4094124061)) (node (lf 135804250415303) (lf 9371927876426256826426) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144052860663513274) (lf 107762944606258) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 34636696870935) (lf 8855121781696298680336) (lf 945864778902454294) (lf 34636696870935)) (node (lf 1450145) (lf 7600833264370896437278) (lf 1450145) (lf 1450145)) (node (lf 8389369933) (lf 725157614459142152) (lf 8389369933) (lf 8389369933)) (node (lf 3326229) (lf 6051171642093026263048) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 9463472261) (lf 3178789) (lf 7305604282303086018568) (lf 9463472261)) (node (lf 1319069) (lf 6346391609265000529936) (lf 9076536759274302636058) (lf 1319069)) (node (lf 918844288368394372) (lf 7379517371482252951582) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8523604047) (lf 1071945231127920648) (lf 8523604047) (lf 8523604047))) (node (node (lf 112709673787525) (lf 3424597) (lf 7748524300655548481548) (lf 112709673787525)) (node (lf 12684992677) (lf 8043492068447412797464) (lf 7305793452179133595690) (lf 12684992677)) (node (lf 114912724082885) (lf 9371873825534146887724) (lf 114912724082885) (lf 114912724082885)) (node (lf 16174915757) (lf 765693303332282388) (lf 16174915757) (lf 16174915757))) (node (node (lf 46732801187861) (lf 878287699444989976) (lf 9076680867865308987406) (lf 46732801187861)) (node (lf 3825655833) (lf 8043744270026546003992) (lf 3825655833) (lf 3825655833)) (node (lf 16174948497) (lf 9371927873127721943092) (lf 16174948497) (lf 16174948497)) (node (lf 136905775538359) (lf 1157560354500165658) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 102814874558611) (lf 981891933633462330) (lf 8781596016378737475604) (lf 102814874558611)) (node (lf 4228341807) (lf 7600896313666168111132) (lf 4228341807) (lf 4228341807)) (node (lf 8120901657) (lf 9372081006510169096264) (lf 8120901657) (lf 8120901657)) (node (lf 115457138711704186097745982) (lf 909835981346619425) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 581655) (lf 3522861) (lf 7748398197666958622728) (lf 581655)) (node (lf 12282355881) (lf 7379508356586416799760) (lf 7748515301152875118618) (lf 12282355881)) (node (lf 57729259987013) (lf 7896125284738862252062) (lf 57729259987013) (lf 57729259987013)) (node (lf 778273) (lf 882794047046451212) (lf 778273) (lf 778273))) (node (node (lf 25840603766799) (lf 3285391) (lf 9224038647673139658766) (lf 25840603766799)) (node (lf 131403384971407) (lf 6862972505321892069400) (lf 8781695107665167712298) (lf 131403384971407)) (node (lf 61028197556295) (lf 9371783754641110941742) (lf 61028197556295) (lf 61028197556295)) (node (lf 140203907735727) (lf 1107974028952256532) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117110136316053) (lf 918841536836894748) (lf 9224416950041839468558) (lf 117110136316053)) (node (lf 16711622825) (lf 7600770212876601507868) (lf 16711622825) (lf 16711622825)) (node (lf 48933972369477) (lf 9371900852629469298742) (lf 48933972369477) (lf 48933972369477)) (node (lf 13872528070709319761976) (lf 945846092506480676) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 8043618171440365453450) (lf 1135020368882270286) (lf 765702099425329174) (lf 8043618171440365453450)) (node (lf 17114325167) (lf 9298077833243826683932) (lf 17114325167) (lf 17114325167)) (node (lf 104576584825608357357961242) (lf 9372081009808703979598) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056889) (lf 945866977925742625) (lf 1056889) (lf 1056889)))) (node (node (node (lf 110511187435657) (lf 3473723) (lf 7748542312855034740744) (lf 110511187435657)) (node (lf 15637815465) (lf 9371900831738748370960) (lf 7748398213060121411620) (lf 15637815465)) (node (lf 128106595147913) (lf 7379535391378320605224) (lf 128106595147913) (lf 128106595147913)) (node (lf 1810593) (lf 725164211931660302) (lf 1810593) (lf 1810593))) (node (node (lf 783713206245908618) (lf 3506553) (lf 7453178238191565750286) (lf 783713206245908618)) (node (lf 7583703057) (lf 7379517368183718068248) (lf 7748524331441874059332) (lf 7583703057)) (node (lf 131405532717255) (lf 7527091336166825705524) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194289) (lf 141300398063638) (lf 16175194289) (lf 16175194289))) (node (node (lf 47832447000599) (lf 981891931754414110) (lf 8781343814799604269076) (lf 47832447000599)) (node (lf 138001528610987) (lf 7600833263271384809500) (lf 138001528610987) (lf 138001528610987)) (node (lf 48934106587207) (lf 9298086856935755857978) (lf 48934106587207) (lf 48934106587207)) (node (lf 69827243499579) (lf 945849385739436065) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 103914386186381) (lf 5829855753602429288464) (lf 1125993373518610454) (lf 103914386186381)) (node (lf 1564861) (lf 9372062967922403770396) (lf 1564861) (lf 1564861)) (node (lf 9224371956933029675162) (lf 9372026973210245202010) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260685) (lf 1157562557281550418) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13624369291) (lf 3490121) (lf 9224038646573628030988) (lf 13624369291)) (node (lf 102266259726474) (lf 8043483061248158040088) (lf 8781541981979301953572) (lf 102266259726474)) (node (lf 113813212455051) (lf 9372062974519473537064) (lf 113813212455051) (lf 113813212455051)) (node (lf 136905372803241) (lf 909805198712061966) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 114908697059465) (lf 3473791) (lf 7305676343195658960910) (lf 114908697059465)) (node (lf 29140480991253) (lf 8043681219631762702360) (lf 8560235114981610897478) (lf 29140480991253)) (node (lf 5436465169) (lf 7896125296833490157620) (lf 5436465169) (lf 5436465169)) (node (lf 16980582613) (lf 738675003700289562) (lf 16980582613) (lf 16980582613))) (node (node (lf 972878685320454292) (lf 1135014320159031342) (lf 1107966880112853012) (lf 972878685320454292)) (node (lf 8389107765) (lf 7822230220953321111580) (lf 8389107765) (lf 8389107765)) (node (lf 9076798002144061571270) (lf 9298276008120105762874) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072701) (lf 115459526115378) (lf 2072701) (lf 2072701))) (node (node (lf 86441664369572614550798358) (lf 5829873768000938803216) (lf 1126008766681628694) (lf 86441664369572614550798358)) (node (lf 1614019) (lf 9297933719155262193694) (lf 1614019) (lf 1614019)) (node (lf 14832853197) (lf 725164211529007112) (lf 14832853197) (lf 14832853197)) (node (lf 3408153) (lf 7305550239107557474312) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 10000375941) (lf 3326245) (lf 6272631650169745866760) (lf 10000375941)) (node (lf 29140078370853) (lf 7379409277394614468624) (lf 7305676349792728727578) (lf 29140078370853)) (node (lf 47834058006599) (lf 7379535385880762466334) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967070927) (lf 1157562552315494408) (lf 14967070927) (lf 14967070927))) (node (node (lf 95118293049477) (lf 3359067) (lf 8781596011980690964492) (lf 95118293049477)) (node (lf 1433647) (lf 9371657641756916432920) (lf 8781532978078582079530) (lf 1433647)) (node (lf 13758980293) (lf 9371900847131911159852) (lf 13758980293) (lf 13758980293)) (node (lf 16107798700) (lf 882786895388745748) (lf 16107798700) (lf 16107798700))) (node (node (lf 10182981059645553180693) (lf 878297595049787416) (lf 8781541969884674048014) (lf 10182981059645553180693)) (node (lf 8120639541) (lf 9371927857734559154200) (lf 8120639541) (lf 8120639541)) (node (lf 185823505580115) (lf 8043618185729653817398) (lf 185823505580115) (lf 185823505580115)) (node (lf 140204310421719) (lf 765702107411333156) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 120409073885339) (lf 954873085252239432) (lf 9224416953340374351892) (lf 120409073885339)) (node (lf 8523341879) (lf 8855274910680699322396) (lf 8523341879) (lf 8523341879)) (node (lf 14564384921) (lf 9372081008709192351820) (lf 14564384921) (lf 14564384921)) (node (lf 140204578889919) (lf 945864784204152902) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 4899086345) (lf 3522863) (lf 882780298319118344) (lf 4899086345)) (node (lf 1491118) (lf 9297996761853464100880) (lf 8781541976481743814682) (lf 1491118)) (node (lf 57729796874309) (lf 8043735266125826129950) (lf 57729796874309) (lf 57729796874309)) (node (lf 729121) (lf 909815644810723340) (lf 729121) (lf 729121))) (node (node (lf 5301985295) (lf 3457393) (lf 78068681195534) (lf 5301985295)) (node (lf 131404458745999) (lf 7895990173451506008088) (lf 9224480015829785559082) (lf 131404458745999)) (node (lf 61028197523471) (lf 7896134300734210031662) (lf 61028197523471) (lf 61028197523471)) (node (lf 139654084812974) (lf 1157562553120800788) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 117110136283269) (lf 981891931620196380) (lf 765693303332192276) (lf 117110136283269)) (node (lf 67624193450035) (lf 8855148809891132719132) (lf 67624193450035) (lf 67624193450035)) (node (lf 12544200349672429731860) (lf 9371927874227233570870) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16712016057) (lf 93461844148257) (lf 16712016057) (lf 16712016057))) (node (node (lf 33537051025429) (lf 1135023667417153620) (lf 945846087204503574) (lf 33537051025429)) (node (lf 516153) (lf 7896161312436369653788) (lf 516153) (lf 516153)) (node (lf 138003542139083) (lf 9298140914424935563348) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105593) (lf 1157552661139882058) (lf 2105593) (lf 2105593)))) (node (node (node (lf 900803498022609028) (lf 3440961) (lf 9224281838754483224584) (lf 900803498022609028)) (node (lf 128104447385737) (lf 5829873772398985314328) (lf 882795691481907236) (lf 128104447385737)) (node (lf 128106595131529) (lf 9297996775047603634216) (lf 128106595131529) (lf 128106595131529)) (node (lf 2105553) (lf 765690004797399054) (lf 2105553) (lf 2105553))) (node (node (lf 927837191354310794) (lf 3244411) (lf 9224065669270903930894) (lf 927837191354310794)) (node (lf 16174686383) (lf 8043600154838469885976) (lf 7748542345840383574084) (lf 16174686383)) (node (lf 131405532717199) (lf 9297978767246163886132) (lf 131405532717199) (lf 131405532717199)) (node (lf 2023667) (lf 111055640731670) (lf 2023667) (lf 2023667))) (node (node (lf 5838921751) (lf 900827139132686376) (lf 8781388850795878055956) (lf 5838921751)) (node (lf 1126004373065261226) (lf 9297933718055750565916) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 65426781003847) (lf 9298113878533520130106) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204713140443) (lf 1071950177184858145) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 121506572181645) (lf 6641512492847125954576) (lf 130849266090006) (lf 121506572181645)) (node (lf 2105535) (lf 7379454321087469649950) (lf 2105535) (lf 2105535)) (node (lf 1810525) (lf 9298276037806919712880) (lf 1810525) (lf 1810525)) (node (lf 3408145) (lf 1126030756914511905) (lf 3408145) (lf 3408145)))) (node (node (node (lf 24740957921293) (lf 3490125) (lf 1125976880844029964) (lf 24740957921293)) (node (lf 11068316686594672508940) (lf 9371648634557661675544) (lf 8781559996377811468324) (lf 11068316686594672508940)) (node (lf 927853687049044106) (lf 9371729710346070769708) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 136355549880488) (lf 1157552657113350158) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 7674566190327676371080) (lf 878288798419763216) (lf 8781415869095107444750) (lf 7674566190327676371080)) (node (lf 11363464596172608667668) (lf 7896125281440327368728) (lf 8781695123058330501190) (lf 11363464596172608667668)) (node (lf 7583965257) (lf 7822347327737772490804) (lf 7583965257) (lf 7583965257)) (node (lf 138555110080724) (lf 1157518573057687578) (lf 138555110080724) (lf 138555110080724))) (node (node (lf 32437673631771) (lf 927848737702264884) (lf 9076680871163843870740) (lf 32437673631771)) (node (lf 12685107381) (lf 9297969746852769595420) (lf 12685107381) (lf 12685107381)) (node (lf 1108007568621101254) (lf 8855365006862502707272) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 14020102025499227422780) (lf 141304022384690) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 122606218076303) (lf 6641530507245635469328) (lf 1126010965704917014) (lf 122606218076303)) (node (lf 1613893) (lf 7527055295275178770462) (lf 1613893) (lf 1613893)) (node (lf 14832803997) (lf 1157518571849728008) (lf 14832803997) (lf 14832803997)) (node (lf 3522841) (lf 9076437670186895654920) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 13221666949) (lf 3506473) (lf 7453223270889304653832) (lf 13221666949)) (node (lf 99517413531813) (lf 8043492064049366286352) (lf 9076563780872066908186) (lf 99517413531813)) (node (lf 118211393167559) (lf 8855274911780210950174) (lf 118211393167559) (lf 118211393167559)) (node (lf 17114587351) (lf 1157506477490077708) (lf 17114587351) (lf 17114587351))) (node (node (lf 7526974222789667537028) (lf 3375457) (lf 6272559595874242691086) (lf 7526974222789667537028)) (node (lf 11142328850567594852366) (lf 6862963498122637312024) (lf 9076689890457726533674) (lf 11142328850567594852366)) (node (lf 13758980237) (lf 9372026947921477763116) (lf 13758980237) (lf 13758980237)) (node (lf 8523751535) (lf 909808493555621908) (lf 8523751535) (lf 8523751535))) (node (node (lf 99516339626131) (lf 918841536568459288) (lf 8560199055398266290190) (lf 99516339626131)) (node (lf 12416639157) (lf 6198817663272125448220) (lf 12416639157) (lf 12416639157)) (node (lf 133605361377491) (lf 9371846809433940754486) (lf 133605361377491) (lf 133605361377491)) (node (lf 1144050661371822294) (lf 882795691481792545) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 120407194820747) (lf 1135017070347386952) (lf 765696601867108374) (lf 120407194820747)) (node (lf 12819325111) (lf 7822320292945868685340) (lf 12819325111) (lf 12819325111)) (node (lf 16711885001) (lf 8855401038958056620110) (lf 16711885001) (lf 16711885001)) (node (lf 140204310388959) (lf 1071965570347876385) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 40134926082057) (lf 3277107) (lf 7453367386077380771848) (lf 40134926082057)) (node (lf 10920724719606218129416) (lf 8043681215233716191248) (lf 9224281848650087874586) (lf 10920724719606218129416)) (node (lf 99135754527527676485861384) (lf 8855419026968287068190) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1827037) (lf 1044923633632083980) (lf 1827037) (lf 1827037))) (node (node (lf 113809185431691) (lf 3162487) (lf 945833992576483342) (lf 113809185431691)) (node (lf 3288719401) (lf 6862999526919656341528) (lf 1126007667169984562) (lf 3288719401)) (node (lf 100949364644900102929432590) (lf 9371900848231422787630) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1974385) (lf 141298250317846) (lf 1974385) (lf 1974385))) (node (node (lf 7822230218758660702340) (lf 878294296917508126) (lf 909808493555531796) (lf 7822230218758660702340)) (node (lf 67623924949035) (lf 6420223628153316507676) (lf 67623924949035) (lf 67623924949035)) (node (lf 14564368581) (lf 7822320309438543102010) (lf 14564368581) (lf 14564368581)) (node (lf 8523849851) (lf 882798996258062378) (lf 8523849851) (lf 8523849851))) (node (node (lf 85835946946058649289785356) (lf 1080983770423492698) (lf 1125990074983677974) (lf 85835946946058649289785356)) (node (lf 499769) (lf 8043744272225569259548) (lf 499769) (lf 499769)) (node (lf 122610245001371) (lf 9372081013107238862932) (lf 122610245001371) (lf 122610245001371)) (node (lf 3416479) (lf 1126010965704917025) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9597722763) (lf 3547567) (lf 5460875833932270125068) (lf 9597722763)) (node (lf 3959791659) (lf 6641530511643681980440) (lf 1125990074983792676) (lf 3959791659)) (node (lf 7969930299079227113608) (lf 9371873823335123632168) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1982658) (lf 882783596853862414) (lf 1982658) (lf 1982658))) (node (node (lf 44531361882121) (lf 3441021) (lf 7305649321597894688782) (lf 44531361882121)) (node (lf 11879653521) (lf 7600896311467144855576) (lf 9076743947946906239044) (lf 11879653521)) (node (lf 8781650092566125297862) (lf 8043618184630142189620) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577880275) (lf 141301337702422) (lf 16577880275) (lf 16577880275))) (node (node (lf 84628054144109948558278664) (lf 878304193461829676) (lf 7748398204264028389396) (lf 84628054144109948558278664)) (node (lf 1126004372998013082) (lf 7895990175650529263644) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 65426780905495) (lf 9371909862027747311674) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204578857147) (lf 1125993376136511530) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 8117414157133615939732) (lf 7600743184681767469072) (lf 945863679390810134) (lf 8117414157133615939732)) (node (lf 2105533) (lf 9297915704756752678942) (lf 2105533) (lf 2105533)) (node (lf 6241869853) (lf 88520082333708) (lf 6241869853) (lf 6241869853)) (node (lf 3522833) (lf 5460866824533992112136) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1206988891270283277) (lf 3539279) (lf 7305649320498383061004) (lf 1206988891270283277)) (node (lf 11879686315) (lf 6641539518842936737816) (lf 9076870031144286797860) (lf 11879686315)) (node (lf 44535388921925) (lf 8043591158634331406380) (lf 44535388921925) (lf 44535388921925)) (node (lf 1007727) (lf 1157560353694859278) (lf 1007727) (lf 1007727))) (node (node (lf 10403094675) (lf 878300893047848976) (lf 891790796242960398) (lf 10403094675)) (node (lf 1499191) (lf 7822347312344609701912) (lf 9224317903835385970762) (lf 1499191)) (node (lf 14027448521) (lf 7896161325630509187124) (lf 14027448521) (lf 14027448521)) (node (lf 138555109834932) (lf 882794047985975322) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 1270046982769180699) (lf 1144021519816441908) (lf 8560181044298291658772) (lf 1270046982769180699)) (node (lf 12685058221) (lf 7527091322972686172188) (lf 12685058221) (lf 12685058221)) (node (lf 5973401673) (lf 9371900862525073948744) (lf 5973401673) (lf 5973401673)) (node (lf 16980598973) (lf 1157533969039278148) (lf 16980598973) (lf 16980598973))) (node (node (lf 8191210140627843104910) (lf 7600761199080276983824) (lf 1108016358136594454) (lf 8191210140627843104910)) (node (lf 178126521434181) (lf 6715425577628246376478) (lf 178126521434181) (lf 178126521434181)) (node (lf 1826911) (lf 1157532865501102088) (lf 1826911) (lf 1826911)) (node (lf 3375389) (lf 738665108095549448) (lf 3375389) (lf 3375389)))))))
set_option maxRecDepth 524288 in
private def p33856 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4fee3db87b50ca6193437c86ff0db6152a9fcc65707d60fa405380a500be03ea9fbc30b11654fd632b83eb07d2014407e53f38f721edc1258676a7e30ff49f7d3d704314fae40088dd0fdd4f9e3e188b6a7cb163c9f153d58f721edc33b80530ce934ee7018dff085e3832436c72f087e233445c886c9a73003c0064d3390d6232c45a48218f8e208268fc7b90f6e19d2626c09900192e26032800c95b70784519c06f001922fe16784fb01d122ce3d987b71a761ee43da86530c9a191434993d5116616042c3858b0b1e34cc6978d1f15b6100c2a5812f0df21b5c2b948b3a7ca041c45f87b30f6e34ec3dc8d390f6a34f43d4865707d60fa49f38b89040e17ac1ba93e30ef20f1418d831d11b6238c6268adb0f7e1f1445988050d92071c27b84fb00ea347c519805301f94f9e9f281070f721ed43498695117e1ecc3db8d3b1a721ea49f3872f118e232446787bf0f821f1446d88b50fea4fac56d820902ca00c49ee8a3327db0b3c27d86c8a7d71ed43d98d3d0f5204a40938d2f19b2178c9f4c36f0ef14f9e18e831715b6049c66c53e58f721ed434986950f6619341f583df27ca2e2404d81e2a7cb22fc3d987b71a761ee469c87b51a7a1ea432983eb07ca17ac1ba877927c6236c1e2831b063a1efc6268adb116605cc364805309ee347a9f1c3750bd61cbc3bc93e1918e4f7e46e88daa7bb195c1f583e9012a03f29ecd3d908014f6e3db87b90ced4f6643487bd04394f5e40a8867913a219a9eac7b3130e34da45fc7b3130e22fc69bc6db0cbd3466201845c91a7232c46f47f78f8e1fda45fc7b30f72261c3da86950d2611f49ea865f0f661edc69d87b91a72198c68f8665189a195c330865308c6014c56d858f063a014451984fb059e082c01887b51a7a1ea432683eb07be22fc376854b19b2041c1b781650fde1fc43df87c1108a236c3ec885705ea1de43b980e9079a17ac2ee8075066e2e2469b8d19032e078245fc7b30f6e34ec2c7831d0f7234e427d820b0cca313433187b51a7a1ea41f283df0dfe34bc10f85e305fa041c0b287ef0fe21fd43df87c10f8a223445188cf0a7214dc31e872b07fa154c386886111a622fa9eac7b90f6a1a4c34a87b31a721edc69d86631a3e199462686610f52194c326864507d20f941ef83f7092e100c37b86ff1a5e1b5c36c821f0b96096417e8d3700a2111c0838a330ade082c27d93831a654f4e17e86f8a7a3012c00653cf82f61d2478953cda6b2231a9e5c64d07d60f7c0f180ff03c14f262f58375278f070c9e2c8050f8a238c3bc53c3820600329e0c33f26714efe03381b0a77b195c329801b001e118a9ddc1032773019c00653b78f721ed434953b58be606540f04b57a76a0da41b28b56a76b2d2c1b98b9aa7671ebc2c086010c794ec61f88426a73b14149ce53afa70e071a0c9c3d70c8a07fa0c7c193031e00329c0c63d270214e29d6c63d26b64ddc44f53ab8702083c08f819103bd4ea63df884505ed239e47388e911b14e9e107837b073e0fb29d2c6d90cbd4e76201845e835b018400641ab835a001c0d5539387de13fc30b939d2726196c236859908254e8e322864707d94e8636e830aa73f100c2fa84aaa73b17b42f78412a73721541e6539389fe4e4c32d539987de10429bcd37907994e5e10f8258a72b1b5c3905393888613829c8c3f100194e3e32e800ca71b018404e538b8f8e22aa9c4c7c111914e1e31e880111ba22829c1c5d92705209e46e8826a70718049c142f1871a0bc29c2c20f0bf6026c0f053838afa144c31e8535270322849bfc8dd1119229e3e288a70c794df632084e090ef22a443b537b861a1c241e6935b26f3214c9bbc8e911cd4dd623685cc8fd323543f45371a4fa16a493c42f186c60c3417283cd26e20bc29b9c8dd10894dc642288dd10a94dbe2cf873aa6db0d04541536b830a4a0e44287f991861fe2714c3412505389e7148e2707d94da616c837f043e0a529b3c21102e2194c1f648479196211a9b2c6dd0cbd4d8e1bf82d907d905b6108816c83f308340fc4f399e763ce41f653618f361ada9afc39f06a94d762ce8171842205c23c8c3f308f515563d5860b0f2115462aa85510c792136474884c8913119c244442187e210829adc7ab0f214d6646e880098ab0f3445b88b910b1235e46188d6912723a4449487b91d221ea629c64507d60f5c0cd81fc8e8f195c1f583e9012a03e239fc7b50f661cfc3a3874d0ea23752627c7b90f6e3154627866318a51cfe3da87b30e7e359c3a28d728e7f1d2c39f8d64a6af00540065355803a00329a9c7b90f661ad240bc2630d291ef63de8816a6a311f4200534f8f721ed499d534d8a2e4d2e2009349a64222029a3c01f00194cf63dc87b526794d1609b812300191f8646987e0a68706d40c1534185d24cfe99b8516911322744444887915e221a99ec2830d294cee24b8692a67314641759337911222744205335836a0452999c21d10724cc6469880ea65f047c006532d8f6e1ed41f283df0df20bf4995c7b70f6a14f437b5329915e20fa993c6810d063d32992c7071b5921c644e8870a647006c98b532191a6218298fc7b70f6615ac38f531d80be03ac069531b836a020a98cc00f262f017c00648239186208a98ac5710e3d4c4e3dc87b3055a1ada988c4f7059a199c363530f8cae194c986c41f08b9) (ReplayFast.packedGroup 6 0x194c0b781070f6a1ecc3dc864507ae017c1008c47270e2f34045c08b01121a629c3c20500c2018c03a87b50f661ee46ed87b71bb21ea41ef85eb06ea1f0c40087bf10aa4ecc64f938718d60c6c16283cd072a0e44459935f1ad94e1e3d987b900a601346c58a51058e4e1a9d9c08d276d4e1e3dc87b309f2081c3eb865307ca03a4018803d02e22c627c4c20702f2181c7bfd3870389064e3dc87b30cae19341f583e907be12ac238806b00de11bc6e780f903c2064c6d58a51179a311c05881791ca135163d488db0ef134ee18e872b02ca233c62dc8a90fe93126035800c95b7138426f87b90f660ad435b4a4f81fe4ee2522c7b90f6a22de23e8692908b4fcc14a47c386ea071a0cfc1010a4d049609287b90f6e1ed43d987a90cae194c326864507d60fa49db819f07de007c2a48497094e10446dd8dbd0dee03f423086d70db21b6c52786610ade172c10584fb059e1b246da8db9116e17743e188a52765067e3db87b30cae194c22f940b05e2067c6c642f1a82234ec7bf84351f11067ea0586530cae117c9db8125020e1ee43d987a907d20f941ef83d71b16067c12c8215003a0beca14822d19d61b6499e93dd062e0dbc17b8357148a21146a2820b059e1efc178885511660f34117838f1969067e3d986530cae117c6bf853d28164edc23e87a90c56316c7ce8f891f8a0c6c1fd88610f76220428a85810aae4f8c7e88ba70dae504a092c7b70f6a1ecc32b86530c8a14b40cf812515b6117c37f86f72816272436b86db034a15bc3158f9d1f1238347e88fc50862155c6c14adb833e4edc29686570ca6500422e80110f6e1ed437f942f0dee272436b8adb1892015c3a380eb26d24e5e1558ca1a81208da624c01107ca0f5c08d830b001a08dc046826526d12b6e00886570c9a016c02c811b0e8e03ac006806b095527263dc87b50d2918ae3dc87b30c56198ca10462b8f721ecca0f8d8a834b0fa41f2939682bf19949fe4125833e04940d287b30f6e1ee46ec93b70bc6195c32293f7006200440af849f0c5613b427d8dad14a603ac270415f8f661edc58d858913921ee46ec852d0cae193432283eb07ae12ac56d80ff020232840af81fd1b9213b462481491b5a3b7c23685131ba52b6e32683eb07be2b6c09d415f820e1edc3d987a90c8a0fac1eb80ff194207f46e48c49029218340af940d8c7a1fc446588a2a7ef1ecc3db8b1b0f72376432b865307d60fa422f8d8d09ee18ac07e8a53007a502c69d462b8f6e1ecc4e493b700ea127c00b862b01162016a06800c8c571ecc3db8b1b0b1206942f1852d020e1ea43268645179e04ec1ba80ff020232849d785cd1b9218046e945358f861f6a092c7b70f664edc0cf8125179e0dd40d289c90bc614b408387a90cae19343bc88e30f8a20140e381c300ea12ac29a811b025600340ba87b70f660fac238806b1ba6064c0bc8c488a6b1edc3da86fe824b1edc3d989c90cae19341f583df02320494006808b095601bc0f041a58f6e1ecc1038209179e507458d419fa76e14b43db87b30cae0fac1f483ef003e129c20893f7033e08241058b1b14a6013c07e419f8f6e1ecc9fb801f07de14b420893b7094e125c2f181070cae194c32283eb07ca0f7c29a862b0afa16246e48b1b194250dc0ba85770ae205c436f804f0a520034529819f276a06940338c49179e35c4270839106ea070c6d687ff01621f2440481f0a86f1ecc9fb87b70a6a15f46e483ef0a5a4edc24b864d0c8a50dc2e6851f0cbd50de65086530c8a15dc2b886df0a5122c6458943591d22022650c6530c8a04042b845358f6e1ecc9fb87b91bb24edc24b801f07ee0fbc2f187a90cae191465094350a6a50dc31e4535a76e0fbc1fb801f092e4fdc65085350f6e1ecc32b864501fe50e46e9819f189218446d693b909c1067e07f819f001950e63db87b30cae191430186071b5a312427080c9001914d62f181070f6e1ecc3d4864d0c8a50e46e985cd0ba2144439e85350eee234e469888ea8731edc3d9864507d60f5c30381fd189150de27684fb1b5a294c26f84e1018a1adaa1ac5e3020e1edc3d987a90ca6193432288a10f7e223446d85350eee144439e85cb1ba6144c2b88dc899431edc3d983df06ea0da41b98bcf1ae232840c79384a7ef007c1f7852d08220fdc2f181070f6e1ed43d486570ca619141f283d70b0e14e4446888f0f7e1f043f788c711be1de41df83c306ea1cbc39586610e02118401881650dee1b6c2b794350e0e4fdaa1ac7b3178650745895433a802117aa18c16527d6071a46ac83b11832354460542f8f6e1ed432e86f6a85b0924115542b8f6e1ed43d986d70e3e1c8437c854d05fe0bb428a933705cd50a63db87b505f61be2a13c0610325509628a841b07fd504669d843b28214f062d393c0a84703f452854218cd231aaa0fc66518b550763db87b50252049c37f541b96361c1c58954198f6a1ecc3db8ddd0f72376c32b865308c6363c331803d1c19505e3838dc6a82b1edc3da87b31bba1c1c6e554138f6e1ed437c81350ded50462188f9ca81f1ee43db867d0f66376458c8c6b1b1619a401f8e0ca81b1edc3da8121023e1bfaa05c7b90f6e195c329845f0ce950261f283d70615501e1f283df0a920bf2a02c457081d500e20093d7a7ae086aa00c7b90f6e095433b53ff8f8e1f7a9fec03b1c19)) (q (ReplayFast.packedGroup 6 0x34ee09187b30f72271c0064c6b8f661ee41eb86450f8a0fac0fe8c47138e194c0a481471b8e22cc28d857310ab1c6c32f41238f661ee41eb86450f8a0fac0fe8c4702ee35b40f487b51bb60dd42f587b71bb21ea432983df06b21cf42e18105020e04dc6dd8123023a344458c83170b1e05243ba8dc711b615cc0f3c7bf0e02231c39541378f6a1ecc3dc8ddb06ea17ac103808b0f6e37643d4865707d60fa42c3877511b61efc3f788a10c7a4edc2368dab09de13ac5288d8b01fa4fd4027803118d62c6418d816481c31ecc3dc83d70c8a1f141f581fd188e07a40f382070f6e37643d4865307ca4e1c09b8dbb0b0e03840b78deb163200c40a3810b1a7650f445940e18f661edc3dc8dd90b0e1ed46ed83750bd6081c04587a90cae0fac1f483e507be0f5c083801101fa4d9c9e68a5116321efc18e87ef10aa22840b283cd01c218f209bc7b30f720f5c32283eb03fa311c3db87b50ca619349e9812d026e2c640a48dc70a36173c2b986dd0df14f4e3d987b907ae19141f581fd188e1edc3da86530c9a0f941ef816f163205246e3851b0b9e15cc36e93d2a70f1f143dc87b30ca619341f583e5003a004c010816f163205246e38deb1b764c7e28d854a9bd71ecc3db87b91bb20fac1f2865302de2c6418e865707d2022c07e8a510f6a376c1ba82070f524f3498f87bf1c3e37ac42a80dd07991f163dc87b30f6a376c1ba87c50f7e236c9c3540380e200329fec06900194f363d987b911b61ed46ed8375270f17ac3d48778a63f1ee43d9865307d60f94083810b02e62c623e2c7b30f72081c04587b71bb21ea432b865307d60fa43f788c70f8a2c642c7831d02c60584018810b01fa36ec528803d1b163b3c23188058cc21cba3e2c7b30f721f1468888c70f6e37643da865307d60f941eb816f025e36ec2c38805062222cc407c30b0dae1bda402c3eb07ca194c0b783d70f661edc3dc8dd90f521cac380830b1166505c36d932a832715240c947c58f661edc3dc8dd90fde1f1458c865307d60f940b787b50f661ee43db82ed0116271c1f483e507be0f5c9b380110dfe4edc2a4811d0327064c00647c5862e081c2c7810902c1022e3da87b30f72376c3db8dd900ea4e1c58c82090b1e0c743e28d11100a50a440293cd0f661ee498f8c47270e2c6410489c70c9a0fac1ef808b03be05d4030818f101e00346b688d903220e443e48dcf1012181c0f7408b8f661ee49e689c70115203e3da87b30f72376c3e28d1106de4f344e387a900c2063c0068d6d0322373c2ee87490ee920163da87b30f721edc3e2931f188e4e1c58c83e507ae05240a38dc711660c2c38d86f8811720143da87b901151f163dc87b70f8a19dc407488d852208a2407c7c5101e08d444687b70f6a0f941eb830b0dae1bdc767c403276d3afe45c881c911b1f1440787b30f724f343db8dd9270e2c6418e858f00ea1ed46ed89c70cae194c1f283df08c600c402a8235111a0bf41148091179a17ac1ba8c9f021635166dd86ed0cbd327e1049430911b1ecc3db87b91bb24e1c58c858f04121ea41f283d7020e50f469d480fa79a4e1c02d940e8f8b327c083823905da1ecc3dc931f188e1edc6ec938716320c742c787b51bb61ea41f283d705f64edc23e93fd0f8a051c459830b0e021b5c39588c70f7e504c5e685eb06ea35123e2c7b30f6e1ee46ec831d0b1e08243da8ddb0f5205847648ebf1d9e1fbc3fa94030f7e1f1410d85e3111a233c40785370e561eec28887011072505c17353fd8f661ee498f8c47270e2c643db87b507ca0f5ca0394410dee1b5c18588b3028e505a64fc7b30f724c7c623938716320f941ef82fd27e6092410f8c9f27fa50fc45981472882505c9cac7b70f664e52a0bc7b30f6e1ee46ec86530c8a3ba42b99416a8831edc3da853b0db61bdaa1fc7b50f661ee46ed8373263e311c3db8dd9270e2c6418e858f04121ea41f283d7287d4ff63da87b30f72376c64f8373263e311c3db8dd9270e2c6418e858f0412271c3d486570ca60f941eb84631b160bc421193fd287f08bc6648399057a0f3442b87c111921caca1ec70106154ff63da87b30f72376c1b9931f188e1edc6ec938716320c742c782090f5222cc11b8147072a4ff452882c7007a50de1e6816310ae1fc646587f0a7fb195c1f583e9018a03ea9e6c3e507be50da98fc3e507ae4ff418594210f661ee44e386570ca619141f583e507be0f5c10081fd28764f3400693230032003c17e943d0dbe4c7c22f8d8b28160bc2a1ec7b70f6a194c326854b0dfd4f363d987b9138e50841eb864507d607f4a1d81750e021edc6ec938716320c742c7820900ea1ed46ed87a9283a2f342f58375038a4f34395543b802e50e607f800ca7fb1ecc3db9395116650843d987b9138e0f941ef93fd001a50de00c8017003650be17e93faa8532f342f581090f864fac0b0542790ae0f329fec7b30f6e1ee46ec86530c8a0fac1eb93fd0e0e371c2b9810303f950861f5805f284d4ff63d987b9270e2c643298645283e040c774857327f9507e32283eb07ae07f2a0ec64d07d60f7c0c381dea8230d646b653fd829e371a9fbc7b90f661ada9dcc20902ca03a49d9c7f111961f62425c7c710954e1e1f483e507be0f5c9b3800f0f721ecc4e39387001a0fac1f2865302de1ed43db811d02361bfa9c3c3eb07ca) (ReplayFast.packedGroup 6 0x146c22384450506096228dc6570c9a12ac9db441182620fc43dc87b50cae194c1f483df07ae01cc14a934f0d2611bc9a982b927e6108c119824908c5064e3d9819316c9101e3a48fd883271ed43d98ccb198e4f3c6574131a76e19341f5806f00da195c1f4806701f205d400083f10f6e1ed4329864509565104098939f03261be436b83fb8ae610920c9c6ed02bf0fc432f41318c9a195c255944107be0fac09281e307e21edc3da87b30ca619141f283d70dfe272420886f726d2111c22286d902e6172c1ab813102be37746de8a5318de2c6c2f583750b12042c01d831903cd057e1f583e50ca605cc04587b50f661ea41fd858f063a057c52a8193144d0fee04587b50f661ea45868a9b163a161c18d81938cca4f8a0afc08b0f6a1ecc0af8c6718c231c462c874902163ada098c08b0f6e1ecc5e78b471416057c53b41258f6e1ed432b864d07d20f7c9db84ab0a921bfc4e482fb05290386223805681174edc04587b30f7203845e693cb07be19341f581e30f6a271c3db8123024a064c37f41258f661ee40708bcd07be022c32683eb03c6048c0f093cb138e0fa417d800d00da0a544e441238f6e1ed409881330dfd03869db86570116038432684ab0f661edc3dc8dd907d20f5c1ef83e50f8a048c9b38b19063a163c1f580fd14a21ed46ed83750bd6081c3d486530c8a51043bc88db0f7e2284463872b0e0215cc6e3855b0aba38ec70580df0c79048e07087c50f6a1ecc3dc8ddb06ea17ac04589c70f6e37643d486570ca619343228031024a36ec0918b190b1e0c749db939f095614ec3bc88db0f7e231c39587010ae6371c2ad855f084a3e621adc30b0469079e103851a8247079c3da87b30f72376c1ba85eb040e1ea432983eb0245079e07087b90f66194c326864507d60f941eb817503fa311c0bb81791ada373c2e885cd0ec631ac58c932b02dd049607087b50f661ee46ed83750bd61edc6ec87a90ca6193432283eb07ca0f5c2c3812502ea07f462381791b9e17442e6873d0a221dd446f87c1111e14dc083810b03cd04963d987b70f7237643da8ddb06ea17ac10387a90ca60fac1f285b306b503863da87b30f72376c1ba85eb0f6e376432983eb07ca03840ba83fb006204946dd85b3163205bc07f84068b67161c103831d0216146e0b293eb0385101e3d987b907f6038403789c7026f0044006412587f603843dc87b3024a373c2e2806f02ea1f143da8ddb06ea17ac10387a90ca61934203851b026e152a28dc7b90f66271c9ab44078f721ecc4e3865307d60f941eb80ff18a605bc623840716310fee3dc87b3024a373c3e289c707d20f941ef83d726ce2c641fd8c53188e101e0a381491166371c42a830a87f71ee43d980e102ea146c6dd83e907ae0f7c1f29367024a373c2e2806f138e1edc329864d07f6503c33a800d04b20074010854a87f71ee43d980e102ea146c6dd865707d20fac04580fd14a204946e785c500de271c21485b31bca382c03c8517001a220420387bb1bfe21841fd45b38f721ecc07081750a3636ec3db8dd907d20f5c1ef83e50f8a4d9c58c831d0b1e01bc3da8ddb06ea17ac10389c70f5205740e188010f7e231c40286570ca6118c203800c8a371ecc3db87b91bb20fa41eb83df07ca4d9c58c831d0b1e195c1f5808b01fa29443da8ddb06ea17ac10387a90ca6042c9e681c30f7e200c3f788c70f820594397888f007a198429c8d8b07ee118a092c7b90f6604943008dc70ca619143018dab07ae0fac3038c47040213442b885110f6a376c2f580e102ea119431680a9018629440668cc90582146c3e488970b661cf42bb86df0b4a040c03781b3035e0f7c1ab826b05064cb228dc7c50f6a1ecc3dc8ddb06ea17ac10383e907ca0f7c1eb87d50ffe039c0e1803102ba4d9c58c41258b4a0384037817503661ee43d987b51bb6271c32283eb07ae1e4438d851b01fe06a410084d1001a0044092451b81161ee43d9865307d60f940b78e1f0a362c6238dc7b90f66271c32983eb07ca041c0b78b190212042c6a28d1083cf05bc58c40e18f8a1ee43da87b30c8a0fac1f283d703fa311c0708dcf02f2079c58c814711661c6c78993a10ec91c6e3da87b30f72376c1ef83d70e7a1d24a08451b8f661edc3dc8dd9063a163c3da8ddb06ea17ac103808b0f52195c1f583e9038620043df87ef1142059431e803101be508a0f3c7b30f720f5c32283eb03fa311c0bc87b51bb60dd42f582070f52194c091c3e503cd03863da87b30f72376c1ba85eb040e1ea432983eb07ca0384091835b9632079e0b78137820e4f1a091c0e10f661ee41eb86450f8a0fac0fe8c470f6a376c3db8dd90ca619340a481471b8e22cc09181371b76146c2e785730e361d9a09bc31d0b1e0dd42f582070f520f941eb810b038620040f3830a82471f143d987b907ae19141f581fd188e051c0a487b71bb2163c07085a50f6a376c1ba85eb040e0ccc6358dbb0216070c4018efb0f824ce4447853681c31ecc3dc83d70c8a1f141f581fd188e271c1ef81e902ee35b40918deb1b7634ec58c810b026e1cf41ad807101c2003269dc7b90f6637ac6dd83d70c8a1f141f581fd188e05dc6b681e90ca60f941ef817102de00440838d3b026e01c439e835a9bd71ecc3dc83eb0ca60f946358b1902de1ecc3dc8c6b163204b469d8471276d))) (q (q (ReplayFast.packedGroup 6 0x1ed409587b71bba022c3d483eb0ca60f941fb81a51b1e0c6c018858b063a15460b78b1c8637022c3da87b30f6e37743318eab07d6194c1f281731c1a157458e41a58f661ed43a38d1317a204ac3db8ddd01160fac32b865307ca0c6c0b98461163a032c00d855127f2069463886650e533aac706855d82ba3b8a2a8d44102561edc3da87b30c9a191420184991b7e1bdc08586d91d4e3adc75185cb0b4e375218dc7b50f661edc6ee855106360c746388053163915462238031288204ac3da87b30f6e377404587a90ca619143948b1d0b1e15443328c7100a2295416784fb0f7e1cac380856f1b9615746cb84031b7e042c75387751d39157610385e900f203a43ef87db10be22e445587f30c7a15740b147bf811613ec16787b50f661edc6ee858f040e232446788cb11521f643fa80e902ca01e40858d97080636fa2a8c7b50f661edc6ee8729163a163c22380312882081c095808b0f52194c3228eab1f8a1cbc08588c9119e36fc46588a90806228c3fa8d9702c613cc2f485510f7715c46e54729888e00c4a2082070f6a1ecc3db8ddd01161ea4027805314aa31c416784fb0cca3f147ce87751fa21ca436b88c90dee232c20187d91b2e01e407447758f6a1ecc32986450e02155c2b78dca8e8f1ed43d98bd102561edc6ee808b0f520fac32983e505da0c5c9fd86ff07ee1dd458e817300621d1c2c5c4f70cc6162c43647758f6e1ed4176812b27f61bfc3d98ddd0116042475586630e8f3b3c6c741238616048a383c061278504ae09589c8825b172c2e784712871048e0918d3c82571c1c9db87b50f66272c3db83eb0cae193432283d7025614f42a484ab0e8e1dd436b858118961efc3da87b70f66272c38393b70cae1934095854909561d1c3ba80cb025a004458e93dd0f7629523a3c7b50f660fac326864507be0f5c038806b08e201bc1aa81ff03c235cc3b487c117a104ae38387b70f6a1ecc1f586570c9a19141f483df07ae1bfc37b82fb0db60a54095807100da01a413382650b9a078407c81ff080e332c52a8c4b015e3942095c70701961edc3da86f70db61b5c1ef83e90dfe0bec14a86d9276e1ecc4e583d702362c742c087bb189629543a393dd01820044137800d01fe0d6208dc11b025600323ddc6450db61b5c3da87b313960fac1eb858118961eec3dfc00d01fe07f23ddc01f0022502ca0c4707a76e127c38347758df24d1437b47078f661ed49db809b17a2023400b89cb28761ed43d989cb001a1ed43d987b707d6193432283d7020217340fe8dd5189605e42c08f09100a3bea2c3c20706ea0c422c0c7b50f661edc6ee86530c8a0f941eb85730616372c459870702aa3ba2208c2ab01ad0c462f593c50f85088e030943a8263081c9e440cb81962722091c7b50f6650542088dca819704c406583f10f6e1ed43d987a90ca6193432283eb07d20f941ef8123052a0fec0f18223001a040c2c3816f0f7629dc58d8b1d0bd60dd43bc88db0f7e231c40088b3272a0c442b98b130eea1604395480187ca0fc41eb87c58f920c2a2c3c13101960fc41ef83e902460a541fd8223001a040c3db87b507ca0f5c7648edf101a194c32282ff272a15cc11a9369276e161c9fd47bb82b60f7c1f48123052a0fc4065813107f6088c00681030f8a19341f581e301161edc3da87b30f52194c322815d0f7622cc9ca814f0ae6372c6e48bc3100204243328d0b26d2318a3ddc3df07d20a5411187b70f6a194c32683e507ae0c2c36b86f90dee4da4296854b0f76382ca158dfa8f8b1edc3da83e507ae3a547438ea70f8a2036459830b100b1b5ca15852d0ded1f1617f8301272a3ac21fdc0ff26a9048e09880cb07e2195c32683fb276e03fc0068123003e1f142554801863a4f923e2c3f10ca619143e287910b8a4ec42b987c98dae197a3e2c64507d60f5c268846d040206a21fdc28307f51eee223805a8eeb1edc3d9941a8b0f0fc43db87b50dfe100c2124223844600849fd4411829e3ba21fdc3df07e21edc3da86530c8a0f949db865f0db61b5c17e86ff27f6100c1fd413187be0f5c098835903e31b640af41318c9a0f7c1f581e10f6604c40f8941f0822101e2038bcb173a05f459e44118e7e3c4a203c587184a05e46b341f18c9a19142e781938db6057a098c7b50f66049636c876681971ecc32683eb07be0f5c09881e1082201ac034812506aa1f143e380cb03e2064c063840717962e7459e817d0f75101e1ef83d706aa1f143e387c10eea510428d41f187be0f5c1aa864d07d6078404587b90f660a5c35d81f10f9235443538e43080e3c323e4c64d07be0fac0f083d706aa07c43dc87b3052e1aec04587bb02f636a43538e43080f06d475641f18f721ecc14b86bb01161ed45e88bb517962e74353840681970f7c03483d706aa01ac3e287c701521ed43d980c90196064c0f88bd1167a2f2c5ce874902fa3c4a3e3c7b50f661da23e2c7b50f66193432285d10b9a1b843b341f187be0f5c1aa87b50f6607c43b487c083e3081c3da87b30f5235cc6b38c250bd60dd43bc8607073205e447281f10f8e20323e0c7b30b0e1eee77b8f13067e3bea3bac7b31ace30940bc8f051e12169c78944118822272238dcc550d9116ce04587b70f6635c43328c588b0f05ec0bb8c448823104403886450cae09949fb84e507e20fa41f284230466) (ReplayFast.packedGroup 6 0x12dc73f8e6318ea1e242178d828abf3f4477187890abe2ed2467c64507ae0fac0ff88cf0f1239fc7878ee91f1607942178c26919f1edc3d9808b1b5a198c6bc48c9979611ec1fa873d2626195c326864509be2a6c9cb84af11921744623806d119d2a6e23d8bcb0cae4c4c32284df07ea1cf41ef83d706b201b40819397095e233e467802d1ced233e54d87b70f66195c329808b1b5a19943318c5f119e35e2657c28904d931d673f855f1c9912be62a84af1ce1319e03883f52626195c3228c6b18b34e5c2734bcba6264e5c5a3447b8cfe11ea5dac7b30cae194c6d284b71cee2f2c9a7845c95371e2454d4a2794a6289a54dc02d1cfd289e32b93130c8a137c5da8c5510da12bc7388fbd05561e2454d447b8ca619142b793131f8e3dcc7ea8c59144e01c423d826f05562d1e0168e7a88f70f941eb830b066601c41f993131ee6195c3228c4f09ce11ec2d28c672671289e7e3873d0f6e1ecc32686450b963eec51385a7066637045a38dc4989f0aac11b49b18cce313a4d7c67f0d0a3eea467d3d108c11ca63da87b30e51232646488db119d26b63da87b3135a26bc3a089b0919f1ed43d988ce98e71b743b24c7180563ba2637cf471eaa10bc7a048b38f6e1ecc6379325116531be38187091a4d31ae2e2847a98d3170c3b24c679faa3dcc1808ee697872f0c6d24c5998b23f52631cfad18c63f7262acc6718aa3e8a633c4b5096e3e4a631c5571f9d318632286570152139c7ec8fa31f7631642588bb498b33e8c2ab8fc698ab12c47dd4c538f6e1ecc0458dd30cca319a623c64d0c8a17445e7c1030b952f363dc87b5011637343a18d60903b1ee43d9881c976b1ed43d98da31b4a1d046ce4a278f6a1ecc51388db1abe1d046ae4b9d9f8e15647734a278f6a1ecc5138d5a94a7294c5da8fa694a72e745294a518f721ecc5288cb697971edc3d9808b1b92198c6c14bc39a4a1c146d04bb59f32156c76a4b9d8aae157c76f4b478e0a4ce258dc62b0f721edc4e38743189e35a43348d40938f1ee43db87b5138d294e7e485591dd118ae3db87b3011618ac52986671b192c660178eec95373ef47c987b30ca6191476d85770abe330a529c7b70f6618ac6374a519b4a1a946cf4a279b861d0c6e249c79bae31a43348d8891b71d3c3a48122919f23246d487431b4d23263da87b31a9a35443a08d4e918b31d43518c72917f10bc1fe486d8d561a9c045486184923842059c0b101662fea42ac4a70d2520766588d790d4a35da406c20702160c640b246e98dd2197a099c133070a1f62166c7b1059a199c36441e38caa19241c081e290130b6c07c48058c321e9a400c61f0add1fd60b3813e8fe7143c17180fa8fbf003c00881dc8fbb14142f7865a8d8f1ec436347db8a1a03e23ecc20f03c51f0e1ba877682870054a02413d8286000c09e474786461d1a3e0c17d0e920b9491447bf8b0605240b041c7840e0dc403b81c68f771eb42f187788f531b6c1fa81010a7a14a23bac06508e91d1e2cb816e8e531b743b3458b855609ba2c0c7b90f6e157622286748aa34fbc1ff44f3852a12ac34c44898932019404f431b8216179464f40d99c06036471a41a5917605ce45487dc82570b3c27d80e48247069433087b50f661edc6ee87b90f520c6c0958123163a0c742c7872f1192232c45a817327ea19da0b9c66101161ed43d987a927da2952091c1a527aa048a095c1a502461ed43d9812b27aa2c72095c075024600c40d286610f6a1ecc3db8ddd01161ea4104831d0b1e1cbc46488cb0fb204ac45f8a5482571edc09181a506361ee4028867682470c6c3da87b30f6e37741f583e50256194c0b98b1d063a069433087a90b1e1cbc46488cb116a122422293db0246107c6d7808b09da04ac9fd81a50cc21ed43d987a907ca0f7c17e821f19460b2436441238f661ed41f583e50256194c0b98b1d0f6e048a244c31b0f6a1ecc1f583e50256194c0b98b1d0cae117ca2086530c8a15c43db87b30247048c36b871e82471ed43d983e507ae048a18dc7b7034a1ee433a41a582561ed43d987b71bba022c1f5865307ca0c6c0b98b1d0aa21ed43d987b71bba0fac1f2812b0ca60c6c0b98b1d0b1e0c741ef864d034a078c03a81df00c2272c04587a90cae118c23093bd07ee5104006941d0322312c6ea85810e021b5c39586f70e3e231c201841f11ba365c6d7887309e6176c244431b87be04ac32683eb034a078c0ef806102ea1ed43d987b71bba272c04587a90ca619141f28031001e00340c78103283a06446b98c4b1baa05bc2c08391040a181c58e87010dae0c742c7872b0dee23142a588e907ee20242c581ef1b1e052422387ba834b1ecc3da812b0f6e377404583eb0cae194c1f281a5063605cc2318b1d0aa3363c3318728863706943d987b50e8e344c5e8820702561edc6ee89cb0116195c329803106360c742c785510cc619946c78c7108ba012c02880cb14aa01d416784fb01d21f543ed88e9117220c43f981630aba0034a108c4b0292051c6e58d3d261e08bc6d78ccb01620e64353829c8abb0f941ef8007013a087c17e45518aa21ed43d9812b0e8e344c1f283df04920bf22a8c7b50f661edc6ee831b063a163c3d4872f119a22e440e812b00621d1c689808b07ca0f7c63882cd0486085417e431b8f6a1ecc09583eb0ca60f942a841a58f66)) (q (ReplayFast.packedGroup 6 0x318e2ab855b2365318611e821898bf222440a4c5d856a08ca62cc4db084531561778bca8efb1b643be876a984f14c458c4bcba6660b9a5e1c29704652ed61f793a4973b10a421140218042104a5a3c02104592c669a585149537018407f81c9035d23a62d4851891bb1b14465d3e71145230e38685190f0e16943b6412d8bde04b245cc39726f522be10393ae8623081c18848ab8f5a4f8a454c5df1f110c6e2c4831a914b022c637489d80de31aa406c58910191fd600887f48f7f08243df47c38f5a1f0a44dc7af27d1217e19393628e5f1ebc397472d8f5e1cb20e2c2070389070e10381c2837f081c0df41c1840e07023c6c7ab0f191e3e3d5878e81c7082c071472b8f5e1caa3b9c7ad0ee503a610580e881cb082c07246c38f621b0a360c7b10d811b263d886c882cb08240b24161841205820b1c20902c51de63d687788ee31eb43b847778f5a1dda362c7b10d8920de42f8836905f217c417480790be201a437c8a911352146454886e901722a4405484390a2210a3f3c8510fcd1f4e42887d28ffb22743fe47e5913a1f923e8c89d0fa121f645c887c90eb22e443a4833917220ca415c8b9105522564658894911f232c447486b919621aa44cc8dd113121ce46e8872912f23a444b47fb915e1fea3f1c8af0fc51f3646187cc8c7b22ac31e48a3914a18f2450c8a30c79227e450863c90b7227c31e43cd90b60f3242cc8590799294e1f7932283df08140f740e78416039a0f9c20503e50b3627b82cc8fbf083c3ef4133812e04ca402c7b3100929263db936e9013084c40447db84261f6a244c01b09111dd61f98774944f0dbc3dd412b841604aa4dfc7b127d926b6009942c833f0fd40cf48c98b324e7242ec20f2769215e282939e81fb084c07e40f7842603da07ac21301e903ee10980fa83bf083c0ef440f87de103a07cc21301f1077610781dc83b7083c0ed41e1841e078223bc3f308ed0806106820083fb08340fe46d58f721b52206c3ef0819104e1f784128a4f0fd4293452587ea1492291c3f50a45214e3d8931088170fbc205442587e21092211c3f1084514a61fa85288a570fd4295447387e611ca0b7c21102dd11d61f9847488f30fcc23c47a78f661e9a39dc7b70e7507ee10681fa83ff08340ff47a58f661e923d1c7b30f451e863d987a0907f018c65747f384261fca0a1c3ef02851d1e1088746906317cc9d5481b870a4e123a5c0710f211aa60458f468d4309041e688570aef232c40d456f879a18f49c5885c89d3214c1e644e3879a217c42e44af80be03ac050442787e2136c21343eb89d2190c27141239dda00ac741408b811622cc091408b82460fd404580d98dc2197a045c08b26261ee43da87b307d6195c32283e9272e139c2578e691f463eb47d387892802157c07d8693269e129c62a80d9149112be04584af00e2048c1fa86450cae4c4c3a5455fa802502a257c3e507ae0c2c322865726264e5c27386530aee15bc257855f0cfe3f722b7c6450cae139c7ea8e7b18aa157a25bc8e91061048e3db87b30ca6191409184b701164c4c32b86450d420fcc038883f0ade1a86350931316311a8654d83f300e2191432b93130d42139c354808a8d432a6c2b7c07107e6048c045858b0ade1d8c32f456f87e61a8423c412381164c4c32b86451192048c27383f300e21aa2091c1231f3215bc7d693131f46195c326864509be3e4c2e585a7135a1f22464c8c90add26b63dc87b3135a270c35189be8adf4c4c04586570c8a15bc1f980710e974e5c41f456f82464c4c7d68fa31f4e1e2432986450ade3e643d9864d1f26172c2d38a531b89048e091874b1193022c98987b90f6e1ecc32b86530c8a0f7c1eb82ab0b1608cc1ac82550ae21c7c32e8675281623249a784de91930aac11980690822034c0cc932327e9048e9cb81232626022c03883f30c8a195c41fc4e70d51048e5da93130246193432285cb0ca615bc51346a988ee1a863dc87b70cae194c24b94330ce9048e32686450b96194c2b78fd518c239ea045d3130f6a1ecc0918fa3011620fc37087650b86232223dc33304e209b2045c7b70f66194c322883f096e048c23d86450cae4c4c2738fa30ca63e9c2b78bc30d521a840454b199f4623263408f92907f048c9898fa30cfe3eb223dc123055608cc11c8c4f05fe01a47b4858b04d60ccc13882eb107e22bc409933d04323c92208c0690821048e23d812311671b7c3a2474b805e00b4726474587ea197a2c5c0690b15048e23d87b70f66194c3228123096f1b7498a4123896e4c4c5a3931300d20aac627826f05fe0ccc09184b78cfe2c62091cfd91ee63f1c5ce93390e961d14091447b8f6a1ecc46484b708f61b84634447b896e2324038847b07be0f5c633835904de0aac5da44b7a62623241f988b3272e11ec9d284b71fb122ce98986450cae316225bce83096e22ca464d3130cae194c32284df17964e5c25788c90aee2f0e1f283d70616157a5dac02d1d052a6e5e586572626191426f86530ade4e5c25794090abe2322528c01508c123263408fbc9167194c322856f0f721edc7ee8fd318c6157c6d08a511b3e19941178c5c8abf22cc3db87b3178511ee98986570c8a0f7c1eb873d08f60fd45e588c900e2319c1ac826f0556139c23b84970c8a194c2bb865708ba157a467c05704b1157e3d9855f119e) (q (ReplayFast.packedGroup 6 0x3d52623d3b708fa22949f987b90f6e19dc11c80cb0f6a1a541388c53188e4fc43448f2a98a73e0c3448f40988f4fc478c48a581961ee43da86570c9a1a543498405851212aa1f2d33d0116032c17886570c8a0fa41f2825926262292092c405024a022c4e4c3f10f91101620281248e8b032c3db87b50f660f7c1eb833306ae0d5436e87650e3e1c842d285c70a9a0bfc99c8c471f6516ce06583e907ca0f7c1eb8f6d0d123ce2202c7b70f6a1b5c37b852d272a032c178864d0c8a1d14202822f0b66172c4e4942b0d123db24e4c0cb18a63eca2d9c7b70f6a1b5c37b852d0f660f7c1eb876506ae16cc7e7942b1eed10163db87b50dae1bdc2968f5328563cea092c2f10f6e1ed43d9812518ae101434486d913921d9c3b286f70df20ccc13185a50a5a0bb49a08f3a914b111c15584e5084510164528405024a1a249898f62914b101406588a51fb1315e2028c571f9e319636d874498af049445b8c5385e21ed43d986d913921d9c1318c478d123d4a40ece5b00563b12092c0cb103a10140928fc0916f0fd406c412581963e0c45b886910863db43da87b3188e0ccc09248b78f721ed445b83fc988f1edc3da82e905da2f3636c86f891b70d4c41f481d880a032c5da8fc08e7f374c17344058d0e10122d9cbcd0b651016646866105e2195c329881d01161cfc4e4826527221014231804b07ca0f5c1ad4405880a4eda2d9c5b311b6314a39fc81d05e21ee43da881701961cf4623873e979b1ee43db87b5179a236c3a08d6b1ade199462b4bcd8f6a2f34650866518ca1d0c6284ca18f6e1ed46e887431ac52076065881c8a37032c28d4c8d991a0fc469b8c8d191f109432986450ae53236065808b18e31a1c40ec6851e991aa62b9842482474ec428f874a8197032c091412d847209c410c40cb8e7a4d3c1f982f10f721ed4326864507d20f941ef83d71392309c34986db0dae127c0659353025a022c14a82b900d61e442e783fb27f6087c1ad412d8196309c36b86db0ca6191440e40cb8f6a1ee4349849f184e1b5c096808b099e134406586a90f1231c473f46a99cf600ac773412d8f6a1ee4349846d0e7a0f7c1eb83570e7d048e1f987b90f664e94091812d0d6a135c2678e83005a3eb2096cf630d063f62091c3f30f6a1ee434993a5184e1b6c9a782f101164cf435481230e9619141558e83025a00940088e16824713440914c2787e6197a3e3c47d07f9157e17887b90f6a205c3e342f18abe057c17849af8512018c13541ad834606b2462d3df113d229634089af1f8121b6036835304dd215623685ca903b15cc9d846a987ca0f7ca17455f8dae3282279d33f05cd118603381fc85e34fdc46284610f721edc33a82f10cae4fdc32284df01160fa41ef855f09e6115c9f98295103a21543548f2504e638d242ac855005237941398df290ab00a46fb44f38f6e1ee433b86750116195c329845f04ae13ca2afc7b908c21ed442a855e903b1ee43d9886c88c30bc432b93f70c8a137c04587b90f6a0fa41ef8c271f76229434a82951b8e3e4c7db86570ca6381c23084351039229645287b90f6a215263bd3e711dd309e34093f701161a247ad4a459f6e3e4c2178f82914b2914329865708ba4fdc32282f109be207434188a4948b4fdc462c08b1eb60bc43448fba89e71ee43da86570c9a0fa41ef84f290db21b44628c7690db21b43dc87b3191a1a94647486180ca127c23b42f1984e29149a793f70f721ed434a8693093e08cc1ef808b07d20a54329865708ba09241788861103b1ee43d9881d10da32cc3518cb4984f4d3c04587b90f6e1ed432b865307d20f7c33a86950d2619dc22f849f04ae0a52522c23327ee022c3dc87b507d20f7c34a8693093e0a5452288619f4600a44304a4587e60f7c04587b90f6a1a541f48693093e0a54322865727ee139c035934f0466088452283d704924f7406781fd07f636f470f8c270d063d02613c6831d8a3a447a98559184d387e34186a89c231acc3d34e0d864a1cea07bc00101f203dc16f805a9c1707740f08381027d380e2fb837b03c137fe1d681fe9bf73984731865a9bd71b842e381030a51377606b80d105aa03f26edc24b1b4208d4115831f074e0c2a6eccee31dc20fb26ebc1f50562035a6e9c2ff0469373e12582349b9b009c8604dc98056402a6e3c249046537161bb83549b830c04175470787ea1c1a6dec3f5277536ee1bf82d107d936b621185930ae536ae15993609b53418c0128fe29b4f16740b74da58a02108a6d0c24b0465367e9bc878e9b3b0b8c0694d8d8a2a10a42a684249a77115c69d4d678052359a6c5d1b100564372053c0a70002028a6c4c3a70571360e3b58767075620126bcc00f00b535de22384249ae714ec2094d6d9ada14a26b8c50b0b321172293c53b0a4e35b600184129ad31b842954d67804a437a6afc02f00523ffa6adc6510ae535461538d4f849e08ca0e8c1a9041e074432d47d387fa02043e988689a8b11042114d41888a108a69dc0152731349e40583cc9a4b11142124d1187de197a665c01100b533260758058998f0924112477f995e1dfa661c237046607d465bc321061532be1a58cae8eff1b643b6876b0f361dfc1f64cb18a1203ea657c35107d931d62d1813e98df1d5432f4c6b8bfa0e243ec48c7918e31a69ef877698cf0a9c122c2450465) (ReplayFast.packedGroup 6 0x3c056815d007600d40078dec82bb00d400c801702ba04241f1820d07ba051417e8c0282bb000401a8019001e02b401d820d041e2cac0a28dec815b02b4106820f1f8a2cac5a1815d045e2df40a380331bd90576107820d1656084c0678b5b015e379c0ae8e4a815b37c40ae8ebc806b084c1068fbd142e3f1c607803515322f5c1178bf50002033c0568e1a9f7b00d40a28e229533084c1088239007601746f140358426083410889db150a3f1c7de8acf156208bc02e8a99006a378a7e3ce23041a08440a8814b15093f1608581090f713ef60008213041a3ef27e0c6550c9e4c7a7dec297015e033c70d4fbb802a006c6f180271c453c3e2818f0e82d709440b5805c864f0c9c18f82349f6f0dfc1c1869a80731f94433811300720ffa7d9c019052208b27d6c5ab0a313e9e22784228dcf1b9c33b4fa380aa016c28688088fa7120c3e94f9d863e08aa7ccc00905be0b4c0694f93859e13ec3634f8b87e20fcc356850109bd15e618e858f02c64ecc07345758af219042ba448187e20fcc27f84e088ff11fc24088a09f13189c1004f838b56145a7bfc5990b221092145c28f05160d7a7bbc51526920ffa456c86711593dce03584d108ed3db67678da50da93da621193b10b26118a7b1d3df10313d6e16b8d6f1d9e108a7aacecf0daa143c02c4f538ef61d9a7a6c4d708ed3d1e2ac851498cf1f9c43440f598ce03d279cc013049204946e38c6704560acc79c808a9e8309240098da10456049479dc235074e0c7c0454f3980263c6402a87db03593cae23184249e4b0ec431381fe8f6f331c18f87b69e330c8c11a4dcf9e320a841318dce850309b4137828104f60aa41af4f198496000411482651b413b9e19282349b9f092c135826d1b9e089c154831f1dcd3c4e6b7828304d53c3e16a80c501f13c361d3839f07ad3c261d78e109e0b188c77dc3ab0f453bde756874b1ddb108c9d887dd8c2a1f72774c2830d353b9e1bb835e9dc723143bb4edf84da09ac114822d1daa0ddc1d082d306bd3b6e2fd87d89dab08b419382289d9f142c36a4eb1802609247584ec9856a08da762d2c108624af275bc5f507d93ac6114837f045535ae14083db04da000411682290706092c6b54ead80e211da755c4fd09c9331e0098cc69d4f188c3d24e118c463842751c0690556398e731858a9d3b09bc1bc826a9d2b0a8417082329d230ab41354e839d0617f40d54e8784aa08ca3eec5930fb93a0e03683530ed209b40d581b1070e03fc41f87d89cff0a1c73dc7850d291c3e706870f0cbd39de1438e71869209b272dc2331cb609ba051c289107e028c050837b032e005c0ef4e6980e20f5c731c2331cb709ac1cf83211c3d39461378e1f04d539361d486210401390e1d48625040138d61568e3b1c6a0e8c1004e35855a38ec65a826f075238d271dc6250c4e1af271ac06d03fd387e16c837906bd385e75e8ded1c0f084c1088013049201526fbc213041a37ce15580ce9bcb222c28a4dd186ae069a6ddc6550426193c1088055002a00442a54d6f8a021ac416b86d49ad71a6c6a4c6951a3f141c36a4cb5855a08da659c5910c3a0fb2657c7930e3d32862e18478991f0e8c30d81a103f932362ca873a904f04242c181608e5717ac9ef9359104e1ddc0e2834304ed0c5e18b872a85930b2436241c180f20702230c61f1919035606a80d30c420ea42304c8d87561c743d14c71892e11da636c5a302dd315e008800f0fb1314e9f58160988f0ab44d74c258d962f241d786b497931b2c35c4b9d8bde17d42944b9b814a027c16d80fa9637094c18382348117022c6dd477f81161dfa0e8c08b03a12b6e0458cae8fbb022c3ee4a4581164e4a42fc08b10bd196e04593a687db022c32d435f81160fb21aec35d079e0d7a4e3c6d505ae26c613f826a914b022c1358233046e09fc19083ec8abf157c62148459a062b2c0858b76903b05e45cd47b9a7ae0ffa3dbc24904691ed6309839d0add1ece599814714d91d16593814914c11ca65d68c3102ee352232bc1030b8e06a2326cb2117da05ec5f0464597ca0514550462b81d6015a2d9c35304d916069f388cc8abf35940bb8bc88143018c05044af801e12ba28dd32905cd0fa603580d687cb1d0461243df80e209b21ebc07104dd0bc6032849908ed06b6009824900b5049600988a48197081c1b8807d1efd022e3dc87b50cae193417880cb024a10a41f4855f1f6e06b40458fc10d261a54144826309560f9431587b716361d0c4d8408b835a07c404541ad8196157c3da87b3103a3f040d6851b0ecd06b6065855f103a3f041ef83d706aa06b428dc6e1264e3eec9a985810b6604942148c8e835b157c065881d1f821ed43d987651a22157c06583e91f6e04945228f830a360fc421d8645035916ce2af80cb103a3f0439487450b6520760658c708c8b003c703455f908a191456d855f09b61a2440e46538dba15ca322d3130abf2114092842905e2109432287b90f6a1ecc32986890d021a1434a8f5b1fb2098c2af87290ece147c2b947b788521edc3da89c70cce198c6364adb973a0492452c24904512116344858126a6022c3408f5a8b03032c32b864515b50fa609284291a3d04963dc87b507d20f7c45281250b02022c34a8693094e2112092c125114a032c7db8bb50d0a3f4a452c125019622946238fb70d12))))) (q (q (q (ReplayFast.packedGroup 6 0x1e44538c830e5213ec3478d60836f28e41df83c106e206ec1b681b706ea320c66f8d650d1a35849b98213146a13ec1088ae3277216242c78d550de62f1a9b9c213146a08440198ae29d43223c29c4e1d8ef213d4462471b859e13ec38d4e13841e084c5028b9514720b1c1678b530d1a1e2261fc68b26a5232e27d88cb137d2f1627a8079113e21cc24540df841a083c51c8fd1178a2d040bc89451ac6101c30287ab042628542ef936b0406084437786f1027a306c600858902160c5406f4b4194722f149b58fd104260834101820f042224ac4fc8b291ac6181c20387ab16821bbc378813d17222da42ec8589062a043406fceb50b5a16ac750853726f622449bf8e1d0fee227c06f8164968308341078b29073a181c10989f926d619541f18211103a4d4c2ee877111b223849bb93e70f1a1e3c380869d0e7619844df8b970cde19b47098b40978b3f4451c865507c6084c106820f042205ec0be89ef1246295c6b184070e9e18141c98bc516760da43b988d911c24ddc9f3878d0f1e1c0434e873b0cc226fc59b866f0cda384c58f4bc5841a08441078a570dde1bc409e8b31164a043475a4a3f841a083c51c8fd1126e358c2038b3507224d8c101833526c20d0437786f117722dcc18a810d27364dcc17a4789841a083c5e28177187d00fe106820f1472191c1ea87a3080e19541f1873b26c6084c10886cb0cde19b402e939d0f1200ec01f8a3ea73b08341078b4502ee2f72628c7c90caa0f8c39d8213146a084457186cb0cde19b46288e1380ba00ec3c4ce151c261e247074d638c8e0f549ce4bc794722f1c6b1455f94720834107855e9a2f0a0c1344c0d82ee2dca5e3c20d041e2f1a5bdca39041a083c68b8c0d02f22dea9d0c06508f13c4622e80569e170f541f1830a8edb1dac637876c94733f4451c4ef58ed61da436e8e109473083410781ab14723bd49d082ad041a083c0d58f0b0cfe3c429d5ceb9274f00bc78053a1841a083c0d58a391dea09bc0348e4f273f00ac75c539d8f921e8a9cbc6cb0d6d4e5626b8790a7270b3c36248dd859e13ec46e53858f121c329bdc065093e11e252ac2fd05de2da251cc20d041e06ac3438f10946f28dc3a48741147128de51b874f14a931162ee87490b61095e12b82288a3b0c6428e4c41855a08ca1f2c3e50e921d0c62243e587ca3072463c7f727fe4dea0f6c8c70e5d04ae0f684fb059e15bc1e681b9037a05cc62d812b03ca05820f6c2cf03da07ac0f483cd02e6316c6204395931e083460e820f073a0e54203938b1a2d163662d81730b1a4e129c8c20d062a1bcc6055387841a23943779386a63f191c1ea8711263d4de6106894f041e0e341c98c132716101a7edc319059600ec1e6851d02e64de23c5c20d041e05dc4a7938b080e084c50f84fb06ce19541f182030de21cec9b38c430ed219847ed877711c2238c9f388a70f163e4a9c5c64707aa1c4c98f53878eee310a9c2c03d09f24dee0b29379836a03a228ec03b059614740b248958de62ee22b1c8950ac54dbe109820d142a0b3c60f4b99841a083c610817917312076106820f10394dae106820f0422298c0bc8a82988304ac0da8160978f2f1c0bb8c40a6cf05dc2f58c42a6c708341078211151e05dc5374d27828e0c3c69381f2a6c30834107874f0e86157a9a9c20d041e1d0440ec81d1845047608e816ea69f126400d82f108f23dcc522840ea68b095411a805b0cf60c8c636533f9efe0fb23bec5ef0ef94cf621193b1085215347bb533384e60862795d2c11e554cb6103820b040a27bc0278b2aa65718542b841178412081c1ff8c67022d01fe103820b00fd4c9e1558232a64b0634991c5f303c14c7e9d287a2a62b18840fe4d7981f235e407d531381363b6a988c2db01f9151629f854507d94c3e24b8478855f0abc13752c1884a13fc9d84fe386fe0bf277fc4cf00e23ab477f86b89fbb0e1c16882949fb31b743b64fd59f5a16ac9b54fd388f213f43c84fd18db21dec3b54fcf8c4e1e8a44ec3f3113932ce177847b843a11ec1744b9d89fa1b845ce86e11ad232cc2944fc98a62145a7e3c273266a08743f188129f8331c430b847882cf059c02a4fbd888a19e27ddc003013d2d261999340953b083c1088a9d02162d2277fc68f04d537ee214842f084638ca6f7c33305d137a62ad93389bb3084c10680d0981f195410986590422015402e801508b92d0e109820d148313440684a3d9ce6171472749dba6660ba201ac4310069200e39886f88fff3d142188df482bb070c0f794350ffd02b632a86470cb2193c6fd85311ce500d6109820d041e084400080031f7600d400c8017001e02b44fd89db142e05740858109147628bc37986f51482290c18e858f06ea17ac51e8fc1035228fc0bc81c51dfe37bc77888031f8a4e2411e872e947b084c1068a170422276c10789fb07c60f741f383d5147a052475e8ded1d9a3f1411c823d0cf637620aec035002e0574742451d8fe2509a0aec0ad0426083450b8211028a276a056c035002e02b40078de9004e3a12056c0351f7602b400080030032005c0078211041a2a141078a65000a05740d48aef02f237bc0138eb882bb08441078a650caa193c0ae810f15d6152c28e865e9533379c0138e4a82bb0f8c1ee821105fa2b02056c035001e3eec05680331bf902b600080350032) (ReplayFast.packedGroup 6 0x1a3c5d685e707821fbc9ef80e90eed03760f281eb281a058a06dc20f042628141658b4505822d841638b53042229bc1f1865907ce00c401e80dd01b62e8c33882590daa0a4415a8e1a8167163c18e9436815f083c109803f140a083459a80ab0166083c01f8b951472083459a8391042229bc1098a05126e080c057873d066a358c20387ab0c2628fc5e3831d09d22164a1a853503e6009c07340af841e00fc1088a6f0426281401980af0166083c01f8b95041a2cd41c88213140a080c0738173025606e40718bc68373083c109803f140a02cc1068b35042229bc1f183d50af2051c1858b848257083c109803f140a02cc07387d526ee05cc5ca820d166a0e441088a6f14721c040958bc70af2051c0a481e9170a2efc3c6871d080d04ae057820f007e2e541068b350722080c071c12b03720f341b180e28373083c01f8937147208343d58de118de101a095c211041e00fc537831501c71bc45b940af8166083c01f8213140a02bc09580e301cd04ae108820f14de084c0198a0481c703a4107803f172a157c1b487d727be1dca057c0af0ed208341078a3901d200fc59a81e51dd502be107820d007e2cd41098a05126e191c1ea812b1766038c0578b610d6638443d286dd0ed9038e01f820f02562ecc2af80e30bc62ee41068a390bce1ca43148b9506d21eb40598b35072208445378213140a24dc1018d27170a4e2c5e3831d10b20f3429a880b01ce07cc018803d02922e8c5df841f119104ae107803f0abe038c2f18bb9041a28e42f387290c522e541b487ad01662cd41c8821114de084c5028937040602c46938b8527162f1c18e88590a6a21f407380e5006200f403a8ba310ae232423284150979038e2af80e301d31cf432383d5041a083c51c855f007e2e543a184070f4624dc3e440e3841e00fc5ca83690f5a02cc1068b350722084453789371472080c3bb88e311ca138c187831d062a2e145e38b732716101c30988a70b122252059c20f007e2e541068b35072208445378213140a24dc51c8655040618e431984f509f613bc394878917661a3c345855f16ae02cc3bb88e509c60c64187831d168a2e145e3866f0e1d02ce51c8647041a083c1ea873d0e86101c35687a4807f28e4109820d02564d8c0bb8a1f016606e401f83b706764de45e3858f01d2157c9b387c311be23843f88535037605940b181b50056038a0ddca39025605dc1068213143e4d8c05981b9007e0e3c5fd838d038e304a074ca3902564d8c0bb80b3037200fc9bc8bc70b1e08341078393080e0e3c5fd838d18260ce41098a1f06ce191c101865903761e2427d80e90c9a1a4461880790bd206f445d817310ee229c072848b096602a42328c330d6613920dec213041a287c27d86c90cca06f2074c4fb00ee09dc416817301d2071e01d81bd845e2f720ddc20d129e191c1ea86af0f4a4d943d341b98426083451c812b02ee287c10787b10f5a1e24621868b0d1a30c405380791bbd02ce109820d147204ac0bb8a1f0c8e083c1ea82c705820b3c3268bfb0f121a3405986af036f1e943d386dd0ed502ce109820d147204ac0bb8a1f059e1e2410782c70c9a1a3c61880790d1a157c3b483e51c8e20fc7af833d1ee900fe1068a39025605dc4a7836726c6080c107803f0c62160c2c4858f187630dc5e3931f2722101c27193870dde4d8201fc20d147204ac0bb894f26c6083c059830f063a0c546098bc718164e2c20386f10abe4d9c3b493610f86238c46c9377036e182c61d8715007e1e2c3c441b78426083451c812b02ee287c10188a709f61e343c48701007d02ce109820d147204ac0bb8a1f06ce4d8c32a8203041e196442c84e327360f34415887527ce23949ac8c5b0b1a30b40db8fdb037602cc2b793670bd206e42f2872902ca30dc345803108061e2423186610e3502ce51c812b02ee08345ee8c2d0426287c1b3865907ce18a40de86c50f1219c436a81c70abe1ddc1f286ad0d5e02cc61941c78426083451c812b02ee287c1b39363041e1a34345864d186201dc13c81c71f8a12320dec0a9041a28e40958177129e191c107865907aa1a7425c8c3309ce107c61d860b080e1e943d386dd18de1daa0ddc20302560d9c9cd81b709c6239442c93e70a6a084c1068a3902ee287c323820f07aa06f4072862900ee01e432687290d221a3c2af87890eee4e4c39e83e50d3a1e920dbc213041a28e40958177143e0d9c10784f509f61ca43c4868b0d1e157c32680770e5504ae51c8213041a080c107865907ce08444c78c1d15c628d40db81bb06222f1c3d7858f1fa2358c203839d025635841ca86610daa1a744558d4d1ade32b416080af10b220cc14e48ab840628e41068c1d042628d41088ae306222f1c3d7858f037606dc107898f1fa2358c203839d0256358430984ef016206f41638c830d1a157c2f588a711c61de20dec8590ade14d40de80e4879317ac3bc43958f5e22ac3978d6511a21a3427182c719050c4651c8395037606dc1098a3504222b8c1068c1d131e080c1078fd11ac6101c3d583111ac20b3c09584e30c6216244728d550ef21bbc6b24311841a083c51c898f1fa2358c6288406837706dc1098a3504222b8c1068c1d131e28e4101820f07920c3c18e831516f62f1c66f938b080e184c37886f30abe35542f5858902161de418888e300ee)) (q (ReplayFast.packedGroup 6 0x11f423c453584162f1228ec7ab0f6913be3d588b8897b1ec446544b984161472259c39f0615032e2f480ca83a301840e8448d80ca4d3a07ac40301e9101e6fd8e3e8807381c79c40a380c6028a161ce5b046d036e27e80da81670b3c059403b858600ea1f2c3211f390f1624b8fc0838317a40e043c1862a209a1dcc2a904650ed67348236848b0a841224395801e18aa098c7ad026104762ce811c8723007c2a49398871f01ac520433b864605ba19ccea31d910cd60348df6863b01a46f9431b8dba32ba18cc2ad0d790c462f587c285970ea498a42af870a4c4a0f5c069055d07a60358b42838f188c7c541bd87623f3a0ddc3b11f1106e67038f40836f01b42d94173866231b2099c5f7026504ae23e847681d3003402b80ff065a05ba072c50301f1037e038847881b713fc20740b389f603940d29392815f175431f85d2807f0064446403b8d4e1b1a019c647041a083c1ea8a39007e00cc0bd817d0166101c057803b0c5218b43018b2f01b62cec1b4877711c24f9c0db820f042608344f7869d0d5a4e4c59b40db841a083c51c80b3080e00fc019817d02f6248c6378d62815f0834107817b02fa248c39e8d62807708341078a390166101c01d803f006605ec108817d14ae163c10989ef0f5e191c10183d501be0ed41c78b23025602bc59d877711c6229c27d84ef166e2cbc3578ef50f4902be01d87af147200fc019817b02fa0834108820f14ae163c06f83b5071a2c9c1c78b23025605cc41783390772084c4f78203015e228c9f380e9165a06e4326868d01b62cda0dcc07b04ed03a6106820f0d1603a459b412b841a083c49185dd0bb22cec3748b3081d3083c109820d13de036e06d822f163d037e106820f147202cc203803b007e00cc0bd821102fa295c2c7821313de248c3d7864707aa037c45e80e90c9a0d9416381730c6617742ed8b3b165a1a2c59b812b0d8905ce472820d0406083c31e8777015e2cea074c20f042608344f7820301d218f427a84fb165a1a3c59b40e9841a083c0b940df807628e401f803302f60834108820f02fa295c18e821313de1ebc10180e90c9a037c0b9c5dd0bb62cec3488b2c81bf28e4107820d007e00cc0be820300761ebc0bd821313de084452b831d01d2193405984070b1e248c32383d501be2cec3468b3711ba04ae34e8c6f0f4903a61b282c709c5037e01d8a39007e00cc0bd820d0422083c0be8a57063a163c10989ef0f5e080c1b4877709c6238c16782c7114e2cdc32684f50d1e2cb2059c03b147200fc019817b041a0844107817d14ae0c742c7821313de1ebc101874f0c0a0e4c0598b3b0bba0da43bb88e311ca229c27184f509f60b1c5968b370d1e1932059c033072600fc302874f007628e40bd820d0422083c0be8a57063a084c4f787af0caa080c32c80b30bb617645968b310d161a4459b864d059e0d9438d84e30cc2198c4788b2b0f1e1e3420186a30e061174597841f166502ce51c803f006605ec0be80af072618143a7803b041a08441078a570b1e1ebc1f1820307aa216c9bb878d0e021c141858b26815f083c109820d13de13d427d8b2d0d162cda019c03f041a083c51c8fd1016605e44a28d63080e18141098a150bbe00ec9b5858f0f5e080c0198bc50b5a16a469b8fcc806700fc51c80b302f208341078fd1128a358c2038605042628542ef803b26d60c742c787af183200cc057868f0c9a0dc403b8c9f0212300418d865f0dda306a057c20d042628541018c1f26de13ec05740dda6fe1fba019c20d042600cc50a40b3947200fc9b58213041e27e4019820d041e28e47e8892b1ac6101c01f8b290c0e084c4fc803b26d60c742c787af040602cc0748b9701ba0f041638b4b0d1e1a345c68e1d10390376107820326d6084c4fc820d1652181c0748b97073a037427a80df187e2e32074c2cf09f60372059c20d041e2ca451c8fd11256358c203839d007e084c4fc936b00761ebc10185dd0bb61764074881d171a2e445cb86910dea0b3c5a58b6906d6051405940e9841e17742ed881d0d162e3206ec0dd0c7a4ffc07340df8426083c4fc82030c6613d45c6868f0d162d5c40e84e311ca1dda06dc665137d02be463863c807700ec01f8a39015e05e4106817b184225142ef820f0cb20f9c7e88d6301be101c40e860526a60dd43bc88d926ee036c1dc936f0f1e19bc34e86d481b702bc51c803f02f605e41068c2101be20741ba85df0ef223849f388d926ee083c7e889451ac6101c9a986050076084c50a865507c603a41db878d0e021cec330866f01b61b2460f40e9815e28e401f817b02f2083461080df103a0dd42ef877911ca083c7e889451ac6101c3d5803b0406138c074839716f503a63d5820d0406138c1cd822f17e500ee01f8a39015e05e4106817b184225141088a83042628542ef820f17aa00ec7e88d6301be101c40e935306ea1de470a88df0fe2203460d86f31802042475a87a91b75036e27d84f9183e19b460b40af807e28e45a0820d041e2e640be8b38807f28e432a83e30426083c01f8937172a281405782cb059e2d143c480db178e19bc071c7c90e75036e01f80af1472083c5ca8213140a0b3c3c480db05962d141608b61078a083459a821114de163c0718163028e08bc5c240e3807e02bc709855f041e084c50282c716a628e45ca82cf0f12) (ReplayFast.packedGroup 6 0x45c407f9228a68b2d149d850218e621c7a752c0ff1d493cee0158e729b8f371c01390209b8f113c9a24b2b9d62371c1248125046a08ac16883a7165536866d0824b04563cec11453c9804a40029e3c765074a1e9a9e2c0071e5e175493d5225800e17542678659244a3cba9dec02b1fe54eee26d82b50d714ee637e86f706563232871d1b70056438a7e6c1751f994ede0159132a76b45ac0159122a76700ac87347c788521f1a9d7c02b21e5486e0159134a2bf457c07f921aa74717f434c4ea788fa037a359c3af0d663a9a8fcd1ab020647e29cec67f237d059e787816693ef27dc0558b24850b001c16182a90542000c142539ba3f204048a153498a324d241fe53938a622d4a9c8c027205d4e2e01591148953128c2545387804e413a5d9c48317654de634192fca6e71a04893536f8cfe44aa9b5c0271fd14d9e92080ff231d3bfe1568efea6c708f46b05361964e136619382fc8993136426483eca6bb00ac8935213896a4bc28d4d0f30de64a8a8acd21301fe45626f9cdf305d5408e8d48cae81d303a402c488d8b9211e22dbc2a111190a162db8285089a05a4811835ea6a71a0c86c534f86be059e001825102cd14d62f48534911b0aa44465341800e1bca99bc02b22014c7e01591028b6f232c2de85b7092531be0138fea81ab109c26d82b51d9231749898c6f01a94c4e21384db056a3b2462e80d500a2108a8add15b01fe485a5a1c02b21e1232e3c88b4308f1159e2b388caa25b00ac89646f383d21bca91dc007099e175432c92259c0e3da28e8c4d103d23bda5a9c88b10d22d4a8d4c53116ad232601588c8a34345ec07f9232a30f001c43388890abf10042af8516a2d7001c21382b51d92136c16580d6a29b00ac889512d9eb21bcc87b50b18c4e07f2811c25100b53f0633482189ee700ac7e046f39ee613443794fe79c7607f27f2d13901fe46827edd22501fe45aa7ead1b7020646727e7d1c9020244da7e6c10702093f1689b80ff233d3f0685580ff21a53e768f88103234d0446103820902213e2e89f810123e13e267c4810101fe48ea7c4d187020645327bad13f01fe469a7afc8890ed93ad60ba81031d693d06447853697672ecc99a4f39805e469a776c02f238d3ad68a080ff23513a8e31281fc9cd310a402d4e638fc220e272dc1db1c8f0dec71fc38504d9387602a87db00b5384e01791ae90df21bc471412b89ae04aa708c7f711c9374e6e982ea9bf7208445e4df7805a42c2395c02f233d18ce29887290e5621a43198fc89be706143fe88409bc300bc8d44ddf85fe3b226ddc02b23bd36362e487909acb00bc8e14d63805647426b0c2ef043530c60148c309a9b00bc8e04d27805e473a66fc2ef08f51ca63de872899ab001c61f4cb1a53248c419e92be995f0bbc3b64c9f908220546594c83846e0c841194c6f85be30da636c3411fa9319e1248c5c98a30c1c11b4c438c3607f261fc3350556398c627447b8f7a210c23d4c3b885e408a61bc233186708dc1908258986300bc8014c2d80ae0154214823927e130860138fee983f054499c447b800e11ea60ec6832495304e01791c8981b49ec341924e981700bc5ffd1bb0d0646ba5fdd1b3004e40725f9c02723c92f1e01791b4978b00bc0149006977f18fc32584de9767319c2004bad85aa0d7a5d1c02720992e761569116973300bc84d4b95805e42e25c6c7050dfd05b60b6816f0b4201625c2c5910a952dee31f86490ae12d861af93a30caa15c2254c4a907d92d5e433888916a736341ff4b4b839204ea249c06509260fb42608476968b1e4423b86150bde173a5a1c4cd09252d0604e8cb10149209e01488268c9b1934892868721e12cee107821301392cae193835e830706cc0c149bf87020dfc4df83db07020dfc07d809c964f0dfc1bb83de8a3b081428e4abda66e1452418c8310149290619e884302ae0baa402c8050ecd28fe1848a39856608da1adc3d307c2093c1ad4a35875e1c824dfc0a50a120272303c39f06bd124e2498606928b08dc65b823291bb095411a48d18d621a62454c39f115105f6468817d164a05ec605417d82fa3032468cb6919be05e460048cb889a1092464c0271fcd22e645c91210d0643c2463c02f0f5d22e6340868921ed22ae88f8681225922a61d0823691471ae435a82b30f452236446835e912b1e4c3b2488d860e094411a487789d622a243ac02f216d216666a8bff02922af2416c82d1812051c563482d82aa053c53f4827805e3f921d6c3ad0401131e26386cd0d71207616a80fa901b009c6f347dd85fe08c23ebc06305091f5610d851b8a36204a3e1c1a70ba11ed61568e9c85270a4c146835e8f631e1c390473f8f7a210c39f47afa17a1a2485a478b855a0b0a3c4c02f217d1dce880868921d51db640a88410e7f086c11c873e8e57220444593310e53210c659471d84aa016a38dc565084918ce2d286328e0b17b42fa84788e07133c9d846f5a14e1a2484f46f39dda1e42376c5c319422e743c846c5889e1092331c02f21791936342868921f518e6108820f027a3922319d35108f118c61388c54850b0a14738462b8ab218a61a085ab2671181e24e83ec8c07173c01945df868216ac9a045d5899e174e21193b108ee1f743c845b3899e21822c7c02f2165163609c935d028115e623b879108fa16949a6455f8b4a))) (q (q (ReplayFast.packedGroup 6 0x174c26084cd1cfe3dce0138ff89cff0aa4150927f066642ca73dd42b005639ec66a8f0b0cfe44c273dccd500564d2489a4b8da8563c2c5c68cd50cfe3dca5ffc289093e1a5a5c6d34919aa4fba593c3010ab618a2142c833050a1bac8119349237e50ac785867f23750a16419934928562ffc0ba8f0b000e0a1433f86811dd647dc1619345055213042668e7b164e08d4185832507b20c9c33b867b06b2112c1ef83ed0d1a2e3273dd3450982001c16182a9054233540828f5b1cfe403493f835904c639ea93fc3df107e0a1c404934ea167000c17593391082169443380df26f611f424d8f0f07fa0fb4214816900ad39fe01290c4850b50ac5ff934919aa05d478580071dca430490082c305420aa4a0e93450982133414282ff046a2c9c7ad80252016094473f835e850b0d0431482eb0a9a21042128867085200941fe900b08fa113c2268f5b07da1e0c3494167800e174c161828502cd2c9e00382c305520a8412990b306be1cd47bf8b270f0a1bfa5ffd34927ee3c2c33f91aa90671baca158bff106614c4811927f24a60c042ad851511064d244609255270a494433893c0a4ff408c298927f0ab6145444588430056370419f93cb269219c4874527fa0464ed4341927ea76b408c33893e890672ffc9da883298db054463653b582ea50ac9da93d70602156c314802b269243ec8b592b50d024d0495453d7a7ae4a9c9a093f8a7af4d2434292b6a76b05d400580070d124ed4180855b0c5200ac013868326924f4c329934122654f4e82b9303262644929dac68928564ed49a486870d064c2a9dac1752856002c003865327694f2e9a4868325014f0601590d890672ffc9e093cb27b64d2433f8832a7971a1c34193d6a7831bac9e086710056432407f909ea7831baca1593d327824f2a9e9c00b000e4d0432980ff28614f06005865f0db219c49e0802b27a54f062ad830127824fbe01590af01fe435a9e5c67127dd4d2600593a497ff4dac9a486eb20462ffa9b5d349288e505a9a4d417283605d400593492796197c33f86d9239d4d269a4800b26d5506ea0d9349800e133c3c884770b4a11f49a4541b9f8a1a0c8d554178016197c36c942927eb1a1c9e3c685238d4a0e9419342a4771dec9e38fd09eeb14c423b879108fa16947ba512d8ef61bf2375c6eb1e5750ac1fb800327a2376c76f86470caa15cc79546eb8dd648ec37393f5225a19fc91d86eb2682002c01593a521f544b6003912ca7eb1a1c341800b00064f4401393a520b94f5e00593a527e94f268008025216948ee3759341000648ec9e490b4a4771baca1583f70016376c91d936ba74a5082373c00b0cbe0fdc373923a9c2b4e9482b46eb8dd6002c9d28e14a69700ac9b54f75a6963f22375d42b1eea4cf4a0b86eb00064f44a0d900709b64f5aa0bc6eb28563dd43408689267a08548e584db282d3dd6001944d27a2401c7ba91f59db23b7a7bacf7502ea471c34191f522d6515601287aea89b1a24340944d1dbe3c2c772544d8006472c7e293d102ea45ac85a802528991bae1fb800b0006001c76f82830cbe193c32c822d167612ac375869a9bb7000c6ed54538b9a00caa28c24b0451513e1ea83dd06b209b2a26d0070d124002a25c2ef0e7d5126013905aa7c74f8c33f9034a88f133c99e5445a556501c8935443a7a24e1aa20c2831d21385670a800327a2009c82b8e050d0e3b7c8164e158d121a1400193d1004e38529c9c2ef05ce210c9c9543fa4a233548724e159c2a3b7c81a46e780061b2c3734e639cc60b9aa1ed43d255a19fc955543d8d0e1a0c983515fa2be4a8c34292aca2bf1a1c34492fe9f13457c2ea8f889d4b3a94783543ba7a200ac0138ff319aa40ba952d2a90cfe4a92a1cc6810cfe48faa18c007286150de26084cd07da126ca19c5b908f150c62ea942f80563922a15c00b0f9150a68fb94238d12473a76fc003000e0a0c76f460387aa193c1ee83590c0542ce1f682c309360a8415480df06be17c4143869a9fff3ffc01290b2a8431a0c3439200a83f1a2434391f6a83b5074342867f23e950768fb86812401506ea0c91cb0d02471aa0cc6830d1247d2a0bc003216a46bc9e4d3d127915056012900ca827166c2a554118f4e1d92a07c02b23ed503699b91d4a81700ac8e05409a75e4722753c5310a2e3a9c2004e8386a617247418ef4a80f0bbc9938c4f04720bfc28dc51b1ac150160159104a6cf001c37990cb805643aa850c02b214203fc86551a9805646a28afd3670202040c8a75149a2be04040819148a80313449d853ff8db247ea9fdc6d925694d1600393449e17001c3c58f0b19693fde0138ff6a7df00ac9f753f9805643e29fbd1ad01fe451a5a1cb43238d4fd692280ff23314f6e9ed9160a693108c9d884290a9a4d22419d16501fe4882338c4db18ba03549dd867108450a6e477883305354fce3fb88f0a7df42b407f90d4a7db00ac8dd4ea78b4a3a9a9f4d0e7005646f29f2c02b235d4f8e8e5802720614f7601290c08dcf092c373822aa7b703fc90e44758c96190c28285cf08e94f5e01290bca7ab009487853d3a14e03fc8674abd8ab62af46e053d19c0e2caa9e7c02b21ad4f3636b9300a797002c003865323954cf6298933ca6031cc437d4653899e17549d8865f168a191c32a8652a357450c07f91aaa4534c0426d9122a2e3) (ReplayFast.packedGroup 6 0x4b60b3812b22b6001c342867f234204b48b58cb5055a1ed407f8f0d1d362292096d23701fe4602095d103025a04ac8ec4fcf8aae1452095cfdb025a440c8e686890d060cf4003920123ee474c8fe8fcf10ce00b445f812b21893f3e42082eb05fe3b247e751d3805a431415a84d7179147360b3812d23de440e017910297474f445d15103825a059c7ed92c5067a096c00580070f924bec6f4802b0b4a3cac88d93951ea13f6e0968fdb2206473a865c02920693f6e88190cb1fb546e689986812249432e09690cb1f9d440e0178fdaa14321a444580070abd3f6e09681671fb64a82118c17504613a9e0b392c505de11ec445886908d23a9a7edc12d02ce3f6c8f74ea79d4e4bb27edc12d02ce05d4003823180563a7488d412d8d0e04b433f91b9238204b47ed8175000e45ac0168e9d220504b6343867f237204b47ed8175000608c48d793d100524002118d16b214104b67ed800b0d0e19fc8dc87c9025a47348e585570c520bfc0168ec9216904b600581750cfe46e43e48fdb0b56001c8b591ff0aae1464314888105fe4cc401690c1055608c4096826aa37300bc7ed51b7a7be1de28d4c6d7184d42867ea91ba9fb73f6c0b390a10d0e4a127edc16721423f6c34385ab02ce002c8e28de90f924a7a8b8c6d70e621bda850d0a102ea45ae0038cb50f6a0ab483a826ea26319fc93750a182ce42cc0b381750016001c3e491311d3b0aac74e90a0a2b3313c9938f0d196d43fe87f802b23a5452681c802723a5432e00390cb05563a72898c5ab0682438c894c67f23d5438e8718de9860237a2871c02b2231432e0ba90a0a16719fc96150a18b16313c83ac39f06b13ff686f802b23653f960128ffc9fb70d041a192849fab001c76f8283289d3b868dc8ee11dbd3f3e01690c49f9b00b485a4f899f124bb434492a09f131a1c342929a9ea33d4497c868325413d46343867f25393cae2d585a925d93c2e12a93269d6b16ac9764e7f8d0a19fc7c8911306724ba271cd073085e41d20b3c51102cd371e92e867f24bd33566e391d88ee749e433f92768ca750e4342924488d314c444588691f9211a42004167a8561dcc14281670ca64d2471c933d23a200ac66a4e39a6923c2c75a92c90cfe4b1a66ac4cf08ca441433f8e7e8ca7059c32993491c71194e14293491f11059e3b982850016001c79581751ea2059c9a48cd523a2194ca02802b1f3b19fc8814cd58056335488041679ea20a140038ec723aa17548eb81670cfe47620b3cf2b050a1dcc7a891d523a242dc0ba8025000e3b1c16182a11cee0aa41af810502ce400a7a8c77328560a147a88f0b19aa00ac7c5c68122053e2634291d89ea31a0478591d69e571dcc1428f2b1fca3f6c8e890a09e570a1400593a50d0a45c275ac6810d0a4b2a71cd33d050a476471c91d49d4b0a1c1a3826c9c73133c6e3c67f23ad1dce6e382850ee638e49b392869d0708cc78780588ee7371c71c8773050a1a0c9639341263d20c69bd849f052220c47d94e7fa58e13448814e39850a2a743b9cdc70ee605d4003800b0ca60a1471c916b266d1dce1428e391b8e1dcc36593bb21424cf426793368ee70fdc6ed90a1267a133c01587729c73371c14286891c7205d48b590ca9c73456499e84db2195376e26d8427056a4c4c2118593098e118a6e3c28526d6470434191d6981b1a048eb4a9d8d121a0494546e78d121a148e746318d9619e2142cc0d153a50ac14286e71b8e18c4083810504b6501c6ed81b700564dbca224ddb84e231541808eb48c6330343188dc78dce0a147524a9d953a3a0c005828523f219fc9d291fa953b303454e86318dce001c65a82ad05fe18c41354a9d850a46dc1428e7f0dcd1bae3bd86ea8dcf0a1400386e71ea24d24a1e85d522bd1b9e60682850dce0bbc1fb8dc7153a4d24a1e4a9d842a041c00385d50b660f9c32783dd07c6195471c829505fa152c1398a9d18f5371e9a4915e8dcf303408386e7050a50ac0018f2b1bb6371a795c2851e56493c343934924f93cae373828500064f449c88f2b00064f4437382851f9d3cae00193d10dce0a149c886e707ee0a14912800327a21a249c346e78dce3a0e7e68c0c8dcf0a148e48fd5050a1b9c34191f88dcf0a1437386891f393036741942b050a30340058f0b19aa3cac33f802b274a44aa795ccd526b93ad601591289d4b335479590e2981b30347418285000e3a9475a8f891e1246a27c4c285042a19c49d74eb582ea08547418285000e00ac34186891d6a449c37992fc9d6b002c00386530ce24472752c285000e452475286830d123e22606c2851d6a30347c582851d06000c00393d123523f3e34194489f170a14784c6810d124aaa75ac2850d3a3ad492793c50d1249d275ace83050a000c3739443050a3a0c001868928753a0e00582851d06197ca158f0b273619fc9ff4e83850a3f3c1428eb50016001c341939b0d12194c7c54e7f9dba3b7a73dc3b10f4d2e363448681239520ce9a8869a8dd71bf437c870528250a164198285171a50ac3758f0b2046001c083810519aa4ecc298855b0a2a222c4218dc1066609bc154830111024c8444188c104b64cf41ff8f090852109430e8573040219442728e83005650fc9c290e8971b50ac41982851e16001c5c68175020a335473d83010ab618a4015934922663a041618681224a)) (q (ReplayFast.packedGroup 6 0xc042ad8b53157a14547bb87bd0666220c1ef88c104e23f0438545df8602156c31491d107e606e49d2912e8a9f474403881b9022639f41da878b1eb62ffc83385df0a9e0ce4856423180560fcc9d291a918da2f2c0898a41163208c488d4a41867a46a45208c49111614c47c18abd25f531b61f9915904624e9488d4c49804e1a1c8c280112099290619e88431482370442692fa97970fcc94f855b060218a49d292a09747133c2114b9d80d60ad426b8fe701ad1dbe155833518a21dba2a7c53105de153c99a484d98da18a23d8cf2b25d64bb4279c3411bd10d6e227867a846316ac1a090e2837300bc118851103720d6c27985730f62009c2ad83010c520fc442686891c2921362ad83010c524e9481a47b18a2215cc2ad83010c5200ac3a986f31ee513ce1ad855b060218a401581b907e208c4288827b274a15cc7b9435b837208c428884f306b615cc013884c8ae73e9c362844f04aa187433d85950ae50d6e279823103720d6c3d886f30bbd235e95b8685254d2136819868920a91ec67d382550466237426784d11b1113ce11881b907e209ec9d284f30bbd1d3689186852269177e0158ff689e71b1446e854d05fe13ca13dc2ab066a01a416141b98462177c0dc874d004e3e2436c827b208a1a24815427b8ab6095411988dd074e0c2c19387370cf610a413d86fa8e9b06e42ad83010c5200ac2ef8753004e1d34826475387e64e923a6c3f304aa4e9488d8c5d1ea106e62ef8231253e06e434492ea8373177c118929f02260fcc01580272232412c58c81b904aa4c640089271046a424c8c182ff04e631522efc5df005605d42ad83010c521d340138753274a002412f91131fde1a0412a8b9d04651d4e88d8f0b20991d361f993a50e4720c488d45df846200ac01391191e16412a279c62924350ce61f88136846308c436e83390b52009c0af86dd0a22197c3bd800522e213cc29682ff0e4608d412a8e011b424072279d1710fc614b417684f28463272419c84651f121b5c0ba87c9001220c4118852d260245c41c1802b004e399c7f785b71d0d08c62ef823086730ce436e815f06721d4c3d8926b03721d32419c0051b411ec619c85110ef61c8c29691708edf4c9c1558d331ca11c8e39886dd0ef645c43f182ed0ede0bfc39087230f2a16442b8476f85ce2f2c420827110ce20ca2afc88b10d2157a3a9c3f326c90ce619c884d0d3a46a4976802b004e4f4a19cc84d23521b5c0af83388bbf1cc436b83410b563e0c2ef888511160bb446b88430fc60bac3b782ff0f621d4a19cc6d702ea144405785ab1f223e2432f83391c6a39fc0f2894e909b21348d489c925d12cae7d3844f04aa00447414b1987e6312246ac02521f521360ba86830cfe46a4952802b237220c60348e9c900700ac87d46f380d61bca3f1c6d710051f863bd869a88d3512c23447b9804a403a3dac5571bc91d76001800710611d463bd82890d351c3634192e88dd71dec34a46c185de16a4350cf5f1f91153e3f187e510262104659447b866a0ce21dcc42f06e3155c7bb42c58f221d7435a427b8a5a3dda12fc3350556162c993826b069e094c70f423b8d1247920b3ceb11c0e0924092827b0771056e176812d8db21baa095c77b0dfa1bdc176872705ce235438541179106230436c870d0f0e3d4a089d349025a1b040b391ef022646fc0148eeb00062cac8064113825604b436091d927ee0bbc0b391ef0a62056c2a780290836045c1ff87b910d208ec3f387bd1086044c08a821d05d20b9c0b18371071a097c3f6884d0689045e177802908360ffc08b87b910d21f9c3de884308f6044c08a821d05d20b9c1878371058a0e3412f8f610d41056e095812d0d824fdc8ec816723de14c417785151632220444587e126624c84421821d07fe0ba4014842904be056a360c12d0d82059c01792c48d8300bc09681670ea21b04939475182ce04b4095923901fe46142988ea71f12461c65746c180062e8a096c6c1025a1d4434391c08ea31b040968cd5000e45ac3da82ad04de3b1c881412d8d0e1d44360812d278e1b0434291f5236904b63a886c1278e04b41778cdf0a6211ec445886928491d4666f8751196e1b04003812d1eea19fc8e584d71f9932de09686c10cfe001c7ba800b1f4a0ab465b82370466314432f8ee11e1a1c643308e510d6e3c4c75e4fa5a3763b9476f4ee18016197c7708fa5196a0ab47e28cb69f4b000c8dd8ee51b411d4666f812d0a620bbc85087e70f7a210c17487511f922204990840107fe10a4218815a99bf1b040968167238a337c8f28fa51fb5337e0b385a71f923f6c66f888a9fb746cc7698ede9f4b14c41778fda9a670c2415882368e9b009c82246c18d0e00bc3a68167250a50ac65b90b289ef13dc21e8d330d81056e23e8003000e0bbc23d8d61043a044c08a823904e201f40ad81b3014a016c7f0474d805e1a1c096853102ce50ac8ad91311f4a0c042ad874d0a293e9694f8fa51dbd44c69258cb72261456e0b382ef22b6210c23d82e706024a7a8adc53102ce222c8508fc90a2a169c2ad92ea825b1a1c09643b987720d7a65bc00722d632d4156826f04660d3465b4fc58e324e5a096c12b000e04b47e2867f235645ac15687b501fe09bc7429103869a22923a6c88311162304421870d0e9a3702096c02f0d0e04b27edc47b2141) (q (ReplayFast.packedGroup 6 0xc8c157434d86460774157c64902dd059e3d48323040e08141578167079e14ac49186fb001a05cc1a68383101d1bee1038205041627bc1ed806300d21bec07c837f0706143c34c452b82ce0f6c1058205070a0e041bd8389045a0f7c37e86ff0db61b5c36c85a31c1a09b412a806d00c601a405781dd0c9603e45098a0d143e283c13ec2171b41059e15787a9040614ac0b3827d0df61f640ed85fd00da4e3c37e46fb840e082c10289ef265a2cc45968b25009a0fe41158e971e3e0bbc7b2427d840614ac103820500c609f4491800c84fb0c8c157827d0cb620fa13ec27d01e202820b3c32302ce0bf2295c32302e60d3476f82fc869b001c37d86db0dae041418582a9069a09ba157c3230c6e0f2c1e38207040a00c40b781730c920abc026852b265a2c7c59c87eb8cd21cbc29fc8cd1d7e0902295c0931db616fc0ee42af8f5214fc2958007040e082c10289ef00b20abc117826a8a57081c10582050a56018c0068923012623da295c1b9040e08142958509095617ec2fc892327fa202462486948a57081c105820511ee27bc00685fb0a5514fe191853e8f530c8c9cc853f809e014c0b6452b80da0772088c1111d8104be1c2835f05b204ba264c18b07230dec9af412f85b60152088c1111e9e0e4417f81111e9e04bc747802f1e8600540098f3d1e2a4e4c79b4391805e3d0c0158e570406132479e811307211326223840f08464e642fa853f099104be0888f4f005e3d0c0978011072300ac72b8b1926263d243408f56825f044c79e802f1e86111c1c841118412081417f83f51e6e04bc0888ec10a563a3c08080110db614f43d48141033e15340ac87eb0ff200342d28207040a06540c08ef28a570bbc4d68f14826b0e1404481da82230bfc79b81111d1e0044103820505ce21043fe852b1eba3b0409a8ef3068205fa295c2ff1e6e0444747801102021b8476082e710821ff441d87e90412081c102813502b23bcc2a681810b4a14aa097cf3705fe0bb40978e8f0223398c088412f825e00447608135805636f472b412f82020bb479b8207040a0bfc7798135025e049c59485a503021fe441e82e696533bcc79b8207040a14a429286e105960d747ae8341165104d679b8ef302020bb41048207040a0bfc09a8a5705960b9c42087fd02fe06041a085a51ad23d7209acf3702020fd409a838126be3a0c73f93229d073bcc10482050a52149437082cb26da3d7273fd3191cae00ac7604e7d8412081c105820514ae01044f74e3f8412081c5378a750e8229da303c31f0c0d38d63bd8fd10ece18642f685cc9c2b04e409f85f703c121660099057004e47da416c82d10b137962f6861907d936b66d68dc19b8216a42d592da9b834b842d692d69b5b48c491785a72459369674a86b69b433684908920b0b4e48226d0d3710b5a16ac93a4d8da67e139a6c4c5ef08da174266fc07104d5213e9f3884e99ab01b471f81a6999336b42ba4cb7819e3a8c0694cb38a1e1b52425c84b11e132be2fb81de98db17f441f81e098bf17ec0f04c51824e077a624c2e301f1307e36d852897970e9c16b835e8b2317b42c8861507d92d4e9b48678964f31d437d4abd8a7a172a520c50b0d25235e18f83250df1232e11c87d48ceb4e6420785911d6d11262248da50ce922360d3861b035d220e24c840e90630bec11544ff83922d02277c60b09dd08c6030823088eb13fc23a480380de50da25ec20b0979097e034825e8ca71194329458787e60362276c7ad0b0d00ee276803a81c3005407045278db6149a3a6c06f11191c8e0378d8c8b7f01b475245b9801e3322051c49f01464dea118c2310b7e232a249c1c9034d08c646585b9092506e61f99402822f00bc08b418587e24c5a08bc231022e07c40c281b90e4506160f887230d0a05d44188681276e0ab41198239030a0ccc1348d1704e200ac4e487230d0a1d34874855b0432317c47441b98d121a140dc83f71106376c40148838d024ad2426c3f126c91dbe0218c368e4707c44e48723037227243b788d70d060cf405488830b5621346f4854d24524ec246bd2a9164e235a441c3f72552376c3e3c68326051dbe4e481f102ea20c4391c02b22462c9c892470b8c821732095c37906a9045e385812b030a0ccc1a0833d022e00ac3914117a53e4a842ad8301022e23a2391c7230b161dbc36c82ad04de1ec6004865e82571c2c11887b125d6156c180802b22261b6413d929b067a2af4296812a8e1700ac38547658ef61d92385c70b0f8e061419e834125420ccc44188858d024a72441c6dd0f263d4a3e3c70b0462444c94d87c70dba34cc1188f9102ea14443bd868325d20ad462e879318a21af43b3876509ba387c2e685ef0d351f1e118929b0d0e4bb2385c2310e16061419983410e461b742c5876f055a1e4c13486b70d1a1d9a3b7c681222d1c8e0ba87228e17444c2a7c0690edd06162d4854f030a1fe441e888505d6055c474454f82a6307a118d1a9046200ac2a745df80260f922a7c6f30a9e177c0f8855b060218a487d833d1bd2370434185a5108244cc43384cf08461f1c23945dfa1f2057c36c86872269153e1f9811300e24744006854f0bbe4e94180855b0c520fcc0898071001a43a40098f728bbf439c0098ff68a9f474403883f30226153c2ef870b0a624e94180855b0c5242bc19c8f728e17) (ReplayFast.packedGroup 6 0x444151c25d14f909e60ed8e03002204fa0b3c09318bd044605081670416081410489cf05aa3c3c03a811082cf082c1028209139e140c12d83cf07b60e141bd838901f229ec541809304ba29f446882b88223028412d863b07960f0c1048203040a08bc1d382b90d6229e41af869d064e2a4453f82c9042e22f44178278814304440b380a100da018c03482a309620814104820b139e20ec000858101ee192c28481e1070a391a2c0c2050412082c4e7883b00a21f6c7d183db1cfe0782258c2a302220284034806300da01c4003800102ce082410583a91e4a07fc31f86430c36189470581e11c060f6c1c480f913d61da402b89e513be27643a488571f7e119c4ee42a382220284034806300da01c40b38209040e082c1028a57139a0ea479281ff107629dc31f86430c36189453880f901ee29bc53486a305aa1aec73c8fb90962119c7cf8a67088e12aa13bc3a9031a310a13ac4671f7d07b602a8321025d02860f683a902ce044410180a1107e09bc13682d1050e0d7c192831f064209d413b82a300220152151c7d9053717dc2fe86fe84ef03044048643040109d61688209040e082c4e680c10fb609d2050c11103da059c1048207041602841438289053609dc4e6429b8752062c0f0863f03f909de0f683a902220284143826302ce0f2c1dd862f0412081c52e827709ee02a40618a6903fa0d64313873d14ee1aac14d878e84ef081c10481ed07520444050827f04060a1c1af832102ce29641928a730c0e297c487828303320034008804514ca19a433d8f311d520bbc7b84275840e08245398a5914ca19a4726883b01ca29b433e8a690842203a050c11103da0ea40b383cb078e0f0c1048207040600c413582a30142030413b890f14b613dc0cc85bf0c0e0d7c52f8325064229cc52c821704ea20a42bb82430cd22994022800c89ef0ea40fc427781820ea413b40a182ce044431a83cb078e0f0c10482070406082c01889cd13a6062c1bd865b0c0e0c9419089d713d2274410b8275105220ac2bb88e10486226c33289eb13ce17f43458c5701420782151c209040e082c16a82a3139a09de0c581f883db059c0888209041608144e781ed165209dc1048167040e081452b837b0416273c101865b0c0e0c941908a7f152629e427b8a7b0b0219843348665150a2a443ed8c5d1d9d16061048205152629fc31b8635078e160454a889b27c21cba2c0c209040a18ec31b83cb078e1a342c08a9089ef0824103820514ae0dec10589cf122218d41e583c7078600c410b8275105220ac2bb88e10486226c3348a95150a17f4022818f03c109de1048167040e081452b837b0416273c1e583c70786080c018807501e2024432d860714f60c8453f827714f220a410b83458aee08fa0f6c4f70416059c1028209139e080c088820714ae099413782d5150618dc31a83c7078620fc1368b25064a0c7c1908a9314f21a9439e8345152a07b433086690cca2a1454880450d5e3d52352c205041229fc549820b139e3c3c1038a570c6e18d41e386a5152a226c46f93890e5e0c5c332870115221abc3d046a5870a17f4636869118ae1f6407f81b11d5a04fc30c8abc89ef082c0b382050412273c1018111040e295c132826f05aa2a0c31d863707960f1c54b883f04da2c941928321152629e427b868d152219942c0c6c90b021cba27bc20504120c8453c83251526082c4e786370c6a0f1c1e18a950e8607b43348a85187e1f6a1a2c209040e081452b83850c760f2c1e183bb0bfa1a340f08a9102ea1994364884f068909961d3839f04dd059e088820302ce20f413283cf07a63c341d3839f075609bc31b8207040a00c4036806300d2234c026883b01ca03e435d864b03c24cb458f8b37165e2c8c59e86670d4a3ee473c84b109ed234e08386370c6a0f0c103820b040a27bc094885d03c2286c50f85fb0bfa28dc50c8a230ed23efc72284830a72234c3bb4265840604440b3883d0646081c1058205135a09944f78e63070a09fc1af4e6382ce082c101883d040a081c13289ef024e01a4031806d0022398c663820b040a080c0b3883d141e081c4f7812714260c8c738826906f6196c0f082e11cff17ec9d14e71840a082c7288a0c9cc7082c1028a0f142601a41178e57941a394e1128e51842e3122132c06900c6013441d82330542099407c85090d2d391e1c486989c3338640158e209ad30fe46d64c499d762cd60158e52935b080c0888167107a0c8c103820b040a26b449188f7164a196c594c2db05aa09aa592c26f04da0b541c2835e935b04444d6820302ce20f40088323040e082c10282ff001a046c0808119061627bc02682330b6e2ca41438207040a2c7c5928b2107be089473882171b4202bc59a4b29840e081458f8b2506660de41a48b21044a085c79a8f1b1dde3cb42d58df2935b059c00880ff001a059c101883d0646081c1058205124623dc4d681cb175920f619183a9107a07e4100806d01fe186c4d682a106be072c1a381ae935b3944119483d87520c8c41e41678646059c1d4833b0c82080441ec54f0615059e1918da702cd20ee2878c48901f105c7cd41678e8e082c10281670092010450e8a170416081450d8e7d002a000c41d85f3183e203a41dc0011c8e315a407c20b040a17ec2f98a19143e1ea61fc85131f091bee1fa93c28a57)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2260448c6b023e0c8c6d3411f83c6059c08f804f0082022403f93990e8e0c8c102852b0fb20f3c1c2837b12822fac5f78be917c206542588bed04ea144c3a4850909563f2c037812c868b0b6c14a4275840a2fac5f18be517da1ea45f441e3811205be191816e82cf0224191816702df078c0b7416784e2047c027804d008202243a3807f01420814018822502ce0dec1a28c031812300412e8bf11e1e301c210827482cf02241918166868b09c4112820506f60d144a88bdf1846065410b8f1b067e0d367e88f34868b0dec31a83cb078e0f0c102834d17aa085c3bc834511bd0d3613882250c6a0f2c1e383c304ba075c3bb88df0aee0d3410b823e869b08145eb8bd317b63c3c2108bd904eb105c71882731e41075e1388225040a0cfc3a48f1b042e24fc0ca8bdc823f02243a3832300fe02841058205143a047c50881d7070a0dec1c48381141e28546d38274855f08fc7b1877684eb08141058a2311ee05d431a83c314360abc0ca8a1f0e9209d44378776832b06540c8800c855f08141058a131436005400980470592283410b8e8b0a623cb436d86fc84eb18d431787490a2616ba0ebc3a704061f6476d8bcb06be17f41688698823f022419180a10416081408f8167855e1f6208fc38506f6283c12e8a14811301fc19187470112047c00780a1041608140b388f7031e05b450a822f04ba28420b3c07f06461d1c044811f039e080c075804f01e2024c32d835f074e081405086a503ae003c19181671b4e09d20b3c52d07f21034417411f80c2003c1058205141e25045f5804f01261c1c0068be317ca064408e8bed17d210343d440bf87f23e12044c07f00c2003c3a383230416081404d8091143228740b785a10b3a285c20686fb14360fe47658f850ab210947bc407f8142096c1058205011201fc05f811f02ce0d340758a0f070a203a1a6c0a104b601fc05f811f069a059e10280110232049c41481d9070a0b6c048804d04560a5208fc0bf00fe0224050825b0412082c1028911139e29ec04880ed070a206c0ed932303c20a54543810700222a3c2fb85fd07ca4d545458a950cb6047c541858114fd02fe03f80890412082c1028271017e0e040b38911139e03ac0ed8011265d059e1c0812718a2076c2fd84ae817f01fc04482090416081405f800f01d6273c06781d906460464117816c817f01fc04480a102ce02fc3ef81dd023204a40ec80ef009e0e4458c815883b3082c10288f7001902fe0b3807f014217dc2fd87cb023207641c880be8f97192419d8166872309c41028041009a013c112840d05920e4433283f912920032332c94b00190e464a3800c82cf081410480a104b60e44541825d14fa29fc138822f198e199453c407f81120284104820304160814003805f00fe059c4e780ed017a29f412e8a8306f6181c13c46a5982e09745fa41678112059c05e867d809a08ca164ce2d04e63c7a13acc1b04ba2fe20ebcbf704ba30620b3c2050416022403f805f017e0dec1c48a2307020d34102820b0142285412e8a1114260f1c1e18107025208bc50d8a0d144e085c09ac8df108e0bda05fc6370c6a0f1c1e1820b040a076c0f08107024e04a42fd85fd1426286c50c8a23144e237c423888f05ee14e410b83f9141a014c50b407f8112017c05082090416081403f89cf141e0e1440d867d143101fe044806b00be0004050825b0412080c10280ed017e01fc1c2881b026a0a5442e81e107ca17f432d835f07561da40b38a89150e2a3c54a8a830e9209d20b3c04d024e08aa03fc089017e03bc035805f000208241028a7b009e01fc0acc5fb03ba12ac094939880ff0814044806b00be000417f8be502ce0564102807f17cd059e7128f030906103c77e41599c423b5c241840f1d9501fe017815900fe108c71841598412081c10287cb0f9e1fa43fd81590302153423384211f1d02260508205059202240eb8041009a013c3e9812702520894352808510562f8c5f48167081a2f941fc882f9cbe00ac76541678a12059c1ed80f8905731241398e188d4b022416481d7009a01043e98127044a046410288290d4a24fc72889428d4b0b240eb80410d4a1f4a414c94100191f4e164880f07020b243e9880f86460abc0ef47d385920e243d0c3231b4e05cc37f44b18a461b7c18541d78592075c1a6820b040a022450782c9064602840088127096208bc508825d142a093432d41d784160814050825b03ae0e4450a472f842e3cb2258c2050416284c72b8a0e83af0224007820b040a283c16480a104ba28441178a0d00b2168419d81271ca6284a044c2c906460284105820504e20e1440d84b1143219f400780890e5e19240eb816e8e5f082c10288f703be1a9608c800c8cfb096c105820503b64c8c0f08107024e04a450f85fd1426286c511858126be28522c0c6370c6a0f1c1e1862f04161d243bb88d911be225c423888f05ea14e419e83f91c4a1f4c62242c98412082c10289cf059212c61c280910962192c0f042c98416081410489cf0142096c31d83cb078e0eec3178203006229ec2c08a8304ba29f411783a705aa0ae453c869d0cfa0d7c1c08a7f042e08fc2bb8cc71dde23b445a83430f1e0b2454b86af152119f6102820914f6028418f87b714fe199610b8eef067a3c6a2c0c0a104b60e42258c091101104460508209040a) (ReplayFast.packedGroup 6 0x841c082090416028412d84c90752080c18f835f03a604bc0ac411987020c7c009801105f9044604280210c6a0f2c1e383c30412082c018811902de0dec1c4818b0222275c4e989d913a227ac10b8277047e279440c874918d104460c58111026a00820c5c11102de0dec08c808500420284104820b045e056405d8043032904460b7838906f60f6c08c808500fe00841d480a10412082c088822f02b203e40218643032a06240ff41118042021403f863507960f1c1e18209041600c413b811113ae274c4ec89e513a227ac10b8749055d05be08c808500fe00841d480a10412080c0c581cf0312063c0b7835f0112076662b863f040105be1d483e1064205ba0c7c07f010a073c010818b264a046466383a901420824101820b03ee07641928321060e317473d818f0182275c4e989d913ca01544e889ed18ae085c3a785fd0ed23cd20c7c1cf0312062c0c741d986be075e12682a50465044641d80f90a121a62044c08902220b540e9c2d300a9073e0ed80111c29062e0c58278831f08240c7819581120446088800c831f0a6c62b416f840218fc3218c5701f201520acc9d513a609744ec41198406028412d8021075201fc1c28119024f0f842ef8294810b00841d482030646021408cc38506be09341c84085804202140ac807f0312080c08c863707960f1c1058031024e23ec0068011008e01240b98a2514521fac5154127804201fc09383a9064602140ac8cc70312080c08c820b02de17f41c48c5706be1f64006824d067223fc47c82171e4200bc75d416f80fe0084093808502b206240b3818e824f049c0b7418f801a00443d0416787e60fbc34a869b0bf6141c25541598406008403f81190752021410582cb03f207f431f861b0c4e1f7c0ee81e1024e04a41c2837b071214943b481591632331c063822f001a23e448488ff04fa23ea0acc021075201fc0fe863f03c20e241c283db0fbe1894313864303f2080c08c823301a6014c035815904aa1a6435e86d482330ea4026811903f204d606082328233013419181d907b6072c119833b0182194407c407f80420ea4101807f0646046407580f102690466010807f010a0c8c00783a90142080c105811903fa08040c581cf03924c64480835f02da0b6416988fb04ba23f208cc02100fe0214191800f0752080c10586410c361894310833b0392049c09481d503f214941af9319263a24147cc8907121223fc168822d0a2623e439788fa810b0ea408c8187067619040fe407f801e00841d48209041601fc075805f11e60154006818703fa1894117931c80ff00841d4820300fe03c4042813586be073c0fc4085804201fc04280911c9a003c104831f0642089427b8187001a1c1c1f88921122a244c48c82171e423cb4183855918c646f2088c91504ba245a044c91b001901fe00780210752028412d82090406082c0f6805513a608bc4ea825d09922762010c2090112081410589cf0042024c543809114f603ac03f81c9039e003c48880a1040606540c78a8f150609740888a7d15121dd40b38467063e1edc74f8f6b14fe0bbc7934021841608141048089139e244403f8203026a004c1f281d314f60e1416d835f0cb60eac5418a9703ae39a454287db032a019c6de8a8f07f61d3c3ec8edb0bee00847e88a8b1f1a3f2c2988eb283af092409a41d3826a004c10282090112244403f80a103a6063c541822f0545074e1388135002602841f2820b040a082404489cf122201fc10182250702059c53e825d031e2a0a09ac20504120224488807f0142096c09a81e314f6074c13a837b07120e045418a9514fe097453e822f14f2085c0ca81d7069909d6050807f01120814104825b026a078c53d81d31222063c050807f01120814104825b026a078c53d81d30416273c48882031506097453e8167063e0c8453f8a79042e39a454287db032a36f49df8f2d01fe044c3ec8edb059217dc20941e3870a0a520e9c2050412082c4e7804314f201145428011002a000c000820300620b240f181d306f60e0454181b114fe097410b8a7d1d16090c7878a911512143c13a8a8b0b222a3421084171e4109d610582050412273c1fc8531150e3cb42e2811e83c70824102820b139e0114542801118ae3b6c0f14135841608141048089139e02841ed82db05aa29ec53e825d150604d400a8011008a315c1648edb150a078e2fb8a8707f22a2a09ac07f040a08240448911031d022603f8203064602240e581e3026907660b38232826b0f0c31a8089024e08141058a1304ea288c1e3810703b2085409a41d98112049c102820b142609d451188f700fe072c0e48011020e028412d84af031e076450782d9052912be31a83c70786082c1028a0d095e283c10b8135826a1de2257c0a104b60a541c8c2d1046509d6044812700fe072400880a104b6082c10282750722283c257805304563f7411944af8416081413a8391141e02240948a1b024e01fc0e581c90022028412d863b0c6e00c450b942d052a0b7416c8691144228341668a190cce22ec1fc8851087d0e461058089040a09d447b807f0022063c0ecc271041602241028127142601fc08c80110142285412e8a11045e283411282171d7607640338b3484870f2c1e38667059a37ec1214275811201fc0e582030646078e33e8167874e2eb208fc5090955)) (q (ReplayFast.packedGroup 6 0x280c029862713f6282c20b86ab097e0a7441b887e808300c40088047009201040b989f113f62824334853f0e59022647a8085809a04d2027c07f00a20c8c01082070416081401889ef1cfa248c996804d009e03ac07680ef01120e9c78780bd165e003462e830b040e081458f863b0c6e0f2c1e38085166e1b54330867b04821c5440f8b3310a2105c21e40858e02081c1028323023a2cc431b83cb078e199c0428241116a3afc42988cd0d461cb459e871316710226102820700420144105867d13dd0216447886b2712081c102863b0c6e18d41e3843f0e5a044c59c8173020e14da03fc051004218ec1e5820704160814018807f010a27bc996804d10762c7c59b8667011215dc45a86c881130f2c1e38240810b01fc02880210142096c1e583c7077618bc103820b00620ea410081bb03f2190c320861b0c4a0cec00880ff011203c407289fb11ea27fc5058a0500a600344f8819d13f21d3c11980f3010a0b5c15c869d0f1e090441088f081e718ec1e583bb0c5e1a8c3638c770f1d03c602883a903f20804320833b01fe004472686252762190c0dd807f00420284103820b01e2013441d80f91012021416a86bb022203cc4988b5d169e003412e819d171d03ce20b80f2822324d45a88b5f001a09740ce8b9281e7081c7cf8bc30d462d92078c429011201441d482010c820cec0088e4d0c4a4ec401082070416280c4ff84171f36095402c408980a20ea410086410676004472686252762186c0fc81bb00420284103820b01120134029822f11ea280c4ff8a0b140a27ec4fa80e9082e1aac0ce806f1f3e3e3c4fc86bb08ce09744fe868f13e502263308051075207e41008641067603fc0088e4d0c4a4ec40ba861b0c8606ec03f8021014218dc31a83bb0c5e081c105808901ca23d44fd89ff1416281422e800d033a27e43a7823301e2021416b86d50d3a1e3c47588990d1216c2078c3f7020e1a8c3c788eb0a924dfc29c8a0081cb013c07c8809125a0b545a6800d16b609740ce8b8a81130ea4100864300fe0084103820b011227c407c82d517862cfa044c42900a20ea40fc82010c820cec07f80110c8601fc01080a1040e082c333808510760162042ca07127203e4404800d05aa2d540ce8b6304ba2e5a03fc07f1c8601440108207041608144f78923265a013458f80850cc219a459c85a30e1d02161038021040a014410589ef009a4cb40428031040e081458f863b0c6e0f2c1e38241103e214420d843c810b01fc0288323004218ec31b83cb078e081c101820b040a00c4044804d01e603949968b1f166603c42cb861d07da090440f8851087a105427085710b6a12749d0407f80a20084103820b040a01fc04480e5009e4cb4211807f010a081c102802100a2039420c8b2e81e319843348b390e2a3232072c3a91c9a08040fc89350c82088c19d408993de3934501407f8a9a4ec40288021040e081403f932d165e105c042ce6500563b4203fc54d276201441918021040e080c10583a9040206ec0fc86410c360cec54d8223127a23d449b8931009e03c4496835f15b6105c1be8fa90e8224ea028c02101420824103820b040a295c4e683a900a23934536807f040206ec0fc86430c3618945378a69010a022452d809514ce1dd42338ed701ca4ec47c740e58ab21c1c7d7408984120084103820514ae01441d481f901423934536807f037608043218625010a018410589cd01e2186c537817514ee1904487825b0c6a0f2c1e383bb0c5e09c4052808914ba0ae49d8800d0d3a0664531874f0f1e23ac47688990aee16bc2898a6b045e00c452c805b0482198468c408980fe0824103820514ae243c12e8a6303320032042c207041229a453b820b139a20ec07c880914e20b7c16a8a5b0d461aec720827304523cca03fc2070412082c4e6863b0c6e00c40078043008a20ec52c8a6514e2199c03f8a5b048609cc33c8e3c80ff20ec538866705b6039453482cd082e22ec428843c80a3081c1048021041627341028a5701822974050805114b6097453183a901da080c03f835f06fa323c05d890f04b60c2c1198043001a06640fe835d0c4e31ca03fc2070412008410589cd040a295c0608a5d0142014452d825d14c60ea412d83d9064a0c7c1ab877b179901461038209041600844e680eb0142096c02883d9024d014610382090042081452b83a904162734076820306be0dfc52f837914c60e1c53a80bb0182243c31b863507860eec317830b04661c04021800d00a207f40cd8a6f0e921ddc46c88df26ee4e243c6831714ee1c4c5394051840e08241028a57041627340618a690182297430d86271fb229dc71f86bd0d563f5a010c20900420ea403f80850112001c001818704ee07f416581f90c7e189c31281e103ba0e141bd8389020204843b4811100a22a9c54f8aa515462aac289874f1f95044602a822f01a50146050807f004202240c383a903fa18fc0f0862505964ec413b862706f60e243b483db0c8607e40428209018208cc35e825500a21b54088825d15722ac455a8abb156e105c3a48fa882231da41048aaf15c62b7c5738ae515d21a9c3a08fd68113021403f80210752028412d82090406044418f838106be132408c82db01da04bc0c4808900420ea4088838104060c7c1af811901da0762097c1ff0c7e078208cc119010a) (ReplayFast.packedGroup 6 0x9061098211002a115c02b423f86a6172401942258a623dda101c2ad09cd07e60898f6e83db084c107800f013d077674d81b51c6507662e285c9024d00d632a8659082a117c01a416f87ba0f542e1803306aa07640b741238caa084c32c82110246117a0ecc3dd07aa01bc038835483a70bbc28d41d1892e103a0e7c4090a51062e9b280e483130394036812781ca083410783dd07aa06041ab806f034d0396323860281030204093818b01de03943d8412781020fc432f80e58dbe1b740c0408181ca381c040868903123b0a040c18b039e049c04080e51b7a3d2c3438858839f22dc040c18b01ca0f8c1ea81810102019c07783f1061608d41109349001906760158e6c8333009c76941959e8a1a247c8418b8316392c0c580e5042a063e0128e1683170394703802b1cda1a240c4c0271be9061e0138e008303191c1ee864f07aa0d5c2e580328103191c1ee864f07aa02020b7c20d041e0f741ea81030cae3742072c3dd07ce0a54072811902db084c10780071f75046607283e707ba0a54109820f0232027c00480610cbe044609386470c9e1b842e68110823300141f383dd052a000408c865e82b31a2470241359caa00ac75e41278c8e193c2e880b28247015412a845c81cb00dc1f383dd052a129c7c086891e7d0236323820d041e193c0d481a706a6172a040c35528a500de23e808d050600dc13880810157084c106831d015637b405ac0251c9502ae109820d063a00ac40640818006084c10680e91d7a0c740158e54806f02341418037024e0fcc038800d002202047468213041a0c7472a800f07aa0f741f383e31c4e09c423e80e50b4a11b40558ef1113a3dd479740ab8426083c0da80830f9e1fec0c080ab016a27fa072c3e307ba0bf403883f7041a083c1ea803303520d6445b812c810302341418037024e0fcc038800d001e1a44008820d04e211f4107808108da00cc0d4833304c608cc11b823905fe086440a88130fa24ca41758e2b1d264c6c77c408180e21e441ee83f3001a0044109820d063a09c41f182fd01020394288889d273e28f2072c64f07e601c400680110caa0fdc2a5820d041e03940d38263046608dc12a870f0dfd03967448f751e0d0206038879107e6003400883f70c8e193c0ba8081025a173a040c07107e6003400780110426083418e865f07c60f5436f830b11ba08d411c93f10432101c40a87d1010606d4724802b1d0900de0468127050609c407285a508da04d434780710426083401b80d11bce0fcc23e865f0102108c0168e0081030fdc32a86590852117c1fe93b110ca048c2a688870a32382201bc07107e60fdc23e86550cb205640b68081006e20546308219047205bc33c865f08be00940918e7282df009473a416d80e237620acc0710426083401280d11ca902067ba85790a5a00dc40a821d05da009431c40378fa2219c1fe8025006e020470d4135824e023403883f3189904be733802b1da5049e04683f702431964327840481db1b7444a40e5811a00cc133820d041e06a401983dd07aa1d4c1ac408d87ee083410783dd0cb2193c1ea808d09560394076846d08de00cc09081a906a90486089812102063b740138e08824300cc1ee83d506a903b60728213041a03b400380d101e72a64012802b1bd903b6076800107ce0f74046829504421a3c327865907ee12ac109820d01a20fcc32383e707aa197c11a823305721ad416287190f4503b6327865907ee023425583f307ba0f54006804708e203b2072c08d01c903c6109821100ad03961f383dd1c0e0a52046c291011902ce01983dd07aa0d5a04cc113024102360468099016611f424f868f01c902ce1fb827108fa1964327846509560a44144868f0132023405980f081df191c109820d0cb2033c06882b509bd02ce07980750426083407780e9025e02cc15a80ce81671a7432c83f70caa117c2328647042608342708127128e240c4ce8995016202ca097c4650c8e19641f383d509be376415c823304724fc4093c6890ffd03be079865f08ca046408980ef01d204867cb80291c110466323820d041e0f7432783d50222046437083570f850466323820d041e193c2e685cb0ec6069a088c6550c8e08341ee865907aa00cc0e8835481e70fc40af800d022603bc1428f6e81df0f741ea80ee81e31a2478b40e584e23ca40748f2907ba0f5407283f102be00340898fb101df040c29080ed86aa00ca072ce0507ee195432c845f1f2210c49f88239047a0392074c213042230b2072c6791f6903262a0854707d9031e2cd8c74817708d416982368143164c986408985be03f2042c21f0df901fe19f920480a70c3417282f480a3182c3a1878d11ce1dda027c40f0a95012602492331d6a4b9a024c04925ea16b491a40498b52169c91c404787e628ca020c89f113216c2010c051009e01fc0428051009e0c8c1058207078e0f2c31b802107520c2c380804100fe0224023800d023a2804024816d046603fc08080cd059607f44ff93b11406186c5028513083a3e52024c02100a2013c191820b040e0f1c1e5863707520c2c380804100fe0224023800d023a2804029822f13f6034c31281fd1b7a03fc074819b0e8e159c5028a030a26106c7ca404780a2013c1d4807f0152008431d83cb077618bc103820b018e032403380bb13ea08cc4ff82cb03fa))) (q (q (ReplayFast.packedGroup 6 0x37c0f4808108fa392472a8119102a219c200852d183e02b201bc081006a0404046807b093e037c0f4803708fa083c32c821102460444009801100560ff409a8e1b1c92218c0da87cd0ff2020c1398e5907be0ccc9a1817f0b4a054c0a2874b14da02845324123811a037c090c1e901e5044601a808d00f6127c06f81e9010211f41f382111c3a08e4088802b07fa392443487bd1c0e04d408ccd611cb9044610883e7011a01ec24f80df03d2387411c8081006e11f401a83dd07aa00ac1fe8e1b10d2381c3de8e5504364ccc1768e591c2a0f7c9a483588203023401a80df03d2040206fc11102a200d40c3808100f600dc32a82130cb2084406f80131e2104460a88f23275605440538035011a01ec24f81110472061c1f183d5181e0c2c46e4111810238cc01a807b08fa084c10881111e8a4ccc139881527e21f4401384290106380402b801103b90446109820d063a04ba06fc01304ad029e04683f30cbe1b7c0c5408d811a00d40538027016b05646fa40a781560236327865900f612ac04081ed00c601840038111006e0b3432f408180f600d40538e2f016a398402f81f90102023459d40a78c9e196403d807503f212aa040c1210101023600781a280f700d40468119011a062404680350426083c10880b51cc20cd404080a701be38bc0a2819900f601e403e89d280f7084c10782110332296c03d89cc81bf0234109820f014e063c717408d806a00ac04681230e9a00d406f8e4f03d24e9a06fc0df011a048c01a812700d605bc13a8e72824f00d404681231942049c73981e902d9049e0918035022e049c091803501be00bc7a28e67040609de3418fa081bf0234091874d006a037c19a85c3016a39cc7278275822e39720cec75b0d35063e0c7819c8333083c1088a6704260844550807713b9063e109820d041e063c59680771431063e109820d041e01f403d89ee824709dc19a81230426083c04080a7006a009c1088f4b1c6e38147038f2904e606740a2818e8247084c13b8335041a048c06782b50d121a047ac412384ee0cd40408035004e00bc32c83e70002048ca288e071c02376c36a86968247084c1078277066a02040538035004e048c6f18df51be2120c139819882470004109821100ae09d40914277806a00ac0178e6704eb07c4046420380d63d320d1c0271bf9063e0c789d2833b084c106820f17ca2c8403c8a0e833300d410682110c89063e107821114b601e455041819f2e09e47804151805e00d2072c035005e06647004099802204ea046c647041a083c32c809901ca01b40c7808d0666069c13a81030405023604c80e504ee023413c80350426083418e819c811b068c04c80e5031e09dc13e85a5006a084c10682a3030201b40468151055f00d4109820d004e00ac0238011063a379a0a8c0350caa084c106864f0a96052c18e942e829700d410682111f9214c4445884305d6052c0a88a8a8547026414dc0350426083418e8f3a83470264072818f04ee09f432386590c9e040c0d185cb040703a414283d71d5a0cd4101427d80da083410780df0352040c0898fb084ef026401a802b0426083418e86851d0109d6323820d041e193c0198bcf034d063e01a8213013208340c741f9806a04640c4c03503d206220c7c02b063a39820c0c02b063a3972093c1e91cb903961ea83dd06b2191c32780330ba2039436d8c26820300ac727409998ca049c0c08003006a084c108810103d2048c02b8099031300bc7bd416d805e3e5a080c035020204660158e60820300d40898f3a81d307e47b340b5805600d605a847d006a001c0b68e230202046476180e91d9a120c0898ed91dba32843438eea81d302d423e8035000635cc0808105016a11f401a810102323b0c0038213041a09dc72580e901a2135c3a69420820300d400180b508fa040476e81131d9a152420941199d0a02d423e803502da388c001800707c6083c1ee83d51d8e046475c8105036a35cc76684831db2328477583591faa0d0452a8ebc823300d40818edd02260b147664035806a062414d4035806a3b6405a847d0426083c76684831c46029c1488118831300d419a80e987de02d423e80810fc234dc0c04035984e00d4109820d0db61b640938277054500d601a8c270db61b640c44035806a388c05a8ecd07e611f415c818f1c96135c074865e831f09d405a847d006a388c76682b9099e057c074cee50db20aba05ac2c91db20fcc1f183d504fa392c1698ee5016a00946f6802d01d23b4c5d1804b0f8a08d205ac27d1c96063c1698ee5016a388c1648ed904e63b0c03882da84f3040c13c42db84e209cc7488ec281d3009413b818f1bda03a476642d384fa392c0168ed303e20abe33f8eea84fb0b2413e8ed885470c7472540b585923b6401ac213041e01d424480651d9a07b46f682a3006a02d2151c213041e0aba0f6c00f054607b205aced303d202d2166c009000a2cea164c6891d861a1477583351c964e941f88274858b0cd414d427d80d6376426b8ee504260834341827c8573120c23b8ed883b30834107806f03b206a213cc20d041e09e208cc28902310abe04f82a3806e2cea01ace231d9a003c01a8dec8537392c13bc213042209da13ec31d1d8509e62e2806f035109de0128ded01c209d60168ed284cf0cf41304249836a27da121c2830451) (ReplayFast.packedGroup 6 0x6562128423032a00ca03dc53b0db6102c03d9398891317d405943e78a060f9a237c3f307e24112236c02b23b9119e01591c888af00bc6fb44518056470a21fd1db087b00ac883441b8ca24df2053c255014d106630d84190b9e02bc03580cd0bde11da20cc61b1bfd1036000840d08de108a204d3b12582185c2f68f7f0165101e187814f02c110161d080f283bb08240ee417f86ee05fa1afc6090b060824275841710b6224c2b0415982120db41e093eb0385050e30b84fd016500ce30e803281b7056432f40bd81b63512053c23307de115c00a8d3b0286029c02c8509001a02f4043835e87f726bc5ff8d6f10c10f766928d41088a18741ee43ed836206a41bd8eda87cf031440e43e5803a20c21f1c49723bd0f7600f840f273213f406443d58d2e1a6c3c283b4825f01c409743cb80b60154286845c87930ffc20084831c7104ce0368deb0b8e06dc1a98133035d0f1e217843b208d0f0e1d890b0876b0b8419080ac82bb0d9c0bb814902b90e4608585e518a6070a1c4c37720e909363c986b681731eac1b1874f1b3d00ee01d80b907320932181c78d10960c0a0e2c5eb06ea07120dfc109037d0e1e3288595084a139a1c0c44708450d7e16a80f8869b0d641ae83a104d50d1e36d8d6c86770ebc3d141eda0f207b483e43358826294420543238f62049a18fc39f01e5077e1be80ac80ff002c00481a707ea0fcc6d0898f129e24dc0bb921100fe480a0d2c07902123f7a073cf93034a039a0cfc37b032e07840ef8861015e1b6c29e819e862f0dd41e443118c1e0b6e27588a685a7081c2f588c506210b3e2c283f927010b363368a4885930fe48bc42c58e6a02ca161c147061e058a15cc1a7035601bc2e540cb82ee183406542af8662168c0b8408d8a120232151c7ad0bba18143a08ee2853718340aa815c8527289c08685e31d42237a073c4fb01cd07e618a81f8851717743bc428186ee0e8405640e5855a09bc65a839f01c909f6036815084f31b2c35a427798e24c3c06c81d084eb1c8c43685c906a63bd212bc5030111093645881f284831414520423fa03a30ec80d41bf86da06fa118c231206e40e4217903a84633b1421a843b2571084e8ed91e908764012108c2e52271083e8b9917d227a45a408b914a841b144c7c3938283f304340b241ed86860cfc83d41e98c02144c2be8f41114107762c1889e81cf0b3c07341d983520dec1ab41cf868e33520d1c24d04a202b20ccc5fd0712077a0cac4fd08a2103a0c7c9930cbd062e1bb80ac806700cc33a40c9806603220c4c0331795061e0198de4830300cc2c8417f8066181a0b7c0331b1905b6019823082b300cc4194157806612a20a8c0330f1505360198802829700cc76f41458066174a09ac0330b6d04be01986ec824f00cc2ea412380660a4a090c0330a890476019848c823300cc140411180660a2a080c0331b9d03ce0198e1e81e300cc77b40ef80660ed2074c0330585039601988a4811700cc04540e180661dfa06fc03315b503660198a44816b00cc42f40b380660fb2056c03306bd02ae01984970826102c0008445088611041e285d5261e0fb42f886930d360b7476740a791ba1c74191811c813301ac9ca408d812a4c42041cdb71b721d0c6aa408180d60f1201ac06703ee3772019c033011a00d201bc3ef0f9100d60408037006a009c04184970426083418e80370422029a046c067010502060408213041a0c7404140818102020e01b80350426084401780ac810300d4013803300ce084c10680cf010200dc10880ef056a038470786831be9020601980350e9a02cc2d2802f010200dc01a8213041a0844013815302ae0534540808301c202ac0798df503d20562041c035005600cc01b8213041a03947338241181e019c11780ce810300cc01b83e30426083c1ee83e707aa02342448279013202047a28b611c6603940418e071f563c8c14a85c904e63262040c081011902660468033047e00dc10982110156038404c408d806e00d41098211011a0cd4056c02b01e60384733408d811a00cc0338037006a084c1088027014f02d407080ee811b00dc1098211011a04ba050c7b3170502667d58083842600d4106802b1cce0c743438f44806700d401780330132020c19a806b042608347a280d109ae09da041c08300690266019809902a2065204cc035066a020e017812f00670f741ea809900660d5410880370426020a04cc03707de191c32780810ba203642e64081842200dc1098080811b0384079408381c202aa040c0e1024101ee00181ce806f01ec04680a708da169401b806f010211f401a820f0422020c05680a1004e3dd49a68df91d2614b404c40a1811a00dc04181d901420834107808d006e01bc04181a70666029c2d280351bd2193c13c83f3010219542a5814b0f923aba056c08d006e076413c829a8107023401b81750102020c01a40a7811a00dc0378175010200d4106820f0352020e0898083005e0602050c08d055e00da041c08d006e09e4040828501d100de04683f300f60f741ea80df006e197c04186e106b200cc236851f0841020e01b80df0caa191c05386a8806f023401b80df03d2113c0794037811a037c0f480370852020c07880f28107023406f81e901e6000c01b8429006a037c109821100ba004c0088239084600ac03d808d08da)) (q (ReplayFast.packedGroup 6 0x2b0c16084ee81cb042c09840cb99e62bec6c98baf1a42053c0ac409d813a032c2f185e5175d032e04e8ba90bd6364204ec5e10bce17a45dd407f95f613c4578403d8c16184c5468c09185e28745998c2b007a0692028c3f9090d012603e865d00921bf2027c34b0ecd0126170809d0daa0cbc03e852d0b361cec065804f0bae18fc2f680e502520cbc004800b0e7605e438a8a3f001600240d4832f0e7603b4380827107ea0fbc1f883f30472048c08880ad01e60d84143805100fe36b402482190aa220541088867005e0fc41f983c923e505e61d480f3035e07f2094c2e10daa0cbc2cd873b01ca013c1fa865d07e22dec39240e58e261abc11b405381ca0a52028c9c1131e270c4dc819900a1013e19782e10daa0274347859b07e20fbc6b8873b01960fd4005800500fa02cc02781070272014c02680891f660962029c79f0bfe1a3c1fa865d07e61a74170832f0252063c1b0828f06f209643b38231015e014c4d4892f134e262c0bd813080a70fd41f980af0e0213c40298715045e00840bc83bd0332176c10b88a711c61de44b7839b139506664c783931385014e27883f507e602bc0cc87ad0bce014c3bc83bb076e237c47188a7108e085c4bd81ed05e9085e1fa83ef07e20fcc6d6842d009106664e5898512fa26444e08397061a0b943a78302831f0b8405682b3031d014e2f38053120224ac03c84ec80a70da43bc88d911be4ddc423935b12fe014c4c3418f8f3e197435e861d06121c920bcc179124e24dc49d8935127a24ac1b785db00a105e627885e902f201e427689bb139615fc29e417992162404483890d06ea0142094c65d031e24b406380791205032e1c28a3f015902761fa83ef0cba0fc400283f305c20cbc03e822d0d36096437e85f50b3635c42a5809d095604a40498056813b0fd400583ef000a00241f985f50b36152c2558139009a0272063c92d09da267a03ec07d06fa031c19782e1115202b2063c07d06fa08d41928189046501f603e80c70f0602ca063c32907de1a2c03e86ef0332031c004868d04da1bc4002822d0ef6032c95e9265252a4b8c19f895f12e2085c4aa40cb80fa031c194800507e20fbc22e817900b20b8c3bd82f30e7632cc3cf852b0dde032c345868d0de2002c0048235074e0ea435e8617036208444b6897b12ba269c4b389b5129e270c15f836b062613c42f085850a3905e603e832907de1a2c3778199018e0024346826d01961bc4002822d07e205e41c8823d056e08fa11ec5ff07de0fcc11e903f0d1240a211ec3ef07e208f421a895b12a625647bc8f7d05de0b3a1c8d04100524b42179c07d018e3b9a0ccc07d018e3b9c0cc807d0f0602cc3bd87850daa0ca437880cb018e1a341798005045a0fd4005800907e61cec295879f072206241d486bd0c2e06c46d089a707f226d21c8c07d046a031e19782e10e7614ac36a82b3018e08da179c2f30722085c4bc83f912e90e464b283f912c50bce4ad83f912b10ade1f783f1086a10ec930423180160024446422b8f2a1e6439d83e10da908461fa83ef07e20fcc6d6842f009107b64bd898f05ca260a0bcc3ef07e208c2065c32907e20fbc03e845d0de225cc4c480cb13020b941b186ef132e05e419782e10a5628e436a417987e20fbc22e897313020c341fa865d000a0fcc11589570d161a343c1818f12c202cc10b85ff24ae3c6c179925b24b23c74297884708fd032e19483f107de01f422e86f112e626241b183251c1a1bbc3898715132e26844cc83930afa031c065817903330b5c119417986521bc44b980c712ae0c4c38a89990e26268430587010daa1a3434e896126b605cc10b88eb020e4ea2065c3f107de11744ab89a10f56247408684b912060b8c6598d790a560adc3c186bd09ba02ca063c32505c20c24295407d8652002c37883f5000a0fcc32486410b2a166c2d1859f018e1ce42a2807d1332265c48e898904120c54086817901960b8411786d50a5625ac346877b0d3a0e2c1d589610b96268415e899b0c1602e20bcc91d133205e44c0407d80fa15020bcc14f0421032e39c853e80fb151439c86f10652002c00280c70b3e168c2cd85950af6190432483f507e200241f982e10daa14ac345868d0ef608b413685cb04b20acc11b83ab07521af40d8841b03320e540658965126619944d1898d136a01f40bc81ec8197032c4d389a5123e25244b1892f131605ec18a814906ca0e42065c009001606c41fa83ef07e613c41fc8dad129e26e44b3898f138624dc3d580ca8a8b1ce42cf859b0c821924194800b0de20fd41f7800907e625cc4bc854105c21b54295868b0ef625d42e583f9056625ec11b8dad075206c22a0c739046a14fe11982d7074e14aa29ec7ab275914ae3c280ac8a531eac307863c83f316240fc42cf89e2178416745258f560e6ca1345218f56367a198c5a306621cea28fc20715d62c3457a8ae109e21eac30585e907264eb228dc10b080d143e3d5860b09e24eb2286d3f309f70e5c2aa44f7959205ec55f43298dc6197a106c4f107f20434106411b800a000408d832905f9132632186510ae1123e24780b2844b10bc11244bf8db244b2258c7851f6e1bfa257c6d90ec9129e2608d44810302040358121098a31c205dc377115202ec25344a9805a3fa2253c32701591276800802f205512367f4802b2001) (q (ReplayFast.packedGroup 6 0x10948bf40e595ee02fc6c9407f821e0db403f80bf01ca35746c083f90a7245e407d916681cb043c1b6820701ca350c07b8537232645b407dc8910682201c0e140f78a26156c6c2815902ea173a079c10f0a7245d4448855b0fee0f02072c4f101e501fe087820701ca01fc5788b1101e70fe474c93810aa645d2072c10f040e1eb40bc831709da05d446f85cf111e14e41fc848515da07a45774097840e14b404e809715862b2c5608ac70f5a0c5c27883f911be238c453888f0aa614ca04bc52d013a04f4085809701ee0394079813119ba05d40bd85cf1a0d03de67a8cdb19e606f40988177180903ce296813d01ca0c5c09888df02ea223c2e785390a6e05f41fc8513037a361a072cd1319d206f477d83f9105a44ea04bc10b040e14b404e87ab012e33cc6748d090c160b3a04bc7ab0f0e042c296813d062e04c427688df27be05d444785cf0a7214dc04b818f090a182c0ee409799e2144c67740518a5a0274170823d00a23bec10887ab0c16025c5b68b7716d6297c5b484f106d246dc0ee40978f56025c104810d017e2ebc1678ba4817f043418a8a2706de0c3446f8031108e096410a82f6812f1eac296809d14ce299453a8a6309e20fe451387431f1a2312028c23d0a5a04f4028870904221ab40de84210196172c0d581a5012e29bc53a8a570f82298a04bc14f021a44f42ab914080a32dfc5be8a61170e07b45b3403d865e01f4170852d0dfa1b5c39d86410c92323419886db097e1a3c20586d5007a0e2c08880ad01e609641c280511d9208dc1068d6f0526015c06580030b9606bc0fd80e480a314b4170838b015a0e1409e84250c821e8c079868f0daa08bc02882030382025c087810b155a0e6c566409784220e4c1cd8b5880a30e2c17f852d05c202b41c2813d02220a1c32087a301e61924347840b04e2172c0e2805101ee025c10881a5072604345314097821e042c27b4051a41e489c62a9150807b0cbc03e82e10a5a1bf436b873b0c82192464683310db612fc34780490daa02fc02885cf084a3bec01e838503c23ecc14493a10252025a01ec07d05c214b437e86d7065e323405f8425097e1cec32086490db6012419880510b9e0c7c347840b0daa1a7401e809703d603ec05683a901cb03940d9412984b20e5414a40fb8a5a04f41478259025203de8cd868722c5025e20d822f0d7900f6296813d071a1a74232820308e611e49d080f7099e0a4c0e081fb0079014618f82e10d1e14b436a869d038a172c10180cb00de35bc35684cf04de0c2c2e5806f08ca0c7c29683cf075201440c88097052a1f64110813e812f025c00640518a5a04f404e82b90382000c09480fb173600f61058211007a4d6c47593df10e601440868a2714e901465b6805116d5082e103820a825314b404e8031004204a4105c10f02160afc56341298a5a0274108823d0c1604a49ad88ed0fe20b242788b6d021a299a0e2c1c507520c2a0e2c1ab04160e143ec80919f66024404b88ce817f0cbc03e82e10a5a1bf436b873b0c82192464683310db612fc347840b0daa02fc3d186ad037a0e941e780cb0b9603940e281ab04160adc3ec420b81fe04fc00081b0838b0cbc39d86490c82172c19881b3056e07820d9c52d027a06640d2810d14de299c6b48a64834b2db45b98d6916d5039629681b3027a06ac0cc810f021603920ccd177232245bc8a2811722a103965618ac91ad22b02065c47308ee01bc2e740bf8c821924170868f0a5a102c36a869d017e173c2e5817508ca080c03784771ade133c0d2813d041a070404e820b040e032c0cc810b01c907068c1802d2159066610385e109ea01e42458879100e07140e0810f0331039610385e113da03944f1420b842e082c10489cc841b0b8436a82b701f106961c28197031a0ecc05640bf8d3a0694018838d06060d2c05f8329041a0eda05fc391017e181451388e726b50e461db830d1a160e4467543b796262bcc1c8c51307f24b7a1a5c38d06060e441a58b171a1e07b46c3434b817e289c46c88df26ee1fc49ad81f906950e461c683291ba90e362ec85e30bc236521a5c60b161d02fe1a58ac715922b0428980bf057d0d2e104834b0c5a13c49ad8ce5199a339c4768513029e158a1a5c7ab02524eb43028d0686530c4c9ad88ed0fe20ca410481f90a7a13c46744329962201fc58a8af10a2602fc09443138c0a182c6e1420d9a26363c6e5820904190c0e1818cf515fa0c346cb4303860633cc6c98afb1a4214340fc4303860633c457c830d83f2384451343038c0a1d049ad88eb11da4f7c3f88777144e0efc6778ac3199e053c0b142f3840a082454542e397522edc5de850f173d0b2653281f916d50b06160838d072634ba160cd59072e345215fcac31582143c566423f86da08fa15bca3902450a4e0008056834b096451c811081cb1eac30581290a6a13c40d281791485032e07280ca834b13c40d2423f862a079a10bc211042e08f65b88bab178229b40f68ba0842f182c094935b11d64f7c10b80cb144e2db210bc4f109ea27ea108cbb114ee2e9c5bc8bd103db0fe4149405189e201420cccb7719d2066468441a599d628bc27a812883330fe42788487025221e45668cd90fee146a0c7cd0b19ba2dc45638ce50e86042c1644179821e04c2094c60b0a7903961ba80e515fa2bdc5688ab313ba) (ReplayFast.packedGroup 6 0x34f2041c0ad06c2182c041809d0172335c0438d291a6a043418a85cb02c21194061c7ed10f6038a05cc7ab0412178c3dd80bf11c60c44668409d9a3a02fc66640838e120e5c187814f0106212c1824091812202745678af10106239c3dd409d8c16027446c87bb15b22c5404185cb11de119443e80e316050276305937710f6020c5698ad7082e13ac2e584650975024658b8b1d01622c142e585e30ef2182420b84eb08ca236443d84ba81071c2427d4079815a0d842ec851300f2020c3d5809115e22b645818709082e4bca048c087012233a41af8cfa810f05240a782011829020e69e8d13163a053c04840798c02144c2ec82390f5a0a2c46f88e327be223c299809d016202e445381dd1f2a105c58240218d3611f42bd86410d3a08e435e823700ee01e42ec85130c02020c04387ad0516237c471888f0a66027405880b9114e00841e38fc2817310ac21b92ee816333ac05f8af2813b1eb430087411f964bd498288a7086619ac45688be810f144c2ec808719d2344c56587ab041202c432d813d108a0272058cca9190209a40588ce0810f020c28985d9010e0c2c1cf83a904d202e4104810d062a024429b8149111e312c5fe82bd0a4902e658e8abb15ce02c612e874f255902760f4918d086645f2048c10d062a14dc06e8160810f144c2ec8aa919463224104810d062a1eac0f4853709f2224451687f70f7e2fbc1d480c30401020e1b080ad073e020c043836b06c63212043c08319020d94670408386e60dbc1b48c7880f301e4041837306de31fa041cc9d06d6343203cc079198a2c546ea8c9d1a1a0e6c15e8209062a1eac30584e90a4212dc343829880f315ec3d685e30ef223649ef9377096e01e46738ac9194e343c63f820907360af4305889f053a13e40548a310836127c07c4079817e2ae458b8aa707360af4305878f05321d0c12d8ae306ba196c0ba817914dd014617086d50c8212fc37e80970db61a6c2bd86490d3a014411786bd00ee01e4048808719262c246db8d011b7232ec10487ad062a182c1cd82bd09c614844728083062e196c5dc4091812232541b58d0281230dcc1b78c7a810f0244104808681232c340488b0a810f027464b8dbf1a0a32fc3d6828b062a0af4472808709c5027630082e10daa1a740488c951a0632f418a839b057a02e42598d568123180417086d50d3a1d0414588d926ee1e3c043c38b061501e66d98c9119fe36d45838cb91b620dcc104831507360af430287410a4101de320864910a9014617086d5012e1a6c34e8ec9046e35bc15980ad06c201dc12c8079040210940288ce319ee334c4168d05082e1c248f640518062109402880f9011e01d40438093093e003409e85cb020a05d40488315013a058c3f793df26b206fc5dd828b177102465868aeb15fe2a2c5358b090f5621da028c2f300620a4c02b80e5001e005425584650f22173c0ba809115d6014454589e1082e02c488c40918c120c5404e81630fda21eca1a809101c7105c27584ba812330a46bf839d03dd01e60188db3192233fc6da8b071af6366469587ad04120c542758397054636c42e5849f1076292c16383cd0402316c1618c3480ef0d8476484250d361a745a3822d1f6606b407a800109561e4410085cf02ea0244071837b00ee36cc5838bb7021204c203bc2f301ca01e45758a6b00a22a8c4f0841700ee424a071c2f301c62c345858aeb160e01445708aff0e86105c97d40e380f236cc6da8d53186a34ac3a1814705ca476203cc09d01ca01e46438d1b1afe038c51d40e59916366c5238d2301c70b1c277409d8292053c608409199c633fc67b882d00f3105c1094053865e038a00ec049065e014c00e857b01c5014e197803d8f920b3200ec2e10d1e012436a832f00fa00f403f86fd097e1b5c36d873b191a19243208331003a014c09e809d00f2340c6768ac519c633fc5b787ad06ea1de410484f111c6229c30586091a0a1ab467b407985c21a3c36a8091012e01e45868b0b15d629ac5838af515c21eac3a1860b09e20b4a03cc2e10d1e027420586d50d3a03941b180f31b2235f46df8bbb1b6613c43d583930e12182c08488af1a5a057403a8079045e30e452686bd018603e2079c363062a1de446c88df26ee1fc442380f31b6a2edc6bd87430212465c8bc843b02c903ce0798bbd07261d0c305878e81e70d8c18a8109078204c417a855b0682464a072c09d172235646a38d531aae34fc1b687ab0c161de427893df03b9025e3578efb046d0246347840b0d3a024435681bd1df6032c2e581ab0332025c0848b8117762cc45c887c11771025e5858a8b15c22b543e08b0881231a3c0488a6b0a3e2c1a048c68f013a102c1048091021245dc8cd919522de025c0728dbf1ab20d0409840e5821208240728743068235f421d823e81cb351c6a9850f1a7d025e1608337045e35641cd8caa81232ef41718393172101fe372865e80a70cbc0294051961a2c1c3848ad4807b0b8434786d5065e01f429686fd081612fc36b86db06621cec64686490c8200f400e805100a70c7c2028236803b0e1404881e10fb203fc09f8001003a014a028c52d05c204f404e8051012e01fc0728add15f605e40ba817b0b9e2be2072c0970a5a04f404e807f01ca043c1b68315017e03cc6a580f702ea05ec2e78d9481ef35d40f3843b0862))))) (q (q (q (ReplayFast.packedGroup 6 0x26944dd89b31356081430880858f5a0b3a02bc0c70afe015c491820501c5015e2768991130a25441b38177053500fe36c80da80771b643bd84bf0dee0cac028800900aa0fbc1f9869300760214088803f0cf2141425585ef0efa0e94257405586fe09fc056834f0ece022c137403b8ef61a4c36c86f70e6a45c402c83ef07e6014425f832b0136039c02b867908b200ec09184ab0c7e17bc91d403b8db21dec37b869307ea0fc425f832b00a21cd407380570cf21164049805910361984002837f07a60a5403a809502ae01542ff80dd0f3a185c30d876702fe0e840b9803b020e13b44db89c51376242c2be80f280af0164028877b0d26206c36c86f70e6a19841fa83f1000a12fc1958673016a0b649b48075094602540ab809300ae17fc06e879d0c2e02c430d81730ece041c1d080c7007613b44db89c512161614079c5e5097900ee4918939124a24c449a892902aa00ea073c69301ce19e405a936902ae22a43ce876681cf0fbc1f8850508bd026e3bd869306fe039c1a2809a81cf048c1468157184a185c06e409b80120dfc14a936907a60b4433c86b717921e6465b848080b30fbc1f883f3097e01441bf86d90ef61bdc195873d02ea03cc34980f501ee022c43680fb01f2016404d866122e21cd433c8123015a117c2558345057600c42eb863f0bf61e9c34e8bc91fc6120408380a901ce1dc409888e112724f9c36140e7938a039c48540fb86fe02d410f809a81170ebc04540598db21dec37b84bf065601441bf80f30d2603d407b80f907e20fbc05c800b000a0fcc436809b024612ac2fd834500b103e6005800907ca044401f8edb074a0ec40d3409b801600241e983a507620a5404d81a681ef0fbc1f9877b0db21d9c25783510bde048c25540f58ef61b6437b84bf065601441bf80f30d26002c00285090946141407a8767095e0d4c1a8819726d2044402ccfe30276016415740f58d2614142518651065603d405a808b046503d61958797075e1cec4368b5281e71dec36c82dd01be02b43b587670f361e743cb85bb01ca1944368873a81cb0b1436a40e3926624ec49a892d12621eb42f187710c1213ac46240c38ef61b643b384af0bde186c0d085cc80a301443bd86d901861d9c64784ae818701449d280090ef61a5436c86f7097e0cac0e383c30376030c06f82d71b39030e25f80510db21dec37b81bb0fc21a5428393a507e60fbc3be84ab000a0f0c3b5818d01864e34060823681870cac3bd86d901860ea4071876680a31b643bd86f70d2a12fc195805101861d9c1d580e38e260c2a061c377073e06241da82328127165404984af0e222002049c5ef0c2a02ca028c4bf0db21dec37b832b0fc21a549d2809300b60142049c3f507e20fcc283877b0db2030c049876701c6185c05f84df0d9e037a071c00901ae034416a82808127141c1f983ef0bde12ac1fa800b0012071c30c876101a2173404981a6818700242578fd1038e0ddc1d280d701a20b54056405b87ea0fc42ba859526561c4425740518fc21dec34a85070db21bdc061805122e21b2c39a923b0bde02ca028c7e10ef61a5428386d9097e014417086d5017608dc357876680a31b643bd86f70fc21a5428393a507e20fbc05c80050452016c02840b98b3e117202dc05900b620ec2d1815680a34e941fa83ef000a00241f987e10ef61a5428386d90dee12fc19582af0fe602e42f784ab0b9a26fc02882fc81734e94005800500121f843bd86950a0e1b6437b84bf065612bc7e88377074a0bf4056813b0d9e059c0e480b881871f843bd86950a0e1b6437b84bf0656038c32080c30e4a1cea071c77b0d2a1b6437b866f046903762578fd10f3a062a050c0a10e8a05540a78a568187190411540bf8bde185c9ba40b98daa0f4c4e3835481631dec36c86430162170430c876702fe0ddc9af865f04fe002434a86cf0da6271a058c641095e3f443ca817f1c1a1b4c1278678813b0c2418380ac812f125c0e885990825024600180330849021e0358126810716ac9418f8280f3474403884a7261e0f1463880ab1dfe17b40b7401980ca00643ae800c80ef0d3c056405387e20a14006405183924e32024c445032900861fa806d0266003200ec2e10daa0124029859f0b46166c2ca857b0c82007434e832f00fa1ccc37e84bf0d361b6c04b8051004201e40438ac715da2c4451385e311b2238c9bb80911ade01dc55b8083161d02463d586bd16020acc15a8311040a0804546408785c201e434d857b0c82192434e8087193634246c0836b021a024435e8da3045e0acc69880ad013a17642f28dc31782173c0cf818d0396357461e82e5028e44e204ec39709d6183c18a82090f560c4429493ad10921fdc17a830102c1024618a810d06d608243d5857b1ade01dc6608dc306260e6c15e85d909c60f342b7889118b614e421c81f8810f08243d5857b05c2178c05f8c7d19ca0dcc3dd88d911c64ddc1888cf91ade01dc6528d0701070e6c30287410f1d01e66e58d0b017e2c4a010c07d065e012400e82e10daa014c2ca859b0b46167c39980510c8212fc37e80970d3611f421286db0af6192434e87270d7e00846b7822f05660ad4056836100f202440418087013a363c6ea8d131b5e172c086860908ca030c203409d84121eb42f187bb017e02c44718cfd0c120b6a043ccd9017e) (ReplayFast.packedGroup 6 0x34940728449163615b412781e90242038a0f6ccb5243103966a08d250c3a11141198fbd0cf60b5c358850101ca0484252840a83d748f46ed81e683d302740568a35046d079e867802b234d061600b818483c300b491941dfa47a1a0c90c41bf87b216320b9cf3924650416014923281cf06fc293817301ce4ec2059c56b0ad2159429d8105037602ca0eed0c7005646720edc5010039076627e84888137026c85541d583b206c20e8c62303b507069de900882cf11cc261816682f313140bc408f836a48d2021c2df0a12023c02180fc837f14ec36d8522820b1b6c9dc85f90be204120ddc441081613f46a241838306050203dc44500f5060624a848e824f02ac24b84a703024c3c2398001083e0742045c4a108a6005420740879fc20094830403d837e06ec0dc81270382022c01e808703aa00ac864811721d5075626781f1007a14440e08703084610a42a6808b07e6467c8e78fad11024c841fe847d03ba11ca0e0c08b007a14440f884cf010e049c77f81c1094e07843818b4503021034223934b279107060458eff2386021c0e040cb83aa0d32045c5b303e2021c065808b03be0786267849708e5022e06581f1099e021c0f0808b0e0507861c081df8d0e444401591e28117049c01e851103e218542e7864b0c92133c21181df0116118a0efc1f1007a144430a85cf0bda133c5a284710376104a0edc7191df5032e065812780de049a065c1f1010e032c3438129a79e46b2065c0cb07ee133c0ed847308461c0c282812883b700f428881f103b6173c30a870283b700f428884cf07e618fc0ed8702819700f428884cf07e6032c239870303bb18540edc7c91991032e24d80ca838b00aca0a40cb899e032c21185930e05032e23e803d03e2133c04384230e0610a428280b301260a5c1fe886310461a1c065802b022e4412065c687237e41dc139826723b100f601e81c503e2021c065802b0d0e44aa065c68723f500f6267803d0e9607140439408807b00f40f8812700de032c0e287030c2a173c32583f7099e108c094c593011603d4231403d83e2049c03781c50e0618542e785f10bda133c211847100e201941f986930d361b3c14a803d0961032e0e2812903e2133c0ed84730e06185406585ed0156477a0edc3e30253021c0e281db092e04a20edc1c503e2133c75684730e06185406585ed01564b843439292838b07c426784230e06164c2b58569038e11cc2da81c50165071e24d84910165071628588a2838732c40e18343067e488a0e1ce292429070601590ec837f001c09341bda1da009481441bb8002049a045c4cf179209e4365808b03760cec19187550d26124424d8423089602ca0ddc4cf04f20fcc38187170cbd022e045870281ab03542228c588367125c0408412835b118478293b08357003c0c441a58a62157a0d0c01709fd067e1bb935e83330e840ef4197865a01340b8419580ce035a0b7c16f2229064682380252229063e0d1823283170184249418987e62e220becfd308f2126c059417989aa02ca0bbc02521b505ce221871a82df00ac8f3416789a602ca018c031004a31bc85b41658056475a0b1c32d1e31058601591d482bb08dc6418c3707a60c2a0acd0ef02af00ac8e2415585fe232a0a7c02b23c1052e343868925b5052601591b0828f19fc8f141438d024a5a09fcd6321f904ee80d802521b904ce0138fec82630aa405641298056442a088c6f90dfa166c70640bd875207f201ec3d9007900ce00a8d77088e02f40198422821f38d4002410d8a862c9a085c59f070d00d632180348213319c201401987e6006200ec66f0039041e36b9020820b14ec1a340fb8542369207cc01b110503de30b8d8881eb004c9e840f386420c7a073c5ef0285038e39886d70dee0e0c9e640dd854226c206dc2530e6e19da063cf5b0465030e0a5800c81730fbc9a340b580060122058c7250e422dec26486210b2a02ca04dc2ef21c9025600381508127187430f86bc80771dec01d408b8c3a187c35a40858a021392028c0d109ba014202dc117228501662a18fe280af1e043b340558a5a0012028c4cb016500ee1d783a10ecd001600293a480171dac30c8766800b12fc028837f0db21dec37b832b07e600241f883ef07ea016402a803b0016015c002854d00b60f4c095405b86561b64056817f074a12bc392873b0c921c2a02bc76b0ece18642e686490c9617bc39d86930f2600fe16e86d48017090405c40058db21dec25f86f70656014402c83f507e60dfc00283a3015a0b7434990b10185001636c877b097e1bdc195805100b20dfc002800b007e076c34982dd015a0e940b986d90ef61bdc02d8057136624d40858920807f1b643bd832b00120154005936907ea0fbc1f9803f095e022c119403f8bde173432184aa80170dfc14882fc800b00ec36c877b097e1bdc19580510012015402c83f500160fc4002837f05f60d549af83d3074a0a54257803f1036128c09d80930e4a0cc201fc10707ea0fc402b8595265500ee36c877b097e1bdc195805106fe00ec16e80ad115200fa02bc94d134a26ec4d98999137a08143098084807f12fc028837f00760b7436c877b0dee0cac0048055007e0a5403a80ad071619b436886cb0d1e1cd48b883f507e21cf43b587671b0618640e388011cf603947f185d70be6041c0638057129a)) (q (ReplayFast.packedGroup 6 0x32d462082ad02a205541a082ff0472000417682ef0c5207ac89f87fd03062d5a160c14b027e0b02041c5310682020a0a5c13f0596052a16ac3f105aa197c34380f50db249e216dc0f523690b2e1438117027e0b2c15dc6870575052e948815f0db2052a16ac0f524990b4607a92628597045c8e3410389b6040a160c27b08da4422108c19304210a1e09f82c103264c4c14342c1827e064c97e8683254609ec143d11d042300ac8f8413f806604fa009c3f10025012e1f893fd264e313c108804b0596109202ec44f04aa16e402e413f827e4c4c09f827b03e20a7202ec6c5089e3e9c02e88dc847b001411e80f8835b1a14340930680e73ecc116828300e504fe07a81f1027e1a141459104827f07c409f8287035a045c34291be835b27243428689022e16a40c9828507e2473ca0e820d196a0ab462081ad20ee0bfc11c84ad09060b6c0f5428783260a1c342912a850f1a140c9802b23f507960c98572827f064c0f88dc105aa04fc16881e50d0a44420f2c6850546478c65a82ad03ca0bfc184818f1be60a1c16042d583e20b5416e8685257d0b760c98dc105ba00ac88784f322210b7634291e284530d3c156822885b721c423542d7847207aa16ac1931b76442a169d0530cfe415a168c6850d024b92167d017004e46ba166cddb0539052e3418687029600f4972405d84aa3a1c595874700b9004e034801281870a643b940138026030a164c6890d0e4b220fac29b2499031618581f503610176062805c858f1a0c85a417182c605c2153c2a70f8e4a92162c02b200d0b0e038833883d72054420821903d60baa160c33304d10afe343924c857b19fc89242bb83e247da15cc68324a90ade900868723950ace33f8683239d0abe33f868321f50a9e34392a4854b449433f912085471a243429298853b1a24340868525690a6e344868524a90a5e232829685331a043429280852f1a148dc42938d121a14326802b239d0a4605682a7031d0a3e0158c0c851b1a04860428b80564762140c027216909fe34290c484f31a24342928c84eb1a2481a422b804a43b20d0c0ff0455018603081a084cf03fc5a5410b8c82042a12fc4970d35062e07f818a835b32d40d68318810b02146a0425d9ee6431212cc025206104ce09990b8849f0094813424191924e72018c0311fd608fe01590028207109c35e80930f263322010c103004108f62968b488077019c01d41438d12050a117c8891f9d08ae1a9822b10d90106433888908020ffc28a85170c02176c2bf84f1008108ae54d818b0b820eb2110c0050ef6215c349403b87de4d5a005c77b0db20d4c436800b0ece1e9c36c803a821f0fc469c40f98db2043a06cc01b01b203e210fd217007a4872109c5c90e9a0d4c43681b70d2209d41d78768840b03fc19c41fb8a620bbc9ec41efa1be00f487241eda0fe00f484041838a5a144c0c1419da6f6127c41f8289033904a600b818881ef005413b40e78a920012059c2970fb901ee05980e703de01ec09480b301ee07b41568c41196a0c240198c3307b60b640fcc35904d107b609480f7016609ec082803303da1a0486941ef825203dc03d80e303de041203dc129020a01ec0f7c68503f107b60128685202907a6156815c82e74c9c6278069064207a203dc07b025202cc07b810502e6194a0f4c2650615076e0f48cb480f703dc059812900f6076c07b80a708ae07ea0edc27b016501ee024800102a23504692861d04f6139403d8d5a82e70ab4019815c816704a4102407b80f602ca094cbb501ef04a4082817301ee04a609481ef0a9e115a07bc1ef025207b422b86dd082a144469980f70f263b2415a8c5d0d7a1adc26e86cf076a1e043b380ed02fe17340ed8b7b063503de07b810484171dec10f812b06aa1a6c34a83db1a3d07be09481ef020a272411541ef820a07bc0f88220841311f43a841ef83e2084a094c1ed02520824082820b0d0a07ba10bc2a51a9d082e082820b042e00b4117827b03be4342117c68104be434c090c15102421ec2114c349031d04a60828129045208ae342923884530414109822184421a0491b422182a200249d2421384260412094c1f1020a1a140b9827b0251087e36e8731021e1dec37c88a91b89039e073827b08ad039e13d80e6842f1a2439542138d12485a0f6c10518ca07b4342924283db07c40f64211863a0aac034932705be1dbc006420d80c634e2105c02d21aa09ec344921e82ab31040aa8cb4841300bc8d1420784aa0d6a102c173020907ee3dc90cc82431b2c6a882ad024236ac6418269050e02b20f0c1e1196907e691c81ef805e46b207bc6810d124872073d0cd0056469203dc4450a7601ec6a080f7081502ce05980e683db378491a41eb866609c413441738d0a1a2491041218d961d7c3ac8817272d04160908173020a48fca1c8687247a4864a208283055a345c00083890459079e1f7936483c30ab40f34105820a0fbc01b8173247e50e4343923d2432197c156847b219e04840f381e103d30ab401981ad046603ec61941e7a72e07445e44121824205ce5da8105820a27240b94105820a05ca0efc0550771041608281df03d607c4a1c41df87e24e9491f9439035a1a1c91e9219055a4e5a082c173020a08dc0f38ddb0556077a082c8dd202204141f893a5024348fca1c868703da48f2071c7310dae) (ReplayFast.packedGroup 6 0x460419f82ef05d2210c04081a525a507a60ee81e18362060601782b68103294c01d8497030202040f041dd89ae0ad40b641b18d3a3d4401782b2830301ac0d884d502f20604a1941b180d600d40c08476835308cc61b82df01a505de217843120a105b6661819481a301ac06884190f21056e014867f2019010e0698043046504ee0d8865b0351028e34e80a2818723247ff40a38186064c0728ffd01ca030c0c980a30dc204ec034858b0556153c1a7826b0d0249ac2e18ca10f221a4426a94108277030c0c9813a81ab190c0fe40c3814607c406180a301ca0354340915524da4984298811324d606ac83f8683249601c410992070abe1f9c0ad933481ab03940b680c3002a04ec06a81b88277039460e40f780de03da061c0c3027605da0cec025203104ee34081dd018607e405181e9042a01c40ce813a83d3077406181f903d201e480f41e9804a01e487040c7818e0b847b641dd81860774341901683bb00949a940c384f607e437986830d024932051c0a301ca064c0f440a39b8e19fc051927d018607ac00982b900e203c4260809124d2045c8df40a3818607ac051820703b902461f8844701224d5a103c6f3002507ae120867f03d5081621184751ed107ae13d80c324aa1a24379927882db1a04935416b802a01c413b414b8d1249aa051c0b50146030c0a5801303d60fec0a2414ba3a2004a0a2c5bf00da03bc0a280dd05523c3c0a680ad089a05aa061c0e503d1028e05180b50d0a409c13d802521d1028e0a58205018602d4036827b01de05141f380a3004604ec0dc925b0226495a051c16d0c92028a09dc02300a604ea102c205029602d41038215a03e009487042118c2e172a103c06d024d081613d80b4829702d4072901d04f6359a062c14b018907e60728bfa83d73e9c103810b029907a633f927282ef05dc80c4127824e4c3c20480aa83cb093c87441e188aa102a09fc02520490396072827b18150486343926881f7237419282550cf50396016858e81ab000c00381b304ed033624b930f078a173c324864b0e0a0cd205ac0b505724a0205ac6870cfe4942025c02f237d01266e48ff4803703ec06a8049003634942a68d4107ba058405a844503e2012c0428465004a048417786890d0a1cfc688888b0a3223a428a80e50b4a01ec29682390816074c1f682ff046e03340f090fa824303ec02581f101aa0f743428027228d03560f880fb08ca0484342813f01aa09ec14e413f8c9a076c8dc4121804a012e07d8465009607c434486850d0240d482e81c103b503ee090846500960fc407d81f10cbe09ec09f802503c3078414b413f87e2197c0f0813e81f70fc407d86890d0a1a0432f93fb03e219c446a40c580ce0312090c465009604840b981e503d21a14232802503e246e20f2c12108ca012c0f4813f8d021a140f8905c824303ec2328025024207c4166403985de14c401c412183e2193207dc46500961a2434281f12069021609f812101f602140e0c15102c30004024408581f604fc090846504f634946a0861d088a0fc47558085081601fc2ae414b8b9617cc0d3413f827e0484232804b029609f41568c41196a30dc18483db1d2a0b6412681f8829704840b0827b029503ee090825b01f50586012819308ca012c090827b02c23fca0d6c0ff01710586232804b02bf064c01590088297064c9b9413f827e04840b98193004a052a09fc19308ca012c0908173038103ee23280fa82431a240c98465009640bc01391c881f7004c09f801301f6048413d81930297009c85f4121832609ec7f940fb804a064c1f880fb20b2197c340905b0242078207dc19307e21984340905b196a0ab42638c371ed203ec9d281d10cbd04fe0c9902f004a43cc3388f088027052c0af8013250e052c0f882c8820b04fc0f240138296057c009810504fa4b1c33f81f12591057e07a86890296057c0b0801300f609f40a58f8b02960a3a0b0c14b21d6052ca05415fa62609ec54e414b81ea03a6019814b04b6012c16a814b01d2012c0af902302c21a1c0f8918a82c3004c025810507e20044527814b04b61a1c32f86d9281e19320afc04b02961a1c0f892da829703a4009804b029604141f8827d02be4e94061415f84fa01b410283f102be408c8c493a50cfe462a0afd2d90cfe4e9496d414b81d2004c025810507e24a44926902322ba00445278b4281d3012c074804b03264a8c0af804b03261a1c36c92fe81d3064c108827b2239012e019804b01d21a240a5801301ea01ec0f8829b04fa0a620a5d023002603d403d814b0d0a1a040af86d922ca09f48cc414b87e2004c07a807b03260a140088339149e01b40f8829281d3004c07a807b0d02057c074827d23c209ec015910c81d31b64151404b802603d403d80e903260fc4344868526ca012c956413f8d8a237438a820681d303d4009807b027e4c4c074413f802601ec0c9868901d209f4879819304fa119a074c1931e12002c0d6405d80da16fc09a80e88097064c13e806d01d204d473b81ac802700cc09f814b23aa07ac025925900264cda025c1eb050e04fc0a592bb022605d410a8161220201740254161827e052c0b041eb827e052c0f580f524b107ae09f814b042a4a1c34192c70ce250320a5c287027e052c168811705b5052e160814b07e20a1c09f93a5022e064c142941d23ee))) (q (q (ReplayFast.packedGroup 6 0x1b74699824d0f260ed435e878101da1d9c05f80f307a902a6001809f98ba3b2404ec6d901f21dec079819f0d2a1b2c088408980d6317476482b50006022436e8d33013309343c983b5009f1e04027408980d600340018069056a320c0338ec918ba033c16f813b0b76037c0d38bc500760206075811f03c61f82035c00d1dda0034017941880d30ad4661403f84be00fc99d405f8aae230a006c753000709ec02f800d000600d48af405f800650f2028c0a324f5000e13d8002808b028c9334003800607d43798002803f028c940400384f6000c7c48045003e000c02f8051001a01a476482ff1a4e18a42ac93c680d301ec01780ff18ba08e476482ff02f9017e001815c808b000c0e9401f80063e2400181dd1c25000e13d800d0226007c001928f0226359200fc687003d010e01791ca8007003400181b2803f003408980030366007a01ac2b51d92026426b83e9033638ec05e4023a5120214951400d801a09ec040400d806a010c0068023030a004c0fa8069189e017c993400d8086008c0c2800d07ee00d458c806b09a250040088423040a11d410b80fd071e034c15893148087010c022847b1f12010c022847b011200bc9fa4089801a010c01a804500f611ec04492c9022e47da044c02f2845011613d804480bf099403482ab196e095c04480d5082101160e980439632010c011801104f601147a886870cfe05e2022cf5103d600a482e401f81f64b52006c00d0ce21bcc13d81d2801b09ec00680350046007c05780a906ba011434e82b51d9201ec17f868700be3534942405f8b560d043148df3195a18341cc829f106a202c0a981f2808b008c00f81d2801b09ec0068d27254100360118035013a007c00681d31d92317403d82ff0472056c19e82eb10724cc43449333212900361ae80af00be294c00b800d038636b44c7401f963209ec00f8011008a4a3c0149028808b1a1c022409d8046027404f827b00260b3c34381c6813f2c648e8801f0242492204ec035004602c404e809f1a6602e45ce807b0d0e07a492540b9804602c407292612496007c58c814a816311ec03480e50172498204fc023006a027404f924724a6492c901855701ca377c314409f80461a1c04ed27324d2039400f847b1632071c92a4081a87a457c026c0431631011602292d4806b09ec01a915f010200d613d80350ce2074c37980358046019c01a804d026e0fcc13d805184f20b24943404d806a30c48a44035806a153c0b98035809a008c01a809f1a66019c09b865d07e600440d880c1056a31740c781cb00ce0be408681390282065c2f6818b00a10136033809f1a6607540fb8023006a04dc0eb865d002206c404e82b518ba063c0e581af06ee0de41be8139028205a402680d303b21a6a04ec7a501620bfc04e81cb035e0ccc1bb82eb028221042968889043a3d1c15b409f806a019c011813707e60314033813707e6074a01ac1b1004606a404f8d33006a088c00b81c907e6084201ac023006a030415a8ec918ba065417f8239031a04f417682e710724cc40b6821b17f505b63ea8d5e827b0ad4641858d0086172c32485ed02e204f2060c1810439027e0d48023035a088c1f9809f01820ad4103409f84460fcc0e4801700ce375c04f816c835b06c40d6821d036207840d6c2b503f106a61128067004606b40df82031a6608cc0e982b51d92317461b81a907b60b642658357035e073425583d48467019c6998217163602b40e581af06ee0df43f142258362026410e8099030106fe00b81c9153622a40df4203836207e415a8202843b4a7434392f88407078410141b184f606c2108c1bf0462172c32485ed02e2099a0c5c1f70b95058e0088163064e094466587f50b320f2a060cbbf0421027e0df818b046203042e585ef013d06fe1ab8377037d081e11b8c83128a12cc1d4818a806b185c01a41f9846e25141d4819580ce06540678257046507ae34190ca8047008c2a781730045056e0ad92c48047008c0f581f58ce20a7433882a683d71bcc011404b85de1a82011c02300963e220f4c0e524aa491c76482ff0c5646ba0eec689178d071e344927882f300a4818404b82f2012c0ee8ec918ba0bfc11c81c683bb008c0e9c29d054d071e017817da382074c89b417980460576017941e82b700bc8ec40fb805e478a025c02303ea1a1c02540c5856a320c764806702da0c2c25984dd07520312068c2b502b9033615a803b02b9020658c80432879008e8d48022808b00bc014900c80472c640218f511632010ca1e8b190086008c0228081019a4acc343930a819b155c0f481f9044a0772040c0450046020433f8683256d02062ab81ea808b008c040806b0199008e58c80431ea2020458c804307e6081c0119319030200bc0ad4023842e008c74388dd05620c2c1ec80fb052a116c022806b01a213540bc817d038e17c434d4207842e01ac529930f078a125c2e785f10bda4cec12f840b052a19b42584203a3d6009c82441f9a55e1a1c98441eb8cfe1a0c8b292b1044a4a620f0c02f0052402a040cb19008606c404081e124de4bdc96192f9253a460419f82ef05d220e4998821d26c609cc82481ab212107a69728687252d07768b08687233102068d48080834b0bbc298873f0abd010e03584d7056a010c1014081836201ac0ee81e925e249bc96192f9253a) (ReplayFast.packedGroup 6 0x1fc0c9800f00e203bc07882a9099a012402d807525ba0a1408780991e1e425c9b0918f05de051492081ff1cb6092203ac19300e201d4142810f013a19fc84c409d832601d4142809926c219fc0c9807500e20a1408780f101de1acc01e80c723260bbc0a292431cb606d45bc869f16e901d60c98dba80b701c401e8193001e016c03a80a5013901d6038819300ea408c142810f013219fc83740758cfe0fec845405b801e00f40c980750152028481182850132051402d914e815301d40c980a9050a026433f9023028a454c08b9146815300ac0a340a5a0460a14087809920d9028601e814e813b0fec8444049804a0122047c2850251012601e80490cfe0236015900c80ff003c01c80e9011a023c6928d410c3a0fc40e084e5037601fc224408d807203a4007808d011f009481686852069023600780e9004a023401b801a811b02241f890530f92076a044c67f0d02415a01cc039007a031c043c3f101561ba499d406b8a2e151c2d28166801f07c4035800f0ea61a2488940818d9636ac06d81230dd501ae0f8800f0ea600ac11d403f81161dec01f406784e620544128841266609841758239016501660129042801f003c0f890fe8063004c018405780260672003c00705e2126406c8478801f4d2400781f11ff9012e05191568047028c09f400f801e015c3a981590326008c07480590096408c11580668097012c84f405981d20162033c1932052408c817404b804a3fea01cc161024d0086012848c801f07c45da8057001e0084033812f001e012c04f81908043015c007806700ae31940258021001e00e46d4802500c6411c298872910d208242004039a22a3fbc831803900c6327a025c00f00950086007804b00420204241806b00f606dc13881fb032101ae1778bb30a620642010c021010e0202025cfe52149003e035800f025e06ac847906b013e421a007c06b001e45cc88392cd210e0bbc03187d7041a136405483eb25a612d44bb400f80d6023c04e808905de05d4046800f00c61f5c10684d901520fac4bb80a125ce444c2988729193e012c4bc88690fca32bc2008115016e11f40bd8969014a098c4b840a185de1b0405040a9855a08a413740a187d625dc9099114811b05d4846808d211d0276835809d11b601ea04ec175041d023e1fa820d20d60bbc0aa908d0d024242035cc6500d601c4109808f22e648ac1778c9f0fca015499a408f8426027404f808f0db2084c03a80711cb606e4002877b025a39dc382854b170a0bf408d91e70c820f4446b81fd0141027e0388632813b084c107406b98ca01ac8b9808905de4b349678175011b16a411e406b80d6022603d886d055a002c2df813480d705d403592e722f614c417793350fca21046f780f880d7021c241806b22f9021e17780551765016602c93d500b240b2036c025050101660f3801a80af039c45b806d00ae0164044808d010e06f41f880170312088c03d8117279102360098339035601bc8419079022e41c2044c0230252421202cc8b700da056402bc1f100ae0162033c089220d0166033805881034114012911280b3023485d4057887e00440dc816f00ae045c03d81a100b1002636c865f001239dc06e80ac80af00440dc91e520e6311c02b406d83e2056403681f101010266161801281030204033801103724532040c0810ea6444a040c081011b00948024081802206e48f2406d80da213400d406d916e01b4040843d08ca00ac88a811700f621b4156800a810302048ed4089804a40f2040c465010201ec43682ad00ad01b6044843d08ca023403d886d06a6019c154806d026a04dc0e781cb04620802046c1172715022685d91db08ca020403d806d10da0d4c0129005026e04d40e781cb04620eb2040c48323ce01ae2d4805526990086010812f00f501a601591e480cf00ac61040598056418a02bc68123d5013668886b703a21ae2021cc65000500d60c980351ea2349c33f8042806b064c7a8802f2841003601a804c8007000c0f8800c8077009c8e3400d84f6003200ec02f200d003600693490005003601d800d003900ee01d800d00ae4bc434092e680af00ec609803b001a3c249bc401d856a320c62e8ec900061b6432f80050ef60074004805700d2033c06b82df0a06037c070876701121ab40c3811100b21baa01dc00d0006019c01d82b51d92317400ec6d901f21dec04e819f049a1be4366801c80cf000c006803b00ce015e15a8c8318ba3b2436e8d33049a1e4c02b40679d920ad46418c5d00ce01a4040403b80760034035888500760034344806b8e1a4a6a01dc00d000601ac01d808d0dba34cc04c82b51d9231741268793076a1af43c080ed0ece02fc09587e08133082c07c408d8006027c001807b0b5203e40028bb5115214b409585170fc2220423e93210802050a01dc00300761b74699808d056a3b2404c8c5c80af1b3c1da80df00ad0236057806a8077019c001800d00760ad47648c5d00d2320c040c0cf05be037c09d81a70b76022406880cd010102269cb86cb1d0e1d5c34a808d0d2500ee03580030152022401d805502861a0495983b9255d00ee01d868102f102260448002815f00bc5c640a98d1201aa044c77b0db2085c0448237046a0ac412980df100a3f42044c77b0db2235c06f8d8280d7000c006806b056a3b2462e80890152)) (q (ReplayFast.packedGroup 6 0x4d9400e846e802b22cc0014013800201ca008c1930205003e13d80048017010c002400380060012004c6830d12414a003c0070d0a09d2003d0570d0e40b2002c011000a163c007400598ca004400a800500560044009800904fa001c005912b0d0e43ca005c27d0c9a01bc00d81a50041001e0078013000e0044015800500121d4c3c4800b04aa1b2c31880810441002e13e81750e7a002c37a8113082a058c00f87930dba013c51f8290803f007c344911f03be448a00fd0f503be43e2005c2ef0a6211a43b68e6f1cd60102004c00500560044009800f001200c4005936f224d002e005801e804342bc343909e8017006c04f8b988013003c00980110056001400488b90026001402e800a8013105403787230e9a17241098fd309ce18940048113005d002600d806f03560fb2002c011001e21d40158011001e00140048789004201ec08b802104fe42f2010c0210046432434390d68047045c85a868721890026008800f0f12004401580050ea601ec00481170f5d0026007807b022e0044009841518820ab465a822900b608e413482ff111209c410c881111821b64011805f218500160158011000e004c0078005001200c614b82a480131e24004801f855e43dc34391328013044c1f98071003d001601580110026003c3a988b90db2001446e8e87074e1dec46b8008800b03e40028333069e0d2429681a3115610bc1ff88691086374a017d1270d0643ca00fc09f026e007c84e402b801e001c0088b9480370fcc03780ff026d001e0088007002b21d4007400798ca003c0088789001e004c00380110036005413e8465118d0056232801500f61a24017802b00b642d2015c5a910e222244748517083a14b4015846a8037003c0038011005e0a32003c0070022004c00780f70cc5001e0088013001e006c00386628037004c008801500624474019801b21e61a1c5da912a8067029c0b590f30d0e00fc89540318022003c02286630026005400d803121921a1c5da90d68063004c00a8497082614b404b808b07de003c023833d0d0e00c401980390a8e0324444816700ce16f48344033a0be00cc117806680631a1c1778fc70e7e1ed40184047801e004c00a802f003642d2022c011001e198c009816b008a434c34190c8808b004c007802f02d6011483290f704e61a1c19e89db2266039c04d4045802605ac1634039892e104c296806a806f1a1c82e4033a15e079c8564031a0d24d948334023855a1b643c9824d063214042708617012603b4083807d0e3d007e84d90a9022e428a00bc02d00523fe2009c011104e003a008c02d001f00447fe80110026003c02b90da801f003c0088013007a371a009c1930022003c0188017002606ac01e811d003e0a1433f9266802f004400b8023006e1a1415f40238022003c018806302a2008c87280390145008e008800f0062018c0a880390045005e018801100660474032819303de4374051801700a500ce0c9811d00ca00f4011801700a6052200fc193007a047400f808f24d100c60088031008a004c0198047007a4fb434193e48067064c04c82850066362a023d0d90d0607ba022c011018500c6008800f014600c4009803d03da02d4051803d0096064c028928101e201c42608091008a020c0a2920c806300c43428037801e00440f24031802200c401e82148063028c09f90e4805711f420940118022003c015911b00621a1c8774031a23600c434291128063446c03880310cfe445a015c011005601a434280368073005c03180dd051220fc03080cb1681001e00381aa80630ab47488cb5188203cc1eb402b801e00440158687006100ae0088157006e0084008802b225100de008800f006300ac8f7402180e2054200dc0950371004600d8011001e00c4882803d1f39006e008801b00420094009823e804300f433f81648037003c145801180361a1c008801b001e1a24892803d0d0644ca008c01b001e0044343802500b1004600d800f0d0600440828687007a01d2008c0210d0e064c142803d260e408c8cc802520ba00440239245022e4802010c687007a031c04392e48037003c010803901d201e401b801b04ba1934342807f2046064c1429121214e09f465a815100b6055403d82ff00021ff45ab82ed0682060c314401b80f2012400d868521e1006e026801b038204ca00dc01b01c64432026d10903824482024d11121f607048994037807201fc074803700921a14878912104fa01ec08b90bc80930fc40249124806f013434290f12212448401b81da809b444487d9133055a32d461b8e95009901fe0c98085223901e634082bc8073064c01e8039050a01e487b9127204642ac04c8ff5007a373203cc03900f219fc87d407983264dbc33f902303260a14857809904b900e601e803921ee01e48864039807219fc888405b855a32d462082ff05ad00860078021004a03a402c868505890166074808c80931f2400d4021804204140248025020a057a024c021007a01fc007805b00b209640128049007a404c08b900a80eb009482e4059807a016202dc67f0389012607782a1055203c401e814d0b7e112c08580ad04a619ea010c1930092502403f8049007a064c007802100b64a5c811828522c20044023821f022e472a02dc02108a219fc0c982852046459400880472442045c8e74049807a) (q (ReplayFast.packedGroup 4 0x1c00580090575002e00480010076000a004c001000e002434186f3007a000c00993dc80131bcc0368002800f001c001800517e5001e00080030052000c0138003238a1a0c8f5800d000d00060078283001200041168ed5002a09140058d171ad604c200ac00f048a0052004c00f05060914a20826b001209b200ac17f0175004e013800280170ab468b4007804e009485d40058052000e00580050006003c1418125000e11ec1569441196a09f468b83890025002e001800f048a01c4a20828319be0f7c004c10100120664123800a80130a0c6a48ee8800f001404482d30d0a4172002c005000609140048015000e046200ac005048e000c141800b864e089a004c003000a00040048247048500260018005048a001c68b8003048a0aa41568d6b0159001e1a48076800b003c001c0070012000c2c380070012000c002800d006900260038009007a0064084800b002a40ac343904c802b001c00c800902120034254800700320024084800b001a1a1c00b400b8ea6001a004c00701ea1d4c9f18683006d001e00486890016001c0f8849c80130024005c0f50015002600a902d000e002c00490550036411400882c51fe1004615a80108037006c0168ff08037002445b904f18ba092c00d8bb5207d006e0bb805506e1005600a80f5000e) (ReplayFast.packedGroup 0 0x40098005000e1a04344846500061b9c8e291cb00225152003c003004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33856 : (runProg 6 (evenMask 217) (s33856,get4 s33856 0) p33856).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H4 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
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
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 60] [15] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 60] [15] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h53 h57 h75 h83 h89 h115 h118 h122
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u122 (R u118 (R u113 Z2553 113) 118) 122)
  have u117 := (R u53 Z2681 53)
  have u54 := (R u118 Z2734 118)
  have u58 := (R u122 Z2946 122)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s33856 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3452,(R Z6767 u75 75),(R u65 Z20 65)⟩,⟨(R Z775 u75 75),Z4761,(R Z7394 u75 75),(R Z775 u75 75)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5236,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2402 48),Z5994,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z3697,Z6955,(R (R Z270 u2 2) u5 5)⟩,⟨Z1126,Z4925,Z7563,Z1126⟩,⟨Z1929,Z5441,Z1929,Z1929⟩,⟨(R u53 (R u49 Z2693 49) 53),Z6166,(R u53 (R u49 Z2693 49) 53),(R u53 (R u49 Z2693 49) 53)⟩⟩,⟨⟨(R u65 Z441 65),Z4008,(R Z7120 u89 89),(R u65 Z441 65)⟩,⟨Z1376,Z5030,Z7813,Z1376⟩,⟨(R u112 Z2064 112),Z5633,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2999,Z6314,Z2999,Z2999⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4476,Z7261,(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1557 96),Z5131,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2248 48),Z5777,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u118 Z3193 118),Z6538,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3515,Z6799,(R u65 Z71 65)⟩,⟨Z921,Z4780,Z7433,Z921⟩,⟨(R Z1812 u115 115),Z5265,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2434 112),(R Z6037 u75 75),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z296,Z3759,(R Z7042 u89 89),Z296⟩,⟨(R u83 Z1175 83),Z4957,Z7659,(R u83 Z1175 83)⟩,⟨(R u118 Z1962 118),Z5507,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u53 Z2790 53),Z6202,(R u53 Z2790 53),(R u53 Z2790 53)⟩⟩,⟨⟨Z492,Z4100,Z7148,Z492⟩,⟨(R u96 Z1444 96),Z5058,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2128,Z5678,Z2128,Z2128⟩,⟨(R Z3047 u115 115),Z6365,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z660,Z4588,(R (R Z7296 u75 75) u89 89),Z660⟩,⟨(R u96 Z1600 96),Z5151,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2286 112),Z5825,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3259,Z6586,Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z178,Z3560,Z6842,Z178⟩,⟨(R Z1014 u19 19),Z4865,Z7470,(R Z1014 u19 19)⟩,⟨Z1845,Z5304,Z1845,Z1845⟩,⟨(R u112 Z2473 112),Z6085,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z334,Z3852,(R Z7064 u75 75),Z334⟩,⟨(R u32 Z1209 32),Z4981,(R Z7699 u89 89),(R u32 Z1209 32)⟩,⟨Z2004,Z5575,Z2004,Z2004⟩,⟨(R Z2861 u54 54),(R Z6245 u75 75),(R Z2861 u54 54),(R Z2861 u54 54)⟩⟩,⟨⟨Z510,Z4196,(R Z7181 u75 75),Z510⟩,⟨Z1485,Z5077,Z1485,Z1485⟩,⟨Z2177,Z5713,Z2177,Z2177⟩,⟨Z3108,Z6456,Z3108,Z3108⟩⟩,⟨⟨Z693,Z4704,(R (R Z7332 u75 75) u89 89),Z693⟩,⟨(R u32 Z1633 32),Z5181,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2337,Z5854,Z2337,Z2337⟩,⟨Z3333,Z6628,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3632,Z6889,(R u65 Z225 65)⟩,⟨(R (R Z1063 u5 5) u17 17),Z4909,Z7522,(R (R Z1063 u5 5) u17 17)⟩,⟨Z1869,Z5402,Z1869,Z1869⟩,⟨Z2628,Z6130,Z2628,Z2628⟩⟩,⟨⟨Z372,Z3877,Z7087,Z372⟩,⟨(R u96 Z1245 96),Z5005,Z7753,(R u96 Z1245 96)⟩,⟨Z2025,Z5606,Z2025,Z2025⟩,⟨(R u113 Z2936 113),(R Z6270 u75 75),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z588,Z4332,Z7234,Z588⟩,⟨Z1519,Z5110,Z1519,Z1519⟩,⟨Z2211,Z5743,Z2211,Z2211⟩,⟨Z3147,Z6491,Z3147,Z3147⟩⟩,⟨⟨Z721,Z4744,(R Z7358 u75 75),Z721⟩,⟨(R u96 Z1652 96),Z5211,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2359 48),Z5951,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3412,Z6719,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3460,(R Z6772 u75 75),(R u65 Z30 65)⟩,⟨(R u48 (R u32 Z796 32) 48),Z4765,Z7403,(R u48 (R u32 Z796 32) 48)⟩,⟨Z1756,Z5241,Z1756,Z1756⟩,⟨(R u48 Z2406 48),Z6002,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z281,Z3704,Z6997,Z281⟩,⟨(R u118 Z1131 118),Z4929,(R Z7636 u89 89),(R u118 Z1131 118)⟩,⟨Z1946,Z5471,Z1946,Z1946⟩,⟨(R u53 (R u49 Z2700 49) 53),Z6174,(R u53 (R u49 Z2700 49) 53),(R u53 (R u49 Z2700 49) 53)⟩⟩,⟨⟨Z471,Z4032,Z7129,Z471⟩,⟨(R u83 Z1404 83),Z5037,Z7839,(R u83 Z1404 83)⟩,⟨(R u112 Z2071 112),Z5641,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3018,Z6324,Z3018,Z3018⟩⟩,⟨⟨Z646,Z4516,Z7268,Z646⟩,⟨(R u96 Z1561 96),Z5137,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2255 48),Z5784,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3222,Z6548,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z3530,Z6819,(R u3 (R u1 Z92 1) 3)⟩,⟨(R (R Z932 u81 81) u114 114),Z4803,(R Z7443 u89 89),(R (R Z932 u81 81) u114 114)⟩,⟨Z1818,Z5270,Z1818,Z1818⟩,⟨(R u48 Z2456 48),Z6048,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z300,Z3763,Z7046,Z300⟩,⟨(R u83 Z1185 83),Z4964,Z7666,(R u83 Z1185 83)⟩,⟨(R u118 Z1970 118),Z5519,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u53 Z2801 53),Z6209,(R u53 Z2801 53),(R u53 Z2801 53)⟩⟩,⟨⟨Z498,Z4144,Z7156,Z498⟩,⟨(R u96 Z1451 96),Z5062,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2134,Z5685,Z2134,Z2134⟩,⟨(R Z3074 u58 58),Z6370,(R Z3074 u58 58),(R Z3074 u58 58)⟩⟩,⟨⟨Z666,Z4616,(R Z7300 u75 75),Z666⟩,⟨(R u96 Z1604 96),Z5158,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2313,Z5831,Z2313,Z2313⟩,⟨Z3264,Z6597,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z182,Z3569,Z6852,Z182⟩,⟨(R u83 Z1018 83),Z4882,Z7502,(R u83 Z1018 83)⟩,⟨Z1850,Z5311,Z1850,Z1850⟩,⟨(R u112 Z2477 112),Z6102,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z341,Z3860,Z7070,Z341⟩,⟨(R u32 Z1216 32),Z4986,(R Z7711 u89 89),(R u32 Z1216 32)⟩,⟨Z2010,Z5583,Z2010,Z2010⟩,⟨(R Z2866 u54 54),(R (R Z6252 u75 75) u89 89),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z519,Z4220,Z7190,Z519⟩,⟨Z1501,Z5089,Z1501,Z1501⟩,⟨(R u122 Z2182 122),Z5720,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨Z3115,Z6461,Z3115,Z3115⟩⟩,⟨⟨Z702,Z4728,(R Z7336 u75 75),Z702⟩,⟨(R u32 Z1638 32),Z5185,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2341,Z5861,Z2341,Z2341⟩,⟨Z3341,Z6648,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3641,Z6900,(R u65 Z232 65)⟩,⟨(R (R Z1090 u81 81) u117 117),Z4913,Z7530,(R (R Z1090 u81 81) u117 117)⟩,⟨(R u53 Z1879 53),Z5413,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2648,Z6136,Z2648,Z2648⟩⟩,⟨⟨Z379,Z3881,Z7094,Z379⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5011,Z7772,(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2029,Z5615,Z2029,Z2029⟩,⟨(R u122 Z2978 122),(R Z6288 u75 75),(R u122 Z2978 122),(R u122 Z2978 122)⟩⟩,⟨⟨Z606,Z4372,(R Z7239 u89 89),Z606⟩,⟨(R u32 Z1523 32),Z5116,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2226,Z5747,Z2226,Z2226⟩,⟨(R Z3155 u117 117),(R Z6500 u89 89),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z737,Z4748,(R Z7364 u75 75),Z737⟩,⟨(R u96 Z1656 96),Z5215,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2363 48),Z5962,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3424,Z6736,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3489,Z6785,(R u65 Z63 65)⟩,⟨(R u112 (R u96 Z822 96) 112),Z4770,Z7410,(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1762 u114 114),Z5251,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u48 Z2410 48),Z6016,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z287,Z3715,Z7005,Z287⟩,⟨(R u118 Z1140 118),Z4933,Z7644,(R u118 Z1140 118)⟩,⟨(R u118 Z1953 118),Z5488,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u118 Z2780 118),Z6188,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4056,Z7136,(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1420 32),Z5045,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2083,Z5649,Z2083,Z2083⟩,⟨Z3031,Z6346,Z3031,Z3031⟩⟩,⟨⟨Z651,Z4548,Z7276,Z651⟩,⟨(R u32 Z1575 32),Z5141,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2269 112),Z5800,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3236,Z6570,Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z141,Z3536,Z6825,Z141⟩,⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z4833,Z7452,(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨Z1822,Z5280,Z1822,Z1822⟩,⟨(R u48 Z2461 48),Z6065,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z309,Z3826,(R Z7053 u75 75),Z309⟩,⟨(R u83 Z1191 83),Z4969,Z7677,(R u83 Z1191 83)⟩,⟨Z1990,Z5543,Z1990,Z1990⟩,⟨Z2823,Z6228,Z2823,Z2823⟩⟩,⟨⟨Z502,Z4160,Z7168,Z502⟩,⟨(R u96 Z1458 96),Z5066,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2145,Z5696,Z2145,Z2145⟩,⟨(R u122 Z3080 122),Z6377,(R u122 Z3080 122),(R u122 Z3080 122)⟩⟩,⟨⟨Z670,Z4648,(R Z7310 u75 75),Z670⟩,⟨(R u96 Z1608 96),Z5164,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2319,Z5838,Z2319,Z2319⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6602,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z186,Z3613,Z6857,Z186⟩,⟨(R u83 Z1023 83),Z4900,Z7508,(R u83 Z1023 83)⟩,⟨Z1856,Z5368,Z1856,Z1856⟩,⟨(R u112 Z2481 112),Z6112,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R Z348 u67 67),Z3864,Z7076,(R Z348 u67 67)⟩,⟨(R u96 Z1229 96),Z4993,Z7735,(R u96 Z1229 96)⟩,⟨Z2016,Z5590,Z2016,Z2016⟩,⟨(R u118 Z2878 118),(R Z6257 u75 75),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨(R u3 Z529 3),Z4248,Z7200,(R u3 Z529 3)⟩,⟨Z1508,Z5096,Z1508,Z1508⟩,⟨Z2193,Z5731,Z2193,Z2193⟩,⟨(R u53 Z3125 53),Z6466,(R u53 Z3125 53),(R u53 Z3125 53)⟩⟩,⟨⟨Z706,Z4735,(R (R Z7343 u75 75) u89 89),Z706⟩,⟨(R u96 Z1644 96),Z5192,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2345,Z5866,Z2345,Z2345⟩,⟨Z3378,Z6668,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3668,(R Z6920 u75 75),(R u65 Z239 65)⟩,⟨Z1095,Z4917,Z7537,Z1095⟩,⟨Z1906,Z5417,Z1906,Z1906⟩,⟨Z2673,Z6140,Z2673,Z2673⟩⟩,⟨⟨Z391,Z3886,Z7110,Z391⟩,⟨Z1328,Z5019,Z7778,Z1328⟩,⟨(R u48 Z2041 48),Z5620,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u122 Z2985 122),Z6294,(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨(R Z616 u75 75),Z4428,(R Z7247 u89 89),(R Z616 u75 75)⟩,⟨(R u32 Z1533 32),Z5121,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2237 u75 75),Z5751,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R (R Z3179 u54 54) u58 58),(R Z6509 u89 89),(R (R Z3179 u54 54) u58 58),(R (R Z3179 u54 54) u58 58)⟩⟩,⟨⟨Z748,Z4752,(R Z7370 u75 75),Z748⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5222,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2377 112),Z5974,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3434,Z6740,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3509,(R Z6795 u89 89),(R u65 Z67 65)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4775,Z7426,(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u3 Z1772 3),Z5259,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R u112 Z2430 112),Z6029,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z292,Z3735,Z7021,Z292⟩,⟨(R Z1170 u19 19),Z4942,Z7651,(R Z1170 u19 19)⟩,⟨Z1957,Z5494,Z1957,Z1957⟩,⟨(R u118 (R Z2784 u117 117) 118),Z6195,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨Z486,Z4072,Z7143,Z486⟩,⟨(R u32 Z1430 32),Z5053,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5662,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3038,Z6356,Z3038,Z3038⟩⟩,⟨⟨Z656,Z4568,Z7289,Z656⟩,⟨(R u32 Z1580 32),Z5145,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2279 112),Z5817,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3251,Z6576,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u3 Z150 3),Z3553,(R Z6830 u89 89),(R u3 Z150 3)⟩,⟨Z989,Z4858,Z7460,Z989⟩,⟨Z1831,Z5296,Z1831,Z1831⟩,⟨(R u48 Z2468 48),Z6074,(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨Z320,Z3830,(R Z7058 u75 75),Z320⟩,⟨Z1198,Z4974,(R Z7688 u89 89),Z1198⟩,⟨Z1997,Z5566,Z1997,Z1997⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z6234 u75 75),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨Z506,Z4176,(R (R Z7177 u75 75) u89 89),Z506⟩,⟨Z1480,Z5070,Z1480,Z1480⟩,⟨(R Z2162 u58 58),Z5704,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u122 Z3094 122),(R Z6450 u89 89),(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩,⟨⟨Z678,Z4676,(R Z7314 u75 75),Z678⟩,⟨(R u32 Z1629 32),Z5173,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2330,Z5846,Z2330,Z2330⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6613,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3617,Z6863,(R Z190 u67 67)⟩,⟨Z1041,Z4905,(R Z7514 u89 89),Z1041⟩,⟨Z1863,Z5372,Z1863,Z1863⟩,⟨(R u112 Z2485 112),Z6122,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z354,Z3873,Z7083,Z354⟩,⟨(R u96 Z1238 96),Z5000,Z7744,(R u96 Z1238 96)⟩,⟨Z2021,Z5597,Z2021,Z2021⟩,⟨(R u122 (R u113 Z2924 113) 122),(R Z6262 u75 75),(R u122 (R u113 Z2924 113) 122),(R u122 (R u113 Z2924 113) 122)⟩⟩,⟨⟨(R Z535 u9 9),Z4280,(R Z7227 u89 89),(R Z535 u9 9)⟩,⟨(R Z1515 u89 89),Z5104,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2204,Z5737,Z2204,Z2204⟩,⟨Z3138,Z6478,Z3138,Z3138⟩⟩,⟨⟨Z716,Z4740,(R (R Z7352 u75 75) u89 89),Z716⟩,⟨(R u96 Z1648 96),Z5200,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2349 48),Z5870,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3394,Z6700,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z262,Z3679,Z6934,Z262⟩,⟨(R Z1121 u54 54),Z4921,Z7545,(R Z1121 u54 54)⟩,⟨(R Z1922 u117 117),Z5432,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z2677 u114 114) u115 115),Z6153,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩⟩,⟨⟨Z403,Z3988,Z7116,Z403⟩,⟨(R u122 Z1352 122),Z5024,Z7793,(R u122 Z1352 122)⟩,⟨(R u48 Z2048 48),Z5626,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u122 (R Z2994 u114 114) 122),(R Z6306 u89 89),(R u122 (R Z2994 u114 114) 122),(R u122 (R Z2994 u114 114) 122)⟩⟩,⟨⟨Z622,Z4444,Z7256,Z622⟩,⟨(R u96 Z1547 96),Z5126,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2241 u75 75),Z5767,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R (R Z3184 u54 54) u58 58),Z6533,(R (R Z3184 u54 54) u58 58),(R (R Z3184 u54 54) u58 58)⟩⟩,⟨⟨(R Z771 u75 75),Z4757,(R Z7379 u75 75),(R Z771 u75 75)⟩,⟨Z1723,Z5228,Z1723,Z1723⟩,⟨(R u112 Z2388 112),(R Z5986 u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3445,Z6747,Z3445,Z3445⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3454,(R (R Z6768 u75 75) u89 89),(R u65 Z21 65)⟩,⟨Z777,Z4762,Z7399,Z777⟩,⟨Z1749,Z5237,Z1749,Z1749⟩,⟨(R u48 Z2403 48),Z5996,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z3699,Z6972,(R (R Z272 u2 2) u5 5)⟩,⟨(R u118 Z1128 118),Z4926,(R Z7633 u89 89),(R u118 Z1128 118)⟩,⟨Z1931,Z5459,Z1931,Z1931⟩,⟨(R u53 (R u49 Z2694 49) 53),Z6168,(R u53 (R u49 Z2694 49) 53),(R u53 (R u49 Z2694 49) 53)⟩⟩,⟨⟨(R u65 Z450 65),Z4012,(R Z7124 u89 89),(R u65 Z450 65)⟩,⟨(R Z1382 u19 19),Z5034,Z7814,(R Z1382 u19 19)⟩,⟨(R u112 Z2065 112),Z5636,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3005,Z6317,Z3005,Z3005⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4496,Z7263,(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1558 96),Z5132,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2249 48),Z5778,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u122 (R u118 Z3201 118) 122),Z6540,(R u122 (R u118 Z3201 118) 122),(R u122 (R u118 Z3201 118) 122)⟩⟩⟩,⟨⟨⟨Z87,Z3521,Z6800,Z87⟩,⟨Z926,Z4782,(R Z7434 u89 89),Z926⟩,⟨(R (R Z1814 u67 67) u115 115),Z5266,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2435 112),(R Z6038 u75 75),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z297,Z3760,Z7043,Z297⟩,⟨Z1177,Z4959,Z7660,Z1177⟩,⟨(R u118 Z1966 118),Z5508,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2795,Z6204,Z2795,Z2795⟩⟩,⟨⟨Z495,Z4124,Z7150,Z495⟩,⟨(R u96 Z1445 96),Z5059,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2130,Z5680,Z2130,Z2130⟩,⟨(R Z3049 u115 115),Z6366,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z663,Z4596,(R Z7297 u75 75),Z663⟩,⟨(R u96 Z1601 96),Z5152,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2287 112),Z5826,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3260,Z6588,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z179,Z3561,Z6844,Z179⟩,⟨Z1015,Z4866,Z7473,Z1015⟩,⟨Z1846,Z5305,Z1846,Z1846⟩,⟨(R u112 Z2474 112),Z6088,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z335,Z3854,(R Z7066 u75 75),Z335⟩,⟨(R u32 Z1210 32),Z4982,(R Z7701 u89 89),(R u32 Z1210 32)⟩,⟨Z2006,Z5576,Z2006,Z2006⟩,⟨(R Z2862 u54 54),(R Z6246 u75 75),(R Z2862 u54 54),(R Z2862 u54 54)⟩⟩,⟨⟨Z511,Z4204,(R Z7184 u75 75),Z511⟩,⟨Z1486,Z5078,Z1486,Z1486⟩,⟨(R u122 Z2178 122),Z5715,(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨Z3109,Z6457,Z3109,Z3109⟩⟩,⟨⟨Z694,Z4708,(R Z7333 u75 75),Z694⟩,⟨(R u32 Z1634 32),Z5182,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2338,Z5855,Z2338,Z2338⟩,⟨Z3335,Z6629,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3635,Z6892,(R u65 Z226 65)⟩,⟨Z1070,Z4910,Z7523,Z1070⟩,⟨Z1870,Z5407,Z1870,Z1870⟩,⟨Z2645,Z6132,Z2645,Z2645⟩⟩,⟨⟨Z374,Z3878,Z7088,Z374⟩,⟨(R u96 Z1247 96),Z5007,Z7758,(R u96 Z1247 96)⟩,⟨Z2026,Z5610,Z2026,Z2026⟩,⟨(R u122 Z2973 122),(R Z6272 u75 75),(R u122 Z2973 122),(R u122 Z2973 122)⟩⟩,⟨⟨Z590,Z4336,Z7236,Z590⟩,⟨(R u32 Z1520 32),Z5111,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2212,Z5744,Z2212,Z2212⟩,⟨Z3150,Z6492,Z3150,Z3150⟩⟩,⟨⟨Z723,Z4745,(R Z7361 u75 75),Z723⟩,⟨(R u96 Z1653 96),Z5212,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2360 48),Z5954,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3417,Z6722,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3465,(R Z6775 u75 75),(R u65 Z32 65)⟩,⟨(R u48 (R u32 Z797 32) 48),Z4767,Z7404,(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1759 u114 114),Z5242,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u48 Z2407 48),Z6004,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z282,Z3706,Z7000,Z282⟩,⟨(R u118 Z1134 118),Z4930,(R Z7639 u89 89),(R u118 Z1134 118)⟩,⟨(R Z1948 u54 54),Z5481,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 Z2774 118),Z6177,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z472,Z4044,Z7130,Z472⟩,⟨(R (R Z1409 u75 75) u89 89),Z5040,Z7851,(R (R Z1409 u75 75) u89 89)⟩,⟨(R u112 Z2073 112),Z5642,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z3023 u51 51) u57 57),Z6334,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z647,Z4520,Z7271,Z647⟩,⟨Z1572,Z5138,Z1572,Z1572⟩,⟨(R u48 Z2259 48),Z5785,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3228,Z6564,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z3531,Z6820,(R u3 (R u1 Z99 1) 3)⟩,⟨(R (R Z933 u81 81) u114 114),Z4810,Z7444,(R (R Z933 u81 81) u114 114)⟩,⟨Z1819,Z5271,Z1819,Z1819⟩,⟨(R u48 Z2457 48),(R Z6058 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨(R u3 Z305 3),Z3764,Z7049,(R u3 Z305 3)⟩,⟨(R u83 Z1186 83),Z4965,Z7669,(R u83 Z1186 83)⟩,⟨Z1972,Z5535,Z1972,Z1972⟩,⟨Z2807,Z6212,Z2807,Z2807⟩⟩,⟨⟨Z499,Z4148,Z7157,Z499⟩,⟨(R u96 Z1452 96),Z5063,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2135,Z5687,Z2135,Z2135⟩,⟨(R Z3075 u58 58),Z6372,(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z667,Z4628,(R Z7303 u75 75),Z667⟩,⟨(R u96 Z1605 96),Z5159,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2314,Z5834,Z2314,Z2314⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6598,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z183,Z3579,Z6854,Z183⟩,⟨(R u83 Z1019 83),Z4883,Z7503,(R u83 Z1019 83)⟩,⟨Z1852,Z5312,Z1852,Z1852⟩,⟨(R u112 Z2478 112),(R Z6106 u75 75),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z342,Z3861,(R Z7071 u89 89),Z342⟩,⟨(R u32 Z1218 32),Z4989,(R Z7729 u89 89),(R u32 Z1218 32)⟩,⟨Z2013,Z5586,Z2013,Z2013⟩,⟨(R u118 Z2867 118),(R Z6253 u75 75),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨(R u3 Z520 3),Z4228,Z7193,(R u3 Z520 3)⟩,⟨Z1502,Z5091,Z1502,Z1502⟩,⟨Z2184,Z5723,Z2184,Z2184⟩,⟨(R u53 Z3119 53),Z6462,(R u53 Z3119 53),(R u53 Z3119 53)⟩⟩,⟨⟨Z703,Z4732,(R Z7339 u75 75),Z703⟩,⟨(R u32 Z1639 32),Z5186,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2342,Z5862,Z2342,Z2342⟩,⟨Z3373,Z6649,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3654,Z6908,(R u65 Z233 65)⟩,⟨(R (R Z1091 u81 81) u117 117),Z4914,Z7531,(R (R Z1091 u81 81) u117 117)⟩,⟨(R (R Z1893 u5 5) u33 33),Z5414,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R Z2653 u51 51),Z6137,(R Z2653 u51 51),(R Z2653 u51 51)⟩⟩,⟨⟨Z380,Z3882,(R Z7107 u89 89),Z380⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5014,Z7774,(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2035 48),Z5616,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u122 Z2979 122),(R Z6290 u75 75),(R u122 Z2979 122),(R u122 Z2979 122)⟩⟩,⟨⟨Z611,Z4384,(R Z7240 u89 89),Z611⟩,⟨(R u32 Z1530 32),Z5117,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2229,Z5748,Z2229,Z2229⟩,⟨(R Z3156 u117 117),(R Z6501 u89 89),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z739,Z4749,(R Z7366 u75 75),Z739⟩,⟨(R u96 Z1657 96),Z5216,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2364 48),Z5964,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3425,(R Z6737 u89 89),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3493,Z6789,(R u65 Z64 65)⟩,⟨(R u112 (R u96 Z823 96) 112),Z4771,(R Z7423 u89 89),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1763 u114 114),Z5253,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u48 Z2411 48),Z6022,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z288,Z3716,Z7007,Z288⟩,⟨(R u118 Z1141 118),Z4934,Z7645,(R u118 Z1141 118)⟩,⟨Z1954,Z5489,Z1954,Z1954⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),(R Z6190 u89 89),(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4060,Z7137,(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1424 32),Z5046,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2084,Z5652,Z2084,Z2084⟩,⟨Z3032,Z6348,Z3032,Z3032⟩⟩,⟨⟨Z652,Z4556,Z7277,Z652⟩,⟨(R u32 Z1576 32),Z5142,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2273 112),Z5805,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3248,Z6572,Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u3 Z146 3),Z3540,Z6827,(R u3 Z146 3)⟩,⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z4848,Z7453,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨Z1824,Z5287,Z1824,Z1824⟩,⟨(R u48 Z2462 48),Z6066,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z310,Z3827,(R Z7054 u75 75),Z310⟩,⟨(R u83 Z1192 83),Z4970,Z7683,(R u83 Z1192 83)⟩,⟨Z1992,Z5547,Z1992,Z1992⟩,⟨Z2833,Z6229,Z2833,Z2833⟩⟩,⟨⟨Z503,Z4164,Z7169,Z503⟩,⟨Z1466,Z5067,Z1466,Z1466⟩,⟨(R Z2157 u58 58),Z5697,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u122 Z3081 122),Z6385,(R u122 Z3081 122),(R u122 Z3081 122)⟩⟩,⟨⟨Z671,Z4652,(R Z7311 u75 75),Z671⟩,⟨Z1624,Z5167,Z1624,Z1624⟩,⟨Z2320,Z5841,Z2320,Z2320⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6604,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z187,Z3614,Z6859,Z187⟩,⟨(R u83 Z1024 83),Z4902,Z7510,(R u83 Z1024 83)⟩,⟨Z1857,Z5369,Z1857,Z1857⟩,⟨(R u112 Z2482 112),Z6113,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R Z349 u67 67),Z3866,Z7078,(R Z349 u67 67)⟩,⟨(R u96 Z1232 96),Z4994,Z7737,(R u96 Z1232 96)⟩,⟨Z2017,Z5591,Z2017,Z2017⟩,⟨(R u118 Z2879 118),(R Z6258 u75 75),(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨(R u3 Z530 3),Z4264,Z7201,(R u3 Z530 3)⟩,⟨Z1512,Z5097,Z1512,Z1512⟩,⟨Z2201,Z5732,Z2201,Z2201⟩,⟨(R Z3128 u57 57),Z6468,(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨Z707,Z4736,(R (R Z7344 u75 75) u89 89),Z707⟩,⟨(R u96 Z1645 96),Z5194,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2346,Z5867,Z2346,Z2346⟩,⟨Z3380,Z6672,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z244,Z3672,(R Z6923 u75 75),Z244⟩,⟨Z1101,Z4918,Z7538,Z1101⟩,⟨(R Z1918 u117 117),Z5423,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨Z2674,Z6142,Z2674,Z2674⟩⟩,⟨⟨Z392,Z3976,Z7111,Z392⟩,⟨(R Z1329 u58 58),Z5020,Z7780,(R Z1329 u58 58)⟩,⟨(R u48 Z2044 48),Z5623,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u122 Z2988 122),Z6301,(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z617,Z4432,Z7248,Z617⟩,⟨(R u32 Z1534 32),Z5122,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2238 u75 75),Z5752,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R (R Z3180 u54 54) u58 58),(R Z6520 u89 89),(R (R Z3180 u54 54) u58 58),(R (R Z3180 u54 54) u58 58)⟩⟩,⟨⟨Z749,Z4753,(R Z7371 u75 75),Z749⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5224,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2378 112),Z5976,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3436,Z6741,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3510,Z6796,(R u65 Z68 65)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4777,Z7427,(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u3 Z1774 3),Z5261,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u112 Z2431 112),Z6030,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z293,Z3739,(R Z7037 u75 75),Z293⟩,⟨Z1172,Z4951,Z7652,Z1172⟩,⟨(R u118 Z1958 118),Z5497,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),Z6198,(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩⟩,⟨⟨Z488,Z4080,Z7144,Z488⟩,⟨(R u32 Z1431 32),Z5055,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2110,Z5665,Z2110,Z2110⟩,⟨Z3041,(R Z6357 u89 89),Z3041,Z3041⟩⟩,⟨⟨Z657,Z4572,Z7292,Z657⟩,⟨(R u32 Z1581 32),Z5146,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2280 112),Z5822,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3252,Z6577,Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z158,Z3555,(R Z6833 u89 89),Z158⟩,⟨Z1004,Z4861,Z7461,Z1004⟩,⟨Z1834,Z5298,Z1834,Z1834⟩,⟨(R u48 Z2469 48),Z6076,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z328,Z3831,(R Z7059 u75 75),Z328⟩,⟨Z1201,Z4977,(R Z7689 u89 89),Z1201⟩,⟨Z1998,Z5567,Z1998,Z1998⟩,⟨(R Z2838 u115 115),(R Z6237 u75 75),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z507,Z4184,(R Z7178 u75 75),Z507⟩,⟨Z1482,Z5071,Z1482,Z1482⟩,⟨(R u122 Z2170 122),Z5706,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨Z3103,(R Z6452 u89 89),Z3103,Z3103⟩⟩,⟨⟨Z679,Z4688,(R Z7316 u75 75),Z679⟩,⟨(R u32 Z1630 32),Z5176,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2331,Z5849,Z2331,Z2331⟩,⟨Z3318,Z6616,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3618,Z6865,(R Z191 u67 67)⟩,⟨Z1042,Z4906,(R Z7515 u89 89),Z1042⟩,⟨Z1864,Z5381,Z1864,Z1864⟩,⟨(R u112 Z2487 112),Z6124,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z359,Z3874,(R Z7084 u89 89),Z359⟩,⟨(R u96 Z1241 96),Z5001,Z7747,(R u96 Z1241 96)⟩,⟨Z2022,Z5599,Z2022,Z2022⟩,⟨(R u122 (R u113 Z2927 113) 122),(R Z6264 u75 75),(R u122 (R u113 Z2927 113) 122),(R u122 (R u113 Z2927 113) 122)⟩⟩,⟨⟨Z565,Z4288,Z7229,Z565⟩,⟨Z1516,Z5105,Z1516,Z1516⟩,⟨Z2205,Z5738,Z2205,Z2205⟩,⟨Z3141,Z6480,Z3141,Z3141⟩⟩,⟨⟨Z718,Z4741,(R Z7353 u75 75),Z718⟩,⟨(R u96 Z1649 96),Z5202,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2350 48),Z5871,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3395,Z6710,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z263,Z3680,(R Z6935 u89 89),Z263⟩,⟨Z1122,Z4922,Z7548,Z1122⟩,⟨(R Z1923 u117 117),Z5436,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R Z2678 u114 114) u115 115),Z6156,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩⟩,⟨⟨Z404,Z3992,Z7117,Z404⟩,⟨(R u122 Z1353 122),Z5027,Z7796,(R u122 Z1353 122)⟩,⟨(R u48 Z2050 48),Z5630,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u122 (R Z2996 u114 114) 122),(R Z6308 u89 89),(R u122 (R Z2996 u114 114) 122),(R u122 (R Z2996 u114 114) 122)⟩⟩,⟨⟨Z628,Z4452,Z7257,Z628⟩,⟨(R u96 Z1548 96),Z5127,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2242,Z5768,Z2242,Z2242⟩,⟨(R u122 (R u118 Z3189 118) 122),Z6534,(R u122 (R u118 Z3189 118) 122),(R u122 (R u118 Z3189 118) 122)⟩⟩,⟨⟨(R Z772 u75 75),Z4758,(R Z7382 u75 75),(R Z772 u75 75)⟩,⟨(R (R Z1734 u2 2) u33 33),Z5230,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2389 112),(R Z5988 u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3446,Z6752,Z3446,Z3446⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3456,(R Z6770 u75 75),(R u65 Z23 65)⟩,⟨(R u48 (R u32 Z787 32) 48),Z4763,(R Z7400 u89 89),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1751,Z5238,Z1751,Z1751⟩,⟨(R u48 Z2404 48),Z5998,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z275,Z3701,Z6975,Z275⟩,⟨Z1129,Z4927,(R Z7634 u89 89),Z1129⟩,⟨Z1937,Z5462,Z1937,Z1937⟩,⟨(R u53 (R u49 Z2698 49) 53),(R Z6170 u75 75),(R u53 (R u49 Z2698 49) 53),(R u53 (R u49 Z2698 49) 53)⟩⟩,⟨⟨(R (R Z455 u75 75) u89 89),Z4024,(R Z7127 u89 89),(R (R Z455 u75 75) u89 89)⟩,⟨(R Z1385 u19 19),Z5035,Z7822,(R Z1385 u19 19)⟩,⟨(R u112 Z2067 112),Z5637,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3006,Z6320,Z3006,Z3006⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4508,Z7264,(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1559 96),Z5133,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2253 48),Z5781,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u122 (R u118 Z3202 118) 122),Z6541,(R u122 (R u118 Z3202 118) 122),(R u122 (R u118 Z3202 118) 122)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z3524,Z6802,(R u3 (R u1 Z89 1) 3)⟩,⟨(R Z930 u81 81),Z4784,(R Z7436 u89 89),(R Z930 u81 81)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5267,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2436 112),Z6041,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z298,Z3761,Z7044,Z298⟩,⟨(R u83 Z1180 83),Z4960,Z7663,(R u83 Z1180 83)⟩,⟨(R u118 Z1967 118),Z5515,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2796,Z6206,Z2796,Z2796⟩⟩,⟨⟨Z496,Z4136,Z7151,Z496⟩,⟨(R u96 Z1446 96),Z5060,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2131,Z5681,Z2131,Z2131⟩,⟨(R Z3051 u115 115),Z6368,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z664,Z4600,(R Z7298 u75 75),Z664⟩,⟨(R u96 Z1602 96),Z5155,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2295,Z5827,Z2295,Z2295⟩,⟨Z3261,Z6594,Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z180,Z3564,Z6848,Z180⟩,⟨(R u83 Z1016 83),Z4867,Z7485,(R u83 Z1016 83)⟩,⟨Z1847,Z5306,Z1847,Z1847⟩,⟨(R u112 Z2475 112),Z6097,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z336,Z3858,(R Z7067 u75 75),Z336⟩,⟨(R u32 Z1212 32),Z4984,(R Z7704 u89 89),(R u32 Z1212 32)⟩,⟨Z2007,Z5579,Z2007,Z2007⟩,⟨(R Z2864 u54 54),(R Z6248 u75 75),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨(R u3 Z517 3),Z4212,(R Z7186 u75 75),(R u3 Z517 3)⟩,⟨Z1490,Z5083,Z1490,Z1490⟩,⟨(R u122 Z2179 122),Z5716,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u53 Z3113 53),Z6458,(R u53 Z3113 53),(R u53 Z3113 53)⟩⟩,⟨⟨Z695,Z4716,(R Z7334 u75 75),Z695⟩,⟨(R u32 Z1636 32),Z5183,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2339,Z5856,Z2339,Z2339⟩,⟨Z3337,Z6632,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3637,Z6897,(R u65 Z227 65)⟩,⟨Z1071,Z4911,Z7525,Z1071⟩,⟨Z1871,Z5410,Z1871,Z1871⟩,⟨Z2646,Z6133,Z2646,Z2646⟩⟩,⟨⟨Z377,Z3879,Z7091,Z377⟩,⟨Z1255,Z5008,Z7765,Z1255⟩,⟨Z2027,Z5611,Z2027,Z2027⟩,⟨(R u122 Z2975 122),(R Z6278 u75 75),(R u122 Z2975 122),(R u122 Z2975 122)⟩⟩,⟨⟨Z591,Z4344,Z7237,Z591⟩,⟨(R u32 Z1521 32),Z5114,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2217,Z5745,Z2217,Z2217⟩,⟨(R Z3152 u117 117),(R Z6493 u89 89),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z735,Z4746,(R Z7362 u75 75),Z735⟩,⟨(R u96 Z1654 96),Z5213,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2361 48),Z5956,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3418,(R Z6732 u75 75),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z3467,(R Z6778 u75 75),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨(R u112 (R u96 Z813 96) 112),Z4768,Z7407,(R u112 (R u96 Z813 96) 112)⟩,⟨Z1760,Z5247,Z1760,Z1760⟩,⟨(R u48 Z2408 48),Z6008,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z283,Z3708,Z7001,Z283⟩,⟨(R u118 Z1137 118),Z4931,(R Z7642 u89 89),(R u118 Z1137 118)⟩,⟨(R Z1950 u54 54),Z5484,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 Z2775 118),Z6178,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z475,Z4048,Z7133,Z475⟩,⟨(R u32 Z1414 32),Z5041,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2074 112),Z5645,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6336,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z648,Z4528,Z7272,Z648⟩,⟨(R u32 Z1573 32),Z5139,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2260 48),Z5787,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3234,Z6565,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3533,Z6821,(R u3 (R u1 Z101 1) 3)⟩,⟨(R (R Z934 u81 81) u114 114),Z4811,Z7445,(R (R Z934 u81 81) u114 114)⟩,⟨Z1820,Z5272,Z1820,Z1820⟩,⟨(R u48 Z2458 48),Z6061,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨(R u3 Z306 3),Z3799,Z7051,(R u3 Z306 3)⟩,⟨(R u83 Z1187 83),Z4966,Z7672,(R u83 Z1187 83)⟩,⟨Z1977,Z5537,Z1977,Z1977⟩,⟨Z2821,Z6220,Z2821,Z2821⟩⟩,⟨⟨Z500,Z4152,Z7159,Z500⟩,⟨(R u96 Z1456 96),Z5064,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2136,Z5691,Z2136,Z2136⟩,⟨Z3077,Z6373,Z3077,Z3077⟩⟩,⟨⟨Z668,Z4632,(R Z7306 u75 75),Z668⟩,⟨(R u96 Z1606 96),Z5160,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2315,Z5836,Z2315,Z2315⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6600,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z184,Z3589,Z6855,Z184⟩,⟨(R u83 Z1021 83),Z4887,Z7504,(R u83 Z1021 83)⟩,⟨Z1853,Z5362,Z1853,Z1853⟩,⟨(R u112 Z2479 112),(R Z6108 u75 75),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z346,Z3862,Z7073,Z346⟩,⟨(R u32 Z1219 32),Z4990,Z7733,(R u32 Z1219 32)⟩,⟨Z2014,Z5588,Z2014,Z2014⟩,⟨(R u118 Z2869 118),(R Z6254 u75 75),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨(R u3 Z521 3),Z4232,Z7194,(R u3 Z521 3)⟩,⟨Z1506,Z5092,Z1506,Z1506⟩,⟨Z2189,Z5727,Z2189,Z2189⟩,⟨(R u53 Z3120 53),Z6464,(R u53 Z3120 53),(R u53 Z3120 53)⟩⟩,⟨⟨Z704,Z4733,(R Z7341 u75 75),Z704⟩,⟨(R u32 Z1642 32),Z5189,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2343,Z5864,Z2343,Z2343⟩,⟨Z3375,Z6650,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3656,Z6913,(R u65 Z237 65)⟩,⟨(R (R Z1093 u81 81) u117 117),Z4915,Z7532,(R (R Z1093 u81 81) u117 117)⟩,⟨Z1899,Z5415,Z1899,Z1899⟩,⟨Z2671,Z6138,Z2671,Z2671⟩⟩,⟨⟨Z385,Z3883,Z7108,Z385⟩,⟨Z1307,Z5015,Z7775,Z1307⟩,⟨(R u48 Z2038 48),Z5618,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u122 Z2982 122),(R Z6292 u75 75),(R u122 Z2982 122),(R u122 Z2982 122)⟩⟩,⟨⟨(R Z612 u75 75),Z4404,(R Z7241 u89 89),(R Z612 u75 75)⟩,⟨(R u32 Z1531 32),Z5118,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2232,Z5749,Z2232,Z2232⟩,⟨(R Z3157 u117 117),(R Z6504 u89 89),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z740,Z4750,(R Z7368 u75 75),Z740⟩,⟨(R u96 Z1658 96),Z5217,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2375 112),(R Z5966 u75 75),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3432,Z6738,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3495,Z6792,(R u65 Z65 65)⟩,⟨Z883,Z4773,Z7424,Z883⟩,⟨Z1765,Z5256,Z1765,Z1765⟩,⟨(R u112 Z2428 112),Z6026,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z289,Z3719,Z7015,Z289⟩,⟨Z1142,Z4935,Z7646,Z1142⟩,⟨Z1955,Z5492,Z1955,Z1955⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),(R Z6192 u89 89),(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4064,Z7138,(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1425 32),Z5049,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5656,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3035,Z6353,Z3035,Z3035⟩⟩,⟨⟨Z653,Z4560,Z7281,Z653⟩,⟨(R u32 Z1578 32),Z5143,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2274 112),Z5809,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3249,Z6573,Z3249,Z3249⟩⟩⟩,⟨⟨⟨(R u3 Z147 3),Z3542,Z6828,(R u3 Z147 3)⟩,⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z4854,Z7454,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨Z1828,Z5292,Z1828,Z1828⟩,⟨(R u48 Z2464 48),Z6068,(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨(R u3 Z318 3),Z3828,(R Z7056 u75 75),(R u3 Z318 3)⟩,⟨(R u83 Z1193 83),Z4971,Z7684,(R u83 Z1193 83)⟩,⟨Z1993,Z5550,Z1993,Z1993⟩,⟨(R (R Z2834 u115 115) u117 117),Z6230,(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨Z504,Z4168,Z7172,Z504⟩,⟨Z1476,Z5068,Z1476,Z1476⟩,⟨Z2158,Z5700,Z2158,Z2158⟩,⟨(R u122 Z3092 122),Z6397,(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨Z676,Z4656,(R Z7312 u75 75),Z676⟩,⟨(R u32 Z1627 32),Z5171,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2326,Z5842,Z2326,Z2326⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6606,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3615,Z6861,(R Z188 u67 67)⟩,⟨(R u83 Z1025 83),Z4903,Z7511,(R u83 Z1025 83)⟩,⟨Z1858,Z5370,Z1858,Z1858⟩,⟨(R u112 Z2483 112),Z6114,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R Z351 u67 67),Z3868,Z7080,(R Z351 u67 67)⟩,⟨(R u96 Z1235 96),Z4995,Z7740,(R u96 Z1235 96)⟩,⟨Z2018,Z5592,Z2018,Z2018⟩,⟨Z2891,(R Z6260 u75 75),Z2891,Z2891⟩⟩,⟨⟨Z531,Z4272,Z7206,Z531⟩,⟨(R Z1513 u89 89),Z5098,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨Z2202,Z5733,Z2202,Z2202⟩,⟨Z3132,Z6472,Z3132,Z3132⟩⟩,⟨⟨Z714,Z4737,(R (R Z7345 u75 75) u89 89),Z714⟩,⟨(R u96 Z1646 96),Z5197,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2347,Z5868,Z2347,Z2347⟩,⟨Z3392,Z6696,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z247,Z3675,(R Z6926 u75 75),Z247⟩,⟨(R Z1117 u54 54),Z4919,Z7539,(R Z1117 u54 54)⟩,⟨Z1919,Z5427,Z1919,Z1919⟩,⟨(R (R Z2675 u114 114) u115 115),Z6146,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩⟩,⟨⟨Z400,Z3980,Z7112,Z400⟩,⟨(R Z1330 u58 58),Z5022,Z7781,(R Z1330 u58 58)⟩,⟨(R u48 Z2045 48),Z5624,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u122 Z2991 122),Z6302,(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z618,Z4436,Z7250,Z618⟩,⟨(R u32 Z1535 32),Z5123,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2239 u75 75),Z5759,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R Z3181 u58 58),(R Z6530 u89 89),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨Z764,Z4754,(R Z7373 u75 75),Z764⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5225,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2385 112),Z5982,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3437,Z6744,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3512,Z6797,(R u65 Z69 65)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4778,Z7430,(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u3 Z1783 3),Z5263,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u112 Z2432 112),Z6034,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z294,Z3756,Z7038,Z294⟩,⟨(R Z1173 u19 19),Z4953,Z7656,(R Z1173 u19 19)⟩,⟨Z1959,Z5501,Z1959,Z1959⟩,⟨Z2787,Z6200,Z2787,Z2787⟩⟩,⟨⟨Z489,Z4084,Z7145,Z489⟩,⟨(R u32 Z1432 32),Z5056,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2115,Z5670,Z2115,Z2115⟩,⟨Z3044,(R Z6359 u89 89),Z3044,Z3044⟩⟩,⟨⟨Z658,Z4576,(R Z7293 u75 75),Z658⟩,⟨(R u32 Z1582 32),Z5147,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2281 112),Z5823,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3253,Z6580,Z3253,Z3253⟩⟩⟩,⟨⟨⟨Z159,Z3557,Z6839,Z159⟩,⟨Z1005,Z4862,Z7464,Z1005⟩,⟨Z1843,Z5301,Z1843,Z1843⟩,⟨(R u48 Z2471 48),Z6077,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z329,Z3832,(R Z7060 u75 75),Z329⟩,⟨(R u32 Z1203 32),Z4979,(R Z7691 u89 89),(R u32 Z1203 32)⟩,⟨Z1999,Z5570,Z1999,Z1999⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z6238 u75 75),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨Z508,Z4188,(R Z7179 u75 75),Z508⟩,⟨Z1483,Z5072,Z1483,Z1483⟩,⟨(R u122 Z2172 122),Z5707,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨Z3105,Z6453,Z3105,Z3105⟩⟩,⟨⟨Z680,Z4692,(R Z7318 u75 75),Z680⟩,⟨(R u32 Z1631 32),Z5177,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2335,Z5851,Z2335,Z2335⟩,⟨Z3328,Z6624,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3619,Z6880,(R Z192 u67 67)⟩,⟨Z1044,Z4907,(R Z7518 u89 89),Z1044⟩,⟨Z1865,Z5391,Z1865,Z1865⟩,⟨(R u113 Z2518 113),(R Z6126 u89 89),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z365,Z3875,Z7085,Z365⟩,⟨(R u96 Z1242 96),Z5003,Z7750,(R u96 Z1242 96)⟩,⟨Z2023,Z5602,Z2023,Z2023⟩,⟨(R u113 Z2930 113),(R Z6266 u75 75),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z567,Z4296,Z7230,Z567⟩,⟨(R Z1517 u89 89),Z5107,(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨Z2208,Z5741,Z2208,Z2208⟩,⟨Z3143,Z6489,Z3143,Z3143⟩⟩,⟨⟨Z719,Z4742,(R Z7354 u75 75),Z719⟩,⟨(R u96 Z1650 96),Z5203,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2351 48),Z5872,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3397,Z6712,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z267,Z3684,Z6945,Z267⟩,⟨Z1124,Z4923,Z7551,Z1124⟩,⟨Z1924,Z5437,Z1924,Z1924⟩,⟨(R Z2679 u115 115),Z6162,(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨Z405,Z3996,(R Z7118 u89 89),Z405⟩,⟨(R Z1354 u89 89),Z5028,Z7799,(R Z1354 u89 89)⟩,⟨(R u112 Z2058 112),Z5631,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u122 (R Z2997 u114 114) 122),Z6309,(R u122 (R Z2997 u114 114) 122),(R u122 (R Z2997 u114 114) 122)⟩⟩,⟨⟨Z634,Z4464,Z7258,Z634⟩,⟨(R u96 Z1549 96),Z5128,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2243 48),Z5772,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u122 Z3190 122),Z6535,(R u122 Z3190 122),(R u122 Z3190 122)⟩⟩,⟨⟨(R Z773 u75 75),Z4759,(R Z7387 u75 75),(R Z773 u75 75)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5233,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2390 112),Z5990,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3447,Z6755,Z3447,Z3447⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3458,(R Z6771 u75 75),(R u65 Z28 65)⟩,⟨(R u48 (R u32 Z793 32) 48),Z4764,Z7402,(R u48 (R u32 Z793 32) 48)⟩,⟨Z1753,Z5239,Z1753,Z1753⟩,⟨(R u48 Z2405 48),Z6000,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z277,Z3703,Z6992,Z277⟩,⟨(R u118 Z1130 118),Z4928,(R Z7635 u89 89),(R u118 Z1130 118)⟩,⟨(R Z1945 u54 54),Z5466,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u53 (R u49 Z2699 49) 53),(R Z6172 u75 75),(R u53 (R u49 Z2699 49) 53),(R u53 (R u49 Z2699 49) 53)⟩⟩,⟨⟨Z459,Z4028,Z7128,Z459⟩,⟨(R u83 Z1395 83),Z5036,Z7829,(R u83 Z1395 83)⟩,⟨(R u112 Z2070 112),Z5638,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3009,Z6322,Z3009,Z3009⟩⟩,⟨⟨Z645,Z4512,Z7265,Z645⟩,⟨(R u96 Z1560 96),Z5136,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2254 48),Z5782,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3211,Z6543,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z3528,Z6805,(R u3 (R u1 Z90 1) 3)⟩,⟨(R (R Z931 u81 81) u114 114),Z4798,(R Z7442 u89 89),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5269,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2437 112),Z6046,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z299,Z3762,Z7045,Z299⟩,⟨(R u83 Z1181 83),Z4961,Z7665,(R u83 Z1181 83)⟩,⟨(R u118 Z1969 118),Z5516,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2797,Z6208,Z2797,Z2797⟩⟩,⟨⟨Z497,Z4140,Z7154,Z497⟩,⟨(R u96 Z1450 96),Z5061,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2133,Z5684,Z2133,Z2133⟩,⟨Z3052,Z6369,Z3052,Z3052⟩⟩,⟨⟨Z665,Z4604,(R Z7299 u75 75),Z665⟩,⟨(R u96 Z1603 96),Z5156,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2312,Z5830,Z2312,Z2312⟩,⟨Z3262,Z6596,Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z181,Z3566,Z6849,Z181⟩,⟨(R u83 Z1017 83),Z4876,(R Z7501 u89 89),(R u83 Z1017 83)⟩,⟨Z1848,Z5309,Z1848,Z1848⟩,⟨(R u112 Z2476 112),Z6098,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z340,Z3859,Z7068,Z340⟩,⟨(R u32 Z1215 32),Z4985,(R Z7708 u89 89),(R u32 Z1215 32)⟩,⟨Z2009,Z5580,Z2009,Z2009⟩,⟨Z2865,(R (R Z6250 u75 75) u89 89),Z2865,Z2865⟩⟩,⟨⟨Z518,Z4216,(R Z7187 u75 75),Z518⟩,⟨Z1500,Z5087,Z1500,Z1500⟩,⟨Z2180,Z5718,Z2180,Z2180⟩,⟨(R u53 Z3114 53),Z6460,(R u53 Z3114 53),(R u53 Z3114 53)⟩⟩,⟨⟨Z697,Z4720,(R Z7335 u75 75),Z697⟩,⟨(R u32 Z1637 32),Z5184,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2340,Z5859,Z2340,Z2340⟩,⟨Z3339,Z6640,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3639,Z6899,(R u65 Z231 65)⟩,⟨Z1076,Z4912,Z7527,Z1076⟩,⟨Z1873,Z5411,Z1873,Z1873⟩,⟨Z2647,Z6134,Z2647,Z2647⟩⟩,⟨⟨Z378,Z3880,Z7093,Z378⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5010,Z7769,(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2028,Z5612,Z2028,Z2028⟩,⟨(R u122 Z2976 122),(R Z6280 u75 75),(R u122 Z2976 122),(R u122 Z2976 122)⟩⟩,⟨⟨Z605,Z4352,(R Z7238 u89 89),Z605⟩,⟨(R u32 Z1522 32),Z5115,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2223,Z5746,Z2223,Z2223⟩,⟨(R Z3153 u117 117),(R Z6494 u89 89),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z736,Z4747,(R Z7363 u75 75),Z736⟩,⟨(R u96 Z1655 96),Z5214,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2362 48),Z5958,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3420,Z6734,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3488,Z6784,(R u65 Z62 65)⟩,⟨(R u112 (R u96 Z819 96) 112),Z4769,Z7409,(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1761 u114 114),Z5248,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u48 Z2409 48),Z6014,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z286,Z3710,Z7002,Z286⟩,⟨(R u118 Z1139 118),Z4932,Z7643,(R u118 Z1139 118)⟩,⟨Z1951,Z5487,Z1951,Z1951⟩,⟨(R u118 Z2776 118),Z6185,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z478,Z4052,Z7135,Z478⟩,⟨(R u32 Z1419 32),Z5042,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2076 112),Z5646,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3029,Z6344,Z3029,Z3029⟩⟩,⟨⟨Z650,Z4536,Z7274,Z650⟩,⟨(R u32 Z1574 32),Z5140,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2261 48),Z5788,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3235,Z6569,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z3534,Z6822,(R u3 (R u1 Z103 1) 3)⟩,⟨(R u83 Z967 83),Z4828,Z7446,(R u83 Z967 83)⟩,⟨Z1821,Z5279,Z1821,Z1821⟩,⟨(R u48 Z2460 48),Z6062,(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨Z308,Z3823,Z7052,Z308⟩,⟨Z1190,Z4968,Z7674,Z1190⟩,⟨Z1989,Z5541,Z1989,Z1989⟩,⟨Z2822,Z6226,Z2822,Z2822⟩⟩,⟨⟨Z501,Z4156,Z7162,Z501⟩,⟨(R u96 Z1457 96),Z5065,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2138,Z5692,Z2138,Z2138⟩,⟨(R Z3078 u58 58),Z6374,(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z669,Z4644,(R Z7308 u75 75),Z669⟩,⟨(R u96 Z1607 96),Z5163,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2318,Z5837,Z2318,Z2318⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6601,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z185,Z3594,Z6856,Z185⟩,⟨(R u83 Z1022 83),Z4888,Z7505,(R u83 Z1022 83)⟩,⟨Z1854,Z5363,Z1854,Z1854⟩,⟨(R u112 Z2480 112),Z6110,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R Z347 u67 67),Z3863,Z7074,(R Z347 u67 67)⟩,⟨(R u32 Z1221 32),Z4992,Z7734,(R u32 Z1221 32)⟩,⟨Z2015,Z5589,Z2015,Z2015⟩,⟨(R u118 Z2870 118),(R Z6256 u75 75),(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z522,Z4236,Z7198,Z522⟩,⟨Z1507,Z5094,Z1507,Z1507⟩,⟨Z2191,Z5730,Z2191,Z2191⟩,⟨Z3121,Z6465,Z3121,Z3121⟩⟩,⟨⟨Z705,Z4734,(R Z7342 u75 75),Z705⟩,⟨(R u96 Z1643 96),Z5191,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2344,Z5865,Z2344,Z2344⟩,⟨Z3376,Z6652,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3658,Z6916,(R u65 Z238 65)⟩,⟨(R (R Z1094 u81 81) u117 117),Z4916,Z7535,(R (R Z1094 u81 81) u117 117)⟩,⟨Z1901,Z5416,Z1901,Z1901⟩,⟨Z2672,Z6139,Z2672,Z2672⟩⟩,⟨⟨Z386,Z3884,Z7109,Z386⟩,⟨Z1315,Z5016,Z7776,Z1315⟩,⟨(R u48 Z2039 48),Z5619,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u122 Z2984 122),Z6293,(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨(R Z614 u75 75),Z4416,(R Z7246 u89 89),(R Z614 u75 75)⟩,⟨(R u32 Z1532 32),Z5120,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2236,Z5750,Z2236,Z2236⟩,⟨Z3158,(R Z6506 u89 89),Z3158,Z3158⟩⟩,⟨⟨Z747,Z4751,(R Z7369 u75 75),Z747⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5220,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2376 112),Z5970,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3433,Z6739,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3496,Z6794,(R u65 Z66 65)⟩,⟨Z894,Z4774,Z7425,Z894⟩,⟨Z1770,Z5258,Z1770,Z1770⟩,⟨(R u112 Z2429 112),Z6028,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z290,Z3733,Z7018,Z290⟩,⟨Z1148,Z4936,Z7648,Z1148⟩,⟨(R u118 Z1956 118),Z5493,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),Z6193,(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩⟩,⟨⟨(R Z485 u2 2),Z4068,Z7141,(R Z485 u2 2)⟩,⟨(R u32 Z1426 32),Z5050,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5658,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3037,Z6354,Z3037,Z3037⟩⟩,⟨⟨Z654,Z4564,Z7282,Z654⟩,⟨(R u32 Z1579 32),Z5144,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2275 112),Z5816,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3250,Z6574,Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u3 Z148 3),Z3543,(R Z6829 u89 89),(R u3 Z148 3)⟩,⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z4857,Z7457,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨Z1830,Z5293,Z1830,Z1830⟩,⟨(R u48 Z2467 48),Z6070,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R u3 Z319 3),Z3829,(R (R Z7057 u75 75) u89 89),(R u3 Z319 3)⟩,⟨Z1194,Z4973,Z7687,Z1194⟩,⟨Z1996,Z5560,Z1996,Z1996⟩,⟨(R (R Z2835 u115 115) u117 117),Z6232,(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨Z505,Z4172,(R Z7176 u75 75),Z505⟩,⟨Z1479,Z5069,Z1479,Z1479⟩,⟨(R Z2159 u58 58),Z5701,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u122 Z3093 122),(R Z6449 u89 89),(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩,⟨⟨Z677,Z4668,(R Z7313 u75 75),Z677⟩,⟨(R u32 Z1628 32),Z5172,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2329,Z5845,Z2329,Z2329⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6608,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3616,Z6862,(R Z189 u67 67)⟩,⟨Z1031,Z4904,(R Z7512 u89 89),Z1031⟩,⟨Z1860,Z5371,Z1860,Z1860⟩,⟨(R u112 Z2484 112),Z6121,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R Z352 u67 67),Z3869,Z7081,(R Z352 u67 67)⟩,⟨(R u96 Z1236 96),Z4997,Z7741,(R u96 Z1236 96)⟩,⟨Z2019,Z5596,Z2019,Z2019⟩,⟨(R u122 (R u113 Z2921 113) 122),(R Z6261 u75 75),(R u122 (R u113 Z2921 113) 122),(R u122 (R u113 Z2921 113) 122)⟩⟩,⟨⟨(R u3 Z532 3),Z4276,Z7211,(R u3 Z532 3)⟩,⟨(R Z1514 u89 89),Z5100,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨Z2203,Z5736,Z2203,Z2203⟩,⟨Z3134,Z6477,Z3134,Z3134⟩⟩,⟨⟨Z715,Z4738,(R (R Z7349 u75 75) u89 89),Z715⟩,⟨(R u96 Z1647 96),Z5198,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2348,Z5869,Z2348,Z2348⟩,⟨Z3393,Z6697,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z261,Z3677,(R Z6931 u75 75),Z261⟩,⟨(R Z1119 u54 54),Z4920,Z7542,(R Z1119 u54 54)⟩,⟨(R Z1920 u117 117),Z5430,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2676 u114 114) u115 115),Z6148,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩⟩,⟨⟨Z401,Z3984,Z7114,Z401⟩,⟨(R Z1333 u58 58),Z5023,Z7783,(R Z1333 u58 58)⟩,⟨(R u48 Z2047 48),Z5625,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u122 (R Z2993 u114 114) 122),Z6304,(R u122 (R Z2993 u114 114) 122),(R u122 (R Z2993 u114 114) 122)⟩⟩,⟨⟨Z621,Z4440,Z7255,Z621⟩,⟨(R u96 Z1546 96),Z5125,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2240 u75 75),Z5764,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R Z3182 u54 54),(R Z6532 u89 89),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z765,Z4755,(R Z7376 u75 75),Z765⟩,⟨Z1712,Z5226,Z1712,Z1712⟩,⟨(R u112 Z2387 112),Z5984,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3439,Z6746,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3514,Z6798,(R u65 Z70 65)⟩,⟨Z920,Z4779,Z7432,Z920⟩,⟨Z1796,Z5264,Z1796,Z1796⟩,⟨(R u112 Z2433 112),Z6036,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z295,Z3758,Z7041,Z295⟩,⟨(R Z1174 u19 19),Z4955,Z7658,(R Z1174 u19 19)⟩,⟨(R u118 Z1960 118),Z5505,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u53 Z2789 53),Z6201,(R u53 Z2789 53),(R u53 Z2789 53)⟩⟩,⟨⟨Z491,Z4088,Z7146,Z491⟩,⟨(R u96 Z1440 96),Z5057,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2121,Z5671,Z2121,Z2121⟩,⟨(R Z3046 u115 115),Z6361,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z659,Z4584,(R Z7295 u75 75),Z659⟩,⟨(R u96 Z1599 96),Z5150,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2285 112),Z5824,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3254,Z6585,Z3254,Z3254⟩⟩⟩,⟨⟨⟨Z161,Z3559,Z6840,Z161⟩,⟨(R Z1010 u19 19),Z4863,Z7467,(R Z1010 u19 19)⟩,⟨Z1844,Z5303,Z1844,Z1844⟩,⟨(R u112 Z2472 112),Z6078,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z330,Z3850,(R Z7061 u75 75),Z330⟩,⟨(R u32 Z1206 32),Z4980,(R Z7696 u89 89),(R u32 Z1206 32)⟩,⟨Z2002,Z5571,Z2002,Z2002⟩,⟨Z2840,(R Z6240 u75 75),Z2840,Z2840⟩⟩,⟨⟨Z509,Z4192,(R Z7180 u75 75),Z509⟩,⟨Z1484,Z5074,Z1484,Z1484⟩,⟨(R u122 Z2176 122),Z5710,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R u53 Z3107 53),Z6454,(R u53 Z3107 53),(R u53 Z3107 53)⟩⟩,⟨⟨Z692,Z4696,(R Z7319 u75 75),Z692⟩,⟨(R u32 Z1632 32),Z5178,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2336,Z5852,Z2336,Z2336⟩,⟨Z3331,Z6625,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3620,Z6884,(R u65 Z221 65)⟩,⟨(R u53 Z1051 53),Z4908,(R Z7521 u89 89),(R u53 Z1051 53)⟩,⟨Z1866,Z5396,Z1866,Z1866⟩,⟨(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117),Z6129,(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117),(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117)⟩⟩,⟨⟨Z366,Z3876,Z7086,Z366⟩,⟨(R u96 Z1244 96),Z5004,Z7752,(R u96 Z1244 96)⟩,⟨Z2024,Z5603,Z2024,Z2024⟩,⟨(R u113 Z2933 113),(R Z6268 u75 75),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z587,Z4328,Z7231,Z587⟩,⟨(R Z1518 u89 89),Z5109,(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨Z2209,Z5742,Z2209,Z2209⟩,⟨Z3144,Z6490,Z3144,Z3144⟩⟩,⟨⟨Z720,Z4743,(R Z7355 u75 75),Z720⟩,⟨(R u96 Z1651 96),Z5206,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2352 48),Z5879,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3399,Z6714,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3688,Z6950,(R (R Z268 u2 2) u5 5)⟩,⟨(R u118 Z1125 118),Z4924,Z7562,(R u118 Z1125 118)⟩,⟨Z1925,Z5438,Z1925,Z1925⟩,⟨(R u53 (R u49 Z2692 49) 53),Z6164,(R u53 (R u49 Z2692 49) 53),(R u53 (R u49 Z2692 49) 53)⟩⟩,⟨⟨(R u65 Z437 65),Z4000,(R Z7119 u89 89),(R u65 Z437 65)⟩,⟨Z1360,Z5029,Z7802,Z1360⟩,⟨(R u112 Z2061 112),Z5632,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u122 (R Z2998 u114 114) 122),Z6310,(R u122 (R Z2998 u114 114) 122),(R u122 (R Z2998 u114 114) 122)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4468,Z7259,(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1556 96),Z5129,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2247 48),Z5773,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u122 Z3191 122),Z6536,(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩,⟨⟨Z774,Z4760,(R Z7393 u75 75),Z774⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5235,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2401,Z5992,Z2401,Z2401⟩,⟨Z3451,(R Z6765 u75 75),Z3451,Z3451⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33856 ok33856)
