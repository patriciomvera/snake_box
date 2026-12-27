import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s34322 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3187075) (lf 1106053) (lf 1106053)) (node (lf 127005875364007) (lf 9298275998224501112872) (lf 127005875364007) (lf 127005875364007)) (node (lf 128106595147913) (lf 1157552656979132428) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727060930605) (lf 8707556834106585333772) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5167521805) (lf 9150485859658302554128) (lf 5167521805) (lf 5167521805)) (node (lf 61027123585067) (lf 9298276001523035996206) (lf 61027123585067) (lf 61027123585067)) (node (lf 120410953392339) (lf 891801247240732698) (lf 120410953392339) (lf 120410953392339)) (node (lf 1135043460841767092) (lf 693636813906198550) (lf 1135043460841767092) (lf 1135043460841767092))) (node (node (lf 30238650343447) (lf 7600770212876601507868) (lf 30238650343447) (lf 30238650343447)) (node (lf 1531963) (lf 8855365006862502707272) (lf 1531963) (lf 1531963)) (node (lf 67626072694859) (lf 93469293854762) (lf 67626072694859) (lf 67626072694859)) (node (lf 3416479) (lf 8560172045895129923620) (lf 3416479) (lf 3416479))) (node (node (lf 121506572230797) (lf 8855274911780210950174) (lf 121506572230797) (lf 121506572230797)) (node (lf 2105505) (lf 9298276025712291807322) (lf 2105505) (lf 2105505)) (node (lf 106390194915959185433296928) (lf 666607519828967432) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3440961) (lf 891806192895574058) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10134560903) (lf 1144021519950659638) (lf 10134560903) (lf 10134560903)) (node (lf 92919941079177) (lf 7600977387255553949740) (lf 92919941079177) (lf 92919941079177)) (node (lf 1053955576194228418) (lf 765700457271476244) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 9298240007368016167084) (lf 7748380185467472363532) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 918820095555379332) (lf 7379400274593406222360) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 7583703081) (lf 9371846809433940754486) (lf 7583703081) (lf 7583703081)) (node (lf 14564368581) (lf 747687708901818404) (lf 14564368581) (lf 14564368581)) (node (lf 16712016089) (lf 82471560331286) (lf 16712016089) (lf 16712016089))) (node (node (lf 963870386419851398) (lf 6862999529118679597084) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8389107765) (lf 9372081006510169096264) (lf 8389107765) (lf 8389107765)) (node (lf 999920078253801626) (lf 909835987185123398) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326229) (lf 8560235096289913225252) (lf 3326229) (lf 3326229))) (node (node (lf 12819095707) (lf 9371927861033094037534) (lf 12819095707) (lf 12819095707)) (node (lf 125908377215173) (lf 1157506477221642248) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925315) (lf 8781388844198808289288) (lf 1925315) (lf 1925315)) (node (lf 3424585) (lf 909834885056249924) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1188989886728962057) (lf 7379382255796850196496) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 129204361732267) (lf 9372026947921477763116) (lf 129204361732267) (lf 129204361732267)) (node (lf 121509793849485) (lf 141297177280532) (lf 121509793849485) (lf 121509793849485)) (node (lf 140203907735727) (lf 891789699952721932) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 113261375897744) (lf 7895981166252251250712) (lf 113261375897744) (lf 113261375897744)) (node (lf 12148056213) (lf 8043681238323460374586) (lf 12148056213) (lf 12148056213)) (node (lf 119311441748119) (lf 90170758971428) (lf 119311441748119) (lf 119311441748119)) (node (lf 14020102025499227553852) (lf 765696607235948570) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 50029859676187) (lf 9371846795140289593372) (lf 50029859676187) (lf 50029859676187)) (node (lf 8523341883) (lf 9372081008709192351820) (lf 8523341883) (lf 8523341883)) (node (lf 14832853149) (lf 1157555959674814538) (lf 14832853149) (lf 14832853149)) (node (lf 3359007) (lf 8781415882289246978086) (lf 3359007) (lf 3359007))) (node (node (lf 1315079681447624741) (lf 9150404808059149271080) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 179226167279687) (lf 945844441561317384) (lf 179226167279687) (lf 179226167279687)) (node (lf 16040911015) (lf 765686711362863112) (lf 16040911015) (lf 16040911015)) (node (lf 3359067) (lf 1062958371630317638) (lf 3359067) (lf 3359067)))) (node (node (node (lf 110512261243017) (lf 9371657637358869921808) (lf 110512261243017) (lf 110512261243017)) (node (lf 130303739125925) (lf 9150485876150976970798) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040714443) (lf 1157540563022135318) (lf 16040714443) (lf 16040714443)) (node (lf 140753663541484) (lf 8781388850795878055956) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 86321931657349) (lf 9371873814539030609944) (lf 86321931657349) (lf 86321931657349)) (node (lf 855785096552431766) (lf 9150548933142830039098) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 5973385241) (lf 1157555957258895398) (lf 5973385241) (lf 5973385241)) (node (lf 140754602934462) (lf 7231871364596804927524) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 119859250970779) (lf 7379454321087469649950) (lf 119859250970779) (lf 119859250970779)) (node (lf 516153) (lf 9298239993616737894484) (lf 516153) (lf 516153)) (node (lf 14967070935) (lf 1157555961956515948) (lf 14967070935) (lf 14967070935)) (node (lf 3424553) (lf 8560235097389424853030) (lf 3424553) (lf 3424553))) (node (node (lf 1026919682362613892) (lf 9150503887250951602216) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1646665) (lf 1157509776025010188) (lf 1646665) (lf 1646665)) (node (lf 136904835670185) (lf 1062924286769856520) (lf 136904835670185) (lf 136904835670185)) (node (lf 3309935) (lf 1071972167954841682) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 9463472261) (lf 3416479) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981531652230) (lf 7600842279266732589100) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 972888033719779464) (lf 88520082243596) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1639371844329504812) (lf 6125057699778824273932) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 42334217805837) (lf 9298077826646756917264) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226795) (lf 8043618184630142189620) (lf 12819226795) (lf 12819226795)) (node (lf 1744981) (lf 945844442769276954) (lf 1744981) (lf 1744981)) (node (lf 69827109511223) (lf 747680009703178262) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1252047979033067543) (lf 8855148809891132719132) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12685107371) (lf 8855401035659521736776) (lf 12685107371) (lf 12685107371)) (node (lf 104575551798932480008470554) (lf 891820489163980868) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3547567) (lf 882795695105933348) (lf 3547567) (lf 3547567))) (node (node (lf 8117414157133615939732) (lf 7896107270340352737310) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1663171) (lf 9372063014101892137072) (lf 1663171) (lf 1663171)) (node (lf 1826977) (lf 675614719083724808) (lf 1826977) (lf 1826977)) (node (lf 3547567) (lf 945849388155682858) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1368199) (lf 963883583041880142) (lf 1368199) (lf 1368199)) (node (lf 128105521160357) (lf 9298077842039919706156) (lf 128105521160357) (lf 128105521160357)) (node (lf 59928551710789) (lf 891801246838079508) (lf 59928551710789) (lf 59928551710789)) (node (lf 9298240007367613317292) (lf 747674511876603916) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10671497351) (lf 6198817661073102192664) (lf 10671497351) (lf 10671497351)) (node (lf 1491124) (lf 9371873831031705026614) (lf 1491124) (lf 1491124)) (node (lf 1761367) (lf 882795697723179044) (lf 1761367) (lf 1761367)) (node (lf 1153058409375531192) (lf 8707601877799440515098) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 84628054252200188107210760) (lf 9371765730346996776988) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685107381) (lf 9371900864724097204300) (lf 12685107381) (lf 12685107381)) (node (lf 6241869901) (lf 1157552660871446598) (lf 6241869901) (lf 6241869901)) (node (lf 3326231) (lf 945846089889234980) (lf 3326231) (lf 3326231))) (node (node (lf 8191210140627843104918) (lf 9372080983420424912926) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111747289221) (lf 738678858701897736) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241477) (lf 7231871349203642138632) (lf 15638241477) (lf 15638241477)) (node (lf 3293515) (lf 1044942873877610564) (lf 3293515) (lf 3293515)))) (node (node (node (lf 92919001325703) (lf 5829873768000938803216) (lf 92919001325703) (lf 92919001325703)) (node (lf 128654538801323) (lf 7896026214343152943150) (lf 128654538801323) (lf 128654538801323)) (node (lf 1062970472097464516) (lf 1157515274254319638) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9372026984762366017742) (lf 909804098730672140) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10035244966473436856328) (lf 9371765728147973521432) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 12685058213) (lf 9371846811632964010042) (lf 12685058213) (lf 12685058213)) (node (lf 118211661586583) (lf 765703206922960934) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980484317) (lf 891797396802551834) (lf 16980484317) (lf 16980484317))) (node (node (lf 3959676955) (lf 9371900838335818137628) (lf 3959676955) (lf 3959676955)) (node (lf 8523341855) (lf 9298122896727891165262) (lf 8523341855) (lf 8523341855)) (node (lf 16980353229) (lf 141300801159242) (lf 16980353229) (lf 16980353229)) (node (lf 3522847) (lf 8560172046994641551398) (lf 3522847) (lf 3522847))) (node (node (lf 99517413531813) (lf 8855274917277769089064) (lf 99517413531813) (lf 99517413531813)) (node (lf 113812943986823) (lf 1157554855733985288) (lf 113812943986823) (lf 113812943986823)) (node (lf 66528037642313) (lf 8560172030501967134728) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440993) (lf 108859839397958) (lf 3440993) (lf 3440993)))) (node (node (node (lf 7379454317793297612932) (lf 7527046280379342618640) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130304812884133) (lf 9371864819434403758126) (lf 130304812884133) (lf 130304812884133)) (node (lf 1071978770998051014) (lf 1157555956185153558) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 974931) (lf 765693308701065236) (lf 974931) (lf 974931))) (node (node (lf 117108257235077) (lf 9371909843336049639448) (lf 117108257235077) (lf 117108257235077)) (node (lf 8120639541) (lf 9150566947541339553850) (lf 8120639541) (lf 8120639541)) (node (lf 14564384969) (lf 141298385240102) (lf 14564384969) (lf 14564384969)) (node (lf 1056895) (lf 747687706016137252) (lf 1056895) (lf 1056895))) (node (node (lf 51129237069845) (lf 6862963501421172195358) (lf 51129237069845) (lf 51129237069845)) (node (lf 466993) (lf 9372081013107238862932) (lf 466993) (lf 466993)) (node (lf 14967038159) (lf 141303217045614) (lf 14967038159) (lf 14967038159)) (node (lf 3457325) (lf 1044926380934758438) (lf 3457325) (lf 3457325))) (node (node (lf 1324087980348211239) (lf 8855364989270316662824) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 44535120453641) (lf 1157516373094875148) (lf 44535120453641) (lf 44535120453641)) (node (lf 9150634525732254580904) (lf 6272559594774731063308) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3457393) (lf 127551537070184) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 10000375941) (lf 3539325) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663433) (lf 9371765739143089799212) (lf 26940786663433) (lf 26940786663433)) (node (lf 1663051) (lf 725162013311025172) (lf 1663051) (lf 1663051)) (node (lf 130307900154029) (lf 7748371178268217606156) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 95118293082253) (lf 9298239956233342550032) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040583343) (lf 9371873829932193398836) (lf 16040583343) (lf 16040583343)) (node (lf 119311307530437) (lf 1062938033081122842) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986667575) (lf 7453367393773962166294) (lf 7986667575) (lf 7986667575))) (node (node (lf 100615582834823) (lf 6862945485923151052828) (lf 100615582834823) (lf 100615582834823)) (node (lf 105015911211163) (lf 8855419050058031251528) (lf 105015911211163) (lf 105015911211163)) (node (lf 121510733373595) (lf 945863684692525124) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293449) (lf 891802894092255268) (lf 3293449) (lf 3293449))) (node (node (lf 52228882915351) (lf 8855364983772758523934) (lf 52228882915351) (lf 52228882915351)) (node (lf 1459212463857270853) (lf 88519813898248) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 2105561) (lf 693629117593239560) (lf 2105561) (lf 2105561)) (node (lf 3293509) (lf 1062942978467528746) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13356032135) (lf 1144034165206794330) (lf 13356032135) (lf 13356032135)) (node (lf 1044928033423917192) (lf 9371873825534146887724) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 59929625468997) (lf 1157540562887917588) (lf 59929625468997) (lf 59929625468997)) (node (lf 62129856700463) (lf 7453250294686092181516) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 13892968593) (lf 6715371531134182948888) (lf 13892968593) (lf 13892968593)) (node (lf 1387141674337476628) (lf 9150548930943806783542) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 65426781003847) (lf 1157536165915082788) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389615707) (lf 6272640667264605274138) (lf 8389615707) (lf 8389615707))) (node (node (lf 119309428007049) (lf 8855274910680699322396) (lf 119309428007049) (lf 119309428007049)) (node (lf 12685058221) (lf 9150566957436944203852) (lf 12685058221) (lf 12685058221)) (node (lf 8389369941) (lf 141300532691014) (lf 8389369941) (lf 8389369941)) (node (lf 3490073) (lf 1062939680201080868) (lf 3490073) (lf 3490073))) (node (node (lf 270361) (lf 7895990182247599030312) (lf 270361) (lf 270361)) (node (lf 7822338331541218279556) (lf 765700456466169864) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676901) (lf 8707610875103090622472) (lf 15906676901) (lf 15906676901)) (node (lf 3359055) (lf 1071964471641882692) (lf 3359055) (lf 3359055)))) (node (node (node (lf 92918464454789) (lf 8043483056850111528976) (lf 92918464454789) (lf 92918464454789)) (node (lf 24741897609229) (lf 7896044228741662457902) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 1157518572789252118) (lf 1695823) (lf 1695823)) (node (lf 9372026984762097385646) (lf 8707908114877520871436) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 9731940489) (lf 7822320290746845429784) (lf 9731940489) (lf 9731940489)) (node (lf 65424633159703) (lf 7896134307331279798330) (lf 65424633159703) (lf 65424633159703)) (node (lf 999917878962176150) (lf 891803996489564198) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 69827243729007) (lf 945840592331096090) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 102815008792731) (lf 9150566931048665137180) (lf 102815008792731) (lf 102815008792731)) (node (lf 17114325179) (lf 9298140911126400680014) (lf 17114325179) (lf 17114325179)) (node (lf 6376087631) (lf 115459526410322) (lf 6376087631) (lf 6376087631)) (node (lf 3309861) (lf 882796794617561126) (lf 3309861) (lf 3309861))) (node (node (lf 125906229469349) (lf 7600959370658021179432) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023109831) (lf 141296371941384) (lf 127008023109831) (lf 127008023109831)) (node (lf 1621357445551554600) (lf 891787501197901832) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3539297) (lf 1044946172412493898) (lf 3539297) (lf 3539297)))) (node (node (node (lf 352269) (lf 7896026197850478526480) (lf 352269) (lf 352269)) (node (lf 1062952877763674276) (lf 9150512897748741242926) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5436465169) (lf 738678859909857306) (lf 5436465169) (lf 5436465169)) (node (lf 16711852213) (lf 891794098267668500) (lf 16711852213) (lf 16711852213))) (node (node (lf 117110136348821) (lf 9372062965723380514840) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416639157) (lf 9298239979323086733370) (lf 12416639157) (lf 12416639157)) (node (lf 16711885013) (lf 1157533967294447658) (lf 16711885013) (lf 16711885013)) (node (lf 2105599) (lf 7748398213060121411620) (lf 2105599) (lf 2105599))) (node (node (lf 85835946946058649289785356) (lf 8043564129339985739806) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564857) (lf 9150666042126304673878) (lf 1564857) (lf 1564857)) (node (lf 14966972575) (lf 5682227753418909384712) (lf 14966972575) (lf 14966972575)) (node (lf 3506485) (lf 1071947978967466022) (lf 3506485) (lf 3506485))) (node (node (lf 161631833538599) (lf 9150548923247225389096) (lf 161631833538599) (lf 161631833538599)) (node (lf 99135754527527676485877828) (lf 1157532865769537548) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906726091) (lf 8707538819708075819020) (lf 15906726091) (lf 15906726091)) (lf 3252619)))) (node (node (node (node (lf 13221666949) (lf 3473791) (lf 13221666949) (lf 13221666949)) (node (lf 57727112224777) (lf 7527172396562072010796) (lf 57727112224777) (lf 57727112224777)) (node (lf 129206509478091) (lf 738678859507204116) (lf 129206509478091) (lf 129206509478091)) (node (lf 132507057627309) (lf 738667312890281996) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 112710479093893) (lf 9372080975723843518480) (lf 112710479093893) (lf 112710479093893)) (node (lf 7583703087) (lf 8855274924974350483510) (lf 7583703087) (lf 7583703087)) (node (lf 121510330785941) (lf 88521021767706) (lf 121510330785941) (lf 121510330785941)) (node (lf 13872528070710259417144) (lf 8560235088593331830806) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 118209782145159) (lf 7379472334386467536924) (lf 118209782145159) (lf 118209782145159)) (node (lf 4094124061) (lf 9298239987019668127816) (lf 4094124061) (lf 4094124061)) (node (lf 120410684874907) (lf 1157555959272161348) (lf 120410684874907) (lf 120410684874907)) (node (lf 3440913) (lf 8707773020082839044132) (lf 3440913) (lf 3440913))) (node (node (lf 86441664369572614550798358) (lf 9371909846634584522782) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 178126521466949) (lf 10805583994) (lf 178126521466949) (lf 178126521466949)) (node (lf 1925349) (lf 7453223270889304653832) (lf 1925349) (lf 1925349)) (node (lf 3227975) (lf 93466676609066) (lf 3227975) (lf 3227975)))) (node (node (node (lf 40134926016521) (lf 1144052856904466556) (lf 40134926016521) (lf 40134926016521)) (node (lf 32438747504683) (lf 9298140892434703007788) (lf 32438747504683) (lf 32438747504683)) (node (lf 121509793849541) (lf 1071945231933227028) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507192090799) (lf 765688910654554124) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 13892968607) (lf 8855193843688383250456) (lf 13892968607) (lf 13892968607)) (node (lf 1515701) (lf 9372026953419035902006) (lf 1515701) (lf 1515701)) (node (lf 65427317907479) (lf 1062939682818326564) (lf 65427317907479) (lf 65427317907479)) (node (lf 8523833403) (lf 7231889373497756303386) (lf 8523833403) (lf 8523833403))) (node (node (lf 7969822190145161560200) (lf 7527172387765978988572) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 16980091053) (lf 9298239989218691383372) (lf 16980091053) (lf 16980091053)) (node (lf 8389369885) (lf 1157540566511796298) (lf 8389369885) (lf 8389369885)) (node (lf 3440925) (lf 7231889380094826070054) (lf 3440925) (lf 3440925))) (node (node (lf 1319065) (lf 7379508369780556333096) (lf 1319065) (lf 1319065)) (node (lf 1630279) (lf 891801246032773128) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 7453250292487068925960) (lf 16040927463) (lf 16040927463)) (node (lf 3539285) (lf 945864781318471750) (lf 3539285) (lf 3539285)))) (node (node (node (lf 110512261111941) (lf 6862900443329807499280) (lf 110512261111941) (lf 110512261111941)) (node (lf 59926403915789) (lf 9297996778346138517550) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405532717255) (lf 909815645481811990) (lf 131405532717255) (lf 131405532717255)) (node (lf 111225898279995991998988336) (lf 1062926486061547532) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 46731190542357) (lf 9371846792941266337816) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416639127) (lf 9371873833230728282170) (lf 12416639127) (lf 12416639127)) (node (lf 5973401685) (lf 1157540564095877158) (lf 5973401685) (lf 5973401685)) (node (lf 115457138711704186634616894) (lf 1062934182642941978) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 102265185861787) (lf 9372062967922403770396) (lf 102265185861787) (lf 102265185861787)) (node (lf 12819226783) (lf 9372026966613175435342) (lf 12819226783) (lf 12819226783)) (node (lf 6376054815) (lf 1157554862176436328) (lf 6376054815) (lf 6376054815)) (node (lf 3227943) (lf 8560199068592405823526) (lf 3227943) (lf 3227943))) (node (node (lf 125905692565637) (lf 8855337967672552390696) (lf 125905692565637) (lf 125905692565637)) (node (lf 7896134315035445444742) (lf 1157506477490077708) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108608430249) (lf 945830696458010632) (lf 128108608430249) (lf 128108608430249)) (node (lf 3342697) (lf 1044950570190569554) (lf 3342697) (lf 3342697)))) (node (node (node (lf 614443) (lf 7527172381168909221904) (lf 614443) (lf 614443)) (node (lf 1433647) (lf 9371909855430677545006) (lf 1433647) (lf 1433647)) (node (lf 5436416017) (lf 765700457674129434) (lf 5436416017) (lf 5436416017)) (node (lf 138555109966004) (lf 945837293796212756) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 954862087519273109) (lf 6641539521041959993372) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12416622761) (lf 8855355999663247949896) (lf 12416622761) (lf 12416622761)) (node (lf 16711884953) (lf 1157540564364312618) (lf 16711884953) (lf 16711884953)) (node (lf 3187075) (lf 765702104525652004) (lf 3187075) (lf 3187075))) (node (node (lf 85837127663781805736230924) (lf 9371765731446508404766) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1548449) (lf 9372081014206750490710) (lf 1548449) (lf 1548449)) (node (lf 778321) (lf 8707493781512778776584) (lf 778321) (lf 778321)) (node (lf 3522871) (lf 882798993372381226) (lf 3522871) (lf 3522871))) (node (node (lf 100616656707719) (lf 9150566937645734903848) (lf 100616656707719) (lf 100616656707719)) (node (lf 128106595147973) (lf 1157536164304470028) (lf 128106595147973) (lf 128106595147973)) (node (lf 15772246187) (lf 6272586616372495335436) (lf 15772246187) (lf 15772246187)) (lf 3449251))))) (node (node (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (node (lf 819750800968704134) (lf 9372062974519473537064) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 128107668906181) (lf 1157554856002420748) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129722466349) (lf 8781343810401557757964) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 24740957921293) (lf 9298059812248247402512) (lf 24740957921293) (lf 24740957921293)) (node (lf 105015105904807) (lf 9372062977818008420398) (lf 105015105904807) (lf 105015105904807)) (node (lf 117661972979906) (lf 1157533966220705818) (lf 117661972979906) (lf 117661972979906)) (node (lf 8523817079) (lf 693636814174634006) (lf 8523817079) (lf 8523817079))) (node (node (lf 47830836387863) (lf 7822131141761518780444) (lf 47830836387863) (lf 47830836387863)) (node (lf 67624059232299) (lf 9150512912042392404040) (lf 67624059232299) (lf 67624059232299)) (node (lf 50033349713947) (lf 141298653642794) (lf 50033349713947) (lf 50033349713947)) (node (lf 3449251) (lf 8707745998485074772004) (lf 3449251) (lf 3449251))) (node (node (lf 121508719730843) (lf 9150422816960100646942) (lf 121508719730843) (lf 121508719730843)) (node (lf 1153025970829459616) (lf 9372063002007264231514) (lf 1153025970829459616) (lf 1153025970829459616)) (node (lf 1827037) (lf 7231799291609604079624) (lf 1827037) (lf 1827037)) (node (lf 3473729) (lf 8560199070791429079082) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11208302727) (lf 981891933633462330) (lf 11208302727) (lf 11208302727)) (node (lf 128104447402149) (lf 8043699245025388494892) (lf 128104447402149) (lf 128104447402149)) (node (lf 1053962173263995074) (lf 1157518572655034388) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 8855504637150434525356) (lf 8560036924712169029644) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 918828891648401540) (lf 7895909108658213191704) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7583703057) (lf 9371864823832450269238) (lf 7583703057) (lf 7583703057)) (node (lf 14832804037) (lf 1157516374705487908) (lf 14832804037) (lf 14832804037)) (node (lf 16712016057) (lf 6272631660065350516762) (lf 16712016057) (lf 16712016057))) (node (node (lf 1253401) (lf 7379508363183486566428) (lf 1253401) (lf 1253401)) (node (lf 4094009373) (lf 8855365009061525962828) (lf 4094009373) (lf 4094009373)) (node (lf 990912328639266970) (lf 1157536168196784198) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162391) (lf 8707809048879858073636) (lf 3162391) (lf 3162391))) (node (node (lf 14966579355) (lf 9298239963929923944478) (lf 14966579355) (lf 14966579355)) (node (lf 117111478853765) (lf 725162012505718792) (lf 117111478853765) (lf 117111478853765)) (node (lf 128658297356482) (lf 738665113598590984) (lf 128658297356482) (lf 128658297356482)) (node (lf 3457353) (lf 945863681806843972) (lf 3457353) (lf 3457353)))) (node (node (node (lf 84122371432583) (lf 7895891089861657165840) (lf 84122371432583) (lf 84122371432583)) (node (lf 129205167038635) (lf 9298276000423524368428) (lf 129205167038635) (lf 129205167038635)) (node (lf 130305886871693) (lf 725164212468531222) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507191861423) (lf 891789700221157388) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 113261375897734) (lf 7379481339386699038744) (lf 113261375897734) (lf 113261375897734)) (node (lf 1482917) (lf 8855337977568157040698) (lf 1482917) (lf 1482917)) (node (lf 119311441649815) (lf 141298250989604) (lf 119311441649815) (lf 119311441649815)) (node (lf 14020102025499227422780) (lf 882790197279359002) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 3959660571) (lf 8043699236229295472668) (lf 3959660571) (lf 3959660571)) (node (lf 4228309039) (lf 8043744299713359953998) (lf 4228309039) (lf 4228309039)) (node (lf 14832804045) (lf 111061479899210) (lf 14832804045) (lf 14832804045)) (node (lf 3408159) (lf 765703204037279782) (lf 3408159) (lf 3408159))) (node (node (lf 160531650773029) (lf 9371765736944066543656) (lf 160531650773029) (lf 160531650773029)) (node (lf 179226167328839) (lf 1157540562082611208) (lf 179226167328839) (lf 179226167328839)) (node (lf 15503777959) (lf 765686711631298568) (lf 15503777959) (lf 15503777959)) (node (lf 3318163) (lf 1062958371898753094) (lf 3318163) (lf 3318163)))) (node (node (node (lf 6198790635083801870468) (lf 7379454313390888255504) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 130304812884139) (lf 9371846805035894243374) (lf 130304812884139) (lf 130304812884139)) (node (lf 14966972615) (lf 1044923634303172630) (lf 14966972615) (lf 14966972615)) (node (lf 140753663541480) (lf 738671710936793108) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 99516339658901) (lf 8043735262827291246616) (lf 99516339658901) (lf 99516339658901)) (node (lf 3825655833) (lf 9298122885732774887482) (lf 3825655833) (lf 3825655833)) (node (lf 8120901705) (lf 91270270599206) (lf 8120901705) (lf 8120901705)) (node (lf 1153061708313116862) (lf 7305658340891777351716) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 1286173) (lf 7895963155152276619294) (lf 1286173) (lf 1286173)) (node (lf 516145) (lf 9372026969911710318676) (lf 516145) (lf 516145)) (node (lf 14967070927) (lf 141303082827884) (lf 14967070927) (lf 14967070927)) (node (lf 3457321) (lf 945847189132427302) (lf 3457321) (lf 3457321))) (node (node (lf 1026919682631049348) (lf 9298077839840896450600) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 44535120453701) (lf 738678858970333196) (lf 44535120453701) (lf 44535120453701)) (node (lf 9150666052579048063176) (lf 1062924287038291976) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3342703) (lf 1071972168223277138) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 10000343173) (lf 3441021) (lf 10000343173) (lf 10000343173)) (node (lf 1384489) (lf 8855220876281263800364) (lf 1384489) (lf 1384489)) (node (lf 1044945627757707400) (lf 141296640376844) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1639378441399271468) (lf 6272631652368769122316) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 86321394720901) (lf 9371864802941729341456) (lf 86321394720901) (lf 86321394720901)) (node (lf 16040452267) (lf 7822320306140008218676) (lf 16040452267) (lf 16040452267)) (node (lf 46734814781461) (lf 1157540563290570778) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528440148023) (lf 7748398205363540017174) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 87421443301511) (lf 9150296715071022415900) (lf 87421443301511) (lf 87421443301511)) (node (lf 12685107355) (lf 9150548940839411433544) (lf 12685107355) (lf 12685107355)) (node (lf 104576584825608357357895706) (lf 1157533969039278148) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3383707) (lf 7453376408669798318116) (lf 3383707) (lf 3383707))) (node (node (lf 8117414157133615939724) (lf 8043681222930297585694) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1728707) (lf 9372081028500401651824) (lf 1728707) (lf 1728707)) (node (lf 1810649) (lf 6272586614173472079880) (lf 1810649) (lf 1810649)) (node (lf 3178821) (lf 945849388424118314) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1630343) (lf 981897981551394894) (lf 1630343) (lf 1630343)) (node (lf 128104447385737) (lf 9371864818334892130348) (lf 128104447385737) (lf 128104447385737)) (node (lf 42336231399437) (lf 1157533965818052628) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 747674512145039372) (lf 1957999) (lf 1957999))) (node (node (lf 11745239175) (lf 6862900447727854010392) (lf 11745239175) (lf 11745239175)) (node (lf 1523892) (lf 9371900852629469298742) (lf 1523892) (lf 1523892)) (node (lf 48934106587159) (lf 891802896977936420) (lf 48934106587159) (lf 48934106587159)) (node (lf 8523849851) (lf 8781388854094412939290) (lf 8523849851) (lf 8523849851))) (node (node (lf 84628054252200188107194376) (lf 7379535384781250838556) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12685107373) (lf 8855401037858544992332) (lf 12685107373) (lf 12685107373)) (node (lf 8389369947) (lf 1157554859894734918) (lf 8389369947) (lf 8389369947)) (node (lf 3408153) (lf 1044925281423130660) (lf 3408153) (lf 3408153))) (node (node (lf 1318945) (lf 7527046293573482151976) (lf 1318945) (lf 1318945)) (node (lf 125907840311429) (lf 1157515273314795528) (lf 125907840311429) (lf 125907840311429)) (node (lf 15638241445) (lf 7453232278088559411208) (lf 15638241445) (lf 15638241445)) (node (lf 3391821) (lf 1062957272118689860) (lf 3391821) (lf 3391821)))) (node (node (node (lf 110511187370119) (lf 6198808649475800924176) (lf 110511187370119) (lf 110511187370119)) (node (lf 128655344107691) (lf 9150404811357684154414) (lf 128655344107691) (lf 128655344107691)) (node (lf 990904631520952460) (lf 747686058896179222) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9372026984762366017710) (lf 8707809035685718540300) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10035389090458612408332) (lf 7379535382582227583000) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 12148056213) (lf 8043699252721969889338) (lf 12148056213) (lf 12148056213)) (node (lf 122609976533143) (lf 1157518573862993958) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980484285) (lf 909811795043631130) (lf 16980484285) (lf 16980484285))) (node (node (lf 6107160603) (lf 8043744272225569259548) (lf 6107160603) (lf 6107160603)) (node (lf 12819325111) (lf 9371909873022863589454) (lf 12819325111) (lf 12819325111)) (node (lf 14832738461) (lf 1157552661676752978) (lf 14832738461) (lf 14832738461)) (node (lf 3178789) (lf 8707745999584586399782) (lf 3178789) (lf 3178789))) (node (node (lf 95119098552453) (lf 9150422822457658785832) (lf 95119098552453) (lf 95119098552453)) (node (lf 127008023060679) (lf 1071945231127920648) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642281) (lf 882780301674709000) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473761) (lf 945866980341727306) (lf 3473761) (lf 3473761)))) (node (node (node (lf 7379454317793767399558) (lf 9371720687753653223440) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 130303739076749) (lf 7896134300734210031662) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465229) (lf 141297311465494) (lf 5436465229) (lf 5436465229)) (node (lf 1007699) (lf 882786898744475668) (lf 1007699) (lf 1007699))) (node (node (lf 117110136316053) (lf 9150666008041444212760) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825541145) (lf 9298140900131284402234) (lf 3825541145) (lf 3825541145)) (node (lf 16711885015) (lf 882798996258062378) (lf 16711885015) (lf 16711885015)) (node (lf 1056893) (lf 747687706284572708) (lf 1056893) (lf 1056893))) (node (node (lf 33537051025421) (lf 8043555122140730982430) (lf 33537051025421) (lf 33537051025421)) (node (lf 1056825) (lf 8855419057754612645974) (lf 1056825) (lf 1056825)) (node (lf 17114587351) (lf 141303217078382) (lf 17114587351) (lf 17114587351)) (node (lf 3506477) (lf 1062940779444273190) (lf 3506477) (lf 3506477))) (node (node (lf 1324087980348211239) (lf 9150512894450206359592) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 48933166964745) (lf 765700456734605324) (lf 48933166964745) (lf 48933166964745)) (node (lf 9150666052579047833768) (lf 8707529812508821061644) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3482023) (lf 129750560325740) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 11074117765) (lf 3359103) (lf 11074117765) (lf 11074117765)) (node (lf 31338833174537) (lf 8043618180232095678508) (lf 31338833174537) (lf 31338833174537)) (node (lf 5302231115) (lf 1157507577538592788) (lf 5302231115) (lf 5302231115)) (node (lf 132507057823917) (lf 8560027917512914272268) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 112710479126669) (lf 9372026932528314974224) (lf 112710479126669) (lf 112710479126669)) (node (lf 1071961176664260774) (lf 9298239976024551850036) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14564368595) (lf 1157554856941944858) (lf 14564368595) (lf 14564368595)) (node (lf 69826975031351) (lf 7748542320551616135190) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 118207768879239) (lf 7379454319987958022172) (lf 118207768879239) (lf 118207768879239)) (node (lf 12550758555) (lf 9150566955237920948296) (lf 12550758555) (lf 12550758555)) (node (lf 122610245066955) (lf 1157540566109143108) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326217) (lf 891802894360690724) (lf 3326217) (lf 3326217))) (node (node (lf 52231030431771) (lf 8043735266125826129950) (lf 52231030431771) (lf 52231030431771)) (node (lf 1459212463857270853) (lf 88520082333708) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1777825) (lf 6272631650169745866760) (lf 1777825) (lf 1777825)) (node (lf 3342661) (lf 1062942978735964202) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1122313) (lf 1135039060579942512) (lf 1122313) (lf 1122313)) (node (lf 1044936279962468488) (lf 9371900847131911159852) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 59928551661581) (lf 1044923634168954900) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826438094895) (lf 7748398199865981878284) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 11745353863) (lf 7379454317788934766616) (lf 11745353863) (lf 11745353863)) (node (lf 11363464596172608667668) (lf 9371909859828724056118) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 47834326425623) (lf 945846092506480676) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389615675) (lf 8560036932408750424090) (lf 8389615675) (lf 8389615675))) (node (node (lf 7969714099905612644488) (lf 9150422815860589019164) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12685058205) (lf 9298140910026889052236) (lf 12685058205) (lf 12685058205)) (node (lf 6241820701) (lf 108862456676422) (lf 6241820701) (lf 6241820701)) (node (lf 3522841) (lf 1071946879187402788) (lf 3522841) (lf 3522841))) (node (node (lf 270353) (lf 8855220874082240544808) (lf 270353) (lf 270353)) (node (lf 8412634141899923931268) (lf 1157518571849728008) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876165) (lf 747672312853348360) (lf 1876165) (lf 1876165)) (node (lf 3391829) (lf 107760327770180) (lf 3391829) (lf 3391829)))) (node (node (node (lf 110510650499205) (lf 9371648630159615164432) (lf 110510650499205) (lf 110510650499205)) (node (lf 59926403964965) (lf 8043618181331607306286) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535523139655) (lf 882794047717539862) (lf 44535523139655) (lf 44535523139655)) (node (lf 1974385) (lf 1044912087283597324) (lf 1974385) (lf 1974385))) (node (node (lf 87970662154376) (lf 7896107267041817853976) (lf 87970662154376) (lf 87970662154376)) (node (lf 11437260579666835849238) (lf 8043708259921224646714) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 972895731106496662) (lf 1157533967026012198) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 69827243663455) (lf 1044919783864991770) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 120407194837147) (lf 9298140883638609985564) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819292335) (lf 9371927887421373104206) (lf 12819292335) (lf 12819292335)) (node (lf 8523604059) (lf 141301337997394) (lf 8523604059) (lf 8523604059)) (node (lf 3326245) (lf 891803993603883046) (lf 3326245) (lf 3326245))) (node (node (lf 125905424130181) (lf 7822320299542938452008) (lf 125905424130181) (lf 125905424130181)) (node (lf 118211393151111) (lf 88519813840904) (lf 118211393151111) (lf 118211393151111)) (node (lf 1621361843598065704) (lf 909801899438981128) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3178857) (lf 1062960570653573194) (lf 3178857) (lf 3178857)))) (node (node (node (lf 614413) (lf 9371765723749927010320) (lf 614413) (lf 614413)) (node (lf 1062944631225090188) (lf 8043744282121173909550) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7583965261) (lf 1157515274522755098) (lf 7583965261) (lf 7583965261)) (node (lf 16980287669) (lf 909808496508747796) (lf 16980287669) (lf 16980287669))) (node (node (lf 117110136283269) (lf 9372080980121890029592) (lf 117110136283269) (lf 117110136283269)) (node (lf 12416639145) (lf 9372026955618059157562) (lf 12416639145) (lf 12416639145)) (node (lf 14564368537) (lf 909820594022334506) (lf 14564368537) (lf 14564368537)) (node (lf 2105597) (lf 8560054952304818077732) (lf 2105597) (lf 2105597))) (node (node (lf 85837127537679366701088780) (lf 6862999530218191224862) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564833) (lf 9298239994716249522262) (lf 1564833) (lf 1564833)) (node (lf 17114587295) (lf 6051162634893771505672) (lf 17114587295) (lf 17114587295)) (node (lf 3359031) (lf 91267653353510) (lf 3359031) (lf 3359031))) (node (node (lf 100617059377319) (lf 9298122875837170237480) (lf 100617059377319) (lf 100617059377319)) (node (lf 99135754527527676485877768) (lf 891801246301208588) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906726059) (lf 675616918106980364) (lf 15906726059) (lf 15906726059)) (lf 3375481)))) (node (node (node (node (lf 13221798021) (lf 3506559) (lf 13221798021) (lf 13221798021)) (node (lf 89464347826477860678582280) (lf 8855337969871575646252) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 129207314784459) (lf 1157515274120101908) (lf 129207314784459) (lf 129207314784459)) (node (lf 130307497500845) (lf 6272640659568023879692) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112711552835717) (lf 5829873772398985314328) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288702993) (lf 9371783759039157452854) (lf 3288702993) (lf 3288702993)) (node (lf 14295916741) (lf 141297579900954) (lf 14295916741) (lf 14295916741)) (node (lf 13872528070710259286072) (lf 8707809041183276679190) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 819742003801809030) (lf 8043555121041219354652) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 8389107771) (lf 9372026963314640552008) (lf 8389107771) (lf 8389107771)) (node (lf 999920078253867210) (lf 141300398473284) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3457297) (lf 8781559996377811468324) (lf 3457297) (lf 3457297))) (node (node (lf 10551960982613844549658) (lf 8855419026968287068190) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 117111747322053) (lf 725156514947497992) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876163) (lf 7748371176069194350600) (lf 1876163) (lf 1876163)) (node (lf 3293511) (lf 891820486278299716) (lf 3293511) (lf 3293511)))) (node (node (node (lf 40134926082057) (lf 5756068777307456864272) (lf 40134926082057) (lf 40134926082057)) (node (lf 3154485291) (lf 9371927868729675431980) (lf 3154485291) (lf 3154485291)) (node (lf 130305886871749) (lf 1157555956050935828) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507192058063) (lf 7453367388276404027404) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 95668115996806) (lf 9371702677753190219800) (lf 95668115996806) (lf 95668115996806)) (node (lf 12685058213) (lf 9372062982216054931510) (lf 12685058213) (lf 12685058213)) (node (lf 65426780905495) (lf 1157554857613033508) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827243499579) (lf 7305676349792728727578) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1269787) (lf 7822320292945868685340) (lf 1269787) (lf 1269787)) (node (lf 16980091037) (lf 9372026965513663807564) (lf 16980091037) (lf 16980091037)) (node (lf 14832853205) (lf 1044946175029739594) (lf 14832853205) (lf 14832853205)) (node (lf 3473693) (lf 7453250308979743342630) (lf 3473693) (lf 3473693))) (node (node (lf 1319057) (lf 7379517376979811090472) (lf 1319057) (lf 1319057)) (node (lf 47834058006599) (lf 1157533965012746248) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257863) (lf 7748398197666958622728) (lf 15638257863) (lf 15638257863)) (node (lf 3424599) (lf 945864781586907206) (lf 3424599) (lf 3424599)))) (node (node (node (lf 92919001391241) (lf 7379409277394614468624) (lf 92919001391241) (lf 92919001391241)) (node (lf 90673421238059478307651596) (lf 9371783754641110941742) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13893198023) (lf 1157536164975558678) (lf 13893198023) (lf 13893198023)) (node (lf 111225898279995991730552880) (lf 76974002192396) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 46732801155093) (lf 8855355973274968883224) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819292327) (lf 8043735281518988918842) (lf 12819292327) (lf 12819292327)) (node (lf 8120901719) (lf 1044926383820439590) (lf 8120901719) (lf 8120901719)) (node (lf 115457138711704186097745982) (lf 1071941381629263898) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 119857371906203) (lf 9372080982320913285148) (lf 119857371906203) (lf 119857371906203)) (node (lf 17114325167) (lf 9298276019115222040654) (lf 17114325167) (lf 17114325167)) (node (lf 8523604047) (lf 1157555961688080488) (lf 8523604047) (lf 8523604047)) (node (lf 3260711) (lf 8781559997477323096102) (lf 3260711) (lf 3260711))) (node (node (lf 810742502202318980) (lf 9150485872852442087464) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8486430125394151096454) (lf 725162012774154252) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108474212521) (lf 945830696726446088) (lf 128108474212521) (lf 128108474212521)) (node (lf 3244397) (lf 1044950570459005010) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1155085) (lf 7822320286348798918672) (lf 1155085) (lf 1155085)) (node (lf 61026184060971) (lf 9371927869829187059758) (lf 61026184060971) (lf 61026184060971)) (node (lf 7583965201) (lf 1157518573057687578) (lf 7583965201) (lf 7583965201)) (node (lf 138555109834932) (lf 1044916485330108436) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 954862087250813060) (lf 6862900449926877265948) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12416622745) (lf 9150503904843137646664) (lf 12416622745) (lf 12416622745)) (node (lf 9150562459341049888920) (lf 1157552658992398378) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3252619) (lf 765702104794087460) (lf 3252619) (lf 3252619))) (node (node (lf 86322065875085) (lf 7379535385880762466334) (lf 86322065875085) (lf 86322065875085)) (node (lf 2105533) (lf 9150666044325327929434) (lf 2105533) (lf 2105533)) (node (lf 761945) (lf 630578722541502472) (lf 761945) (lf 761945)) (node (lf 3350935) (lf 882798993640816682) (lf 3350935) (lf 3350935))) (node (node (lf 127005875314855) (lf 9371927866530652176424) (lf 127005875314855) (lf 127005875314855)) (node (lf 110514274869385) (lf 945844441829752844) (lf 110514274869385) (lf 110514274869385)) (node (lf 1071986469458493610) (lf 7231817308207136849932) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3473785))))) (node (node (node (node (node (lf 1597575) (lf 3375485) (lf 1597575) (lf 1597575)) (node (lf 1035923583082487942) (lf 9372080988917983051816) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 128106595131529) (lf 1071945231396356108) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792233005) (lf 693631316348059660) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 42333143965709) (lf 9371846788543219826704) (lf 42333143965709) (lf 42333143965709)) (node (lf 11745452199) (lf 9372080992216517935150) (lf 11745452199) (lf 11745452199)) (node (lf 119860996235458) (lf 909815645750247450) (lf 119860996235458) (lf 119860996235458)) (node (lf 8121147479) (lf 8781388851895389683734) (lf 8121147479) (lf 8121147479))) (node (node (lf 47832447000599) (lf 7895918118056491204636) (lf 47832447000599) (lf 47832447000599)) (node (lf 67624193450011) (lf 9371873840927309676616) (lf 67624193450011) (lf 67624193450011)) (node (lf 67626072694811) (lf 93469293887530) (lf 67626072694811) (lf 67626072694811)) (node (lf 3482023) (lf 8781532974780047196196) (lf 3482023) (lf 3482023))) (node (node (lf 121506572181645) (lf 9297996769550045495326) (lf 121506572181645) (lf 121506572181645)) (node (lf 1614019) (lf 9372081016405773746266) (lf 1614019) (lf 1614019)) (node (lf 1827033) (lf 7748308125674411048968) (lf 1827033) (lf 1827033)) (node (lf 3506497) (lf 909820591136653354) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13355786375) (lf 981894683016511560) (lf 13355786375) (lf 13355786375)) (node (lf 101716168335497) (lf 8855355984270085161004) (lf 101716168335497) (lf 101716168335497)) (node (lf 1053962173398212802) (lf 882794047583322132) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 9298240007368015970476) (lf 8707610877302113878028) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 918828892453732493) (lf 8043483061248158040088) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12550856885) (lf 7896134305132256542774) (lf 12550856885) (lf 12550856885)) (node (lf 14295802005) (lf 765702107411333156) (lf 14295802005) (lf 14295802005)) (node (lf 16711884985) (lf 7231862351899992031258) (lf 16711884985) (lf 16711884985))) (node (node (lf 13745439023113) (lf 7379517370382741323804) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107757) (lf 9298086866831360507980) (lf 8389107757) (lf 8389107757)) (node (lf 999919527894007962) (lf 945864784204152902) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3277079) (lf 8781596025174830497828) (lf 3277079) (lf 3277079))) (node (node (lf 12819095703) (lf 9372026940224896368670) (lf 12819095703) (lf 12819095703)) (node (lf 125907571875973) (lf 1157507576733286408) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906709733) (lf 738665113867026440) (lf 15906709733) (lf 15906709733)) (node (lf 3490121) (lf 945863682075279428) (lf 3490121) (lf 3490121)))) (node (node (node (lf 92918464454791) (lf 8043465042451602014224) (lf 92918464454791) (lf 92918464454791)) (node (lf 129205167055019) (lf 9372062976718496792620) (lf 129205167055019) (lf 129205167055019)) (node (lf 130305886822541) (lf 1157509776696098838) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407143362735) (lf 7748542315054057996300) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 1187857) (lf 7379508360984463310872) (lf 1187857) (lf 1187857)) (node (lf 1482901) (lf 9150485882748046737466) (lf 1482901) (lf 1482901)) (node (lf 122609976631495) (lf 90170759004196) (lf 122609976631495) (lf 122609976631495)) (node (lf 114852675792889672121417788) (lf 882790197547794458) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6107144219) (lf 9371864809538799108124) (lf 6107144219) (lf 6107144219)) (node (lf 4228309023) (lf 8855401038958056620110) (lf 4228309023) (lf 4228309023)) (node (lf 16980353237) (lf 141300801126474) (lf 16980353237) (lf 16980353237)) (node (lf 3440927) (lf 765703204305715238) (lf 3440927) (lf 3440927))) (node (node (lf 160532187643941) (lf 7379535391378320605224) (lf 160532187643941) (lf 160532187643941)) (node (lf 118211393167559) (lf 1044923633363648520) (lf 118211393167559) (lf 118211393167559)) (node (lf 1071984270166769830) (lf 7453367386077380771848) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3375457) (lf 1071965570885075014) (lf 3375457) (lf 3375457)))) (node (node (node (lf 7379382255801213173892) (lf 8043537100045640073232) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130303739125901) (lf 8855355985369596788782) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040714439) (lf 1157552657650221078) (lf 16040714439) (lf 16040714439)) (node (lf 140753663525096) (lf 747678910191550484) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 117108525703317) (lf 8043744270026546003992) (lf 117108525703317) (lf 117108525703317)) (node (lf 8120639543) (lf 9371909862027747311674) (lf 8120639543) (lf 8120639543)) (node (lf 8120901657) (lf 141298385207334) (lf 8120901657) (lf 8120901657)) (node (lf 1153061708313116862) (lf 7748380198661611896868) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 15944730714125) (lf 8043537107742221467678) (lf 15944730714125) (lf 15944730714125)) (node (lf 499769) (lf 9298276022413756923988) (lf 499769) (lf 499769)) (node (lf 17114587355) (lf 129753177604204) (lf 17114587355) (lf 17114587355)) (node (lf 3244331) (lf 945847189400862758) (lf 3244331) (lf 3244331))) (node (node (lf 1368103) (lf 9371864816135868874792) (lf 1368103) (lf 1368103)) (node (lf 57729259987013) (lf 1157515273583230988) (lf 57729259987013) (lf 57729259987013)) (node (lf 9150666052579048063144) (lf 74774978936840) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3408241) (lf 1062977063327989864) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 11074084997) (lf 3473789) (lf 11074084997) (lf 11074084997)) (node (lf 22542605918217) (lf 9371729710346070769708) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044953874296258696) (lf 88520082276364) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 132507057873069) (lf 7231862344203410636812) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 95117487743109) (lf 8043744265628499492880) (lf 95117487743109) (lf 95117487743109)) (node (lf 12819226791) (lf 8855355988668131672116) (lf 12819226791) (lf 12819226791)) (node (lf 12544200349672429731860) (lf 1044923634571608090) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 8523800663) (lf 765694407944257558) (lf 8523800663) (lf 8523800663))) (node (node (lf 100615985504407) (lf 9297870667660967264284) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819325099) (lf 9298122893429356281928) (lf 12819325099) (lf 12819325099)) (node (lf 121510733439179) (lf 909834887673495620) (lf 121510733439179) (lf 121510733439179)) (node (lf 3178761) (lf 7748524313849688014884) (lf 3178761) (lf 3178761))) (node (node (lf 8117414157133615890572) (lf 8043699237328807100446) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1613893) (lf 9372081032898448162936) (lf 1613893) (lf 1613893)) (node (lf 2105565) (lf 7748326140072920563720) (lf 2105565) (lf 2105565)) (node (lf 3195205) (lf 1044928579958013994) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208417415) (lf 981902379597906006) (lf 11208417415) (lf 11208417415)) (node (lf 828755251310133384) (lf 8855364991469339918380) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 59928551710733) (lf 909815645347594260) (lf 59928551710733) (lf 59928551710733)) (node (lf 69826572574799) (lf 7231889365801174908940) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 13892722823) (lf 7379409281792660979736) (lf 13892722823) (lf 13892722823)) (node (lf 1523894) (lf 8043744286519220420662) (lf 1523894) (lf 1523894)) (node (lf 65427317907539) (lf 1157533966891794468) (lf 65427317907539) (lf 65427317907539)) (node (lf 69827377979483) (lf 738675009203240986) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 84122774184073) (lf 7822257242551085383708) (lf 84122774184073) (lf 84122774184073)) (node (lf 12685107357) (lf 9298122895628379537484) (lf 12685107357) (lf 12685107357)) (node (lf 6241869853) (lf 1157555959406379078) (lf 6241869853) (lf 6241869853)) (node (lf 3424537) (lf 1044925281691566116) (lf 3424537) (lf 3424537))) (node (node (lf 270367) (lf 6862972514117985091624) (lf 270367) (lf 270367)) (node (lf 125908377182341) (lf 747686057956655112) (lf 125908377182341) (lf 125908377182341)) (node (lf 1941733) (lf 7748380183268449107976) (lf 1941733) (lf 1941733)) (node (lf 3457357) (lf 1062957272387125316) (lf 3457357) (lf 3457357)))) (node (node (node (lf 110512261111943) (lf 6862891436130552741904) (lf 110512261111943) (lf 110512261111943)) (node (lf 128655344124075) (lf 9371765740242601426990) (lf 128655344124075) (lf 128655344124075)) (node (lf 1062970472097464460) (lf 1157516373765963798) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8855513644349823500462) (lf 945832895481266188) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10035389090458612408328) (lf 8043618169236979400728) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 1499191) (lf 8855355991966666555450) (lf 1499191) (lf 1499191)) (node (lf 999917878962176198) (lf 882796797234806822) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 16980353213) (lf 909811795312066586) (lf 16980353213) (lf 16980353213))) (node (node (lf 50031738740763) (lf 9371909845535072895004) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325103) (lf 8855419053356566134862) (lf 12819325103) (lf 12819325103)) (node (lf 16980353181) (lf 1157554860700041298) (lf 16980353181) (lf 16980353181)) (node (lf 3195173) (lf 8781532975879558823974) (lf 3195173) (lf 3195173))) (node (node (lf 125905692598437) (lf 9371783751342576058408) (lf 125905692598437) (lf 125905692598437)) (node (lf 118210990497927) (lf 1157555955245629448) (lf 118210990497927) (lf 118210990497927)) (node (lf 62129453998121) (lf 882780301943144456) (lf 62129453998121) (lf 62129453998121)) (node (lf 3490145) (lf 945866980610162762) (lf 3490145) (lf 3490145)))) (node (node (node (lf 7379454317793767399556) (lf 7379508356586416799760) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 130304812884109) (lf 8043708253324154880046) (lf 130304812884109) (lf 130304812884109)) (node (lf 5436465225) (lf 88520753365014) (lf 5436465225) (lf 5436465225)) (node (lf 16980582613) (lf 882786899012911124) (lf 16980582613) (lf 16980582613))) (node (node (lf 99516339626117) (lf 9372026936926361485336) (lf 99516339626117) (lf 99516339626117)) (node (lf 8120639529) (lf 9371927876426256826426) (lf 8120639529) (lf 8120639529)) (node (lf 14564384921) (lf 1157532867782803498) (lf 14564384921) (lf 14564384921)) (node (lf 1056889) (lf 7231889378995314442276) (lf 1056889) (lf 1056889))) (node (node (lf 51129237069837) (lf 8855211861385427648542) (lf 51129237069837) (lf 51129237069837)) (node (lf 96718788214909369626001440) (lf 9298140915524447191126) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967038111) (lf 10805526646) (lf 14967038111) (lf 14967038111)) (node (lf 3391797) (lf 1062940779712708646) (lf 3391797) (lf 3391797))) (node (node (lf 161631296618535) (lf 9371873823335123632168) (lf 161631296618535) (lf 161631296618535)) (node (lf 57729259986953) (lf 1157518572118163468) (lf 57729259986953) (lf 57729259986953)) (node (lf 9150666052578913616040) (lf 666609718583787532) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3506545) (lf 130850071953518) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 13221601413) (lf 3383707) (lf 13221601413) (lf 13221601413)) (node (lf 57727112241161) (lf 8855274919476792344620) (lf 57727112241161) (lf 57727112241161)) (node (lf 1486237360290627659) (lf 725164212334313492) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 139104396091597) (lf 8781388846397831544844) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 112711552868493) (lf 9298275985030361579536) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719405) (lf 9372026952319524274228) (lf 3288719405) (lf 3288719405)) (node (lf 121510330785989) (lf 1071945232335880218) (lf 121510330785989) (lf 121510330785989)) (node (lf 2039929) (lf 909809596020375574) (lf 2039929) (lf 2039929))) (node (node (lf 118209782161559) (lf 8043537106642709839900) (lf 118209782161559) (lf 118209782161559)) (node (lf 855787295844155546) (lf 9298140907827865796680) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122610245066907) (lf 1157552660737228868) (lf 122610245066907) (lf 122610245066907)) (node (lf 3375377) (lf 7748542328248197529636) (lf 3375377) (lf 3375377))) (node (node (lf 10551816850933027127318) (lf 8043744273325080887326) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 178125984563269) (lf 141300800765985) (lf 178125984563269) (lf 178125984563269)) (node (lf 1153043565163249824) (lf 7231862342004387381256) (lf 1153043565163249824) (lf 1153043565163249824)) (node (lf 3162439) (lf 1071950177722286122) (lf 3162439) (lf 3162439)))) (node (node (node (lf 22541666230281) (lf 1144046259834699888) (lf 22541666230281) (lf 22541666230281)) (node (lf 1044936279962452104) (lf 8043744281021662281772) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 100344827939109294114947084) (lf 1157552657516003348) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1648379043718479918) (lf 8560054939110678544396) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 13892837511) (lf 7895963151853741735960) (lf 13892837511) (lf 13892837511)) (node (lf 12416622757) (lf 9371927874227233570870) (lf 12416622757) (lf 12416622757)) (node (lf 65426781003799) (lf 1044925284308811812) (lf 65426781003799) (lf 65426781003799)) (node (lf 68727731871803) (lf 747682208457998362) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 7969822190145161576596) (lf 9297996768450533867548) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16980091061) (lf 9371927886321861476428) (lf 16980091061) (lf 16980091061)) (node (lf 8389369933) (lf 141300532723782) (lf 8389369933) (lf 8389369933)) (node (lf 3375389) (lf 1071946879455838244) (lf 3375389) (lf 3375389))) (node (node (lf 1319071) (lf 9150368779262130241576) (lf 1319071) (lf 1319071)) (node (lf 8412670170696942895236) (lf 882794046778015752) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876133) (lf 747672313121783816) (lf 1876133) (lf 1876133)) (node (lf 3424597) (lf 909835984299442246) (lf 3424597) (lf 3424597)))) (node (node (node (lf 92919001325701) (lf 6198817656675055681552) (lf 92919001325701) (lf 92919001325701)) (node (lf 59926403964941) (lf 8855274920576303972398) (lf 59926403964941) (lf 59926403964941)) (node (lf 61028197556295) (lf 891801246972297238) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129856946281) (lf 1044912087552032780) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1220629) (lf 8043681219631762702360) (lf 1220629) (lf 1220629)) (node (lf 11437512784544570728470) (lf 8855364999165921312826) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 999917878962077846) (lf 1157536166049300518) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 69827243663423) (lf 1044919784133427226) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 120409073885339) (lf 9371927859933582409756) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819292319) (lf 9150666037728258162766) (lf 12819292319) (lf 12819292319)) (node (lf 6376087583) (lf 115459526443090) (lf 6376087583) (lf 6376087583)) (node (lf 3162407) (lf 891803993872318502) (lf 3162407) (lf 3162407))) (node (node (lf 99517413499013) (lf 7896107275837910876200) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023044231) (lf 141296371974152) (lf 127008023044231) (lf 127008023044231)) (node (lf 136904835915977) (lf 909801899707416584) (lf 136904835915977) (lf 136904835915977)) (node (lf 3211625) (lf 1062960570922008650) (lf 3211625) (lf 3211625)))) (node (node (node (lf 352283) (lf 7379535378184181071888) (lf 352283) (lf 352283)) (node (lf 1062952877763674252) (lf 8855401021365870575662) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5436448785) (lf 747686059164614682) (lf 5436448785) (lf 5436448785)) (node (lf 15369674933) (lf 909808496777183252) (lf 15369674933) (lf 15369674933))) (node (node (lf 810733705035423876) (lf 6198817663272125448220) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12416639129) (lf 9372062984415078187066) (lf 12416639129) (lf 12416639129)) (node (lf 16711885001) (lf 1157536166317735978) (lf 16711885001) (lf 16711885001)) (node (lf 2105593) (lf 8707628904894762926116) (lf 2105593) (lf 2105593))) (node (node (lf 85837127663781805736280084) (lf 8043591150937750011934) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 2105535) (lf 9372026971011221946454) (lf 2105535) (lf 2105535)) (node (lf 778333) (lf 6272523563778688778248) (lf 778333) (lf 778333)) (node (lf 3473719) (lf 7453367404769078444074) (lf 3473719) (lf 3473719))) (node (node (lf 96218610196615) (lf 9371909852132142661672) (lf 96218610196615) (lf 96218610196615)) (node (lf 99135754527527676485861384) (lf 1157533965281181708) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040943819) (lf 6051225687487578062860) (lf 16040943819) (lf 16040943819)) (lf 3408249)))) (node (node (node (node (lf 7231862348606289805445) (lf 3539327) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 89464347826477860678565896) (lf 9150485875051465343020) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 129207314800843) (lf 747686058761961492) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104127393965) (lf 7231871351402665394188) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 112711552966797) (lf 6198808653873847435288) (lf 112711552966797) (lf 112711552966797)) (node (lf 7583703085) (lf 8855337975369133785142) (lf 7583703085) (lf 7583703085)) (node (lf 117112149942421) (lf 88521021800474) (lf 117112149942421) (lf 117112149942421)) (node (lf 113643749955258445145505848) (lf 945838393039405078) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 963857191877664902) (lf 9371720694350722990108) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 4094074925) (lf 9298276015816687157320) (lf 4094074925) (lf 4094074925)) (node (lf 8191345281055680184474) (lf 107762945048644) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3490065) (lf 909817292601770020) (lf 3490065) (lf 3490065))) (node (node (lf 10551960982613844549654) (lf 9150566932148176764958) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 125907840344261) (lf 1157502079175065608) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925351) (lf 8560027915313891016712) (lf 1925351) (lf 1925351)) (node (lf 3342663) (lf 891820486546735172) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1188972293469110281) (lf 5829855753602429288464) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 1342104577880981547) (lf 9150666019036560490540) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 112713566560397) (lf 88520619114516) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192058031) (lf 882782500697964556) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 113260302041222) (lf 7379472332187444281368) (lf 113260302041222) (lf 113260302041222)) (node (lf 12685058197) (lf 9372080996614564446262) (lf 12685058197) (lf 12685058197)) (node (lf 103367511432038939215151126) (lf 1071946882073083940) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2072701) (lf 8707628899397204787226) (lf 2072701) (lf 2072701))) (node (node (lf 2080612379) (lf 7896107269240841109532) (lf 2080612379) (lf 2080612379)) (node (lf 4228341807) (lf 9298276018015710412876) (lf 4228341807) (lf 4228341807)) (node (lf 14832853197) (lf 1157552661139882058) (lf 14832853197) (lf 14832853197)) (node (lf 3490077) (lf 7748398214159633039398) (lf 3490077) (lf 3490077))) (node (node (lf 1351717) (lf 7896026211044618059816) (lf 1351717) (lf 1351717)) (node (lf 1468220762757857351) (lf 909815644542287880) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 15638257831) (lf 8560054936911655288840) (lf 15638257831) (lf 15638257831)) (node (lf 3490135) (lf 1044943973120802886) (lf 3490135) (lf 3490135)))) (node (node (node (lf 110511187435657) (lf 7895918111459421437968) (lf 110511187435657) (lf 110511187435657)) (node (lf 90673421238059478307602444) (lf 7600959373956556062766) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 131406606491851) (lf 945844442500841494) (lf 131406606491851) (lf 131406606491851)) (node (lf 111225898279994892218925104) (lf 693635714394570772) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 46732801187861) (lf 9298077831044803428376) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819292311) (lf 8043744288718243676218) (lf 12819292311) (lf 12819292311)) (node (lf 5973401625) (lf 1157552658723962918) (lf 5973401625) (lf 5973401625)) (node (lf 115457138711701987074490430) (lf 1071941381897699354) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 981886983952629915) (lf 6715371534432717832222) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 17114325151) (lf 9372062995410194464846) (lf 17114325151) (lf 17114325151)) (node (lf 6375989279) (lf 141302814392424) (lf 6375989279) (lf 6375989279)) (node (lf 3309863) (lf 909818392113397798) (lf 3309863) (lf 3309863))) (node (node (lf 1026919682631073957) (lf 9371846801737359360040) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 8486466154191170060422) (lf 1157507577001721868) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803273) (lf 1044909888260341768) (lf 136905372803273) (lf 136905372803273)) (node (lf 3244399) (lf 1062964968700084306) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1946296333) (lf 7896107262643771342864) (lf 1946296333) (lf 1946296333)) (node (lf 34637770743847) (lf 9150666020136072118318) (lf 34637770743847) (lf 34637770743847)) (node (lf 1728595) (lf 882794047985975322) (lf 1728595) (lf 1728595)) (node (lf 136354744402100) (lf 1044916485598543892) (lf 136354744402100) (lf 136354744402100))) (node (node (lf 954862087519248516) (lf 7379409283991684235292) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 16711622837) (lf 9298077857433082495048) (lf 16711622837) (lf 16711622837)) (node (lf 1794139) (lf 1157554858015686698) (lf 1794139) (lf 1794139)) (node (lf 3318163) (lf 7453367401470543560740) (lf 3318163) (lf 3318163))) (node (node (lf 103914386186389) (lf 7822257243650597011486) (lf 103914386186389) (lf 103914386186389)) (node (lf 1515681) (lf 9298239996915272777818) (lf 1515681) (lf 1515681)) (node (lf 761937) (lf 630578722809937928) (lf 761937) (lf 761937)) (node (lf 3375425) (lf 7453376411968333201450) (lf 3375425) (lf 3375425))) (node (node (lf 127004935774343) (lf 9298239969427482083368) (lf 127004935774343) (lf 127004935774343)) (node (lf 128107668906183) (lf 1157540562351046668) (lf 128107668906183) (lf 128107668906183)) (node (lf 1941613) (lf 7305604284502109274124) (lf 1941613) (lf 1941613)) (lf 3506553))))) (node (node (node (node (node (lf 13020217476) (lf 3391869) (lf 13020217476) (lf 13020217476)) (node (lf 1035927981128999046) (lf 7527055302971760164908) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1044953874296258756) (lf 1157555955514064908) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1639378441600868396) (lf 693631316616495116) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 42334217707533) (lf 8855355968876922372112) (lf 42334217707533) (lf 42334217707533)) (node (lf 131403384971431) (lf 9371765743541136310324) (lf 131403384971431) (lf 131403384971431)) (node (lf 119861130453186) (lf 1157536165243994138) (lf 119861130453186) (lf 119861130453186)) (node (lf 69827109511255) (lf 738672810448420886) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 47832447049751) (lf 8043492070646436053020) (lf 47832447049751) (lf 47832447049751)) (node (lf 67623924883483) (lf 8043744296414825070664) (lf 67623924883483) (lf 67623924883483)) (node (lf 67626072629275) (lf 141298653675562) (lf 67626072629275) (lf 67626072629275)) (node (lf 3514795) (lf 882795694837497892) (lf 3514795) (lf 3514795))) (node (node (lf 8117288054694580748428) (lf 9371783745845017919518) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1630403) (lf 9298276037806919712880) (lf 1630403) (lf 1630403)) (node (lf 2105567) (lf 675614718815289352) (lf 2105567) (lf 2105567)) (node (lf 3522881) (lf 909820591405088810) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1237127) (lf 1144026468625399884) (lf 1237127) (lf 1237127)) (node (lf 128104447402121) (lf 9150503889449974857772) (lf 128104447402121) (lf 128104447402121)) (node (lf 1679437) (lf 1157532866306408468) (lf 1679437) (lf 1679437)) (node (lf 9298226494919463764140) (lf 8781397853597086302220) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 918828892453707908) (lf 9371648634557661675544) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12483739828) (lf 9150512902146787754038) (lf 12483739828) (lf 12483739828)) (node (lf 8117540287063797563540) (lf 1157518573728776228) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136904835801273) (lf 7748371185964799000602) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 84628054252200188107210772) (lf 7896026204447548293148) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8389107741) (lf 8855392030659290234956) (lf 8389107741) (lf 8389107741)) (node (lf 6241869909) (lf 1157540566243360838) (lf 6241869909) (lf 6241869909)) (node (lf 3293463) (lf 945846089620799524) (lf 3293463) (lf 3293463))) (node (node (lf 14966579351) (lf 9372062969021915398174) (lf 14966579351) (lf 14966579351)) (node (lf 125908377247941) (lf 725164211529007112) (lf 125908377247941) (lf 125908377247941)) (node (lf 1908965) (lf 6272640657369000624136) (lf 1908965) (lf 1908965)) (node (lf 3244363) (lf 1044942873609175108) (lf 3244363) (lf 3244363)))) (node (node (node (lf 110510650499207) (lf 9371630615761105649680) (lf 110510650499207) (lf 110510650499207)) (node (lf 102266259734699) (lf 9372080991117006307372) (lf 102266259734699) (lf 102266259734699)) (node (lf 130306960629901) (lf 738678859641421846) (lf 130306960629901) (lf 130306960629901)) (node (lf 140203773255855) (lf 909804098462236684) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 44531361882121) (lf 7379517368183718068248) (lf 44531361882121) (lf 44531361882121)) (node (lf 12416622757) (lf 9298059835337991585850) (lf 12416622757) (lf 12416622757)) (node (lf 122609976631447) (lf 141298251022372) (lf 122609976631447) (lf 122609976631447)) (node (lf 14020102025498287898684) (lf 891797396534116378) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 50031738724379) (lf 9371873816738053865500) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228243487) (lf 9150548944137946316878) (lf 4228243487) (lf 4228243487)) (node (lf 14832803997) (lf 111061479931978) (lf 14832803997) (lf 14832803997)) (node (lf 3490079) (lf 7453367402570055188518) (lf 3490079) (lf 3490079))) (node (node (lf 160532187676709) (lf 8043618178033072422952) (lf 160532187676709) (lf 160532187676709)) (node (lf 127007486189767) (lf 1157552656710696968) (lf 127007486189767) (lf 127007486189767)) (node (lf 1908841) (lf 7748515291257270468616) (lf 1908841) (lf 1908841)) (node (lf 3408225) (lf 1071965571153510470) (lf 3408225) (lf 3408225)))) (node (node (node (lf 7379454313395251101828) (lf 7379472327789397770256) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 103915460010125) (lf 9298077843139431333934) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040845519) (lf 1157554856673509398) (lf 16040845519) (lf 16040845519)) (node (lf 1007735) (lf 765693308432629780) (lf 1007735) (lf 1007735))) (node (node (lf 99516071190661) (lf 8855401009271242670104) (lf 99516071190661) (lf 99516071190661)) (node (lf 3825639449) (lf 8855419042361449857082) (lf 3825639449) (lf 3825639449)) (node (lf 14564384981) (lf 91270270631974) (lf 14564384981) (lf 14564384981)) (node (lf 2105473) (lf 8707610890496253411364) (lf 2105473) (lf 2105473))) (node (node (lf 33537051025429) (lf 8855193846986918133790) (lf 33537051025429) (lf 33537051025429)) (node (lf 499761) (lf 9372062998708729348180) (lf 499761) (lf 499761)) (node (lf 14967070879) (lf 141303082860652) (lf 14967070879) (lf 14967070879)) (node (lf 3391789) (lf 8707908129171172032550) (lf 3391789) (lf 3391789))) (node (node (lf 30239724216359) (lf 7896134297435675148328) (lf 30239724216359) (lf 30239724216359)) (node (lf 40136939708425) (lf 747686058225090572) (lf 40136939708425) (lf 40136939708425)) (node (lf 8855486620552901755048) (lf 6051198665889813790732) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3441009) (lf 1062977063596425320) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 13221568645) (lf 3506557) (lf 13221568645) (lf 13221568645)) (node (lf 57727112241189) (lf 7379508371979579588652) (lf 57727112241189) (lf 57727112241189)) (node (lf 1044953874296242312) (lf 141296640409612) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 139104127639725) (lf 7453223273088327909388) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 112709673787525) (lf 9371909838938003128336) (lf 112709673787525) (lf 112709673787525)) (node (lf 16040452263) (lf 9371864822732938641460) (lf 16040452263) (lf 16040452263)) (node (lf 12544200349672429617172) (lf 1157552657918656538) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 8523800631) (lf 765694408212693014) (lf 8523800631) (lf 8523800631))) (node (node (lf 118208171548823) (lf 9371657643955939688476) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819325083) (lf 9371909869724328706120) (lf 12819325083) (lf 12819325083)) (node (lf 121510733439131) (lf 1157536168062566468) (lf 121510733439131) (lf 121510733439131)) (node (lf 3211529) (lf 8781541981979301953572) (lf 3211529) (lf 3211529))) (node (node (lf 34636696870935) (lf 9298077834343338311710) (lf 34636696870935) (lf 34636696870935)) (node (lf 46734412161093) (lf 141296371245064) (lf 46734412161093) (lf 46734412161093)) (node (lf 1810593) (lf 693629117324804104) (lf 1810593) (lf 1810593)) (node (lf 3227973) (lf 1044928580226449450) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355901063) (lf 1144031966183538774) (lf 13355901063) (lf 13355901063)) (node (lf 1044936279962468516) (lf 9298086849239174463532) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 59928820162629) (lf 945844442366623764) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826572574767) (lf 7305676342096147333132) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 13892837521) (lf 8043492068447412797464) (lf 13892837521) (lf 13892837521)) (node (lf 1482805) (lf 8855401025763917086774) (lf 1482805) (lf 1482805)) (node (lf 52232641470487) (lf 909817295487451172) (lf 52232641470487) (lf 52232641470487)) (node (lf 69827377979451) (lf 738675009471676442) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 119307280507017) (lf 8043618171436002656284) (lf 119307280507017) (lf 119307280507017)) (node (lf 16980091067) (lf 8855419052257054507084) (lf 16980091067) (lf 16980091067)) (node (lf 6241820749) (lf 108862456643654) (lf 6241820749) (lf 6241820749)) (node (lf 3473689) (lf 1062939679932645412) (lf 3473689) (lf 3473689))) (node (node (lf 270365) (lf 7379481348182792060968) (lf 270365) (lf 270365)) (node (lf 8412670172896167502018) (lf 1157516372826439688) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676933) (lf 8560036922513145774088) (lf 15906676933) (lf 15906676933)) (node (lf 3490125) (lf 1071964471373447236) (lf 3490125) (lf 3490125)))) (node (node (node (lf 84122371432581) (lf 7379400270195359711248) (lf 84122371432581) (lf 84122371432581)) (node (lf 1417261) (lf 7600896323561772761134) (lf 1417261) (lf 1417261)) (node (lf 1062970472097415308) (lf 765700457405693974) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9372026984762365821102) (lf 945832895749701644) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 82209907429036952849055752) (lf 7527172385566955733016) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 34638307581975) (lf 9371864826031473524794) (lf 34638307581975) (lf 34638307581975)) (node (lf 8191327264458147414166) (lf 1157532867514368038) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153060608667254972) (lf 945840592062660634) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 6107389979) (lf 8855419025868775440412) (lf 6107389979) (lf 6107389979)) (node (lf 12819325087) (lf 9150566958536455831630) (lf 12819325087) (lf 12819325087)) (node (lf 6376087639) (lf 1157555960211685458) (lf 6376087639) (lf 6376087639)) (node (lf 3227941) (lf 882796794349125670) (lf 3227941) (lf 3227941))) (node (node (lf 99517145063557) (lf 7527172394363048755240) (lf 99517145063557) (lf 99517145063557)) (node (lf 127007083520135) (lf 88519813808136) (lf 127007083520135) (lf 127007083520135)) (node (lf 66527500509225) (lf 891787500929466376) (lf 66527500509225) (lf 66527500509225)) (node (lf 3514795) (lf 1044946172144058442) (lf 3514795) (lf 3514795)))) (node (node (node (lf 221197) (lf 7379517363785671557136) (lf 221197) (lf 221197)) (node (lf 846771849111306380) (lf 8855364992568851546158) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7583965263) (lf 141297311498262) (lf 7583965263) (lf 7583965263)) (node (lf 16980582581) (lf 891794097999233044) (lf 16980582581) (lf 16980582581))) (node (node (lf 117108525670533) (lf 9298275989428408090648) (lf 117108525670533) (lf 117108525670533)) (node (lf 8120639513) (lf 9150666026733141884986) (lf 8120639513) (lf 8120639513)) (node (lf 14564368585) (lf 891806195512819754) (lf 14564368585) (lf 14564368585)) (node (lf 1056881) (lf 7453250307880231714852) (lf 1056881) (lf 1056881))) (node (node (lf 51129237020685) (lf 9371720695450234617886) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564861) (lf 9371927891819419615318) (lf 1564861) (lf 1564861)) (node (lf 17114587343) (lf 17247977590) (lf 17114587343) (lf 17114587343)) (node (lf 3424565) (lf 1071947978699030566) (lf 3424565) (lf 3424565))) (node (node (lf 161631833489447) (lf 8855401018067335692328) (lf 161631833489447) (lf 161631833489447)) (node (lf 57729259970569) (lf 882794047046451212) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960235) (lf 666609718852222988) (lf 16040960235) (lf 16040960235)) (lf 3539313)))) (node (node (node (node (lf 11074183301) (lf 3441023) (lf 11074183301) (lf 11074183301)) (node (lf 31338833158153) (lf 9371783753541599313964) (lf 31338833158153) (lf 31338833158153)) (node (lf 120410416455883) (lf 1157509776561881108) (lf 120410416455883) (lf 120410416455883)) (node (lf 139104396091565) (lf 738667312621846540) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 95118293049477) (lf 9372062961325334003728) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719377) (lf 9372080995515052818484) (lf 3288719377) (lf 3288719377)) (node (lf 14832804051) (lf 1157555956453589018) (lf 14832804051) (lf 14832804051)) (node (lf 13872528070710259417176) (lf 909809596288811030) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 118209782210711) (lf 9371702679952213475356) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094124077) (lf 9371927884122838220872) (lf 4094124077) (lf 4094124077)) (node (lf 122610245001371) (lf 1157554859760517188) (lf 122610245001371) (lf 122610245001371)) (node (lf 3408145) (lf 8560199067492894195748) (lf 3408145) (lf 3408145))) (node (node (lf 10551960966121102983190) (lf 8855401012569777553438) (lf 10551960966121102983190) (lf 10551960966121102983190)) (node (lf 178126521434181) (lf 141302814277665) (lf 178126521434181) (lf 178126521434181)) (node (lf 1892581) (lf 7305649318299359805448) (lf 1892581) (lf 1892581)) (node (lf 3211591) (lf 1071950177990721578) (lf 3211591) (lf 3211591)))) (node (node (node (lf 40133852274697) (lf 1135043458626453624) (lf 40133852274697) (lf 40133852274697)) (node (lf 1400875) (lf 8855419034664868462636) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114897932) (lf 1157554856539291668) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1648386740299874350) (lf 765688910386118668) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 13892968583) (lf 8043537104443686584344) (lf 13892968583) (lf 13892968583)) (node (lf 12416622741) (lf 9150666024534118629430) (lf 12416622741) (lf 12416622741)) (node (lf 52232641372183) (lf 1157552658589745188) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523833435) (lf 747682208726433818) (lf 8523833435) (lf 8523833435))) (node (node (lf 7969822190145161576584) (lf 9371783744745506291740) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12684992669) (lf 9150666036628746534988) (lf 12684992669) (lf 12684992669)) (node (lf 6241755165) (lf 945866983227408458) (lf 6241755165) (lf 6241755165)) (node (lf 3391773) (lf 90168141725732) (lf 3391773) (lf 3391773))) (node (node (lf 1319069) (lf 9371729708147047514152) (lf 1319069) (lf 1319069)) (node (lf 8412670172895966150788) (lf 1157532865501102088) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369543845) (lf 7231889363602151653384) (lf 15369543845) (lf 15369543845)) (node (lf 3490133) (lf 909835984567877702) (lf 3490133) (lf 3490133)))) (node (node (node (lf 110511187370117) (lf 6641539514444890226704) (lf 110511187370117) (lf 110511187370117)) (node (lf 33538124849165) (lf 9150422825756193669166) (lf 33538124849165) (lf 33538124849165)) (node (lf 12322920488879407095882) (lf 1157533965952270358) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 62129856946257) (lf 1062926485793112076) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 29139004497941) (lf 8855337958876459368472) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416639143) (lf 9298086856935755857978) (lf 12416639143) (lf 12416639143)) (node (lf 999917328870719638) (lf 945847192018108454) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 69826975227999) (lf 1062934182374506522) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 120409073901723) (lf 9372026939125384740892) (lf 120409073901723) (lf 120409073901723)) (node (lf 17114325175) (lf 9298239990318203011150) (lf 17114325175) (lf 17114325175)) (node (lf 6376054863) (lf 141301338030162) (lf 6376054863) (lf 6376054863)) (node (lf 3211559) (lf 7748542329347709157414) (lf 3211559) (lf 3211559))) (node (node (lf 125906229502117) (lf 8043681228427855724584) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466157489772093634) (lf 725160913262510092) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136904835915945) (lf 8560235080896750436360) (lf 136904835915945) (lf 136904835915945)) (node (lf 3309929) (lf 111058862653514) (lf 3309929) (lf 3309929)))) (node (node (node (lf 614427) (lf 8043618164838932889616) (lf 614427) (lf 614427)) (node (lf 1062952877763625100) (lf 9150548926545760272430) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7583965257) (lf 1157516374034399258) (lf 7583965257) (lf 7583965257)) (node (lf 138555109966036) (lf 945837293527777300) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 954848893111279748) (lf 6346391615862070296604) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 16711622839) (lf 9372080998813587701818) (lf 16711622839) (lf 16711622839)) (node (lf 14564270233) (lf 945849391041364010) (lf 14564270233) (lf 14564270233)) (node (lf 2105585) (lf 8781415881189735350308) (lf 2105585) (lf 2105585))) (node (node (lf 85837127663781805736280076) (lf 7379517371482252951582) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1548473) (lf 9372062999808240975958) (lf 1548473) (lf 1548473)) (node (lf 778329) (lf 7748263089678137262088) (lf 778329) (lf 778329)) (node (lf 3506487) (lf 8781532978078582079530) (lf 3506487) (lf 3506487))) (node (node (lf 127005338443943) (lf 8855419032465845207080) (lf 127005338443943) (lf 127005338443943)) (node (lf 119310502125765) (lf 909815644810723340) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040943787) (lf 6125012663782550487052) (lf 16040943787) (lf 16040943787)) (lf 3424633)))) (node (node (node (node (lf 1122439) (lf 981891931754414110) (lf 1122439) (lf 1122439)) (node (lf 101716168335525) (lf 9371846803936382615596) (lf 101716168335525) (lf 101716168335525)) (node (lf 981897982156300482) (lf 1157516373631746068) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 9298240007368016167116) (lf 7453232280287582666764) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 774704907479523460) (lf 6862891440528599253016) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3288670225) (lf 9150485880549023481910) (lf 3288670225) (lf 3288670225)) (node (lf 14295916693) (lf 141297579933722) (lf 14295916693) (lf 14295916693)) (node (lf 13872528070709319761976) (lf 945838393307840534) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 963870386017198214) (lf 9371729701549977747484) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 4094074909) (lf 9372062992111659581512) (lf 4094074909) (lf 4094074909)) (node (lf 999920078253867162) (lf 141300398506052) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3522833) (lf 909817292870205476) (lf 3522833) (lf 3522833))) (node (node (lf 10671579287) (lf 9298140884738121613342) (lf 10671579287) (lf 10671579287)) (node (lf 112713432342661) (lf 725160912994074632) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892547) (lf 8707601867903835865096) (lf 1892547) (lf 1892547)) (node (lf 3375433) (lf 909834884787814468) (lf 3375433) (lf 3375433)))) (node (node (node (lf 1188989886728896521) (lf 6862873421732043227152) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 102816082665643) (lf 9298239971626505338924) (lf 102816082665643) (lf 102816082665643)) (node (lf 130306960629963) (lf 88520619147284) (lf 130306960629963) (lf 130306960629963)) (node (lf 140203907735759) (lf 882782500966400012) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 113261375783046) (lf 7527046284777389129752) (lf 113261375783046) (lf 113261375783046)) (node (lf 1548469) (lf 7600959380553625829434) (lf 1548469) (lf 1548469)) (node (lf 119311441748167) (lf 1157555957124677668) (lf 119311441748167) (lf 119311441748167)) (node (lf 14020102025499227553884) (lf 765696606967513114) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 32437673631771) (lf 8043681221830785957916) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341791) (lf 9372062994310682837068) (lf 4228341791) (lf 4228341791)) (node (lf 16980353243) (lf 1157554860163170378) (lf 16980353243) (lf 16980353243)) (node (lf 3522845) (lf 8707628905994274553894) (lf 3522845) (lf 3522845))) (node (node (lf 29140078370853) (lf 8855256902879259574312) (lf 29140078370853) (lf 29140078370853)) (node (lf 179225630408775) (lf 1157536164036034568) (lf 179225630408775) (lf 179225630408775)) (node (lf 16040911047) (lf 8781415865796572561416) (lf 16040911047) (lf 16040911047)) (node (lf 3539287) (lf 1044943973389238342) (lf 3539287) (lf 3539287)))) (node (node (node (lf 110512261177481) (lf 8043492064049366286352) (lf 110512261177481) (lf 110512261177481)) (node (lf 95119232770189) (lf 8855337970971087274030) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972619) (lf 945838393777602582) (lf 14966972619) (lf 14966972619)) (node (lf 132507192107241) (lf 693635714663006228) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1243039680132481045) (lf 9371864807339775852568) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12282290327) (lf 8855401027962940342330) (lf 12282290327) (lf 12282290327)) (node (lf 8120901717) (lf 1157554857747251238) (lf 8120901717) (lf 8120901717)) (node (lf 140754603065566) (lf 84670583586842) (lf 140754603065566) (lf 140754603065566))) (node (node (lf 119859250954395) (lf 6862945487022662680606) (lf 119859250954395) (lf 119859250954395)) (node (lf 516157) (lf 9372081009808703979598) (lf 516157) (lf 516157)) (node (lf 8523603999) (lf 141302814425192) (lf 8523603999) (lf 8523603999)) (node (lf 3326247) (lf 909818392381833254) (lf 3326247) (lf 3326247))) (node (node (lf 1026915284316102788) (lf 8855355982071061905448) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 8486466157489704943750) (lf 725164211797442572) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803241) (lf 1044909888528777224) (lf 136905372803241) (lf 136905372803241)) (node (lf 3285391) (lf 1062964968968519762) (lf 3285391) (lf 3285391)))) (node (node (node (lf 3020038157) (lf 8043681215233716191248) (lf 3020038157) (lf 3020038157)) (node (lf 61026049810471) (lf 9372026949020989390894) (lf 61026049810471) (lf 61026049810471)) (node (lf 5839167571) (lf 1157532866709061658) (lf 5839167571) (lf 5839167571)) (node (lf 138553767657652) (lf 81372048703508) (lf 138553767657652) (lf 138553767657652))) (node (node (lf 1237015) (lf 7526983236581629083676) (lf 1237015) (lf 1237015)) (node (lf 16711622809) (lf 9371864833728054919240) (lf 16711622809) (lf 16711622809)) (node (lf 67626206978123) (lf 1157555957527330858) (lf 67626206978123) (lf 67626206978123)) (node (lf 3350935) (lf 7748515306650433257508) (lf 3350935) (lf 3350935))) (node (node (lf 103914386186381) (lf 8043618172535514284062) (lf 103914386186381) (lf 103914386186381)) (node (lf 2105529) (lf 9372026973210245202010) (lf 2105529) (lf 2105529)) (node (lf 729169) (lf 666607519560531976) (lf 729169) (lf 729169)) (node (lf 3408193) (lf 891806192627138602) (lf 3408193) (lf 3408193))) (node (node (lf 100617059360903) (lf 9372026945722454507560) (lf 100617059360903) (lf 100617059360903)) (node (lf 119310502125705) (lf 1044923633632083980) (lf 119310502125705) (lf 119310502125705)) (node (lf 68727060930637) (lf 7748326142271943819276) (lf 68727060930637) (lf 68727060930637)) (lf 3539321))))))
set_option maxRecDepth 524288 in
private def p34322 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdfc86b90e30152171c2e589c30f97400411a40a9a1c6435c05485990dea1bcc2f986770b3a1bc42f885fd0dee16442c690810bca178c55a84a7088a18a43e58aa2956b01ec378882106f60dd424d82ad062a2ad402690eb80b2001a55ac13b0de21bd455d86f3157a1b9c2c8838106fe04e420488c903620bbc272869f0fea1fdc38087030e6e201c3f38ab502aa24a4874c539064e05da55ac6f10dee2ae43798abd10421b9c55a84870a560f143638aa906ce11bc32e508186fe166437a86f30cee1bc42c8838121d2126c8008139046a103c5e39081119143a669e8d5f0de216342c3851b1a96140455a50e38b321bd437985f321ae19dc2f886f115761bdc55c858d0b0e0dec13790e30c52112c853849b1542146c2e48ab521cf357c69e85011a9502a605490e58b321bd43798a9b859619e2054c6f50de62a6c05485990cf12a6e2f885f30b321bdc37a86f30b1a0dec1378629089625e625286768153166437a86f30cee00442f885f30de61bc455e858d0b0e0dec1ba80eb01e2232449480a9062a148454d8ab5028e1ad464f40a98de21bd455d84e505de03540d886f3157a24a429c8327027605d439b87010e5604ac3e386f715722084373800721ca184455180a108e6160405680a9155215744bc50e5806617cc2cc86f70de61bc42c8837f0c524394222840f046a4206550803b13851f2e37886f7157211cc3798abd0a6a01ec37a8abb10421b9c2c6838106f6420487389290122025c0c4887303660a8c156800702aa054486e8ab512f223242aa84e50b021f2c382871b0195439e29a86e706f60dd40d783270d8e203c383873d02ee04ec85cc3150559420637a86f30cf219dc3788abb157a1b9c2c8858d0b0e035481180eb01e2146c4648929156a06c42728327210242e42a88ab315520f1426650e5a1c601ec2e380d50de21bd455d86f3157a1b9c50883250cee19e407580f1119224a40d882ef09ca14e434f817920d21fd2871c6f50de61bdc2c6837b04de1884314859d0be2178c22590e1873619da328ccfd1806094465d464f8ca2167432750df86260ab286ec59107020dfc09a80210271436e67e8d6104fe337a86ccd3508aa35aa86bc5b5202d2cc637b86f5166217fc5bd50d58dee1bcc2f7861ea1a735343348d62a1a316fc85750cf833e056a866c5cb1355432e2c880150012103a864c03f218f1d54386c8010e1943161c5858d07020dec242815b011603bc0c650478ebe411c1e0500987164022861c4c9215d430601790aea17f19ac6a750bd8b5a42ee37b86f30be6187a85cc52d0a9e420285bc1c9213d42d60e4822ca1671bb426d854f0b0142c684b8780a15f0e1c1ef5081a10205e2856c1b7065a0d2c1c150ab87361022854cbef17e20e0a853c39b0a86112a852c5d90bb6168a332c6f70cc9306e29d853d076d306660d8c190705428e3bf836ca1430d4c156509f845a08d42de8208a13b0e141da477d8efa0db284dc1c904690f261c383c9000d426638487d0a12f1c0c3fb50818b021cdc40487c68f9b42040b8476790121d9a3d7c8090f651dae38387cd0b01097629a860504ba10dc3b587cf0f5d1df63be8813902a204a84ac23300621032849c5a907690a0e141824ca123170c2d1508f85b60ab25f1cbe517c60e0a846c331039209ba845ccc5198e0e0a844c1b920e616441c150878ff21dba842c32f0cfd420e1988382a1031cf41b687070f0941fe60e8c1f0705332e0da81b9115133266648ccb070541f61c5849b090941ee16282aaa0f313cc8395077858203d2611cc2118460e0a83ac2c3055113de0dc84f7026d41ce0dc8136a0e316fc2d14de7859a379c154506f8bee168a836c2f105c112be1c485f9084912ae25784ab0b0141ae24f8484a0cb0e2c83243d7870e0f5a36ec6e90ab61b72834c8090e6d419e1b687e90fd61e0a832c49d0909418e40487e4a0c3097c04f4de785860b146f347df8b6a168a3adc2cb03c51c963ad87df0e49417e37b86f30de22d7c3178b56a0bb16340108007001e416e004844ea0b30dec00d9057802a09da4e5c6f70dea272c4e285c91391410682083bea0ab1f0c3cd5053803e02f2828d0250ea9413e69e904d80f233ea81dc6f70dea40ea37fc6ff0f25412e37f875ea0931d7c1e190478dfe1e72822c20b042a083c5e88cc3001a077a821c6f70dea178c2f283e104160efc0f690418f361f0c3ae503f801e001a81ec017000d2ade37b86f50b9a173c55b503b8b9a173c5b847a78fe21e9a81cc6ff0ea540de2d985a2a05b1bdc379902ca06b0e2400a843d076d40be37b86f3205d40ce0798006a0630084003502f84c21882816c43b0c3d40ae00a8006a053165c37b86f50b2216ec20485eca04f126c33b502590021d2a811c6f50de6127c33b502181a2007c05f501f80ea325a80ecff303d9406e3498a82a0331a2c5ae50178dea1bcc16186788f531f0c3d450158056001a809c07500f2321a808c75703d5403e6a0900d80f233fa805c8010f15402624d83b6a00f120433b500585a207ba801c027000d400600485a11fff007c0034ffd88520e627fdc6f50de619e23cbc2a50cf11d9640187968eb31fc43b246fb83e21bec3ac4ff996a618bc5a64ff78992121a7fac6030c0a2df27f9c8030ead3fc622a83c29fdf31a413f8c50850f1bdc37882870c95) (ReplayFast.packedGroup 6 0xf344e185cb05da1a0401980a90de62af441086e70b2216341c0837f1556137c298869f0fea1c043d985d90c02284487c8873006a232409c907301aa123c1c6844f0812026c88545d98de21bd455d86f715720f344e185cb0152356420cc5a70bb10f3634080330de220842c8837f079a171c207840d04660e7c0188006879b0f34054858d1ab2176c2ec839b0832113a2ecc6f50de619da20cc0a9079a35642ed85d90d0200cc37888210b2216341c0837f073642ac224802b220630dc09c84a7119204942d18c670832430a881c6f110421be60088006879b1a0401980a90de21bdc55c86f3157a16442c68601222a284487c88730df2113c207840900f6026c2e387170de21bd455d882109b62acc1e680068e2f1bc437b8ab908f60a8c0d986f515761b9c38b51018de21bdc55c847b054606cc37a8abb0dce137c38bc69f0fee1c0c38c80ca8df31bc437b8ab90de62af43008a11222a1a0401986f515761b9c2c8858d07020dfc1bd838d07362aac26f85310df2171c34f87f50e021ecc24780d50272232406c91008df31bcc3788abd07361bd41ce86f715721a04019860114220dfc88182348d0302a437886f515761bdc55c86f3157a16441bf86f90b8e172c4e187171792103c11a86010bfe16dc5088aa303920e6c34047178de21bdc55c86f515761be42e589c300b2013438b510383921a02871c6f10e2f208400346f981521bc437a8abb0dee2ae43798abd104216442c6838106fe444430085ff14222a8c88a910f2206113c03d8095013a21cc49481b3054614e419386f90e2e1c0439b817702f2035487184e51192443488ed05d0269445637886f715721bcc55e860114221bd455d88210b220e041bf82ed05de0ba488a89c311922a1c85a813920e6039c0168006a21f1bd4379910f178e444e2d38676a21f1bc437a8abb1556137c3798abd0dce1a7c3fd87050ec61fdc38187190dee2ae488885ff1546180450880a90b1a0dec88786f9089e09dc1ce81bd043a1a040e489c28df301ec04a887303661be2888c0a90de21bd455d86f715721b9c5e48d59080a443c88887e70e061fdc88a91131556137c34f51138de21bd455d80a9179244546ac8401080a345c69583e10912444c26d911b878244661cb9117a0161e5288ac2ed05de270c03088c8a22702a45e48d59080a1bc437b8ab9221e44443f387030fee1bd455d86e70d3d444605486f10dee2ae4373858d0cba11cc23d8aa310e60344227510f85420a8c4e1805f10e5443637888210b220e041bf813920e61024074910b805e001a883c4bb1565440e05486f10dee2ae43798abd07362a8c2ff8bc9080a3562871c13b01521bc437a8abb0dee2ae43798abd0dce16341c0837b01aa0624494869f21f605943fb86010bfe1c0c5088aa30e32113c04a887305461be623d80ce815316b405486f10dea2aec37b86f30b22163430f86f921c6137c27184e515562a84464839b094e03ac33c50fd8a0e34e2871d0fd01aa438c2fe86f10dea2aec37b8ab90de62af43738381220624a40d78539064e43ec363836905da0bbc403880f1386232438087070fca1cf432e817908ee11ec03d8aa110e601840695103a1fa035437b86f30152187c31090e30bfa1bc437a8abb15721b9c881869f0fea1fdc3fe87010e061c1c40387e70e62441c46481b1025600cc87c887322130a8c23d865ca20f1bcc3788abd0dce03940718aab150e14c4882c3210d8d440e17782e91192038c54350fd8dee1bcc054861f0c421bc42c6838106f643f4880c929013a063287ed0e30bfa1bc437a8abb0dee2ae43798abd0dce16441c0837f0a720c9c36390fb100e0da417682ef0e02270c46487e5027219740308477154143ee19385390d3e1b1c879c7f52103202440346f98dee1bcc054861f0c42438c2fe86f10dea2aec55c8abd0dce16341c0837b0df2270c17682a121e6035487d869f0fea1fdc3808703100e1f9c32e857d08f61b1c4398327012a420287dd0f301aa1bc437a8abb104216441c0837f09c6139455088c90272437402b8006a1e71bc437a8abb0df2270c176847d0de6438c55e86e721ee43cc87d90fd0d3d43fe0758138a1f30e0487c50fd8dce1bcc3788abd0dea2aec871847d0df2270c17690f721e62aac37b8ab9054202a430f85fd104216442bf84db09c619745598aa10fce0e6c38185a30ec20f2c10e8033081143ee37886f715720a8437a8abb05da1bcc054861f0c42438c2fe86e707021fdc3fd87030e0a1f9c3b1865d043a11ec019887321f3025406950f789be14c434f848d0f5e1fd2879c6f90dee1bcc054861f0c42093c87186f1155643cc24f8c34a1e71bc455586f5084e1bcc37b85ed07c20e6c87990f5855e19e2879c3912046309a1c8c39121e31e4c81c81c68df31bdc37980a90c3e109c310824f21c61bc441086f5041619dc33c85a30912126c15781c90dfe16f437c86fc8e9741440f746fd86fe0dec1ba8cc30cce422a37cc1c10e961d4437c86fd0eaa1e441cc81ef199d1bfe65b8d150dfe0702877c7510ea71f0c3c846ff8ea61bfc1cc50ed8bb2168a871c0a90de21bd455d86f71572208437985910b8e172c2e489c3154216b4310861f0cee2ad41cd84068e671c243995081831a24a255ac6f50de60dfc2d186790b86072411740a98de21bd455d86f71572)) (q (ReplayFast.packedGroup 6 0x1bd43788b3f0dee2cec1bd8aa304ee2ae44f285cb1652432c004808d15fe2f1c01c888a96532cd437a86f1167e1bdc59d8ab913ca172c61a90d7196e209c00386ff11be2d9c632812516512d9e010802d178e083466e4b35a1ae1bd43788b3f0dee2cec55c89e50b9632dc3148aa306f609dc4138011000e00a466e820d1653007c5e34abb806a2f1a55cd0d70c522a8c1bd82770de2209c555c37f046a08bc0118aa98012001a551d0d70c521bc441386f5167e1bcc5a086f716760dfc51586011ab217242e58aff13ca2a1c8758234954316d40f042878bee0a1a543c59106fe013484a4a4d8702017c0694a118b561bdc37a85bd044617924e1c6670d85269e26d869e8c531bdc379837b0c4a18a42d690bb1253435c13748c9872a21ce87781c290c31bd437985ad0cf118a637986f70c5216b4800861e905f1cdc404872a8c531bcc37b862504d61bd4378837f105e08d44f285ad0c5219e2417c6f30dee1894132807b0bfa1bc459d86e70b8e169430f85f1105e2514048888b03660a8c23d865d0fda1c1c38e80ca905f1bc43798b410dce16342c3837b06ea06bc29c83270d8e203c383873d02ee04ec18a8521159e051c59a46298de61bdc31285fd0dea1bc459f8b4116761b9c17682a10b9618a404889450a720c9c87d86c70afe203432e87e98e0a1fa2314c6f50de22cfc37b8b3b0b960a8417686290bfa1b9c2c8838106fe222c050847b0cba1f9c38187f70d3e137c2728b2911be03c409c46298de61bdc31285fd0dea1bc459f8b410dce16441c0837f105e025c00889450c52002409c88df09ca0bbc87d46298dea1bc459f86f71676171c2e490cb15fd189631485990c4920be2fe86f50de22cfc3798b410dee2cec37385910b1a0e041bf837b105e00340ea81cb002e2a3c4f28139031a0ba42e588df128a139487d482f86f61e8e85e826e8e2f0dec00381d50d03002413b45ed8bda165c2f5446d8152040423680d505c61bdc37a86f30de21b9c2c6838106f61a044d489a5134e172487d869f121e1fdc0c687030fce197414e82a312de0244430468181fe02a4080846d07c2041434080d505c6048c37b86f50b22161c1c0837f06ea06a438b82a90cea435c156831302ae1e8c24384d50056001c4178bd105a22ebc2e185e3046a081a417c02b0dee1bd41bf837b001209bc41085e307b602e40578209045e01aa410c6f70de616742e186211ac60b4466f47ab97762edc1f28bc68f471bdc37a86f10dce16442c68587094e13441c68b7516ee17243b1c69f07ea1fec3f587a28e2f02a407f82e30e2e1bdc37a86f30de21b9c06c8b6316d22d9c2e490fa8e2f10641ba8587070206a437b86f50de61bc433b82ad0b5a05446ac89570b922562340c6f10b22161c1c3838b099e20ba236c6f70de211dc23c846d134a224c0578b588bb3006c0078234879b0dfc1178233043b00347ff40a98bb21bc437b8ab90dea2aec1e68aa10b92138c23b80a90de62af441086e70b220e041bf821d0b4e19e438b8a11053a1804192865d0fca1f9c3808703100e1fdc363869f0a7214d417789291546232407886808e2f08742d386f50de61bdc1e685e30cf216f42f685d901521bc4410837f06f642d40e4803304ee002438b88c901d61bfa38bc07b0de21bdc55c86f515760f3455085c909c611dc37382ef0d3e1fdc381871703621c64494809110e60a8c067471780f61bc437b8ab90dea2aec1e68aa10b92138c3798abd0dce43ec38b85ff10e6025455146ffa1ba001a10ec5d909121bc437b8ab90dea2aec1e68aa10b92138c05486f3157a16346ac86010bfe2844551821d089e01ec04a88730e2e0bb417489c3150e072437f421d8de21bdc55c86f3157a02a437a8abb079a2a842e48d590bfe2a8c3008a110bb2138c410859107020dfc252821d00f60254439871705de1d8a10ec6f10dee2ae437a8abb079a2a842e48c350de62af40548d590bfe2a8c3008a11104216442c6838106fe0dec13b818d125208743b1c8c90d03447409c421d837a1bc437b8ab90dea2aec1e68aa10b92138c37382ef01ae1a7c54387fb03921c144e18763054200ec10e45d98de21bdc55c86f515760f3455085c901521bcc55e88210bb21a0482c8a11083218046ac46818b660ed22ecc6f1155610642c680a90de21bcc55e86f715720f3455085d91546113c03d86f515761724410837f1ab218045088095013621cc88082ed05de0ba44e188c9150e072411a8049000d17662ff838f1a2d0f3637a86f30b221a0401983cd086e444c20744378dea1bcc2d98676879b1bc437b8ab9079a2a8c23986f3157a17fc29a868100661b9c2c8858d07020dec2ec838d222210342e390e3149a21cc151865d0fca1c043d5843700f6021449484a50319293637886f715721bcc55e83cd154617fc05480ab015a2934554864f0c623582871c5d90746438a888c5d9074600ac87145d98de21bdc55c86f3157a0f3455185ff0d0200cc05485910702102401591110bb2034c6018873010a438c07789288bb31764888c68100661644204802b0de21bdc55c86f3157a0f3455185ff015216341c0837f186e04e425388c9024a319c881c4c9023d176634080330b2210240159102879b1a0401986f70dea16441e685d90736103c887d029221b169c2f245d98de21bdc55c86f51576) (ReplayFast.packedGroup 6 0x20d47ff513d8bfa1b1a89dc6e70b1a1cdc4038a2b0d8e01ec2fe844ea2730bbc34d812b226f1ff489ac7cf0e61344e1f28d1b0962344a899c2990cb9447e2e6911ea26334a469e84551ab544be0148006a23b0454839510585d244142bd869e94570c9c0bc47ab94561eac68583ed1a29438e37a90e281cb1bdc37880e50b924472072c6f70de2039458d512d86fe426a55dc5cb157544ae37b86f30b5a1882873c72d0ff21f22382c7050e35042e2c8837f0216007c83950e38de616b433b50bd8e82066a5dbc8150e812cfe162867a93cb27942cd91289537088455049e591162a6c00589e5000d2ae62d391289537011c37b86f50de61bc42c8858d0b0e0dfc85e840915362edc5158b1b163e2ae42d688610c3e17c416582352046277428d85cb21ce2c5a55cc5910812438c54d86f50de60dfc59f8ab894571eac1f78a2aa24334ac6a684b11ac52ede85e8a9b0b22102402386f70dea1bc41bf8bb71a1634541f68b1b163e438c2e58d1713ba44844304a9b8b22102437b86f50de6169c2f68a9b11bd438e37b86f30de22c842ff8b1aa17b438c1c3912a84831bdc37986f1048242f45c5512b8b4e279437a86f30cf240cc33b51298dea1bcc1628678a24f43d40e25123858a2182877c1c121de0e5a889c0d31125438e1c389e5008e438c8899123224b039c00351238dea1bcc33d80e9000d2ae62c8840f0dee1bd43788ab91ab22e2458d911d8b9e27fa889c6f50de60dfc8888b3f967e08d2888c591081e1bd437986f1104e2ae42ff8b8d164223cc314ca050b9218a2871c3870dee1bcc1bd86250b5a218485d82cb0df209ba55cc591081e1bd43788d591a2e2f241f780e5163d279602386f10b220dfc4458ab92222444c88e840f01c6438c4f280310466209c2ff8d591a2e2f2466f821521cb0fbc4ee49e59572438c071911d11164444889804706fe43944f29121859608d2871c5ad21c54396002888b2222447455c80e32226011c1bf886113ca08d411981fd21ca1f7a534cd1b085235124f2c591081e1bc441389e50bfe29a46ac80e58b962772071c6f50de60394071867aa23f00e45e3511d88322ae2889c02b2225445637986f10dea2e3437b8b8b0b22103c59085c9006e2f1a889c6f30de21bd45c686f717161644204841914d22c82888c0230042443e1bf8375058a2cd2880c6f50de61bc45c6868b16f1438e37a86f30cf203c433b50bd8c06291a59fc2cb167716d433c40458de61bc437a8b8d0dee2e2c2c88045140a00ac05580ad0b961024542864f16be17b43188d5a8f471bdc379837b0f46189255cc00106fe0dd416280f515462ae40108b3585c20aa2120c6f70de2090255cc37f06f60dd4013908895470dfc1bd8375004600b48444a698b921eac68a8a2b87ce34a24f2c6f70dea164420485ed0de22c7c4788a0300761eaa413c6f70dea17b43788b8911da27fc58d85cf0c5300ec5e342418bfe181452040478dee1bd437986f1104e435c551824115fe169c314888b000e27942f685e5205219e433b804701e202824f2c045014210662d386f50de61064078867891bf1bdc37a859106fe08b420485bd0bc5222e25284368c5342f457f807b1546171c86b86f50de22cfc37b8b3b0dce2cd486e88df0362139434f87f70e061c64314804511162516151847b019518a659a8aa30b4e1bdc37a837f06ea17942de8629004e0b82314c37b21ae1bd455186f30dee1bc459d89e505422cfc2e390bd0dce2cd486e88df09ca1a7c3fb87030f0206c43148b411572180451582710b1a0e0405482ad047e0c4c534818906862514193836ca17b1bc412088270dea2cfc17689e5217a001a022c37f008a00a4116480986420ac43b6c69f0eda20243fa50bd8dea1bc459f859106fe0bbc17288df015201240889072a12b169c33c4bbb87322e3e87781c496cf1bdc37a85bd044e179255ccab9166b09043788827000d2ae600f80290c522f2486b8cbb0de20dfc55c4aff84821bc44138007003e090486b86290dee1bc459d86f316820dec13b8a2b0c02209c0038cbb06fe2f240148ab9845a337c10689e484832a8c86b86290de21bcc5a086f716761bd42c6838106f6090455c8277145618046018bc9001606344a2808311162b3e02880530bd92ae61208aa30b8e18a437a86f1167e1bcc5a086f716761b9c2c8838106fe01ec004801117922e3c09c860111be28ac27282ef011a1a7c44587ff054611ec0678a8f8e121c7a120caa30b8e1bd43788b3f0de62d0437b8b3b0dce16441c0837f00662ae4008813911be13941778241111602340458a2b128a180487d42418dea1bc459f838106fe00cc2c88ab9002204e446f82ef09ca06c455190d7151e279411685bd0b8e1bcc5a086f716760a8c23d803715fe176c59a8a2b012e2514193837b0c52435c1388aa30b8e1bc441386f5167e1b9c34f85a30fee0904121870314d22b3c3c0833d06d92cd637386010cba1f9c594c7030fee1a7a55cc03306fe435c3788a8f13ca08b400086290de62d0437b8b3b0b1a0e041bd827701a628ac44586010ca2300c041894503160a14123815101752a3e01990d70c521bc43798b410dee2cec2c8838106fe0dec55c827701a628ac4458601006a32ec60188df037e020c09c8a8f01da251255cc6f5041600cc55186f7002a443a551d0d70c52))) (q (q (ReplayFast.packedGroup 6 0xe041bf80d501b2097214ac6f10dee0e0410d80d311261bcc5c583270a7206bc2c8837f02f22e7406a803704bb04e447641978de61bc437b8b8b064e06bc10d86f517121b9c2c883810e561fd414a8a95032e23b427282ef0252049c01980d901a62d8c4498035006e27fc58d819d037a0724520808304ba1d84207425d85360e341cd804708ea09720cec6e706fe1d8411a41978de21bdc14a8a950b220e041bf8197058a04d20cbc7f504361bc437a86f717121b9c1c08b2916ea136c0ce889301a6304c096805b00ba27fc2f682ed180230d434e8165032d067637886f50dee2e245948b750e8606bc7f7836105ca02a408689a50ab206727f7c7f50de21bdc14a8a950dea2e245948b7509b63fbc3bf86f317160c9c0d786e706da1a6c34580a9021a269419f9027854a2bca7f7c6f70de220d42c8838106fe0da414f829b13fe29047f7813900aa1bfa7f7c6f10dea1bdc5c486e7025a3fbc34f4b298de21bdc14a8a950fea1dfc3798b8b064e06bc10d86f517121b9c1c0810f022a044c4d280a905ca0d141b68b29025a03ac0698b631126137c14f829b0d3e27fc5208fef8b8e44b2594c6f10dee1d0c0d7821b0dea2e242c8838106fe04e45948fef1126016c60985ed186a30040b281949fdf1bdc3788835053e27fc626c055000d2ca637b86f100ba0184449829f13fd0a563a1872b0de21bdc0d786f517120a544768b290aee136c26f84e316ea2d8c58d8c4d021e04544d280a9068a0672626c6f70de220d42c8838106fe0dec1ba8135211203a402580069827016c02e80e4832f1d0c37886f7035e1bd45c4868b015204344d28559032d2ca637886f50dee2e2417486e70fea1a7c395829511da16441c0837f165204e46268c1298b72dd434580a8989b015c02a80e4982743748a24b298de61bd4157821b0b1a19ec4f28a87894a448c227429585d206bc27280d7024d086e14a86f10dee086c8a14a7f8de61bc437b8b8b0a7214c44ab80f116c5209e193913a8fe71bd437990268ee71fe439642958de21bd437b8b89227e23b400982ef09ca1b9c004837f150e08d42e3869f0fee1c0c3c087f30e161dcc2d38ffb104e269459481e5052a02a4080834505a5209e10d86f70de220d4003801104361bc437b8835000e209c86b821b0de21bd437b8b89227e23b417784e50de61b9c2c8858d0b0e0e041bf83750012005454382350b8e169c34f867711be1fd43fb84a70e021c0c39b8781052a0ab453f9103035129fe37886f7227e23b40d8807b0de62e2c09d815121d2255a14acb290de21bd437b8b89227e23b417781b10de62e2c37382a503e62bcc53f831b067a0db414b8295112602345204a87802a002489f86f70dea16445434827a1ae086c89f86f70de220d437a86f306fe19e42d380070012432c11a8826974b129c33d4b298de21bdc10d8835000e1bdc89f86f50b220dfc0098009002a08b4543c827219610242dd910c901316a42f147618b8e1a7a20cc69f21620db21e4c013000d086e37886f7106a086c0158027005202ac0568a7f16b2193c1e48c57189a31a47f7845518b617e4124809508410f2637886f7227e23b40158029004e452a10dc01f04350c862d385e284371bc437b8893227e23b4015821b163600dc013802922962e9210dc21b06421bc437b889308321bd45c4913f11da0bbc27281b10dce16341c0837f06f62a1c2e380290ec22d64238880914fe02cc4d2855d07920d8c14d8a41216a2a5406b869f12ae1fcc0c4870b027642f21e4c6f10dee44fc47681b100f60f22404c6f10dee44fc47681b100f60a5c1e4c3c901951d8610d8a870b8e1bc437b913f11da224c19086f517120bbc27281b100f61b9c05a80b7134a29fc1a382970792032c0648579024a06743a0870b0fe61a7a1e4c6f10dea1bdc5c482ef09ca1b9c594871884371bc437b8893227e23b40d8807b13fe00d414f801f104e086c38187190191086e14f80350de21bd437b8b8905de13940d885910e5a1d8409480ff005610342e3821b03ca452a190c6f10dee224c20c8001227e23b4190880908ea11c423c804716b22c6c1e4914d13fe00d45d080210046304a8a6c00107921bcc37a8591009a2a1c85585db0ced0c8620c86f10dee44fc4768297053e0a6c53f89ff148207d41908ba100420094609d14b1825202637886f711261bd45c4913f11da0bbc272807b06fe43dc019803513fe00a43b6d0d704590c86019837f0de21bdc01a89ff005208b40de803716362a1c2e386f517120bbc27286e7064242d454a876d05650c8637986f10dee2e2c1bf8321152a00a485a44198de21bdc89f86f31716202429c841912ad43de0d8812b019e1cb43fc8718883300ac00f802908324532404c6f10dea1bdc5c4913f11da0bbc27286e7004e00ac00f8029229a171c34f80d50de21bd437b8b89227e23b417784e5036201ec3798b8b0dce16442c3838106ea1fd43fe87010e0e1cdc3988a2b024e255c0bd81a9134a040c5ba84cf08fa43dc4048b6301e22a528a6c59106fe08cc2068826a2971bdc37885910b0e0dfc1ba84d505c22dd408280a8a29316344f290230b5a451e2d984488f6f1c1c3db513fa27e009c8a347798e121de28a3d141228b1bdc3789143906a001a8a0c59107020dfc0088009027144fe1bf837b06ea422400486f70de2) (ReplayFast.packedGroup 6 0xed43d9840d0e02171c3fa869e832f1bd437980ed01de19ea075c6f10dee0e0410d858d06f601244ab89e50319012610d86f10dee0e041bf837b06ea065c07f80eb01a6422444988ed0092011c0428b9d024a27945ec41638c4a09046014049843601242c6844b089a16bc2fe86f10dea1bdc5c4837506f60dfc0cb80ff01d6422447682ef09ca0e0406988930de62e2c1938539035e1b9c2c885870fe61b1c40387010f8e1fd434d84d116ea12d425c8bfd1786031c2c040eb8092065c07f86f30de21bdc5c583270a72086c41a86f517121b9c2c8858d0b0e0dfc1ba803304ba2d8c14a80eb11da1394177816305662bfc853844d08962c6c2fe849b08da1b1c87d880701ca1c043fa869b09a20b845ba802303f612d425d83dd1a4d0ace0d786f30de21bdc5c58539064e00cc12e8b63052a0acc0bb821b06f6022452085590e0f435c13b45598436109c86b87a285671cf4383880f0e6e1c043fa86f10dee00cc12e8b6301d623b43798b8b0a720c9c37a8b8909ca0bbc37389c30d35058e0d7816281d70a54024819701fe1bcc37886f717160c9c29c81af04361bd45c486e70b2216341c0837f06f604d407580d5152a05d439c873d0e061c1c3b7880f05661b1c0de85fd04ee1d8214ac049032e03fc37b86f10b2216342c3838106fe0dd409d81a9134a05045bf851d1fde23b48a4813484bb01240cb80ff0de21bdc2c6858707020dd412e813b035226940a0852116fd097637886f50dee2e2426f86f3171601240cb80ff064e14e40d7821b0b2216341c0837f13fe23b409a80d502ea1ce438187b5091e0e3422589e48093065c07f86f30de21bdc5c583270a721bd45c4859107020dfc14a813b0ab200cc12e8b6313fe23b4024813493ff137c0d782ef01b2058e095882f02e9012637886f50dee2e2412e8b6309be1bcc5c58559052a04ec1938539035e058c41a86e701aa002c0ba800701ee1cdc024804b0e0227fc07287f505da1a7a12ec559052a1bdc378825d16fe146409d86f317160c9c29c81af04361b9c2c8858d15e6129c06a89e502ea113c39e85fd0e0e203c3634af38dee1bc441a872b801e3ffa2acc6f70de20a5409d855915e62d8a2acc6f10dea1bdc5c4837506f60dfc0cb80ff211223b417784e50702086c06988930de62e2c1938539035e1b9c2c880d90ab205d438087390e561fd4381812b0d3e1ed401b85c7091e2c6c1c6840e95e71bc437b837506f60dfc0cb80ff211223b414a825d16fe146441a85910b0e2bcc003802b099e2cfc5ba810313492bce37886f706ea0dec1bf819701fe422447683810436034c449829504ba2dfc28c80f3163600dc5ea866b17851c2e3c583988a9f16442c384d081e71bd437985910b1a0e8c20784a701e6425212ec19701fe1bc437b85910b0e09742a8854f16b22dd4285c45b09a9097637986f10dee2e2c12e8af30d6a142a12ec4fd052a04ec0cb80ff04361bdc37888350de616441c0837f06f60c4c59481350e1623b406b80d9152a2d8c15280a9020a2dd45d0825d0cea435c1378620974316442c685870b3a17c426a845b0056107c1ed80070746113a594c4fd052a058c0ad83130276065c37986f10dee2e2c1938539035e086c41a858d06f603540ba873d0e0e203c594827514822cfc00380170032113c5ee4b3f81fe1bdc378810b005600a45d0425d852a058c0ad821b0dee1bc441a858d0846109422780b504ba001a594c6f30de21bdc5c583270a721b9c89e488b85ca0d0c1b6470b832e03fc10d86f70de216441c0837f026a2f6459488ec8a170a5409d84110de61bc437b8b8b064e14e4373850b0f821c2c40286c2852b065c07f821b0dee1bc42c3838106ea06a44d2829516fe05042aa8be1111623b408080a91652035c54a8c9f0de61bc437b8b8b0d6a409a594c6f10dea1bdc5c482ef09ca1bcc5c583270a7206bc10d86e7070205d439b87010e561f1c09585810066031c889488b8de21bdc1ba8587032e03fc1c081a9134a05043798b8b064e14e40d7821b0dce16442c6837f026a03540ba873d13ca1c1c40786c70bfa222c2274295832e03fc37986f10dee2e2c1938539035e086c37385910b1a0e041bf8b29167e23b409a80d502ea1cf44f28707101e0a543634b3f8de21bdc37a8b290de63fbc5b180d9167e305a7f7c6f10dee0dd42c3819701fe0e040d489a50b22040c5ba8c4989021342609c5ad089d1a7624084a684bb1bdc3788019001e0e7c1d48b1b16c6097434e4bdd86f609bc37b86f3008e189412086509743452c4764b298de21bdc1ba8587032e03fc1c081a9027a269214ac5fd089e16342c385b30fe6147a0cbc6f30de21bdc5c583270a721b9c0cb8701100e44f459481970e021cdc10d86f70de220d42c6844f17422f7482e8559052a2d8c1cd8b1a97432e8437886f704360dec86b827714822ca441a8381010609644498c4920ba034a5d0c6f10dee065c38088070de62e2c19385390dce1b1a594d0d704361bdc378837b008e2ca413b8a41048202246014b29a1ae086c3d14761889a0ba6120804685670ba4159469d8de21bdc1c0821b01a6224c2c8837f02722e8401b88ec8ab31bc437b83810436034c44988070f661cdc3798b8b064e14e40d786f517121b9c2c684df0d8e17f412e8a2b091e02141c6844f15fd097637b86f10b22)) (q (ReplayFast.packedGroup 6 0x8bc09b8a05157623ca380c253196d086e2da875a82eb14e451587030d8d038e37a86f302ea038c4f283b50b6625e2071c17501c60e1c37b86f30de216341c0837b031a086c39680470c4a058c14a80d3033e001c3788295001e013c38086ff899204720b1c6f70de6058c023421b82ea1bfc10d83870e5b0ed42d986f50de619dc1d4800684370e041bf8591026a0dec2c6818d0dee1bcc37880470c4a090461b8c671806086c38085b30e0e034c5e48125108d1c1e1c3800f07f60eca380c2411a9a30dc37885910b1a129c68b848b1292022451946ff82ea038c37b86f304ae0ed402386250482300c68b842b1a7e14643fa43b58b1a112c22785f12255095e2d987f2832f1bcc3789101076a2de20bac37b1252038c09d83870dea1bcc37886e70b2216341c0837b04ae03544f28007002e065c005801904ee034c22585fd0dfe03fc3968701081e171c38381b10e7a2e340ba89588e7b06c417784e5024e44dc34f470180921bd437887010e0e23c42e488d88e5b1bd437980e901ce19ea380c0490dea1bcc37886e703621cb40ba8b8d11321c04590472d80921bd437886e712b22504429870185de1724380910882eb14e419386c702ea1c0e40787cf0e791c060d886f50de61bc43f287e70e021c0c39681270af613945c6882712b11c1e02486f30de21b9c42388a711e606cc23d82a30a720c9c32e906322751bfe22d84af0a32153c1efc3870b220f7c1ec85598b76103a29ac6f70dea14d212bc0e321ae095a29ac5bb0bc90ed60828c6a853b17e42d1425786f616341c0818d0ec20e1c1da82770c2242441bf83750626056415681e7833e0b82071c3870dea1bcc378858d07020dfc1bd83750316038c383831521ae095c2cb85c30b7619e433b9129045e0abc15284890152001c14e824f076a08fc13b8427075217f42ac853519ba255c0f3891e8ab3012437a86f30de21b9c5018917140a26dc0d78539064e0a6444586c721021dfa29ac0490dea1bc42e585cd12b22a0c4e1816503ce307a14ec58d0ede0a741208aff08db0ea4227429d8b1a0dec1c0818b00921bd437887b30ab2356212bc58d06f60e040c580490dee1bd437986f10dce11b437f8625008e279423982410f66300c65d895912b6247410d82570a6a0a7442988070d8d20d62c6912b0b4616cc2274807900e1c043f2865d0b96172448b8a4d12811c1e86b8707008e0ed43d1824119251c1e1ba837b01c6435c6398315070e1bd437984270dfe165c2e185bb0cf219dc63b8c8f055e1224107800707522eec63f46ff8b1a11b43b7844d089e17e481b446d8ec2090c2d14305860a255449b814d121d0c16236898702822bb2075cc970caa323a071c835060a16341bd838103161bc407185f30bf2113402389e501d6090464987b31ace34fc283895481d720d407185f306f61c1a071c835060a0e1c37a86f304961d8433b85a30b762ad43fa90d70b1a0dec1c0818b076a112c85383a9094a1bfc03480d301c603ac07289568ec30dec2da85ad04ed0c1641a858d0b0e14842fc886b060a16cc6094305906a16342c385210bf2147c125886b082e109c127837b0702062c1c380490dea1bcc37886e70b220dfc33c86770fe6408c2d182af0912120422785c30b760f6400385fd04c208bc1f0840f00ae23b44d2895912b6251c48b88a7063611bc15085cb0362323c6af83050ec126964e18957134a31cc63b8c7f041e43ba4e1c37f06f60dd45f8839117c526961bf837b06ea059460c8391184d255e6008c8f02ca30d2476c6f50de61bc43738af715ea24dc572848f139a136c17690fa90d70e1c22d8420906b20d41c3886a9127014c069486b86f6435c137858d0702062c37b86f30de2161c290851f000e0aac162886b008e18945ee82410f662472435c58d083644ac22783ab0fe520d62c6837b0702062c1c380490de61bc42c8858706ea435c137883510d62bdc5768937142e05043008bdd130e19440d485ad21c61d2400391290752129a435c37b21ae09bc2c6838103160e1c02486f30de221ac5c28a3b0c022f7432887f5000e438c1d4844a90d70dec13786f30de20dfc1ba814712b6247435a8d07181e0944845483586f609bc37986f117c231ec64f8c7304a2291c51d86b5142d1fd61c386f50de6163422d841f084a16642ce85f107b619dc1cd844e8e930e1c7fb47098e121d223d9cc931806059461b476f8dee1bcc2d685f30c411d862e582ed0e6f419c32e455992b2172c48b448f80921bd43788af50b962732236c147027e26821dac37b0f4609da159c30714b50a5610d8853011221aa10dc085010e2472075c0490dea1bc458f8897223e280a071c0490dea1bc44ac891710a62aec45340498dee1bc42c6838106f620d410d804912ae0634075800b01c60976012800681c70dec10d858d07021bc437b804912ae0634075800b106a001c37886f50dee2e241bd821b0b1a0e040248957031a035407188ed036203ac01986e709ca44e42c8858706fe0dd4011802105c2135462d40eb81d6086c37886f70092255c1bd858d0702063437986f504ba2a1c33d425d8de21bdc024895706f6086c2c68381031a065c41a90150dee1bc41bd821b0b1a0e040248957031a03c45b18a7f032e1bd45c480e311da0bbc27280eb01aa20d437385912246113c1c685b3091e) (q (ReplayFast.packedGroup 6 0x1c640d88049070216442c6837f06f606344ad80cf11320a8c23d80e3005600a406580cd0106021401b8035148e2d045908a05216a42ac33d40e3803e0112067c381003e034a030d01704dd011637986f107a60184019805b0b8e011408586f30de21bd45c6883900921bdc37383810b1a0dec0048ffb031a256c0d780e3164217b423b84e300aa0144479889905de0a8c34f87f70ff21c643f380cf2212020c2fe8717148d038e37986f106f6042c2c68381001206344ad81af001a00cc02d85c70dea2e3402486e700ae014c479889905de1394151847b0d3e1fdc3fc87190fce033c88480830bfa09dc523406180b6011408586f30dea0e042c8858d06fe04e403080f302261024071853508ae004c11682df0cee047c26484a682270184089845681e701842c8845701e61024089c3a3086d03ce22b80610de61bc437a8b8d07020dfc0858591027223cc177805b0b8e1b9c272869f0fee1fe43c087c90362011402480e30a6a004c7fd822d0cee03cc0898197157a0a940f98af7150a0a6419e836d06320c5c4ad8097148d044e02486f30de21b9c1e2848116be2e1423785510b0214b4294895b01322d02030c6f506fe016c02286f70bda178c2de805da02e08b202dc10b0de61bc437a8b8d107201241c085910b1a0dfc1bd805b031a0174030813911e6044c59085c9178e00dc44c808b000d044e37986f10702042c02e837b0b1a016c0c68839021b432c003406180ba0dec085858d0702016c0c686f30de220e4554405d803e1bc4379805c80b7018400f805a80c31bc4379805b00bb164402e8b210056103202ec6f10de6042c86e88f300ba0e3437a8b8d05de012437385c9076a30d4092802718c9017637986f10b22103c590802b0f55016e37886f3026e2a5c08586f5171a20e402483810b220dfc02d805d0272103c4798b210b922f1c01d8a05046a073c003405d8de21bcc37a8b8d1072012402e85c90b962c848758a0480bb1bcc378883915521bcc37886f5171a017427282ef0066256c0d786e70d3e1ff43e78731025203fc3fb87f90f92042c02d8d15186a16442c380e31802101c694816f16420f8c2c084b709aa2de202ec03300b61bcc378895b035e042c37a8b8d00921b9c1c0859106fe23cc09a8113080e017403080e31132281403d82a308f6172c17680cf021a1c7426487cf16f21ff44d3411387020dfc08585910de21bcc4798135026e2a5c37a8b8d107201243738b2108ee17242718113140a0a84176869f0fee1fe43f3865d0bfa1c5c120905d1681044e37886f311e620e4626410d8de61bc42c8858d094e044c5b4405b8de21bcc4ad81af02161bd45c680490dce0e042c8837f071a095c2398b2108ee17242718c351a9612ac01983b507ea0d841b482e505da0bbc3cf87a50f422af450288f3102a1f3c3fc805b026a1d043fe8719113203fc08a810d0d2e033c5bc89a902ca12b40cc44ab80921bcc37886f5171a172441c83810b220dfc09c8bc711e600dc44c902b01a511ce37886f312b620e42c88473081a40ac07144738de61bc437a8b8d08e60bb41778a0500c223ca239c3fb0066095c08586f30de21bd45c680490dce16442c3862911e6139423985cb140a017c44c82a308f612ac34d84cd16f212e45a0839b16d203646188509185512e60d78537010a033c38f871b0f121fac3e8872f0b0212e409444ab809211ec15186f30de21bd45c684e5035e1fdc3fe87f90f9e1c6439880cf0256021406c8b4107362da2239c6f30de21bd45c6862911e613941fd803304ae06bc08580490dce16442c38c351a961a7c06c87f70ffa2da43fc87cf07361f243988b41025211cc29b80ff0956133c5bc462987f600cc12b81af008a1bcc37886f5171a0124373805d00c2226450282a308f6172c6a58d290a121a643fb86770ff20e6c38c8b41010a033a284c6f30de216442c384b1099a2de21dac4770b92138c3b14137808a1bd437990f4808b16d42d383b5026e011422b43b58b66042c37986f1070216341bd8761076a06345238b4102c602244ad41378de61bc437a8b8d00920dfc865914100122c8447982350c5101162d385b50b661bcc3788509004a04dc02288988a131bcc37885a70b6616442038b21003e1eaa22bc6f30de20f4e41c8006822730d468a848b1a95042e37986f11072279408581132252165c2cc86f91069044e01580270de61bc42c891290b66169c2038b210f56008c887410b82161d84894410b8de61bc441c8011000e27943818443087a012437886f3012a226423d82a3013a256c008807b01aa1bd45c6883906f6042c47980f70e5a03d2085c411009211ec0d986f30de21bd45c685910b0e2a8c08589a908ae2d7c20b8b850a5a15540a081730e6a1cfc40a87890f821f4428490b308fa2de41e98113099d115e024847b054606cc37986f106ea1cf42ae813f01962bdc38a88150f62115c3158631150a08fc149472d85de1394165867521ee09c40198035006e17e488a8a0521da2c82381c6f10de6279404a889900221cb4381473d8366157406587150e3620543f587410e76066c1af81708e072ae4381472d8dea1bcc2c6826b05961124252867a8e071bcc3788839000e04dc00f80490de61bc42c8837f046a1034502911f164104de37986f10dea2e3402483810b220dfc018802f004a) (ReplayFast.packedGroup 6 0x167c1c085910b0e0dfc4aa82e1033e009c1b480071352133450b811c93531464862495586ea279414980610c8a16442c389a9129213544aa84b9140626b62cf8519090d26a62c88587135235bc25c84d51293067c01389d106d11d060cf8120891f1bd4378804916ee172c4fa42b38b3a165c37b86f30c5a19541e18d670f2a187c21d8801084e347c3c5873e81c303840c6406193ca19141bd8375062a0acc3a089cd1292018418386f70dea123c156820103f6295c52a85cb1359123e2e185c70dee1bd415681fb091e18bc57789c90b9e226456140618b3a165c37b86f306f6326c36880490caa324c30f8621088601824a4c5c30b8e1bd42c885871a5a35a438e8899055a0b7c0fd84d518d2123c4e584bb1292172c57049498dee1bd42c8858715de1a243438a9915be0b7c26a489394ee26c42e58a748ebf1cb437b86f115aa18bc56c474186ea279414982b30b8e19142e286fb8b3e16741c0858d0b0e0dd422d802b084a108405f80c30a3e06a4264800707b2023c44942b3856616f44f542b386ea2794149837b062a1914378875f146616ec51589490df6338463b82b319c91bee22886f50de216342c38a21055a0b3437d8a5b14ae1b443a086870a3e28ec52846fb8e3a1b4431b86fb0fb9288603a8c9a92930dec1ba83150b3e1bc41c085910b1a161c4a48a3d19c231dc36883071442105c576850519b2121c24282ad0556135408c8117206606241824a3d84fe407a51dc5970dea1bcc8034a338de2356c64781971aba0ace36882b28ebf35ac6748d6f1abe26a42dd8d351456114415682cd03e21d743af87c30ef61e6c3f183c30d1a18da515c59f0b3a1bdc37a838106fe0dd421082ad05c2009c05f8007011e2b3c0694a21809201142ce85970dee1bcc30f80470bfe436a4f2c8070c8a167c2ce8461084a279428c8a08942f4504505c04f01a528264ff8a058cce280e3358d5291e31bdc37a88f1156e2a742e58a9e93ff35bc4f9c6691aad27ae4138d5e93d3199c67249e5939a01d43d849cd80ea327a4e0ccc3001a2f42478c6f70dea26fc4e085c91375205600790308ec7003481846458b3a165c37b86f50de61bc42c8881511e6341c67a864519fe23c42de85c30ec633ec6788d0308aa1b440248b5d0caa172467e8b050c3e438420348f199fe167c2ce85970dee1bcc2c6837b1a061b4402488f10b7600ac67d865519fa187c31080070136112c00d826e91e3340c1ba829306fe0dec6648cff19ea16442c38cf108d211544ab8c5109aa0b8416884bb154919162cf85970dea1bcc2dc85c10b7e33ec4788645122e0f344e68027033e02f43cb89d091e317042df85b919f6167c2cb86f50de60f344e68027033e0da400389d10f2e0e042c6837b11e20aaa4e8c59f000e0e042c8837f0552046c073804f027127366788d0306ea0dfc1bd8cc90dee1bd42c8858718a2135417082d109762abc4de85cb1561270e4f489eb0b9227424dbc6f50de2039450149a99ad609fc67449a78da218da25cc6f50de212e24d2c6f70dea29c453785c914b925e637989f320762c324adc5870b22135437b86f11ad635bc69a90d918de12ec345cb4b0c5e2d1225cc4b90d161a243438a488d171bc437a84b901521a2c53c4957804e067c06149558cce25266b4827f19c9250682481f0926f030c0ab8916925317244f8491f9aa6095c68d491d96da1abc5b749178b3e0e042c6837f06f60dd415582ad05c2009c0cf800711e202f2479c0790e3523c60ac808b01da0632476cb8713fa173c58c48998b3e1644203872b0819222e3338d6290731aec35a8044906b0dfc1ba81e7855a079c0b046b98d721acc02248278cce357240ad013100d20263f98b530d5e2d42403cd070fef199c68147f58b3e165c00a83b28fe71bcc3788ad315b21ab456b47c1a1ae09c23d9c6ab15d51ec63338c9a8f431bc40228a7b0d6a296a3cfca0b0c5a28223a0c6f31ad61c743a047819ad61dfe3338d688ec7161c2e085c308d11d8612b8d388eb71954024868314791d0652986ad14b11cfe1f283948e7b08840ef4731980e10b46b0472f981e10b46b3472d8c6618c4024471f992e141c6b5471d992e0c1c6b5471b9a921c663338d448e2b303c2ce85970dee1bcc2c68621089a359c381c42d0d2d1b963358cf88d332ccc5978601144501b60368d068d2f011c37b86f3164618b451086011649196e52e8b050c5e2c02036c6d11a0501ae036800100d518a60d780d905d604aa2a8c0ef066e115a284c5650dc912e6525901b14ed12de16e82ad069e046a19dc33b0d9d12b60cd8741102a1c5439a80cb06ce05da255c53d0b2911ce377865a88df0a6432c4457836e063221bc23f04e9090608a82f504810f8e2d783b287a716bc1db43b589d215a42ca4369804e02ea19ec3790b1e0e0436742e5871641aa150c2ef09ca16048738126848313b409a41979ab609fc66e416fa08e07ba09bc285049904a637b86f50b760fe4404411390e60e5a085c26f08961892079c5f301c716c481740cf887a0282055c7ed00b71f3c38e4045819e01ec37986f10dea2e34085804521ba23cc177805b0b8e1b9c272869f0fee1fe43f38719036201244a28899015602b45428b5f053211bc318865a819f1bcc37886f5171a042c02290dd11e60bbc02d85c70dce139434f87f70ff2))))) (q (q (q (ReplayFast.packedGroup 6 0x26b602e837f06ea0b842dd85bf0b3e33846b48d5b18d20f344bcc2d111e120d6189883492ab255487e8c8a92ab14142808c86929b1bd437880491706172c4fd49478b9a2c4a3ccc6f70de601245be86af15cd017602e80608c6b19ac6a54391878618d41c88798923b26cc69a48938d6e1aac5a847dd8dee1bc44498c8f1a9614145398b6f0c5e2daa3abc6f70de2196a398c6f30de22d245a586ad16851c5637986f1161e2c1c3568b0c8e1741040f846378de61bc448e883915ca1ab4571455192f20f0a1c8c7f10fb90ba62818b4282c71bc41c0858d06f6062c226873105d21b4422a8a31128e058c044804680bb017450442958dee1bc46b48d451aa6115428089e480bb167c2c685870c6e120c243870b14160e44189823f0a42280c2cb859d0dee17142cf86f50b220dfc14a801f016e1084855805d0bd90a562cb859d0dee1bcc310859f070216341bf837b06ea001c4f5818b0aa21d5c17082a920661c544a6846d052a1b444fa446d8b1a11b214ac59f0b3a1bc421080b102c60a54023494d86fe0dd4170858d06f60e040c58ce11ad2325c63489551876301c1688165124d1d5e4f5859f000e1674515811d017210822a8c3810b220dfc4db80e900ab015409c4391941609e42cf8637090e1c2c2e28483091211f42ce85970dee1bcc2c6837f06ea092c15682ab049e0b3417082af004e001c4f5903303aa15443ab861f04ae109c22589ad082e0e44641806f17e90e46378837f06f60dd45198a1703e233946708be918ee41fc6518ccf0da205941c889470776253250bc75d0f861e4450b4a3399d2347c1cc81f114433fcc3c64a0b8b3e18dc243870b0b8a1674126831314421674124859f0b2e001c4f58a0b21761d5a510c59f0c6e121c2ce82490e1617141bf8375004e007c17082a9216a095c81449f5993601bc6054715993e01bc607470b8b3a1bdc378858d0b0e0a2c327824d08c20c4c29046379406161c2c884d513ea1714254870b0e2a18dc4f447038bfe011a31bc313004e27ac2cf80070b3a165c37b86f3144209e411f8621145628cc210873105d211541e187990fe21f7431b86d118161c0c6b142e99a8a34fc36882e88e6316342c385210dee1bcc6b08d410e3e1cc434c4a3384f2167c013800708a202e41e1879b0f861d740f881ed059a082c4db811a9457167c37b86f50b1a0dfc82e844f073e006c11685ec9443167c003847d0b3a165c37b86f30b1a09243ab861f084e282c24284890752112c257845107861e54400878b142f199c1cc891e941716342c38521082e282a3abc37b20b209dc0e5800d20511c5601389eb0b3e001c254859d0b2e1bdc379837b0496093415682ab04f20b3408b81d504ee187c4f486f70dea07c43ae87c30f360f0c1e0845107c202f42f6805121f11c2e2c3859109aa009c4fa85c513d6167c00384a90b3a165c37b86f30b1a33a43ab8313193e28ec242870b047e188438a846908da108a38acd6b0b3e16742128d4921b21c524f5c59f000e0dfc8158009002608b4814470b8912167c0138007095216742c389eb08a211a41e184230f2a109c1d488010e16347a4f5c59f004e001c4f58a0b8b3a09242cf859d0dee1bd421080bf159e43e23abc59d0dee1bd41bf837b06ea092c12682ad0556093c13c82cd055e07540f8908b0eba1d5c3e188030f361d341e081c107c2082c2f649f58b3a1bdc378828b0c9e0934230831313e9280e69a86671a6127d64f787b10cce01dc6a249f1991e01dc69e49ef993e27ae03b8d4893cb3fe4536491d8de61bc448e8adc93a345041c08a0a81c345041c0858d06f603824e6c6f70dea2c445bd85cf13ed26a637b86f5135127262e58ac48e83009c3a049b78dee1bd41c0859106fe17b402b8139003240a24bcc7990da21fc43ee863692ab35a425d8c6885670acc4bc8d3085672554159468b8dee1bc43458a6a8d132a943448b4692f3349c25a8c5691270394449862f0319255625884bb18c1063637b818c9293167c00385970dea1bcc2c8858d06fe0aa410181cf12a924de3348d4a91db01e469e48998b3e00a400383810b0e0dfc1ba80c3017e06a416f82a90406073c028909e8c8b01e46a241fb8b3e00ac00385bb070216442c38375018602fc0d484c909060f6402983a3081d0186030880683ef039437b86f501ce1abc4e58aef0b9e2b0a073c6f70dea1bcc476406193ca19142c8858700c224dc2de85c301ce0b7c0fd84d5135a22640fb89790efd0ace6a984b318d507de2c3859109aa1bdc6b58d351abe35bc63780e509760acc0c6c9ef20762c22073c9370b8616f403089e50c8a167c15480291132001c4a481f701ce26b43a0818d139225e6413897901ca1b446a98c6b096634c2072c6f50de2012407289b70b9a2c7a4bcc48f0d5625e24e4c6f51a5a356c6b48d4f11e212c4247868913e240ec585418d8b8616f437b86f51ad634d46af8d6f11e2355c258848f05661a245b840e7870216442c6858706f6133426a8519033e046c0ad80e7228206324a4c59f0052001c15485c30b2e1bd437985910b1a161c1bf8949040613540e789ad12ab427c005800f094e19da49bc06113ca19141ba829312aa167c2ce845b005624dc21249b38cd6349a449c6f70dea224a4d8c5cb0b9a29824d4ca7d1366173c52f495586ea279414980610c8a) (ReplayFast.packedGroup 6 0x19540248ad50d5e2d5a25cc58708d20794368882703ef012437a86f106fe195469f845516ba172c50589ec82c7079c1c58820821f079c1c58a4700ba1bdc2c8858d0b0e168c2f985f908d2148424384850952135408782ad05560b3408c811702c6327c6a48d6b1abe359c86c865515aa2d340a6899082c7291c2f982a70b1a161c2fc852103ca1bc41c0837b02c609e40f8894120660f343ae913103121f0c3cd83c10f620f8418281f70c5a1dfa0b1c587148e11a4061410f80ba079c1c585a30bf227bc02e81e70716168c12182450b0e16442c685f90a42121c26a8a470be60a9c23482950b1a161c29081e50dee0f340138007018602fc0878163193635748228d451ac6141c32a89f682c71b440b190012056023c8888046852b291c3bf41e783ca16342c381e70bf2146c41a8a4703ce17cc14a82a79a5a34c46948d3513ea1b4402442958b1a161c0f385f90a3617cc2c884cd148e27fc4aa82950c6e1e640fd89790caa448214ac1e70bf2291c0f289ff0b0e11a42c6851b0be6168437a86f3048a090c14a81630f2e291c2c3846913fe163428d82950b22133437a86f307020dfc1bd84b90cee44a486b88b90312129c1179131002a270c15380a683cf07942c88821070a101c1c48a470b1a161c1bf83750a36209418981e6904b16342c383890a361bc44128d2d1a6234d43688955106120962c685870712146c2348591099a27fc4aa882510560eec416482180ba168a070c19f004e056408e80e1000d0a9e2c8840d13623ffa059c58d06fe0dec1ba816102be02cc0cf800705c2025c41082a6949700848754a4987860efc68983ed102a2f42523c05d0de21bdc2fb828b0c9529062d385a28bd7017437b86f50b220dfc11684090bd528f6005903094771644818840d07611e463e18791073128ce1bf837509aa0b842418675055128ae25d83c283a30dfc0e8822e942f16441d0840683a708cc0e990309387270c0724a0ba1ae08ba504c591073a101a4fdc1c90cf11a4e6788cfb07ca33b2054c6f50de21a4c80c80a88d271a1c3498aa693f3351403c8d0293eb34b432a8d2a93d7008c81f49e781ca1a340c649ad8dee26b44f385cf0b962c024f3c6f70dea2d542e68b0293cb03942c8858706fe0dd426a82e11387270c0c649d7842a07ba4eac257080d272e28c842493931634071825f089d03a600380e90239270e34988f0926f24dc6ae49bf9aba1b446af49b58046001a4d9c6f70dea1bcc3788ad1168a2d2c5a38b4913ce172c3578d5e8d131a245a541fb83f635a24d8c591073e101a45cc5870b1a147c2c884cd0dee1bd437882790d160f544aa8b4f169a2d4c343862f1ad11a2e34588b91ad5252637a8948935b1bdc37a89c287bf0f7c68149a98dea27244e543d59a6a0f546b74899913233924bccd291aba12c46a549178dea245a3b1c215041e2f343b18cbe92cf0dec1ba8314929326a44d889b50b9226ba494c66b1add245e4e689f90b92275a45cc6f30de216342c38b4b16921cc4357851f06262b4244cccd3096233621efccf9096233c20c6c6f5031a0f7a410c0ed08ad0f562588d5683f734b42588d4e831b1bd40c6903b1251018608e89d10175017602e85c30b8201842ce85970dea1bcc2c38285005209241268313113211a40fd841721761e5c1ea46fb811a09da1efc18d1616172c4ea43d58b3e0dfc15482030e2e42da0fdc05d0b82161c2e18061050a16741268313113211a42cf81fb0052001c12485910b1a0dfc24384850846135424483a9084e026c16f844f0552080c07182af216e082c01983d50cce27045dd8d1a87ab0dfc1bd837521162eec68f41fb80ba01842ce85970dea1bcc1428029049a1e5c4a4405d80ba16ec030859f0b3a165c37b86f50de616442c6858706fe0dec1ba81fb07aa208429083df0cce33a46af802b079a116c37d8007084222e417084c909060f6424483a907c2432c2078d1f08da00343108967211522e62cf802b000e16ec6af859d0b2e1bdc37983810b1a161c1ba82ad055208fc3108917035231bc05e82d1011e23c41cf844e87bf07ec2c6858700c20174410852107be0f542dd859f0b3a165c37b86f50de616441bf83751aba339401583cd08b61bec003842111720b84264848307b212241d483e12196103c68d846d006618844e08967849e083c87a90ee9173167c01580070b7635742ce85970dee1bcc1c0858706ea0ab4154823f0c4241146b189170caa06a463589bf12ce02f408089d111710f7e030805d03f60f542dd85bf0b3e16742c6858706fe0dd46708d5b0056001c410852108b61bec2108279084e25e416682e10992120c1ec83a907c234641ef8395001a1e3465f8803041e40424bcc59f00ba00ac00385bb00c216742cb86f70de60ab4154823f0c42245c4d683cb219611b424149178b3e0e042c8837f0992047c82e90ff090520862cf802b000e16741bf837506260934156891705c20f4405c811d01c205621eac58d0b0e147c28d831308b6245a0fdc05d0b7601842cf837f06ea20d4504848707960f54264800705c20ab415489b303f633a46af8d6f12f231ba0fdc05d0b3e121c1e584c9135a0dfc1ba82e10b3a0f4421285bb00c2165c4db8d5d1936351463581fb11e2141c11f89cd0caa20824dbc6d10152039466e82d118c926ce1bf81cf045d)) (q (ReplayFast.packedGroup 6 0xeda241c38b09050ebe1c283ae87bb0e1c1ee43d9870e0f621edc38707b512161c58484884b0e2c24344238712109209cc1b9027104ce0dc8132826b06e409a441f8712107a1eac38908450eee37a86a8875b1bc437143a38de21b821c0c6f10dbd0ba637986ce848306e4120429d80aa33c2143c5c1050d0a561b6858121321e1a0fdc36d0f121e1a0f3c19f0179074e2df8465031b00ac857416381a2028a071c19f02c102ce508805d0dee1bd42f28b6711bd015602a8163142202cc02e86f70dea038c2cc85e516ce095c46f416382c617e4071416381c602cc02e86f500aa1bdc2cc85e50bc60e2c2c6858706fe0dd40b1852106260aac15682e1004e292c00381cf0459058e02e86f500aa1bdc2cc85e50bc602cc1c585910b0e121c24284d5004e292c00383a3081104663688d4881c702cc1c580e2821f1d943a640b3923a291c2c380b30bf211a402e86f500aa1bdc2cc85e50bc616840878a1116ce0a1401488df017e40ac526410f8b22161c266858d016617e428d8a4708d2166441a81e7031a0464087829508aa07ea059c0b30712038e02a805d148102ce523805d0b0e11a405981d9026e038c1c0858706ea074a059c58d0b0e146c52384690b2213340f3816307aa35240c690d906261a2c41480b30495058e2c685870a36291c2348591099a1bcc3788119052a11540b1831312aa0a7214acd45096234e20fdca470b0e11a402a805d1172410a0f3ca4703ce35aa02ac0551405074e18982df0351038e1428029018503861c4842502ae030a02ac0e100aa33a407185f9071207ea0c6c58708d2352486c81d281c7038402a8ce9148e161c23485911ade352407190d9031a0ab416f84d518de256c25d8a6b03e626ca071c05501c2038c67441d38b0e163428e8591099a35246ab83d505d2327a071c5910b0e13345238469050a35241ea90d90d1502a605486f50de21a2202ac29503a6038c2fc8055071607ee02e81fb0b450e9637a86f100922d742e48b0483f701741428029049a081418981fa81c717e4070859106fe337467286d10092195466f80e3045e039420385af2059074e0708055052a291c2c38469074a0e2c0c681d2874f17cc132824a874b1bd4378859119ba339466a86d108aa01245ae85c913aa2c12159d117078107ee02e83810b0e0dfc1ba828500520764124800705be07340d4823500a202ea0e9c05d07020a1401480bf048e0814003808d00a2034a0c6c38b00ba16442c6858706261484243818d09a9043e2c685870a361644266889919aa1154398405580aa17e40fd81d3021d07ee2c685870bf2146c2f98591099a291c37b86f31a9e07ec6b08d410c6e14041218b6b16da180451a40558b22161c266805d07020dfc0f3810f03a60e241d282b3005a0b7c08f8207000e0aa48928054874b01740f3810f03a60e242d185910b0e133409b83890b1a161c1bd83130a3e108c504828500521f7412481cd0c360e8613b809b000d076614280290411074e2c88587099a291c02e846902320acc0c6c02d05be0a1410441198b1a161c28d86f10e6218dc22a83131a8a25543688b6e821f16442c384cd01c20dfc66e8ce511321b44505848e81c3038469a80e1021e166c2cc81e50b22161c1bf837b06ea35bc6af81d3031a12a426a83a101ca0e941e0879b0f861d7434788f102de07c408c820f04f2001c84581d904910e961f683e517aa205468f43a18b22101c1d083a4831b0794087818d01c235bc0e98d5f0b36120c50b89e683a70dfc1ba81d103a62cd20c6c9ff01c31c7c38a882703ca043c0e980e1074e291c0c68481074a1dfc07286d10d56039c2d686551ac50e962cd8591080e28241d28a3a831b079408781d301c2166c37b8483142e03940c687630da20eb41dd862d13b2009c10782151382001a1d6c4890b36009c00383ad0f2e346a3b1c0e50b36291c37a8d690d0e1ec41dd876313b51ec6244859b148e009c00383ad1a321e5e1f2878ba2320efa0e9c59b06fe074c117471581c2043c2cd81e50b22161c51944b9936e35721d3c4b9021e166c2cc81e5148e12bc2118485090e11442138a0909120e9c25483cd07861e54400878b0732345468d8d190da20392070c10f0b3607942c8858706fe0dd4266871506260ab407082e08e2b16442c384cd0972043c2cd859903ca291c2c6851f095e108c2288427141224dc38a81fb0566009c1e6800701ca0eac3688d131a36292488b83948e2b0f0c38a879d209616640f2837f207606340f6822f04f2073412444b989721c7e6948a471a5a043c2cc81e50b220dfc69882a70da2038c2d7822f080e039225cc10f0e3e16b425c471f948e161c234810f0b3607942c683130a421e5c2428487142e12a43d891310e3e11546a286d1079a039238fc58d0b0e148437a8d410e3e0f3448b89cd0b96251a3d8c1e507861e6c3e1875d13e226b410581d103de1e6616682a88f2f291c0f2810f0b3616342c3852112aa1e5c89881e708aa351436883cd12991e5e2c38a4708d21bcc378829d91262d4a0fbc3890539058e3f9883902c5079e52390be82c71bcc3788808821f291c2c381630bf211a42f982a703ce043c0f286f70dea1bcc1898835097235246b58d6f1abe359c86c81f70caa2d543439007168912e6523858708d21bdc379877f097235746a28d6308aa) (ReplayFast.packedGroup 6 0x350402a900c809b065c2d286f700ba1bd42f18a5100aa1bcc1bd80a90cc210140268a1104de189434790e2809b02a402680550d6e1b7413f879f80e62fb235bc7b5032e1694026879f00aa0dfc1bd83750f761ada3daca6d00991e7e22a8a6c8cc31bd437b805d0b4a17942f180550b221024115810a81531bd437b805d032e16942f285e314a2285c2c384690152408433046dd86fe0dec1ba86b780f23322330c6f70de616441bf8409045a111413586248153013437a86f700ba065c2d285e5142e29440598a6d0b0e11a402a859108aa1c540fc802d09aa02a44fc446f877e114e389879c809b0dec02a8a51032e114c026826f0b4a285c2c3846908de3354059847780521c52237c6f50dee01742f2837f03ca4084116404d94a2065c2298cb100aa33d437a86f700ba16942f285e3142e161c23486f30b22189431085a108de09445fc844508120024026800688df1bdc378879e88a7015467a86f50dee01742d285e50bc61bcc2c8822b081211bc312844508a511be1358452879b0e6c871419794a201540cb8cf5079a114e0388bf8879b285c52886b70b5e161c23485910cc109f66ad8cff00ba1bdc1028a3312ce276438e89a8832f285c0cb8d5b1a5a015467f86b7070a161c52884690bfa1bdc2c88477003e0f340138029081a2f344a489e519c228cc4d680e507da09f44ec84530dba11bc3f4881888ef285c35b85af0b0e2944234859108ee19868108015088a10341d94477942e161c5288469017e0e1481f80d287eb088452c41978d6e164450b858714a211a40cb8757081a0e9600783851ffd0a0603c8d0684f70154826419794a2285c2c3846900aa0f845368455032e2694826419794da115435b838d142e161c528846900aa01741d28cfb032e00a41028a5700aa33ec13d8281172e19842fe86f50de21b9c2c8837f08ee18bc3da8b5d0fda1fbc3f287e709c61dec840909707ea1ef40198a91224644b409c8a3111c20c9417781fa94af357c02486d11ab90e9650b858714a211a43308a6d08aa0f8402a8a5707da0e9431786ab0dee0dec6838bd504fe33a48108221181e09bc6638251145929b603c829c8d6f285c2c38a5108d2164420386b70eae29b4537cd3d1a460f946874a6d8b22101c50b858714a211a435b875700f21a4a35bca5100aa285c80746b18d621adc0224a0d8dea1bcc893410b8dee1bcc2c6837b02151e7e530879f141929ae1bf837b06ea30045fa83e52151298639686f70de228b43178a3094bb17c4221842094b3008c1024a5792921cb44d647578dee1bc43ab872d14be18b45314a518b5a0e242f88820879b00a41e64a4d87ca0e54525d117077d29262d885a294672f346ad821519c1282e02e8205148e282c5194a47994632dc65f8ca704fe252251dc05d01a202b41028a331756328c10a8cb6946728cc5e3820f175d28ce106821919b9285e02e86f70de217bc3254a0b8012019a504c5ef0c91280e2f8842093ef169429a49f5901e1b1a323c647075927c617b83ba93df0cb40c549ed8a7614824f3c01b0765276e018820893ab034c05e49cd98ca318c1c149c389da04e24e0c2c1055526de2448482936716e42d149b18716001a4c8c5bf07b5256e5fe8bfb070525366458c890705251e21684291c39237e2de88de928b046c27684cc923b425c34f491787da0efa478c4b10781237e11182048efb1df40d948b987de1f7244cc4a907b9224e2dd83da906b126424248318b664022416c015076520ae81288009053126c24148258caa174240ac15b036e06042ca4809801e0fec84e48038b760fe41ed4801841a070a3fcc5bb07f20f723f9c3850b52168a3f8c3ed07811b7e36f822105920814103835307051fae84086c28fbb10a41ca47db84a61f4a3eac2af0cf91f4e10c81c28fa30a3c102412d825a03da3e7c5b700360eda3e6c01b03c51f261c3910a8f8f0fec0128064895b0abc15541af835e12b23e2c1af0f990a860d882a082eb06bc0ba47c38dd643ea3dec6ed22091eee02e90428d27015434943df80aa0f7a314c4e10c5111be377846e8f6b1bbc89946db85f2420a34fc6ed0d3d05de0d7817682e306bc0b84173835e05ca0bcc1af02f11b6637486d883671ba436d40c98366032234dc6ed0d351b0637586c0819706cc065465d8dde1972095c1b10255049e0d881268d871bac36146c78dd61b1a35fc6eb0d7d1b1637586c48cb31bbc32c47a58f9e1ef23bdc7cf0f491d1e3e787468e531dec39447218ef61c82389c77b0e251c9e3e187268e231f0c38847ad8fd61eb23b4c7eb0ed11ec63fc87ba8f371fe43da47978fe21f6a3c4c8030fa91c3e401870e8f0f20043e945818fa216023c2c7c90b011e0e3e385808ec71f142c0436d8f0a0db2398c78306d91c7e37b805d0de21922190c6f50dee01741904715870a40aa0ccc1ad0331066e0d6819a832b06b40ca40cd83660332284c6f10a110cee379833a819f005406743e3870a0f8a21bc32b086d0f4e1c283d28437005c10d46e383662512370c6ef22111b7e0068a9a8d9f00bc86146a9870a306a347c4ef21551a2e17c90b48d13004c8304663870a424a330c72d20bd034e0dd80d2831306dc0c443b3870a0eca0c3c1b7030d062e0db818a88430e2421041a9836a06a2247c6f70cc5121e37b866087630e141d843b7870a))) (q (q (ReplayFast.packedGroup 6 0x2e342e3804d06f6290c1c785d9167a358c3688d610b9a09dc60189e70856345a2ecc6f30dea290c3788b8d009a16341bf844d0b9a35843178a8100f233f412f8285045d173602686f50de60dec2e689fb04e10e3e37a86f30b8e01342c68655071e0f3659e87b508910e3e2138429071e0f341d9438f871e34622e6c37f04be0a1c117438f8de61bd45218837009a01741bd85a30cf217dc0e4827081e717241f085c7009a017437a86f30b1a03cc5378d0f08920e1c1f78bbf004a0f742e68b3d071e2d9441086b1170117360268d3f0dea1bcc30085ff144e011c3568b3110421c5c33d43cd86fe1762079c66b0ec10136528804d1a92294438c804d809a0e3407980790dba341a079c04d0b5e03cc02e8387103101363b7804c8217083c0f6409785be046a026c0f3009a00ac5288387012e001c86b810b0012413403c8ced07de2eca0fac3e10dea1bcc07385cd0b922802079c07900aa025c02683e10d261fb4222879e812f01341f0805d0dee1bd42d285e2809b025c079812900aa16bc37b805d0dea178c20285e5009a0f34430868b211a07d438a40f3812e03cc12b8936812f03cc3b7809719f6294447640978ede013413c805d0dee1bd4379859106ea16942f285e30416025c0598409052608ac2f787f721aa18842288427049e1bf44648ca30f7632b237ec0b31a161eec667409791c2109c3b78a5112921bd437b805d0b4a17943d18a1104161bf404b839492ab232465348e18ede01342d286f30dee189412786f500ba17943d181f31422082c4308677055e122415683010ede2944026827911c2252667680791a1d23868778397194e1e3c3ac823c8edf17cc52886f70de616342d6876f0c3e229e132844a912f0e2c524488f89520b34429c451128120862c685870902146a181d04b0fb103ce18180f30cd235ba181c0f314a21bd43798d570b5a095c68f8677060612242f983970f2640e486b8cc702162834800821917a91fde02e86f70de22822181c38b06051f2e16684b5855e0aa2079c7b501e50f3637b86f3079a1892079c0f30f9608dc2c885c7080e12d441c47a3809a017437b86f106ea0a4c2f784650c9112d62c8840714a2432c25a40f38f96171c528858d0fee01540798821074e20e4429844b0f45214e2d7839f217520e61c39014904301541c385f314a2013437b86f30b22163411f86250c420e74207844b0fdf009455447ed8b5e1bdc379837b0c4a279c1f1801504dd1f2e3f683870b8e2944026805d0dea1bcc1bf83750b5a2084015883904ae19e42d185ef0526214c3f782a521ae081c3e5810a90a71fb441c85ad00ba00ac1ee86f50de619dc24086f1162e1aac58a483980ba1fb41c3802b07ba16442c384d10b5a1bd437985910b1a435c8948677094e40ac3d183a920051fbe41c86f30de21fba410c5ad00ba20662f985a28ff717cc52447ef95921ab456347ed8cce015452889f88fcf017437b86f106ea0a4c23086488fcb0e242c6837b0a32056c242800701de115a3bfc0070d6f014c05e4661a1e20e52322c45b14b918de60386d1181501362d6804c80c3083c0f7404d80c217c402683871041153e01283dc8a6b002c0034061809a0e1c02e8061097317cc0ce43218be60994124430380ba06762d685a280c30184072c2811a91025e3c99039141901860308a170efd01b60ea82aa80c30184368864500d901863f2804d012e00ac4d8806101ca042c00680d281cb1bdc379830280c30dd41bd8061062a013404b802b017602fc0cf8157084a0f14430804d00ba0a944ed85ad21ae0c8435b80e50971025e1ba837b00c20c54026837f012e0a940ce802f00620b820cec58d0fca01341c3805d0dea1bcc2c88007033a0f7425a86f9174912d637b86f30b221634225810b0cc218920cec04d070e001c2c685870a360dec2a7811706d2056c04584570016034a0a9c05301a5025e2c3837506f6018418a804d070e164404b84d1005e067c801811b13a20da204bc2a900ba01344ed87e5070e1bdc379858d00560f7404b80070896042c0ea8624812f0e1c1bf80072196004c00485a5045a14d2030c2ad0fee1f94026838700ba1bdc379858d0b0e0184018820505be054c28d84b50556001c0af8097033912d62c685870a36164426886370de2255457683071936322c25a8c4482a7018416f805d009a00c410287f70fca0e1c37b86f30b0e0dd4155819d02a606a405d800706070234047862482a71f9402e804d006208140ce86f70de626c40a98097812e0264312415382a6057a0cec6f70de61634225908d0c49054e2c685870a4204ec02e804d0062081402487e50bfa1bd437986f106fe26c40e7810b00f6450400482350b5a19dc2e38481215e1e8405781530606067444786e101561b8a181c04500921bd43788af512b2225c18187e6833b0dfc11a85c7008a012437884db033a0d9417788a7108e1f9e29c81770dc21fa439d419d86fe08d42e3804500921bc43e1819d10a61fec3f486e08f43056404580ba80c31fdc026858d0b0e0dfc1ba82e1005e27a413f87a10a42146c264819f00c226c23f2c7b50f7b35bc12b89f28f6b0e3436ec6670cd6247a054ca4f0dee1bc40548a5a8d6f01744ed86f70dea0dfc117909f0802178a330c1cb001a27dc207419786260932054c62d14a9013650b804d14a2) (ReplayFast.packedGroup 6 0x2d632a85a700ea33ea057c0af0e3a02a41bd837507220c5405a841701d61ae41c88149193d03ae02686f70de60dec5788acd0c0a07e450a40b587be109407385910b0e1352057c71d0e2e18ac05480e70b32013437b85910b0e0dfc1ba81d7047203ac28581a9015e02e422d80b50a3217ac4d88485075611b400480130812169c11a87ab14162762285c71d0152039c2c8858704fa1bdc37989a306f60dd418a8c9f0d5e2602075c1d70e2e18ac1c885a701d50e4605480e70b22161c13ec5190a1508e60eb871d0e2e18ac054804d0de2164402480450bfe180402384170472116c05a89b1090a0eac236809b001210242d387ab143d08e602480450bfe011c300804d0de20dec4b7827104ea02742d5815b01d5075e38e80e7009a1bc42c3837b06ea04ec0d4831503ae012402286010e3e25ba0ebc3750e3a0dec09d831501ce161c0d487170152114402686f70de60f7c3af89a313021abc13e82ab1a6a31bc1c8823912da075c1384391872212ec6b7475f86ea0dec09d83150b0e06a437986550ebe1dfc2d38cfa8eff0c1c35589848ebf01d4683471d8e3a02a23abc5a71abd1c7e13881d705551c7622d80548e2f02a423087808bd714641ea450b8a1610921efc45b01510e86356898683f316d413840a98b32166c1bd8375139602a418a842100aa166c026805d0b1a00ac00383db0756113c2d390ca815316cc2cc80a903f209f402a824b0842272401583a084fb1ae468341f98152039c2c383750b32166c4e581a900ba0dfc15681f905c200c41ed827d0b361dfa13ec5990b3602f4210800703ff023c06941f98b32166c4e582370e3e1c74073837504fa0f7c00f81f90f561d5c0ff829283f31bdc37a85ab0bd607e42f643df8b22007c204427d8b0e0dd40d48599009a163413e85990b361084003808f017902a6073858706ea16642cd89cb03521c7c026858d07be02a438b8237052600a405e8421089e023c003471787be02a4073858706ea16642cd89cb03521c7c02686f70de216442c6871700aa0a741498ced005202f4210844f01a210245d983e7054e2b0a38bc5b50056201c1d0c59b0b3201341bd824b074210821efc5990e3e1e02054c75f01510a9e55f862d1591039e2cc83750b36039c4e5837b00ba1b3c02a8315054e1084156802705be001c3f3808f017d0a9e2d9859901ce01342c6827d889e10820e8c43d0841039e13e80e703a109f622d84830cea109428c837b06ea015418a82aa81cf00bc07341d18b660f7c15784c900aa12a422885990b36013402e86f70de216441bd83750b4e19d42da8407090a14640038315055a0b7c08b87e703a2192c1538a4706d209f432881c70e9a1d941e1427d8dee164420380550de2002451d87ab04fa27644ee862f135d0f7e26480550b32166c1bd837505560aa418a81170a321f940ad800701320f5212bc59b000d039e02a85910b0e0dfc1bd83750052009c17084d5084a146485c406981ce01a412b871680d3015402680e701ca171c37a86f30b22345c20383df0cee12241cb87932072435c37a86f30cf20abc811804d00ba16441bf8cbb038a071c105820f0432194466f8bc900460024103806905be04d21efc6f50de616442c686772252129a073c0e700aa03942e3804d0dee1bd437985910b1a0dec3cf83df0f821124676840708522be457d8a190b9609c44fd89ce8f8301543f543df8f3e171c37a86f30b22161c3e0840704ae19dc1cd84cd07be1fb4300860316591fb637b86f307be2dcc3028b2a8f831e7c073805501ca1f043f5c25719f219a449447c1809a16342248ced08521ed637b86f315f2180457e479f80f2039e02a80e50b8e013437b86f50de616441bd8d3f19ea35143348d3904ae435c33c86771a1e101c1388cb1055e122412990ef1436172c50e40e5879a039c02a80e4879b0f841c780e7079a0f843b0879e8f47193c6b5479f809a359c6a486f70dea1634039802b08ca303c6b586550e2a112459b476f8626038a3b0cd49009a359c21380f3105a1cba39ec03107b91c6603c8cfc8e2f01348694709884e1c1c07946fd8d061b6236ec04d06fe0dec1ba8d672116094c68346938fd61e0a328c6510d26329c12a8be48d27094c12c8bec8d171a0c6b74637801a1cf22ecc6f9094d0f362e480490d06039c6b7438f80ba00ac1ed40f39a9210a468f40e781e6012435580f30dee1bcc2c6858701ce146c1e641f58e121602073c6f30dee03cc419805d0b4603cc2e383e101ce07d42fb80550de61bdc4198049009a16341bf85d9046608d401880070026072c226863701a60e3a2ecc5f70de61bdc4198049009a16341bd8fff200201440068277089a18dc1c7c891147e021c59c41f58de61bdc079883300ba168c2e381f507c2039c026858d0bf617643459001089a0e3c59c468b8f6a1eaa2ecc37f0bb2435c11a45d987c20174012846507b50e3e800801f1362003c537842d14d507d607986f70de607d41c783cd8d622df21c7c6f30dea1bdc07981f5170e01240268d630d0e2dcc410867683eb03cc355804881e701342e480f303ea222c2e48601009a1bd4378837b0d561f0452241f580ba1bd43788055070e173430086b90d56168c57a8243148903ce07985c907c207d41c785cd0c06163402686f30dea0f322e6c04d11150e3e37a86f30de2)) (q (ReplayFast.packedGroup 6 0x8b21c7c281008a017437b86f50b2217942f1822b08120c961c2801b000d0a76022806904f709ec38d40af808a01a402a871b209a015438d837f06f60dd414e8cc921ae013466f80450dee017437a85e307c21794105837f194608b41298405015e333a14ec04501661c6c03c87c085030dfc1bd837511e60a04015805500523322140c02b008a1bdc02e86f50502178c1f085e5041623cc02a829d004e314468182ed89760b440b7428191e60114015805500d233ea13ec95d137a040c45842578ea60e5a05bc4010ed902a6575813f12a5011602280a90e3501162cc86f70de20174022864b051602da11cc521090902de03c80b681e701340798d66839b043459b40b78b6a07342d98ced015216340268449047233f42cc86f70de20174022864b0c92164405b8009228202c45d982570502180446d8887006e00d43da827d13bd0a06378859900ba1bdc02286490c9602c4054858d009a1124379859111ba222401b80350f6a278c13ec5db081d095e5d9837b009a09c443488bf006e00d44aa40b784ae166437b86f100ba011432580b70c9108e60268cfd085216cc676422f8dee1bcc34c41cd839a16cc08c41cd815201342c6844d008e0dec2da82770de607343ab85a71ab232dc60082590d5628a20e6c04d06f616d413b80a90b1a113402286f70dea0dfc1ba85c7047207346b3908b181e0a0412c8287144a289c11790cc8473171c026837b04ee1bcc1bf8239145208bc1438650839b02a4026858d089a1aac023411986fe0dec1ba8119085a42a42148119809a345c2158c02815f10a44644045808a02bc0e685a705d902be2da80a9009a16348a3804d015202bc69f8d41008a0dfc2d38d3d046a19540b1827d17f201340548d3f086616cc68740af8b4e0114026837f0b6a08bc17680af0e3216d42d98325197e046468c4325871e1954192438f8b6a16cc65b81191a290c96022837f0b6a02a42c6804d0b661124176823506f60dd413e8429085a058c85442ed808a01341bd82770b362aaa08cc5b50152163402685b3089210a437a86f3023219ec1578781008e011410581c50ea21d3c3d4879705da195431684150d62357a176c27d049e182208cc04506fe16d411785b30416122417680af023232fc67f825310e63ff208cc5b30b6a0bb42448429015216340268449023209f2176c37f008a08d411780230b3601342c8858d06f609dc00489b10bb109f6022837f045e08d402686f7015e289432881638012058a08cc04506fe16d4117820b0caa32dc7fe8793207201e40e18cfb049e02ba086c6f50de62cf43008a26815f16641428248808b02bc1c780450f02195408c84290b4e16cc68a40458f020c94022838f015e1954086827d0dea1bcc1768391164a2cf41e28b2d0d0e169c6ae4391815201342c6839d08910bb619280450f020e3c317810d04fa02a402686f70dea1bcc2c685ed05da2d6c59e8a0115022c7422483ab005602c4033911f11290bb619280a9009a1bcc2c682ed228e2bf2176c781015e0e3c32a8325008a18bc32b810d04fa0ee405484e307221dec3fe85b301520134379858d0892278c176869e87230134379858d07e20fcc1c68449164a299c4f180b1007222221c7c0a90de61bdc1928045015e1e04026858d0b66112459c8a690da203ca192c0a90b1a01342d98449015e1e042d383250caa17fc4df8046864b01242d380a90b1a01342d98449015e16d43c086f70dea26fc3558d1f01e6331c59b89df064a173c1ca4119815e1e040548d450b4e34f432a8119009104362d987810152013437b86f30b1a1124086804707be18b459c410d8b4e0e44228827d015e166c1bf837b06ea10a421690a9005604341c743df8f0202bc054858d009a11241ef80490b6a169c396845104fa017437b86f513be2cdc532802b07b60f8421784310d06330a218c0a90b1a013422486f70dea2cdc024837b041e0c941ca8ccf050a09c4676825314490c96176878f0f2e18243558683064a06fc5468675164e14c426f86c321e61a6a217c0a90b1a013422486f70dea2cdc02486831ab90e463c0845104fa02bc2da80a900ba1bdc3798b9519620e44022862d0ab600ac4fe83db07c211b468786f70de602a42c6804d08922ce421784310dea2e1c176850b091219d41cb8a930f1e06fc3cb86068a171bcc37a86f7170e01143738b6109be1dac3fe86830d3511b605485a907f634f410c8bbe872316cc0578781015201342c6844907220f7e31687028723012405486ab1a9109f605785b5009a02a43c086f70b220dec02a827107220f7c236825304fa02a403c846d80aa33d422a829c87bf32c422a8cac872316d41bd804d00aa09c4054858708d202bc3c086f70de616341c88a2f16ae19543018b25089216a41ef43918b6a0dec026805504e202a42c38469015e1e042c683910c0a1a5c224839d0b5226b41efc1f919f50e462da837b009a015413880a90b0e11a405787810dee163451686550bfe1a5c22485a9209d09f62d985a7080e44c45378655143502be02680ae84731bdc37a86f31672278c2e58b3c83f301343808d5883af00440bd80fc81cf1e5c30440a981ce02a450240eb809217fc02240e793fe02a602680a9015f17346b340a98152039c2c8858704fa02ba05ac20d02dd02be38b80af0caa1c7405a85a7191d) (q (ReplayFast.packedGroup 6 0x4da2cac24d065609222c8c22714b1163627480b28b0f09941d380a501460cb40aa80110311156e1028249069614c617985008a1717e412545018656016227fc5bd0bd1138e1a5824c89bf00a41f94431837606e4011843089b72f9c04b8bda895731d40b28c1c886300342184097836a06e404b446d836a06dc189815888630884031442f837606d41f9442d802e06dc0dc907687e70a1405d421b8436129a1f8c3e100d50f7e10681ed10561d521e6c01901ed0ed6321848e873b0f942e883bf072341543eb438f8b860f6a1c1c59d0b2e123c310437f8e521e721bdc4e706eb15a402e4157869e159c0ab81a8866f0cdc0c4435789d60eea183c4e718910a762dc8a40853314e484090690ece1b140bb830704b50a1e2b5835707450a062fc824d04920cac13b427b8876280a0fcc3390c3a0ba2044c4f905fe04e2043c087010a022443340879232021c42741cd802203d2094c82f024d04662d581dc821b0cd417440f38a82151c24240eb8a7a150c2424045808a420a072c0450dbd033602288148167011425540af808a0ed2055c0450db501a602290ac80bb01142ca4059808a0e0a02ac42708a21082026c0a9133d011e0a08934808b015435c866b0d62199c0238389008a013402e86f50de60dec6b1891f00d219dc86b85a3055e122466185f50bf235a4681827104a6071c3a8874f0ea61d641cc823d084e298420e80ae80ab011c1c48045009a017437b86f506f6359c02a8d5f1ade435c2d185f50bf235ac36e82710eb501563de80cd00aa341c69a80450dee017437a85e307c21794105805901661d3467487651fe602ac22883be819b011437b805d0dea178c1f085e504161bcc86b81290cee19e46638d1f09120abc05bcb8f072d02ae37b86f103da09fc13c87a280b3011402e86f70dea16442f285e3041610241158cc70dba070a024c45b0845011e2c6804d01d6435c02c8049016e03cc09480ab1abe01143b083e10e122f54023837f198e08d414c80cd0fa61d343c481f90ba5033637b86f3021902de05b80ab00921a2c02340b78092073468f80cd18de02ac140804d00ba1bdc37a86f30b220dec59e8b370232039430083e1016e09ec6af840f0caa35ac143827104420b7c103427b8092011402e86f70dea1794508820b1192331a05bc0e501561bcc37a8b3d0dee2cdc3008049039a0164022805d06fe09ec6af80b70bc909ee0248ce907c2347c86b8cc7041e23220e6d0d70156012402c81291abe01143838387009a017437b86f306fe0dec11a829913be278c32a86011ad626ac837827082331bdc37a81cc821b181430189fc819b033408c80ff0156012402c838705021c6c022804d0b220dfc397870920e62f5408681250df23102086c6f70dea1bcc47585ff11dd033686b80cc81cb012402c804500ba1bdc37a85e315f60f346af40cd823209ec2c6804d019a0464055804900b2011402e86f70dea1bcc59b8b3d0c02331c07285e50bc604a410583e11192347a072c04906f6013405581190dee1bd459b810d04e2331c3798b3d0c020164022829d0e0e347c6af80e50caa23246b5820f050e33a214ec1190dea01241bf823513c20a666af8bd50432331a13dc0ab009a1bdc37a858d06f6113413b81cc823307e408c422f920a040445141f980921a2a0fac943131a04fc56541ad91ee25ac0a38968819b033422441638e0a1cea08cc58d009a02ac02380eb88921134066c01500b20e1c1408006815701346b380498b9a02ac2c6804d00b201240948449008e1b4453480cd015616340268059009204a422480470da2011437b805d0dea178c1f085e504161c6c0758d1b19ca0e543c6878f1fe61e9c0f6872d082903ae055858d009a016402481290892011c36a86d3008a1bdc02e86f50bc61c6c37986e709fe141c3568b39167a18bc32b862d14ce2c9405c83c5131e2cb40d6819b09b607d2066c0ab0b1a013402c80490252112402386d114220334661404781d6011a057c6f70de602bc5118a390bfe28da066c059009204a402286f700ba1bd42f183e10bca082c5348d1b072a1e4c81c81c5055e01a2057c24f0dee1bcc7fa822e8157016402480450dee017437a85e30bca10041bf90d7045a199c05582871ad102ae0558667009201640948d1a8157012486b86f50dee017402285e50e361734214820b0de601a433b82af09122eec03c8ca680d301147fd40498b9a23cc02c8049104e0134022847d0e360e1c02e86f70de616343338d03123e0e3421485a30892011c2fb8d690caa1aac59c40498c6a012447986e50cd601641c3804500ba41bc6a740498d6216342c3851b009a1bdc379866b1a9a195402486ab16f90166022806904f60e3c02a837b009a09c405781e5008a01a438d805d0dee1bd42c6837f00b20a742f285e3072208b401984050892058c08c8651140e21a40238a25053218bc23d84730156033202cc0af008a01a402a871b04f2016482680450f7629b202cc0af03ca01541ba8293008a01a4140871b00ba1bdc37a86f10b1a161c1bf84510c9216841ce851b000e07e42f285e300b208b20fcc5870b22133402a837b009a09c467d81f91a96357c4bc850114690e7602a804500d21c6c82680af03ca0a04022805d0dee1bd41bf85e50bc608b402c89b08723011402e86f70dea0dfc2f285e300be) (ReplayFast.packedGroup 6 0x2e6c0f4800d0eaa1c6c5f143bd842e176c183863917de0df40dd837906e606e41de8b9b086201ac5f187bb0eda07cc3bd43bd83ca0c1c3af8216860f0c1c10b800117ae002c5cd877f0396079426d810307791a0e152886c860f085c31c8bef037606dc0dc879520161a0c10585db00d6213c5cd81cb03d60c1c0f2878110ea1d7c5eb839709120a9407c46838eca1e5410b863917de00041be837906e61a0c5eb871b17c600345cd877f024a2f6c04b81ca8e37402c812839701b60712341c37d06f20dcc00b87ab17c5176e0dd81b9041600d40358b9a842f06e40db821711410c1e0da81b7060204fc0ac8bde842f072c0f581b9118e06d4456879f118608043d181e50002164c2c48373012e136c604868309aa0c1c1c782170bb60d2446c46838372234c1ee84bb17e5085e0dd81b9039607ac463879f118607cc035863911a2085c06a80dd0f4e007210bc1bb037221040e581eb118e06d4456879f118607cc459829f00d62e6c1be81b706f20dcc5eb801701f22f8c1528217119604fc5eb8017172606d40db837917be1f140ac8313063e0c8c152826f141d07ae0e580010b2616240dd81b503720b3408d8bdb03d6082c03582071736170c60484d517e612ec38d803511a507ae00081b9036a0b3408d8bdb03d6072c31c8bef0f6a088400b81cf17362f5c0928041118a1c3c06e86828f6b00040dc81b5059a046c5ed81cb0c722fbc1be837906e62f8c3da8b9b00162f5c3dd88ad0f46041c469869d11a203740e2874d0eca0ef23ddc0d901ae02da3dac63917de0dcc1be837917c600040dc81b5059a046c5ed81cb006600743d587650e1e010408283bd800206ec0da80bd07e611445f583bd00f22fcc22d8bf68f5706dc0dc874d0f1a1eaa0f5c1b50372258408088b2839718e45f7800106fa06ec0da837906e606e45f381cb00d62e6c0f58bd7002e2f8c106896111661e7c3da81e9059a040408d8bda8f6b06dc0dc875d0eaa1d4c81287ab872e071424482af01f11e7e000821b837606d410d41eb837606e40e5806b173618e41be837301aa00740f5878105c21e7c3d181cb037606e4035863901aa007400081b5023a1a7446880dd0f4f0b0c462469d8b26163c34e47a3837206d445681b702b623540a08bde8f3f072c0dd81b900d62e6c5f3863901aa00740f580010b2606d42c780d901ae04945ed811d09521e7c01a89d302de129c2648bf28f3f06ec161886c8f0306ec0dc89bb118e00d443741eb859a41d20e5cbe7000206d40dc878117ae072c166811b17b60b4460441cb841600040dd81b5039607ac10dc279017507ae31c8bef06fa0de41b9821b173600345f181eb0eba1d543a99025072e03740e2421b8082431c0f441cb841618e45f780010b260df40da83790b1e0dcc0dc80d901ae02dc5f1800d0396073c5cd8a8b024a086c5ed811d095213240b78bf28f030df400b800b04591dfe019863917de0df40dd81b70372213c450803512261db413c877b059a07cc1168be7002e073c0f48bd712461d7406d82568ef706e40db88a1036a23f4000811b124a04045ed476d836a06ec3b3c001017518e6000837d037606d40db81b90036003c00a801917ae2e6c31c884f1142049401a8bdb1226046c11681f306d118e6007801517360dcc1be837900362f8c3b3820b041a18e45f34767801e00545cd801917ae1d9c0928001002a2f6c007838d012e1d6a3b3c00f002a006c00085930b120df40dd81b5036e06e445988ad045a025c5ed813d17be02f405d83f302b607cc5f588c700f2041c5fb88d30ec3107428c841710d6133a31cc01506e60df41bc801b17c600640f28003000216240dc876104322ffc2de85a90bce08143b38c090b4618e460283ad11b21b44606476797ae1d7e000875e8ec32f5c0dc88b30ebf049426d475b80020df40da81b706f20dcc0dc875b0036005400c8be3045a2f5c5cd8be7041a244c4b088b3027a049406b8bdf17b626e40ac82a502351d6e000859306fa06d40db83790b1e0dcc0dc90a9199a2ed40098011195208b4612820d12262584459813d024a036463e8c5313a6056c34e811c8eaf0be417882068e5f0f9c176472d86160162394c19f01c6056438fc54108ad1c76200802507b51c6e42e810110851c662d289b28e2f0ddc17881e103b616c413a4473854611ec23944d78c820eb2269c4d70b0a134a384c2f303e608ca34dc2ef0d351c1e01081208e0710f43fa47018b3a1bde104820705520ab41a682f9057e016237ac4ef09ce0f72134c26900b1099e13380588de71d4c3eb46f18b8600c41c790af0dcf13a420746e5805217043e846df8bea118421046dd841600fa36dc221001a008c2d585bd11be078431b820706a60bc402246d58a7e0ba20fcc54903f11b4e12f8261089d1ae62b283a289c717e41a984e283f307e4174832f04951ac633286488b1b15842c646ab84f2092234cc5f704911a5e2fc850b04920d3402c468b8a96115a341c78d072d195e2a384568ca3139c26a438f80620e3a310c00d04421882323c0290b820a3c10446358a860172310c1df06620782303c031215d181631b82210b2e081a2b7c56f075917ae38987928bcb0f9c1ca45db8ade191a2ecc023044a080a2e7c5c313b51736092804087230e442e945cb8ac615a4212455b850a00a42fb85c10ab6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x216c0dc8841036e213c0e580110c7200041b980c902c61a7406e887b0a661384094817102e606642af86b9110905ce0dd81b510b606dc09e884e82e31d0c3a290690ee605e41b2812682530d7c1b0812902f1058e0dd81b510b606dc427815b10fe050460a40dd836e06ec05b884f0c72072c008800101921a7443d853306fa0de41b98013183200245cf80dd041a41fc1058219186616f410281b510b604f40b98735176e0a3c28488850abe0d240cd40dd837606d442d81b910820404437837d03d6218a064c1bb036a216c0dc8841023a21f40818c10816f072c0048011002618e4000837d06f20dcc0648b9f184a306406e803503d206bc2be852d0a6602dc089831f053606fc09e80cb02c605c20dfcb9f006a0df40da8961037e262a0d7c0010396004c0088009019203740f481b5036e096c0d7815b1316051460a425b8002072c00980110012032406e81e9036a06dc0d7815b027a30520f4cb9f006a0df40da81b7037223f4489822d042e07cc08d8925020230420d7c1cb002200240648b9f01ba00d41be80130c7200040da81af12c206fe11685930b120df40dd81b506f20dcc0dc821703e6046c4bb8c11020a262405e83f3184601d403c8c150ec230b20d7cc2506f20df41b98c19037606d40db858f027a30540b980bd0176056439d87690f5a06bc464824f06460a6c0528417089230b42fe807904b506be1be81bb036e0de41b9842708ea029411f8c2304e201e42fe843481bb06d40db81b9114222b409e80dc832b06ec2c7816f8886161a06ec1b9036e22841bc81cb00220df40098373019230640048b9f0c7200040da8c1502b6037428c8c2d032a14cc0b74195984a0df41bc8373072e1e34387804100f20834610842f20fd05be06481b9036e22840b9873b0e0a1ce43cd8735176e037423e81b5115a12342bb857f03360d8c06540df882e029206ec0c903960044617866b187d03260e58009002218e400085930b1206ec0da81b70372032445088ad027a03740b781950eb631f40f483f3017a314c67580791a1a146422d8d111a12133c25988d281bb06e40da80c9115a06dc4508639039604f4008801301ba31c40ad815901be23442458cb30a320c4c65780791949037e0da81b702b6164c2c784a70a3232bc03c846d194903760dc81b5019222b40db88a10c72072c09e80090022164c2c780dd174e056c0ac80df11a2129c28c8bbd00f211b45d840df89162f0428c8313177a01e45d840dd837206d406488ad036e22840e5813d05a6056c0ac80df0a66037446282a5118e0d140d78323053605dc39a873b176e1c140cd8579019506be0dc81b5019222b446281cb054a231c1a281b7114204f41b988bd0136233c23a81af0abe1ae446c40df872e1e343c9870f0e42010406f829f063e06fc45e809b119e14dc23a817702c6032a169c1b9036a032445681b71142072c09e8013000600040dd837905a60c041cb878d0f261c3c390804101be082c10c820d037e323463a88bd0b4e16f41f985a30bce18341384301800206ec0da81b9019222b40db88a1027a02ec05e837906e614cc06e88c5054a231c1a2830102ee0c8c45e823f06290c060dc81b5115a0dcc39a873b176e1c140cd86e30abe235c46c86430add0b4e0dc81b5115a06dc45088cb067e0c6416984890a66122c0bb8c890e6a120c5db82ad0336157c14388d885a70e5c3c98721095a037a167c2d11981086e2c985890b8613520f4c1b9036e22840da811d02361a7446880dd054a23120cac1b9036a22b40db88a102b2232c09f8c7c82df06e40da88ad036e22840ad88d5028231f2064c1cb001200440098639000206d40dc80c9176a049401a8c53023a046c166809709522ed40928c530b260df40db858f199a08b40b789131a12036426484a713a5032600081cb002600240f481bb036a06dc0dc8195006a0b4c06c80d7072e1e343c98ff32072071c12780a501922e8c08d82cd04360b3c0f88bac8193072c0dd81b70002004c00481e905a6035c06c83970f2640e40e3824f014a065401a80c9175a0b3e0dd81b5036e02f41f98bb100ea01e45d38bbd082e056a064c2d30002072c009800903d2035c06c83970f2640e40e383230f1a3fcc0ca829f006a0bac10d8b910356032402d836d059e07c2169c0010396004c0088009032a00d431c837d06e60b4c183830105c10c1e1698593036a06dc2c781b9023a12a418382a51246036c49d8397094e1e34264876507822ee2183c1b5036e23f40ac892b02922e9a180c1b7036a23f42c9858903762e8c081893d017a0fcc5d8807500f22e9c5de876102b50b4e0db81b511fa06e408d892502022e8a0cac1e906fa06d40db81b90f7623f4489822d046a07942de821703e6046c492810105c60d1416987770e8e076462780750329085e0da81bb017507a61be81bb036a06dc0dc8ba9024a00d4623811b03d207ac48941e9837206d45d48125188e046c01a837d0376035c0f489b903d708b40f980ba83d306e40da811b06fa06dc04b82a5045a05644e28961027e31c20e5c1bb036a07a442d81b711fa072c0f58977042e176c4b081f30ecd07a60da81b703d20c040ac814917bd07a61838217037606dc0f4884f10ea07ac06b868310dd07a618382170c722fbc1be837906e61e7c2ed83bd17ce072c3bd877f059a) (ReplayFast.packedGroup 6 0xc142af81b3103620743b581fb08e20a5c569864314a5064624381bb10ee06d44bf81ab067e18fc5298ad3052e15742388294831f06e40a188cd053e2ba432081b7125e06ec43b81b512fe06ac1bc858f031e0ba4054405b832211ec151829506da05b402d86e283230a8c0c8418f854613941778327031e06460c9819106da016c89a8758831f0c9c29c847b0546139417782950b02063c54786e302ca0a8214fc641028606e446681b7037621dc0da897f0e721b0c14f82eb05ce271c544873b0eda2b9c182847b0abe06e446681b7125e06d44bf81ab0ce219bc56d80a90a66138434946418e722e6214fc1430dae1b0c14f81b9119a06dc49781bb10ee06d44bf873903560db4851913521021a044e380350c52190456d468182861b5c361829f037621dc39c873b0d0211ec57346d7836a25fc0db834908e51b0e0db8143125e06d44bf831f064e2a2433780a88d0306e446681b7125e06d44bf81ab06da428c89a90810c822b6c29984e101b20a540c881268c8319b405485390d850a7e0dd8877053e0a8c4e3873b15cd18060da82e70ce225d2115c1b5102219b411545ff836a06dc1a084738eda0c12202c1b5036e04fc3b683050376217c23d83190b260df40d5866f07761d144cf85c71ada1b0c406880f0fd21dac36b8472867f1904243422b8d86267a0a1c1430b1e0de40db822b05d2254a115c1b5036e241c19f8743063608ac4a882ef09ca101220cc62b0759101637581b7037621440da89070e7216240d583731aca0e8c182855f080a171c332894f054619543be4405836e1bac0dd8851035610144a782a3083110160da81b7120e157c243862b0366247440b422b8e86164c1be83bb0e7235940db81bb10a206d43bb894f0bfe18040fa891b04562f4c01b8035127e178448a422b8376163c0dc801f04561784202905b00c508ae0dd8379037201ac032822b0d011dde0db81bb10a206e439d85dd122a01ac01a8bd28edb16241b983a28e7316241b983a30e711da63c287b109791d860dd81b510b20a8c4c0475f836a06dc4c181411265011e0da81b7008d1d6e0da81b70372227c0a088aa8eb31b8c0b281268e8f254409f899c8e8b04fc29c899e8e8706d40db81b9115e04fc452473b8bbe199239cc1b5036e0c142c7837905d21cd439087b28e6b06d40db86bb0d5e0132390c1b5036e1ab4023c04713090cde2a083368dff0c2c15546b38612092a34ec28504091a0e2fb864c8ceb045c2b681a88c7717e421044a38942128c02e463988760f522edc5f7051609322bfd0d10b1a26422bec3ef04321f4c2e885798f121d322bbc63b091d153e1fd854e8ae715cc1d1456f8a3210922acc28900b114de2cc85318cee0bf433f450985560bc415644ff887a107a26dc585215e15641ec44ad8696078c2988aa086f703ac212837b090910d62fa842287e700247ff43bd867215142a486c9076e1f3c82b436184f6158c1ea435f84b2070a1a2c2c315410c1e0da81b9155e265c08088e6860306d40dc8ab31332040447440dd81ba19a43358d6c83d719a46044195804e02f20bcc1bb036a414a06ec19501ba05e42c481bb036a0dcc0f5806f054e137c60683a306023014145846101810c065f38bf31812164c2c4837d06e61b44180802717b60b8426a82d1220d0c060dd81b5037202ec05e827908a2269c3f087e320aa412c51581f117b608f6166811a83d7065406e8179037606d40dc81eb054e137c1808519190231d411e802706d2046c05e8279111e047211ecc75190232642c9858906fa06ec0db837305c2135462182d104790c062368c88854f06ec0da825b8056116c05e423d897621c403e892683d332740dfc667193106560bc80dd032a06ec0db8689019e17e41c481b5019206fc13c82850516093c11f825b084e105c04d80bd1ffe00ac13581e919a208f45dc41e98b26102412781e9054e0b4e673866719c50a9e1f3858906e60eb40cc8cb9197a33141ca878f0f2e182430586b3054d096e0dd81b7019e01ec2c980a110d6002420480b704b609ae5da8ca907be333212dc1e907ce334411ec3df195507a65e98667179d066610688c881bb05e40dd81b5036e066403a807103d6033c06481bf03d209e4127826b002602842138417017a007c015823d01ba322211ec0750a32327463e8c9103960e543c787590f2e08f4359860a83d70df41bc837312b614645ef41e98b2606ec0db8379019e06fc13884430be202844358009081202dc0f48c7d0a3234420f4c1cb0a3234941f38bc0839732041f38ba6837f06ec0da81b7013e02940008417017905e60bc819a835f0f9c05b419b8336351c3338d42833701e40cccd050cce34020bcc5890b1e05de236852082e706d40dc86fe82e305c46798075190905c603b807918f1058e0b8846d02c505c603c807117ed058e5f5807319e504a6161867e820733bc1f38bb081bb14646aa86671aa103260dd81b5036e02ec0608001082e028205bc1bb036a06dc0dc80010c72072c0098011001202dc427884110b6032406c80d710f621b433886730cea220444182ef09ca0c9c29c80dd0d3a056c43f814102ee31f45d38c710e721eec84b82190d3d03760dd81b510b606e442081b7109e0df41bc8373023a21f40818c471746314c3dd820b043208344e684ff189503260dd81b5016e)) (q (ReplayFast.packedGroup 6 0x272a0dfc5f907a906ce1aa867482e700bc0b941ad8b86181a0bac5bb0e3905b61ae857282d7170c39e415d88621b6a0a6c3510d7105262fc824c828f16dc4f341438a9a0cea095c5f304c207740f1800d04921c2415440d987de0e5a063c3390153151417440858b6a0b240ee405b86121562026c5250b06148a023c4bb078100d60da81b702ba11cc01a815d009a011c0a381b5037206dc0a6889b05de13940dd88490dda02a42fe81ab0d76154c1a0805b121a14ac18d86c5101e20443b581fb08ea11ec14d88ff121218640d6405b808e0d0402685530d7600d40ae8147036a06e40db814d11360bbc0dd88490dda02a42fe85930356016c294852711fe240c30a861d121206b41518317037e07ec2e385c9103a23f40d986d9073618b4343840712020f14482405b815205740268047028e053402d83410aa61aec01a81b5037206dc44d84e50dda06ac3b188130df9016e0db81bb036a212423a847b11fe18544844047809a05740a2815d009a06d40db814b11f500d601a804d02ba016c0a081b5028e260c29680a90bfa06dc3b680c7060a011c2a98721064e1b1c4028813010a0d8c3b081b30bbe18ac247408580b605740268147028206d44c180c7008e0c9c29680a90bfa1b1c40687e9006a06ec42c859306fa0eec2e385df010a19744c04035809a057402d8141036a051c4c181b9115606ec42c852d015217f44af82eb006a031c02383270d8e202c3b990870c5225f4338897301ae0ac2042c47b08f226042ee897a80b701340ae812b036a06dc3af814d121501360db804d125e05740da8149120d01360ae805b009a02142ff80d8810b06ec0da815d00b604fc42f80a9036e1bbc375863d133e185430b898d014a02145c9404d837606d40ae805b027e217c2c48373052e0a8c4b8863d09ae06ec0da815d00b604fc42f82a30c7a02a40db829b035a18644c680850c2e0134309860d052e25c440f8143181a0e9c19e85a281b306d40ae805b027e0c643a181ab036e03642bd84e109ca264c21a876d0c020c140fd822b0cda1cd206cc1b502ba016c09f8743036e036417782e7086a25d43b683050cde1cd429984050c7903660d5805b0632428c06c81fb10221cc43f48705037606d40ae813f10be02a42fe8589036e0dcc0b680cb0aea020c04281ad03ea187430c804d0c7a1b141508419028503660dd81b502ba016c09f885f063202a42fe81b708ea11ec0fa863d0c2a186402681ad01060a6202dc15d015206ec0da81ab036e06e4411897f119a21dc0b580d902ea10d437684e50b5a1db4182834900b62b9c18f85c7091e17bc1918ad30aee168a191c1ab02ba06d44bf81bb10ee06e44668175086a1bb427280d902d606dc054876d060a0d2402d8ae70abe17f4238816d0536284c30b804d0a721dac4fa416d8e620a54382816d01950c7e37685fd0f861a7c57587ff0c2e07ec14d8a1282eb057436b80d902d606ec43b81b9119a06d44bf80a90bfa06ac0db876d060a1ba40ba8ae70546016c0fd857b09c2204456d86c70cda2baa0bac1b5036e05743b68581060903660b581bb10ee06e446681b512fe057405485fd035606dc1b582ef05ce10d4544876d060a157c3378671009a2b6c29c84e101b21b1c0ba880f010602143b58a1303ea11ec30c8ae682d70574054836506ce0c8c0b5831f02ce0c9c5098a8915d6185c5738507037621dc23d81b9119a43dc27084e515b619c421a4507942602a43078a89037621dc0dc88cd10460df40198035006e271c56081c9214a08d20dfc2a308f61cda063c1b5036e0574054863f025605043b683050aa61ba40dd88590a5a1d6c0d581b90cda19bc07c897d12e6138406c82e7018d04ae0ae863f0eb602a42fe81bb036a06ac0db81b9109a23ec3b68555060a1ba42ae866d0cde03e449689210a4e138417380db018f30fc2838505185a12342f881bf0f721ebc5eb87330f06031c095455d836a06dc47d83490aaa06ec426875b0b260df40dc80470e4214ac35f8805101a204c3f481b30c560eec2e386e11262177c2ee855d122118fe054815d0bfa164c1be81bb036a06dc0dc8147029a212444d876d060a1aec2a983410c7e243418d86c1100a203440987e9036618ac1dd85c70dc224242ef85dd0aba23d231fc1b5037206dc44d866d0cde03e448188f901b630fa31ec1b5036e253c09f899a8a6706d40db815d0b120dcc1d183050b260df41dd8743015206ec0dc865f0bbe1774035863d0a6600d401d887e8c7b06d40db8915027e25922c0c59306fa0eec0dd887703722334054865f0bbe17744e3855d80d600d4299cbd3179e1b445e5419d8bde067221ac15d086a2ba2026c15d036a06dc0264435836a06dc3a343a18b721fca0aec1b5036e05740f4436d8cce32721a3c5ef0e310cfe2308434867b0dcc31e848f0b7a0a4a150c2a30cb10a7e2f881bf88860f520c9c58f07120e14224419198fa164c0e5818f881202da054c1b5036e05740548c9d015206d40db815d037d053e4a686691931050e0a186b50d5e26820a1c3a112fd02a60a1814f0151050e05481b5036e050c0a288fa8287052c054c1b5036e050c4bf818f15ce02a41a48347060a0cfc52940a9836e050c49781b512fe063c5738487067a02a419385390c5606e4466829f15d213941778641037621dc39c81ab0322) (ReplayFast.packedGroup 6 0x187430d861106f209bc13a838d03fa0d1400085930b1e07242398431094e04a2218c8970bae19e21a2c001068907f6000837904de09d41c683450002164c1be858f046607240fe8473112e0eec5d241798b1e0e34402844b06f209bc2188178900f0e247ff4179837606d41b98179003e02ec2308292900b03743ffc0350b2616240da837906e6033418a47fd80f2313a3d9c9c30f650ad615a82a88fef15a426844ad8a8e12b23fac2c30b6a19f21a7c34f0f0504d627681348acb159421247ed884a1214273856909a90d5e1dd83570fd713c424147e98daa1f1c17447e785f60aa2276c4ed09e6120a2a2c4e70a8a01723f2c027023d1f8e010811a83bf16c40ef461f8b2e167430f47e186960b823b5c2c30ed51f562e1820681e30a9424280f102bd1f4619984568f9f0ccc32b47c7892e12123e2c111000d1ef617a87bc830b149c02e836103091bde2cf80050ded1f0e13f81ec8f830aa415582f300d1062e4eb8215218e19d207ac0f501f6151c0c5443784d210da3dec4ed22391eee16d82df03511ed616b85d8850717e418682828f6700b408d47b185b6080a3afc4190ebd1ebe29e84170a411eb62fc82488f5714f429047a585861e923c3c78700991e9e16b802d0f3e0aa23d2c5b503b91e8e156906d05551e86228827a8f3f0b6417d811a8f37134c26884e907b51e1e28f853d0c751e160ac878386aa0ab23bfc2bb055518e605d8639017d09de13b85f3049915362a6818a8efb00b416f82028ef70c4c1234777861a0e8a3b9c00105860aa43b5c31f05551c6e386820d0e3601023b1c483000216cc2c647618272046a1b5c59d06d60f523afc4e706e91d6e29d84e70ac201722c6c58d21391d6617882f70cf116361db858d09091d3e2b1805c8c6b42741d984e70c691d1e21e83b28e8b16ec520437b841a20041bd81ec8e870b140eb473d8daa19fa05ac3e70169099e009826680cf170c03342078046081a070c5f501c10c662f883188e77003c3e344358b7610d21b2c5bb06c90a6614c842f805210ba04bc02d012d1ce61c490148e6f0e24003405f8062170c02f473580a208d2399ca2101b11cc6227841e8e5b083c36d40678062019a1a0c45b00560d02033c1750802089c00580668e430e24897418d88b6063230bc61702151c7603c8ebe8e331c6477a85f91e311c662f985f11ddd099e0f081e3043e099a38bc5bd1fd1095e1f2825702151c2603b8f7c8dfb17c42fa848682171d443ae810a8dcf412c085460d8dae01dc7eb456ba04a1832033c2050162019a0e9c56b0701017e23281d300be1b9c1ed46e18cfe19e420c86e08de70ffc1ec46ef824a0422376c42b1c491bae28883d48dc710ac6f846e189e2129a36dc74b03851b664f8867c8d0f1a1c33586691f311b5e76f86690d391b1e35786691d41148e29181c28217083c08546c585a201821a0c3db068242ba34ac6950fa91b0e0398df6840f10c410346c18cd23c721a0c2a708b60d0443546bf8cd619a473f46bb8f4a1dc2310c66b1e69031e33e80c70cf10c4602c85590622091a1facfcd0cce3f2a103c62107ea088410381e106a61d5c02c42fd8cfe19dc17e835688b317d422c46b9849e091a35ac6671ec51abe74e86671d3d1aae03a8ea68d3f3f8c3338fe08d3b3b3c34dc6671da11a4e79386671e511a1e7c486671f151a0673c86671ced19d61f785cc8af315e4412466f81ba108a336c46300b9181e37986068cbf3aec32ec06f1c5d19660388e408c870344050405f88ca0a3c37280bf00be0f6a320c21503d918fe1a781a88ab70f942ad463d8b6a16cc77f46398ae206a2070c5db05161184070462988661cfa30bd0550ea6185a302c3e70c09185e1df80550e7d184e107855d0ea9042e0e1837b0215183e068809e8c1b0abc0e24607841e2092302ca4b0bc9180e1f28d9c8c03055c0614235840a082417982348a47148c30445ff87ce122c2b945ef87ce0efa237c3ed08de15da2f5cfbb0cce3ee2073c0e70f1d173e13f83e70e1517267d286671f4516067ed86671fb115f632a82530af915fe10c812507de03642f580408af701d4761457787da08642e645758cd23c421acc359035115ce1cb91170ab515761f2902520161e1c0e1873f0c0617422adc4b30781155624584b30aa70f9488d453985ae08220c4c09f0146152c0c44447888e0172299c56313d914b62cc852b861a0ab41a9824c8a53108c21085610a7a147a293c1b70376027a292c4210ac6147a291c7970e9d06160c280a68a0f055425644d787ce0f02261c34b098511ee2cb847a89870d342e744ad865a062223dc4bf0dea120a1bac375084511e622a878a88e706e40db80f482d712fc1fe816a84db09b402c445988b2108c2bf842088830b7c1544435805e0ff426183dc883314ec2a183d4882b10a420a440787ca0f02202c01101f50f5e3ca83c0877b1304241437b849e1aaa1b5c37b08450d9e29d805c86cb009420083dc86c70c4c1554361888201721a0c58d08450cf683984f709da0f5a19dc0f520f203f2193c34b0e590c8e00087a081cb008c072412b8b6204aa18fc5b509590c6e1798716863310ec1b043178b660ef2182c00920610bae014869c85cf17c431c41298b6a04a2151c5b30032129484e42a189ca1a6a14cc55b0c8d08ae011860483f70c4c0b041f58716))) (q (q (ReplayFast.packedGroup 6 0x8fc3b3416382f2058c039806f1909058e0bc807b02c506fe236813f1a0a19ac67b417981ba06fc0bc40c983be33ac23680c917de08460378c7c8193077c675846d0b1206ec0da81b70b1e029405080010192148401a823f017503260dd81b7101e02941278689036a06fc26f80c904f209aa0efc071036a06dc0ef80dd00ea056c5ef41df846e20120d5cba9054e06bc655417785861f320b2c03902ee31640b28bdb00de310c09f830682cb00e40bb8c59037606dc03d80cf18a605a40b282a718a905a60dd81b702d1059e0048167101d000e0018526832b06ec0da80bd0002149a0bbc17700721ff20c9c3870bee41c20bbc4110b12163c0bb80390da601dc62140d78036035c0cd41738b4a20620b4c0a102cf01b4293416580722f6c6298009035e2e8a0a0c1bb036e1a24402413f8a321b4a06bc26103bd02de1c387448107127424140658072310c25d8c988077037401a40398072020c1f0880d08da00ec64c8bcf00ca002404bc06f181100ee01c808307c22034236866717a601940048c0d0cce01bc64e40398106025c406846d0b1206ec0da81b70b1e06e406b8c75016e00e401d8165107620f40b9813f02823344255884507ce2f9c66680cf0a4102de06b8097016e1b8409fc083012e05cc1e68166816f020c04b837d006604fc1168169101a11b406b8c7509562f9c0c98037016d064e0418169012e20342368c750b1206ec0da81b70b1e06e44548141116e147c2908173019e059e66883e7199904fe04b880d08da035c63a81bb036e1a240378be681af035c09f880d08da05cc1698c80827f035c406846d059d035e0198083036a06e409f817302ca059c0b480d7006e06520b4c1bb036e06e442580371139059e0da802f02e60e1c04b880d08da16241be81bb0b1e08b411985bb0b56147c01a85a3048a02ea06bc13f02e605940da81b9005e046c0198097101a11b42c4837d0376163c0b3813d10aa08b411981bd085a16ec2d5851f006a217c152885703ee035c61685031021059e0dd81b5037204f441e4165810620342368589037606d40db858f037200e401d883b107a050428f8844827f020c406846d0b1206ec0da81b70b1e06e40c983690072084c01d8215042220ec41e8141027e211441f851f0eee211c2af834902ce32ac344842d02c9059e374808303560f9c1f583e902ce202c6128c3f07421b4461e416782d2059c14a4369812e0df40198369045a20340dd81b70d120b4c2184369816e020c0da81b7037200dc44e8195827a22a20c9c0330106025c1be81b7037206f4106822d01ba02dc01b889d028a22da05bc0dd037606dc425814510c9026e86481ee810702dc01783870136020c00340b78756026e04d8033016e064c1c59003031f01ec2c98015031d064e2c98589036a06e440940b780f606d40dc8387005e047400380b7078a065204dc09b06d2064c004861117710da61b483ab81360eaa28ecd330cce34ba1d5cbf3101a11b40378c8086d31f24041c1b5037200bc08e8173070e20340dd858f032a0da41e283d1016e0a9c28e823f048a020c2d183ab089518460b98610832720340dd81b70142149c1328193000e40c40178bb8901710b41e68ca8847b127c241409b847a026c40a809705a6335c1c5803307722034013880b000e03740378485037e1a3c05b42d3836a06e41694811996610b461743a1901a0f3461c8c330bee0e8204dc097036a06e404d8bad05a7009c408409b812e06d40dc8021023a12a404d82d290230474254809a847b06d40dc823d0952204211ec80d08da025c63a809b836a06e4013823d013520561dc85930b1206d40dc847d10271334408c0270239203e0dd81b700120282405c80d0b1206ec0da819506d20a2c2344165985205945f941fd901607f466d480d81ba05e601a81b506e606dc1bc81789017083410a8cb48f0330243338c0c8dc3335c3348ce28137009c0dd81b506d2026c05e41af8b260ee420481ae80cb06ec0dc8064810706ec0db8087127221e40418a188da706d40db815a879b06dc0dc849d07990f8e21d83e287530ea42424663841a07b230ec3f90cc514762c481b5036e163c01a81590a39186e06e815a8c232f3c3348bc088e712cc25d8d5083972ef40928c2c813709e4429406580420192036c06d03960e2404d80dd006a08fc0dd81b50ece3ffa10dc097084a086c40c4195837606d40ca409b8396037404d41cb80da0e340ccc58f114e112204dc06d071a163c369824f084e0e240e5809b04ca0664003430798ba19ac63642cf993a19ac6444199895e11441c6859306fa06ec0da8373054e137c0138461081208b4183834505c206641f38cab18aa34bc10682d10db506660cc8781059e311a1a2c60519a10c1e243821797722eb45e58ba30b2616241be837305c213541d68bcf05a212ec4a083070c5e2aca0e5c06d036a06dc01a815b047e0e342c786d3049e109c0dd8217054e137c01381cb173601bc5d341cb86fa164c2c4837305c213541548425055e0d140e387510ea60e540e583e7086301bc5f94345998219a465941fd84320854650406d871a06d40db83790b1e0dcc402844b00da105c01a817982b60c52036c17906f2201413a861d0c3618442c7838d089609bc39b81d5085a0e341bc83730dc207d418a806c82f305e41bc880504ea) (ReplayFast.packedGroup 6 0x17921a4c74b03890d1621486e2864f12a44db839680ab41543a983bf00aa0e52036c4c900d90c7e287883485670f94159862886230fbc10c855d07ad01b6212802f00d90c1e241850d012d05e6212817909090c06155850900890b4e1798058859f0d2c15442a786b60e8a14ac495090909f6274805c8007000c83a426d8812118c26d426b8c2a121a0f5c1eb1bea3a8c12a8ea884d3166433b426785fe13e4839404b809613da122c54300b908fe1048757055a08be194834d00b106562de802d05be169c06481950b4508b632a8522844b16843f7421b843215e43ed4171893605c210bc4f500b9084e6cb86031b29084622283b683fb131402e41eb83d609641288ebc83d738041298df88323006424e8190835b158c26d411d835a158c02e4037823a0484279803683d3009c0cf811c83bf16ec3678749099210d42b181b90a1e01720e5c07900e2387a0dfc5670ada10920ddc22500b106e62418533084906de24d8190819b005c06641b58dae19ac34e41af9df219a477841ab87ce15ca0c8c1910905066e15682a909860ca402c400380061daa0ccc0030ee5065600186f68323000c2c6418f800618d20c2c0030a8905e6001875e82ef000c1ba417180061d8a0b4c00306d5059e001875a82cb000c21b41638006099a0a7c003088d039600180e48297000c1884147800619b20a2c00306c105060018458827f000c13641038006128a02dc00300b50376001832681af000c13440cf80061562066c003063d032600187008167000c34b40af80061402022c003008902ae00180b2812f000c0574095800602aa02ec00300b90166001805880db000c2cb90af0ac6120c23d83668077025406940398346275201bc2f5027100d6001800f07f613241ec83dd0b2e00dc84e874901d612443a74003806a000a01bc597078e0eca001c03b0a3a07a42c4858f000614842c9803900761354212816508e600dc001803b0b12163c2908593007213541b9842502ca11cc0b8837d037606d40db81b909be0b840a2822f124d00de1b985890b1e000c29081710b2600e401d84d502ca0df40dd81b5037223944ca8101155a137c1704003800606ec0db80cf006e025c64c403786da000c0db81bb019e164c01c85890076135406e806f006e10945fd4065801e201a01dc03b00060e1403285b70192168c03681768193000c032801b06fa06e40dd873b0b8616ec1198385036e163c15380d703361a242268007079e051a036c37906e6090c18a40658372000c0dd873b0072164c2c4837d06e60194268806d05c208b4066810301920592036c42f00d903362c480390b2613440dc800303761cec1be837305c208b40668103820616a42dd83f90ff217a4000861d0ce20aa2081c1fd178a2ea41078bac819b05940da81b904f903260648107020a332a064c165036a06e445a810112c50196032806d854e05c2032c065000616242c785f90a4241f2032c003070a164c2c4837d06f2163c03283bb0b6620a424d85a3090a19dc1e8852104f61b52032c5bb0fe500de00181bb036e033c0f54003800600d60da81b70c35000e001803502ca00e42c9858906fa06ec0da858f06e603740648037089e2f7c2f88071054e108c63c8c8108c2137c64a8c9d075a135464c82e100ca1b4418040378192000c01a803700da01ec0b38527054e0642064c03700de000c0668167006a01b429381410356110c0648075084e059401c837d037606d41b981b9054e06540c7845108c2040c24384df045a0b8410b813f024a0d14168820d116104fe01b8bcf035e34ba066c06f0f0103260378003006a00dc03685930b1203243c08011030903260018035006e01b45eb81670a4e0a9c5cf81af1851000e00180dd0199000e2c78035089606ec0db81710d12112401b806d00061624290814b090a12242d68819043604fc064807718e10326064858f006a11242f98037084e0e643c6879300ee3fcc81c8ba706f631d209fc035006e01b42c7844b0a4e06ec0db8689027e032403d8165185a2ef465781af0afe34842dd8d3a829716242c78521019204fc01b81650b2606e4253814b1a8e30b46428d370396141424588e282970df41bc837300ee053a09fc035006e163c225801102d103262c780350896059c01bc03709fa06d40db80c9027e00dc01a81b5036e0de42c7806f029605145f7876d121e110c1748d1d0d5a243209fc03709fa34340b180cd806a164c2c481b50b1e033422540c982b631f201bc0dd02ca04fc5f78035006e03242938009176a004461281250b2616240da81b70372033445788a5027a31f201bc0dd054e04fc5f780371a2200e43ff87ed095d04fe01b8d110b1e00d403d844b027e084203ec49f058a19fa01bc58f006a00dc03d844b089e17c423e80390b2616241538d09099e19bc0b284b3037606dc20b894b00fa223201bc5930b1206d45f78179006e033463e40c98332066a01bc037019105e62c7803708fa162428d403797de03741c4847d02ca00e42c98589037606e41538d09099e12cc44688e507e62ed42048037160d058e03b8c7c819301dc68640a587161f7a01ac589037606d40db858f0192058c0df813b02f2066c2908035014a01dc5fb41bf83be084c0df81e88427058c06481b5036e03740ad80dd006a06ec0da81b702e22f7c052c0a502d2)) (q (ReplayFast.packedGroup 6 0xed61a6829287670d4c32740a9865e02a2183c5a50769025e2d9849b1052025c1d740a7802a029a0bbc75709221254212817709fe025c2cc83b281ef0ec418383b68107006424e808307620fec00c83f7093a131426483b1078a0f2c19b805d0a8203da1d6c4ef07590a56286829488f717d429383d4806f00bc01b85670e910fde24883f7075e0ec4000847a8e971d2c435476b879e043433b41e7804e079a3b3c05d09d61faa3b1c08f00a2034a3afc34f03511d6e01583d88ba319542e847578922149a3a7c0490e9716740c6464d8a4e107a12ac2551c960944791425584aa19347084317862e0ba23a3c52700ba03ac20f474580261cda057c0af054502ce015827d07b502be30a8309061a02bc059472585060162363c53f0ced17362d982fd0a7e41f21bec6ef06fa17322e8c64106061742358c3f9075119960698358887310e402e44f7a006054c05e43fd90d614f4024411d8b86120c08e842487bb16ec1fe83dc82d314640b4443789ee10dc39282191e910cf623e866b0d8d03de07e833d01ed10ce21980e686530ab419482a88c9b09641298e3281cf039c1ca45278a26149a153c6b1054e1994326473b85a2062a392c20d086d174610a85d0867b0bec19e41c5841a07121fec3fd00b909de1a9834b06de09dc123421f843e01620b1c16305920162084c5cd024a0f8444c81088e4710ec08183b68c1710a4305470185861fd483a82ab0d461f82064c5a70062032416b82db00b212ac84282aa8c3b0c3402c41a78dbe0cfc230853d12ae18740d3851e8aff15fc79545cb830e147a183c5990b9611a4380830709091c0620c84ef00b908be1448045045e092a31fc1bf0c7d1bde3338e4c8deb199c72046e98cce38a2373c6671c091b8e71e86671c7d1b8671b86d78cce38e22b1c56901790cee00b833a823b00c408e44cb8996158c86046d38cce3922087c4a5021e1fc21c8c21907da0e443f846cf86120162356c59b001a26d2354c4c5092e017234bc4850b5a169c15584f90c6919be107866f08a60c9e3ce83268d1f16b4345ce570cce3962025c2c500950af615e86fe81e3121415682ab02be03c43e7437b8ea21d741bd468980121cda337d04b20721132336c7cb03dd061e2cc852d098503ce0798186841300a41044635855219ec17b83568c53165c11f461d804e030a30dc2f9045d010e02182f520e51856179861185f20aa2301c095055117a622186de80770cfc36f84610bb60a2c0ab8699007603022f2c2f50fcd147628e82a8833700c40cd87570551178e16b80588b6f0f5421fc43f00b9164e3348ee88b2301bc70b458f883213bc2c6c45f00b916260378e108aff199c79645798cce3c1a2afc66b1e59157610a87c28ab301d40388dfc8a9f10f436f454d80f23e7a2a2c66b0cd23eca2a1d0390dcd14ce24385e28a4f143402e44f18cf219fc27889f0873708341a442cf859e0c52136c1090e4a07c2122c24507361a3c015826c823b14ec37a811c831f153c1fd818f07b5129610c81c488db17dc236436d86e20db2025c4a50095148e187878482cb0d340b2451d85f2426a08fc021023d0b2e00687d4819b0b2c0664035804a00d2282c0150e8d140e2b187ae8a030c243bf4207801a081a22cc46508b113e619786d4848b13bc12244e58b7a16421b0c3ed042a0d843f843cd8b760f321aec4eb00b90bbe35180588543024c227412789ca0bbc09382a086a30d3402241c99bba19a46eb409d866202540e4835106ba09bc04e815889ef10dc6e4820f1b51049e89b812689e70cdc26dc51500b9133e2b084d50b161482261c3130602092a0bec2df033e1e9c0be82ad061e01620bec17d06160562255c2b9057e0162202c0091071055616282ab047a127c17280f9080a05542a089ee828300ac0a044a3801a000a239c313054511b61458249007602fa22cc02b1321114e3c990390f1a3fcc226c1ef0f960712225c3e5104911261a981f305250f361fc83cc86b302f41ac80be836f16cc0db44478cd63c2221bcd951e0208547704435841a083c6de41ff80a607fa016c02d05be08fa0f0c1e1138110c61078348885f00042b18567018508fe11f82a8885b144c2c181f5083e17c422744238a26160c0bc84250be215a439841038632040a1f5d07513e21fd2104c2090eae08ba0e6c17b03990556240815501f10fa6264802f07c700dc2414337884a1214262849500b9078616081e105510286050833701450f5e6e186671b810f4e3338dc287a3166433e43cf8b2e19f2193c3e5064e101a1e6c3dd07b616a40c743c787ba1fdc1ed43a98b66126c1d783a92139047e260812f023d0eb62748482875740d421e859908410cb686780e3065a115a1d1c0270e290e86105834884bb00341c3825c86fb1c343914379858a0aa219dc2b505820de415582a900d20cea1bcc2c108810dd62b0852086e70d2c1aa815886db0b6c11942b585ae0ad21b5c42506cf120c85785630a761bd402e41e3865a05542a6418f8ad2063a0f0c34b03c6078417980ae85ff0e144f542a385560d9c15640fb8a3210f421c849d0922017407d856d0add03ee0b0815b065a1a2a025c5b30cfa0e1400c82a301f60aa417f80070f8a012a1b4c29f14ba158c221801507c616bc1e984ef0d5201721b3c2f10a16138c022436188a601021adc4d7222e) (q (ReplayFast.packedGroup 6 0x1ebe25580590eb20aa23d5c06f1c610f3600a83cc8f0b09fc0f84735859a0abc1a4471d803e00ea38dd0030132433a236c20d100241443e1403b8076009c230846d0dbd02ae1ff80aa8e070f9c02a46cb80ea01bc70541d18cd23be2056c0711de1028621e81d107aa1c5405680a08d8f1d443ae866d8cda0712362c2cd0f910dee1f3805506f51ac626b911707211a6600887368b1f19a46e745358b2e1c0c81a858f03a110c60a6864e845b096411643f7803e14d21d8c28b0d3105ae0c7816a86a306d40c7c75700c20d44358862504fa167c2cb83f70b8617041d88ec71db611540c783751d8639741f2829900e610a47028ed707e6363c237878b08623a021d8c06106a20fdc2e085c30eae1ac4312827d0b3e165c3338ec91dba063c1ba84551d8a397c1f2829900e610a476c87df08de1e2c2188e8286a309f40c7861307621ac4312820f04fa1d5c3628ec707ca1e142298429072e3b5c24483510fed1b161d886b10c4a083c13e87570cce3b243c2845307ca0bb421483971d063b64218c48906a10ec613e818f0c261d5c03086b10c4a167c2cb83b106ea397421883ef00f21c6c75f875513ae137e16687d4876301842cf85970eae199c1ba8e5f076201842df8edd0c4a1ac413e87571b220fbc26f871b1db21d54362802f0e9213241a881ad13d91ac613e869b9daa199c76946078936202226fc3ef0c0e22e213ec1b500c216f41fb862500c209f42dc87570b2e137c34d8edb1d861ac41ba8e5c8d6311542cf85d508611a6e2dc869b0eae137c2cb83750d6213fa1bac07d05ca41ec1ba84f88d6311542cf80730cce397c2ea87de845f1a5411782aa86eb01f4172823d0d920dd22eac3e70bde1c6c3ca427d8b2e126c1d4907d10521754363827c8d37199c76e44df8b76133e76386671d9111e603980791bf105ae0b58eae86bf076406981b309bd06462d9819082d719ac753406186be11e40b580610d36133c767469b88f205ac030869b099f126c365447982d606d4281876c82d70d7c0b5429988aa29320b5c1b502d601843ab84cf1d863b4c3588ec708f23b5c21480790e7e3afc3c6829905d61e2476d820b089511e676383e51d8e0e2c3ab819d0d963b6c24484788d9700b43fb46b18eae0e2c03080310e3a1aa40ec81b30239133e27f816b00c21ac401687f70912133a358c16b00c200c41c5823f023a06cc3e586a989be0a141758735000d0d462d68483098e0d42267c4cf0cce3a0c76484bb0aa517363658314899f199c76a440d858a127c34b4225898a12fc02e416b836a184c0b580610eae0894763840d1dae01e475f842905320a1476d84e508aa18146c7440d871605cc3e242258eae1f2c11286671db23b24214802d1d0612ec1ad840c82d71a7405b8060819302341848246816f02dc0b5811d0d52032224ec015107110361c587e6876301cc3ed40eb87ce1c6a041c0111071018607583b100c100660418018876306d43ab81b7002a04b60398e0481d719a42e64019803212748328483099e1304263852101d615041d8812d0819020e041849d20ca03ac24184c50a4117362e680608753126c1d48829075e15843d545cd8cce1732281c3f90b5205c424d86b11006140c1d745cd9da21d5c0db80150ff9063e24d882920fa17341ba400f801e00940c7472d85a21cb23b6c76d1051018603086139d8613fe3338ec480c301841afc47d036901863ab835f1d5a3ad476780611d8e13fc3378ed289ff3b3c1c580791d7e089476b8429148217dc76d84550c0a10c603987ae844b0e2c0b940618eae3ad427f8ebf044a3b4c3f78ed70faa0b3403084310eba0abc3a982ab1ffa0c2424487e90c69089627f8ebf1d6a0e2c3ab81df1d0202dc3ea82cd00e6381401582250df2363c72e820d021113fe03c875686bf1f343e587eb036a0b343ab84ff0ff21fbc1af86671daa3b643e786131d910d7e1b386671daa3b64362820f0eba1d543a9902511720d7c3f847f98eae13fc1c5866709723b6452084290bee3b743fc8ec908aa18143f347f98eae3b641c58a4103be3a0c3fc8d91044a1ff60398e068ff30b34106839b200a0abc3ae82ab0ea60d2c1848ffd05c21fa424485368fef121426784828fe336442028e068fdf0e2c25c47eb8faa1f2a3f3c0730fbf36443edc3f31c0d1f5615482ad06520ae430e47cf80c23b52362ce830d8a3b523e6c6671d6d1f2e3ab866700f23b023e4c2af08611f1638e87568f5f38141f98d8e8f0b083c229873e8f030ad406b87a48d9f12ac155422f845e093234ac30d0d9d192e2da82c320ea0aac278834b09f21b2c095831486ff088c15a82c302cb000c0cc87a50556004c0b288de83c3005c0f040478976011c1bf86ee87230f9c1cb410f87221a54087435185fa192c242422b8442008c115835104051dde244911a8ee7003c0db476d898a12fc24d85cd00b91cce39989d681b303645108640828f051c1ec4367899200bc1b387488eaf3b2c3338ecc8c9714fc290436d858616d483a84f106da0b4c19782aa8c4f199c75646259d5a13fe3338eae821307bc3ae87110e4e04221aec56106b909f62b0827c8923068c05e416d82da192a1fdcd890cce361a1fbceb70797199c75a43c587da4104320419d8b820672099c4ed02650ede6d68dd7041e366a183c627060e1892050c0150141) (ReplayFast.packedGroup 6 0x794202880f02d3063c03b831a82bf1094241836b035a27b40a6c59d090103e607c8083107a047601585c3050a08d207cc0f9023a1fc207cc0830fe202de01583870b86066c17586a907fe0b6c0dd815f0365020e0158387016e07940a685bb06d6089407c823b029a00ac2dd836b044a12a433280b703ca05a40418269050e2084168881b024a09b403c827f1e3509a633282690cce0d9401585bb06d608940c282d107360abc4048825059e0aaa11dc14d005616ec1b58225016e07940b4838701f200ac1b581e50106096401583d3041a199c73486071d1d05360b4814d081e11620bac2d106f905360b48037016e02cc0a6817504760a1c41082d11036199c0c58f2c850f01e46cc423b82d202dc0f28037016605d40e9813304620a1c106866705220d94092823b0d1a22ea11dc20d05a2049436d823b04d90a4603c8e74850f05a4059817504d301e4200417582d202dc01b80b3029a0f4c3338e691f1e1cec747414d816e05a401b881d02ea079421b84bf029a09a425484250a1e1cb2134c2d1200a1d7439386ef0cce39b20bac0791b89053603c8e9081f3119422c8809030a29043e38497104a09a42ee8287029a0c54148864e816f05d405b85bb1012199425f40838056020c18f8499106a150407c82ad0c7e0ed41ee40f98f7a06cc07c82b705c20d4c1ee40b7900202dc0ba415f8a1e0c2c0c1815e904b169c24b82bf0cfd05d6059817502d212fc3f382250e5920163f484f08e5b00ac2128483035a1bc6249805c89cb199c6da40dd81ba1b3a200c6671ba905d60ba825884a3116c3784175904e20740b4802b07a6199c4008f8f0b8604741f78219006e08fc2548e69059a0df20b4c175080a05a4128436580f23a5a0b4c6650b7601d40b442518cca1002113c6671f0d05d60ba8405044e07d412883650cce13940398f1e89cb101403c8e0e86cb382c0398eee84a307d420284e50cce1cb4128807906c91cb60fa80791c9113960fa84050803199c71c824180e63e1a113c175044e01c412043659fa21cb474b4241848209663338efa8483090412c86671f1e1cb474742418cce3e4a113c4050dae01e433380b31c9105d6402866500ce185403c880080cf10040ba83650b7600ac11f822709ca019c120883683eb17c40fa4805900a1d1c0598824907b199c7a84825880a072e0e58f3a900b10143a386f380e61bca3a3c02b0b86047411f83ff05b6061425584970c691bce03c8e1a8c0f0b4408445038c0e0d062fc886b07fa113a096c077025905a64048060816705a405941f58056116c0fa834087bb034c05d433780560f7419b85028ccb00ac1ee85bb08b6063426287468a933d6c3688f5e897f01e441243418092297428985270cca12fc37941698fce05a41ff40b3868202ca009cd750026364a1ffc02b10090d062ce802b08b601241fe85130a4e12fc24983d907fe13d43328a5d0b0502ce22d8341031a166426280b30a1a125c2a4841e901300ac404483b80f201c472345498a920bf241bc0b100d520ce7c2882f80e638da416c6671b1d20ae76086671d7d209e40f8e8c81570f6428980aa904b01d43ab47fb8ff6076a399cfa10cce3e7a356cf5f0cce3d72072c23f05b60ad440c80a501ca17ec1b687808c2b199c7af45659d5a01d477c43818cce3baa0e9c1d30aca0e022f2c51902f10ece3338f1e86773c7c3338f1c8637199c7d042cb9baa1ccc7e84287855a1e8c14383b280db078403686ad06750b0635682ca836f3ccc3338f348037006c0db41dba0ea0b0c2da82ab06960b841bb81cd8fd21d6207ac5f3104901b60f082c11382005c2cc806d05520d2c17083770c2a17940ed81cd002e0b0424080f4839b0c540e6831a81eb097c07a482584c20922411c077031d20863338e8683af127c0eb43dd8b16161425f83dc903f199c747481d8cce3dea40dc6671cc520662808058902f0b5c3bfc2db01ba1dfc02c47499f26199c7c84037893e08f425f80368db317dc2404037881a0de416286d880331324241874913da006401a80368ceb086433a481586260d8c40787a301e20aec38f8522902736d4408c6671b65203e18990df04ee1e8a009c013136115e62bc8f6c83fb1c0424b849303fa0daa400c8011e891dae009800286db088c1b64375881a0dd21d4c5b3075105de00a81768b07165c3b54255846e095201bc4c9006d06162c181848e4716bc391480d8be608ba0cdc5c3033516de2f885b6848b13bc12242a18a960a820d6c56103591abe19e86ae8c0f16cc303447980ee11e2405c5b50c4906761c5819c822317e40bc40438222010a03ec40d00f9141e2a0850690131f9c402c22506d51f6e2fb87da8af3199c7b544c38af23c22240d0df09860d4c0cb414387160c4c0c381fb02b22064240814305f9200e7c786671f1920063338f428fff3bec3338ef88ffb199c7bc47f99dd6199c77447f19ea213ce3338f4e830b14fc0c28484866f13cc28783368fd70afc37f47e78a1e1f1a3edc387202a119422c828b005602fc1248053011a034a3e7c4ab05511f3613c83211e450c0e3e1830310491f2e3608f14807b049401e432d9c5a0fcc6db40ef81de0cb2207c3ad081d13de27b879a8a8f3ed46e984051c8d03be80180ef219d0cb68678547065913de0cf84f68f9300540db47c580e239123d5c0750f55))))) (q (q (q (ReplayFast.packedGroup 6 0x1f2470740b7816e03e207bc43d002a05dc07b83aa81f33c4c3338f10816f1fe405b8f2501f23bfc79083e51d4e04f46cd821500de384403a8ef10bf201543ae87d70c82112c3e6413d9d4e0e24037813387e6384207ccea71e4a3c841c480f91b360fcc2c48ea681f30e341f6821500de384400a87231e460c0c778863d0bf214d40fb40b7816e1fe2074c43d002a20c205bc0e9016e1c5407c812d1d5d03e60838626816f06dc2bf80f91d5e03a405b8689025b01bc70c411d8be2163421f842081f303e42fe80e9016e1a240968df500e23a8c2d6811c825b1a24365811d00de1a3a08ec5c503ed03e607480f90d12041c752880b1d5237d41f28655086617140fb81ea820f199c2c840f98462102c0e980f907da084a07cc0f91b3e3cbc10a81018da2277207cc6670caa368c78382150ba22774319839c816f08c405b40e982e2007c118857f003e102c01380e91b423c147428eab07da085403a8ef70bf20a8c02a863f0eba25844eb8101020e0d82074c01f016f102c05b8da50cce368a064c5f100a902de10a83ed0c4a01d40e989dd098608541f680c9016e18cc38c81ed00aa1d72064c215078a18bc1ce40b7842a195424789d88167163420f40ab914204f445640119cfe004472d40839ec6199c7b2406d8dee393a033c71504a9015e009869c806b004c0f390af017a068c3cd40198a7a150432140138056004c26484830032116c3a580ab048a0f6200cc0130992120c0158387006a019c01a801306ce16ec2648483084a00ac00c40358026132421284830a76020c1dc8033006a101402b811d0eae05a4333806c8157004c264802b08b61d3c055874a810700ac00984c90822109424181df010602cc00cc019035a27b2059c08300261324241802b070e019a041c0770026132421284830a7610440ef80570476063a02bc013099200ac1c3900303d204bc02b814680cf067c07483e880bf251c3764037886e3c047818f0506063bb2009c013066e1db4009c02b070e00dc2dd836b016605cc00981b903b5004e03380b701660e1c01b85bb0cca00ac1b58225030a131400981750192017c6e98f5d1e3a3a54739820d02120b3419482ad1482125c29b861c80cf02cc01b866500260ee4019825d080a019c407818f010603e205bc0370b7600ac1b58225030a01f2059c037005616ec1b58225033600dc332801300be3e142dd8809097d017e01b86650b76017a041c0370b76199412e805f9012208a01bc0b3006e04741128497030a0bf431a852d095500de059801300560e1c01b83c9107620ca01bc0b3002600dc74680791d2900de00980370166020c3a3805f016e08c409981431ce6374c78e8fcf041a04b20a1c013006e02cc041874700be02dc118813300f23be47c68e671b8210d4096c3ef024a103c45940b78a9a3de2041c0b300260ee401984050946020c08e80b70286063c09680f980de151a072ce3d00e63e7a041c013080a02cc041883b1f09020e009840500f220ba036cf8500e2151a02fcf4300f23d72009c08300be0794009815f023a0394041801300be0794134401380be07940158083002616ec0fe401381f2020c059805f03ca01b4161907505560b341a582e105ee1fd424480130cce0b2a009c08300560e1c1e480f920ea017c166903d00da06f40098079104d004e03c8073002638d40c58de880bf020c02f815f023a06e413480e581ca08920dcc387043a00ac1e485c303ea0d7a02fc02b0106017c2dd836b044a066e1bf80e5892e1c0202fc0e50106017c0fa80b30c290396015838701060f2402f81f50de5017e04180f903760944041802b0b86017c072406d870e020c0cd81e500da16ec3fd806d0b762024015838701060f240368665050e00ac1c381b880db01b4041802b070e0f2413680b3050f38ec0388f7484db057c18d41bb8586076c83a85b5055613c41a585cc80db066c041802b070e0f2403681e50376205403c881c8377020c0cd81e5037609a6161812b03b508ee3258424833700ac1c380830792066c332837f1c3a01cc7a3419b8106066c11d87f104a20c6a11dc2c1001a1ce47a3419b810608ec3f8819b056a0b6c40c423b810606ec3f881f58056170c15a877f047d06ee0158387010606e61e4847881f3128c041c08302be047407c85bb044a06140ba818f037201dc0dd83b30cce00ac6ea8e97041a0b44084807d1ce906ee20281ba8373020c0af811d01f205d426281b903ea032430a41f580ce18520dcc15f104505d62dd8808819316ec01589b1050a066c17587bb01760b6c16980c901a5047601589b1084a120c1b5853b0b3a12040dc852107b206fc35b81ac81f3020c0af80f9095204740f28143031e07d413483b3095200ac1c3823b0df2199c7968e871cc6369410a83ef02e909a60af802b070e01dc3338fd11baa3a5c0b4820f07de1be40ba8e7483eb020c0af811d03ca050c0fa818e8477199c0398e1883eb10140af80770377199c0b4c06f1c9104760418169023a0e04041815f01f205a408e840f04621f6c0e981bb1eb215246d5821921c906ee041815f02d204740a1882282d3057c20280b7101e063c0af80770c29057e01589b108b617e431d84af03ea12042898359011e140c06940f981f200ac04181bb02be07940b48143862612043d1859d069e050a0ddc08301f2) (ReplayFast.packedGroup 6 0x393c7ed82b31fbd086e390817502960914343821d1fb23f746ec8fa307ca086a10ec4bb0cce3e947ed8ddb06223f7a087c23b00ce00843578669011319ac7f48fb30aaa39fa033c72102ea043c34f872102ea00a411d810f08ee09cc1d2814b0042134c122821d0b3a07fc34380670b1612842c1808909ea084c21382511fb23f746ec8e4d043208b2128c4bb0cce230473c81251bb5091674d8e991d1607f46c2410f8e4205d40a583a508ee008401485b3043a16740ff84a10d5e12cc334866b0e2e043c6f2421d80520872010c72105be067c010817c847700a4118c5bd043b08fc16d821c844b199c6ed421d85ae037210ac6690cd63fb20bac5c102e9084e2d9821282eb118414781750dbd057e2d3815e842712841d741ff83fe117c2c684390dd507fe01c8439084107f61f6821a836706cc52f8a630c5a196a0d9c2790cb618cc3188b1a831b0b2433f4175805202fc3b1820481f318ac0a58147002603e2045c0791e29014e03c8174806300c42e18739031a116c1c7823f09d20b7c0d984d104b615840ff841e806b00c41c380070b86063422d838f006a08fc274805305be134428b81a30072022c0ad41fb80461a220d6c02b0bf2116c024886b0a521e1c3ad81ad073e1ce20f6c5410a3506ee189907a829706ec208814703da208c20880a1028e0254189850907721e8c407836f069e0a24291814b03f6024428a8469018107b605081bb0822051c0f3c82301db0e2c801831306c6067c28480e302b203b428787d10666033c19141bb83760cea097c371025d06ee0a380a10222144c28685f90772079c01b838b03da07d452086f10376120a0fac1110a26143408e813d101907b61518309061a07ae097805883cf0284046833a812b0a1424090df06c61dec2ce82db012a0baa0efc51508d106ee26a84eb0b0506de260805c825f0b643e7408d8bf20a0c09780290e420a143d681970b2a18e404680d30f6a0162099c4290c0904be141828505be1eb4301877c822b01cc70a410786f208f408a8154814302843ff404f809e02ea07dc3ad092604bc26086a109f503de07b81328193124c1de40a180f2028419d40b3890a194421240a18166028408380c901f60e2c1dc81b707e606ba0dbc519084a12a42428489036e199c0dd41d187320f0c2138451083d06ee3588da2836f1ac46d241af8a32121421284e709aa15a421641ab87ce05a62128169090903be1c580ee8193032419d40ed855603b40ac416989521dda064c0a1019203dc07d40c98266032207bc38b0a3203dc867413387161464077c0ef0909041e05984c281ef1c6c0c0856f083e13042c640a18142040477880791e2a0e240388132819301d40b4402180421f8c383812f009e158c26640a181ee06bc03c80a0815b031436e40a181421f2c05980c90d26111c05681bb0356122403881070e8606da0ddc66b1d0d06de3358e870bfe398a064c0b3077205f406481d108a2117c0db81df059a06ec6cd85cf1dc906ee0f383c30bde06ea0f3c79d20961e142c941df804e067c4a28740836f3b84784827f036d03261c4900302fa02cc00e80d50192077c22880711c1209fc6b983e71bce1c2a0efc027033e030c14981db861e42820e8c0270712400c0cf80c303ce022c1da8158836f06dc2a88f06837712c46d141b79dfe12c47834177800210bc3af80c2816706dc05981bb02ee3bc20ddc1d1036f01e40db41b982ce13542b6815a836f02cc19d418b8b7a08fa0bec17d0315066e03b835083170b7c0cf87410f4e1eca0bbceef02e21c540398e0a82eb01c470741738b66100c0afc6a10a65028605086aa81ef188479240b3828e057c059825900ea0ee407b816980e237d20afc0b30ac9051e0a386670cd23ca20a3cf370cd63c9a04bc43b052a025a0a1c313074d04f62d6849305721a9433e412d94ba0c842218265060d015621f847a806f00dc19d810100a9041e3358e18820319a406cc66b1e6d025e04b827a80ab0154080862507120364312838907e6041a080c05501f600ec3ff40fb80ea189205bc653086101562fa85e50d2500de01b86c1006e157c01b8621006e15d405b803700aa028633580751d5d01563fc80b7006e028402a866b07123abc06cc3f3025901560e885f90cd63c247578da507ca085403780551c321d743eb8641089609e41908f30814307442fc866b1d5e012c03780a11c3102de3fc80370abe18842ba8473016e0e2406c83f303a219ac0388e1881b3074413f866b1e12369406c855d08fe1d7482a8406816f02dc07d827f07da15742e883c50eba114482a827b11e23cba07dc065015902de23981d0815b19ac6d24037867602dc3fc80ad01f2146421284a9090a122405980371e0203ec3588d9c81f714640888ef307160fcc0388e12806f02cc28c81790be2109425484850912044407d85531b2a0fb401b40fb8166146421284a9090a1224088838b07e6154c77680c980e23832059c519090a1094273849501f602ca056cf0d1e2a3c9479081011dfe0f940568d9b042a11cc778855d06061d740648f22815b0e2400f8aa91c2211cc056410180ca366c08084731de1040610a83ed04fe0c0c1e287a11e4502de3fc80b71e2a3c2c3ab8f1b1e2e04f477e83e5028608c42058d99042a3c7c78e81d30201050e1c583f300de383a09ec75700de)) (q (ReplayFast.packedGroup 6 0x160a150c1e50bca0af428c80f70bea10942428335083e02cc24981bf075e06e4150836585260302133c11d0a1a16da083c38b093e0b142068155020e0fdc133432780f21cca077c7e701dd0a562fa829c836f009c1c583f30fce067c1f184c7036d03be07785150192017211dd07d064e0a5404b859d0bea08ec0b98526864f1f2403882ef80f21b4c41d42d3882200040f2803704d216a41db42c78802374a133c2670cf90aee208800103ca00dc13481d58b4e0eda063c1d5018d08a62da82c704520772122c455026508b6068801f08ce1242070c71d01c1084e289832683d70e241b241d989c60b4a095cebf00de38da000c2c3000204ac0ec82610be61e9435982ab045218720ecc12b00020b0c2da907505560c3418480590eb21a8c05487f482570004161812b05560c2416182ab20ea16d40ec413d80e604f20ecc4f101520ba42c583ea839f1e0c060413d80ee37fa000c0010d0e1dac09e417b80e238fa09ec13d03b219ac09ec13d03321d1400082130cce0004116413d827a1dac03c824500020daa09ec0010d0d04a603b81b4817f19ac0bd4001800202fc07ac2c306c502fe07a80be8037006c3d240f580020b0c155830f015a07ac161800105560c3c1b780ad0ed61f9c22b90750026079417082f7027a1fd40dc84db084902fe00080ad0fd204a400080ad0ed60dbc32b80f520ea0b0c29180be81eb000405687e920ea16d416184f081e701cc37040bf85a609d408c40ad85761bfa00dc1cf0dfe0162000c01b0002004c0798ec90026199c7634001894603d407980010b5602fc0568756817f0e2c00085ab010a0bbc3b580f3017e1d7482a837d0bde11540398e0286fb01cc6b842ef81e6184a119ce710cce39ba0c6c6f51c8503ce07980f5800241d42da82c30256140440240f38b56000407980ad854602bc280830d05861e9413080ac81e701dc037876b050d02fe2d5907505860b34155850103de07c4186820b04f21e9407a80ad85de031a043c6671cd502162fb89b28003128c3b58013015a00046fc8ebb1d72362c1f3876b06de079483a82c301e60b34155834b062a0ddc195832f010a063459d820b046612242f081ef01361d740628753010e0e4a000c0ad0ed6004c32e80ad000600043b5838b03ca0df41c783e7004241d42da82c3059a0aac1a5831506ee0cac1978085031a082c11984970926026c1db858d018a0ed405f438f8ed601bc6ba437d8ed601bc71640ad8ed6004c2ac838f0006000403a83bb07ce07941be862b04fe41d416182cd05561e14385834b062a0ed43ae84510656021405f871101590df63b580710042380c1be864b067d0eee3b580711ae10e3e03a876b071d0ede2fa89b28767167437e85e6875f0d3c187851502c10eae6e886671b9d0e96716806f1d710e7e03a838f80e237ea1c0ce3900de3b021bec5f50b7202921b7c5b503c10db67ba84551eed0dae03c87c486cf0aa43f082aa8043008423c875686cb3ffc01d41ad802606b202fc38d00bd0d86110836c86bf00441db433d80260f1a0c6c5b5031902ce00980b2866f1b3441241cb8de6072a19ac0130fd9018e00f8062825b17c4096401980120062199c0111dc9064e2d98192853b0a7401b4295812e0e2c2d9849b20fa168c14a858306ba20a2193c45d095d09a60a5826886470b5c3e7431f8e2619d2113c2271f090c6e16d84aa86333e543338f968623199c7e343079f6a199c7db42eb8cd60baa181cfdd0cce3f7a17ec66b1fd10bae25c8fea85a319a43358de4859f01cc72742cb8a8a1722164c793064d0b0625984b11d290af62f885e4856f167429a42b387161be2148c6671f810a26009821c850f39243338e46842300542d78210850b03e473042838b7a09b213dc3e704e714640b4426d87162902134c0f91e1d05660cf8158848f1ff47bd41af81ee06ba11dc5b3093641f4414841b05fa0ebc3f4833509d20ddc1dd83d0842f03e478d417581f23c9209bc0f91e6900460088031047500d63338f7e804301dc3d540118042004401a409582ea1c8201ac095006a04dc10b86671f11085e01a8095042e04de1098f8a802300440108035012a04da0ecc07102f719a472d41378cd220ec3434011804219ac390809501aa1a1c0388669002100d601486f902f6167c291823f057a178a010c02100630a1401480310b3a16f409b82490b2a0c3402c82d70bb214741014031850a00a40ec853905b6016418482ab0662091a010c687004200d4018825c806b1a1c010807904a200c601a803084b319ac7eb402180421a1a122c66b0489008612c802104bb01e41fa42598042095603c82518cd619a47eb424580e23922031c0d10012018a010c02104771a1c0ffc0750369008601081038bd6022633480678cd63f22010c02100521c840ba814b0476019c08180890d5e1a1c2c081ff0d12086e10982178cce08b2109c0711c9d07fe00e8a5d08a207fc73b846f1bb107fe51586670f2a39e46ed870d0aed0226010872102ea052c11d8067020619a4044833c820717c40148477074a16bc1738319087609ec0ff851108a2040c10983e1042e19f4157821b077e1e548128581094a08766ed86671bb1086e343810f8cd219ac0388e5a80cf08ec39081750042019c087869f0052086c34486af0d0e0874116c0711c99087625d86671f4a) (q (ReplayFast.packedGroup 6 0x19f40c2835c829f01cc356413180ee3ada068c0770d5902e603b86c2814714540d1816080330064182409f863e0b22042c5a7010902760ea800a80d300641f940078012001c00cc4a3003101160a58ee280330e2c1038019008a01a404e80c107161684170834b06a60934343409d80d2006412e82ad06521872034c2b9055201a41554045808a0b6404e82a8808b168404f82ad05560b7405180450495028e12e8018813f006434a825c80d301a417a82f300c501a61a5800900d20164195860e813b0bec17c806280330e242cf801900c202741c58207071201dc7ab409d8712167c00c806100ee0e241c5820703ad0066002801901a202ec0d08009013a0aac284805902fe0cc4307409d800a006406880bb204215c42d08481070e0e242cf800906160544321860f04e211a430c816c80331684240838b040e0e242cf800903b6098c1bb8293045a006404f82710146190c0ad814f0c3202e4098864900c6027417982a88147076c1c582070b421204149822d0a12060413f409f83b60e2c10385a109020a4c11680d10a120024051809f0a9609fe02e813100c6186c3e0426383b6002402c830b02fe0c04307425d8716096e0608686840f166c2cf8207002108ae15a82df088208ac1564257a0ea0d8416d878084ab025c1d4423d8566002a10dd0df0e6a0d8a10ac81720e9084e16f9074840b170401641e98ab2197a0d6c4ef094d052628082b50e49049e1c5834680d702bc1d684ed00d5038623981ac80930ff422d804908e614a428f875b0ace054c12d405581c2069c145833f08c2084c0bb828100b6015416c811e80b7016c34a8263019e052202dc7ad00b6142a08ec1271b59025600881790a1a144c08e84ed075a00a434485e5136202541c4841703d2165c31487bb042a01440588204842b00a405d81f300d507a62d185bd091e187c311833904dd05ce2d882b501ae18da040c081019504de107820d1bbd00be1fc81370b76004c06086870fe617dc0b9802f00560cf2017c1e90cd20854009802f079a0b3a10ac01301821a1c0f485a90b76004c33481f707e907a61fc85a90b7607a47eb85051cb601c40fb8f9883d301cc24e8e5a826f0e1c2dd80c1002612e4343406786c61b1486f404d826e07a402680670b7e022c36c813d8cd619a4306413783d2019c2df81a70115019e033804c825301c47a141278cd236ca026c04d026d024e0388e20809b013404982b70b3a049c7278129025b120403781b4825303047c541278b3a024c02682b70cce39340608f89090201bc767404d8b7e024c1c68127009a1a1a093c59d090204a41fa40d9827a0fd2049c2cb0b7203642c081e9024e03642df80930d0e17ac09680d907ea07a42ce85bf01261a1c2408128824f03640f4810b80021a4a06cc66903d2042c00080d88217019c0f485bf0216022e0458686821707a403386690b72167c2ce821505fa083c1f282570a86042c245879d0f261f6438884070ab60efc39f85d3024e104c0208e73058228f46e9421583d2019c33485b9025a0bf2033c6690b7e019a0ffc0751d6907a609b85c103c719ac07b41d78cd23d720d3c28b0bb600ec230833f034e007c30041378b82020a096c3e50b3a185a080c52507a903f6190812d08860a7c52e853f0162161a07bc6691ee50306060809301ee03f4335866904aa05043228215070e086a07ec09301ee030407e838707e619140a080130512083408087c30eaa40940e1825306050406009869e81fb024c009825c81ef024c00981008183030404940bf8cd602fa060c0010026051a05fc001026d024e0458103009a022c05f80fd03ae024c07b8075099d024e1c583f303ae0eac1068075099e1464212848501660cd42448493037206fc20f8093084e03041cc8279203a1e320ebc079060d03f6038818c817f0e2c0458001057601e4785400b86f203f40aa823d00161ef2045c04d017e075c0f1827f03fe09fc1c483f301161d443ae8295041a19b2045c38907e609fc82a87110ea60a8410683e70e06135c02083910be217d4254812308fe07a435783030e5e022a150c38907e609fc14ac2d1043909fe090807b07120fcc13f8075105a1f7a13fc23703ca146407b8145084a12140598335092606fc1d7841f0372024c1b241e3809a075c0f180be8477199c73d41d18ea6415428c8425090a12a424481d083c70e24080812103c601c403a86e70fbd078e1c681ae83af000405f84110712079414a814a81fb41ec162807d093e0b940f180fc817f01e41288079017e01340eb83f5071604841f982c683af01c414341d5858a075c1ba41a58d7e1a02090c20d07ce114c1cb8489090612a405a84d7059a1e542b582a8821f378c3338de0817f000403c833a80db199c7d54053817e01b2026c1d500a60b2a013c02706520ab40908741034a0c5200cc04d003208b428d405383aa014c080810f04aa0da42a7823b0cd219ac10ac2151fd609fc12983de84770e1410dc3f305a1043e1c283f3074609742a785eb06d21abc10e85b3041a14141f082ed1fba022e129808a8203043c10d408b9bb211b47f0405383aa000413480530a9e0404000808a80a70e1416980528203000408040538002014a0eac23704760c9c150857b00ea13fa0a2c38b0bea0cfc23086df03aa17a4289850d028a0a9c249848306ba) (ReplayFast.packedGroup 6 0x4005841100ee0d443bd83130146437c07f81e500261e8c1b98277012211a40e7407d806201ac0058411000201f404b807704360d4204bc03100d6004c10683aa80fb002c009807300d20632033c06706a101ae0188001002609a436c80198062002c00084110335002e00580188087162c0af86a10b050066021803100020794009838b0032052c2fb829c80c71d443ae844c803304e401880430002079400c8fa102423754034828700c601bc407835080c704e401880431f4204846ea80690cde3f44000806300cb01bc1a8406381f601aa00cc139008600c400086671f3e19bc0908fcf1ba6019400c80fb00c60d44035c3130fce136c07840638cce006403140658cce00c402181391f3e04846e9800100d61424189806480d700c402181391f3e04846e9809d03ca0d9c09a82af00d6016e01890df00b60b341d0406b800201961a8806900c701bc723405b806200040f2831321be1e8c03182768087004c183800b8bf205e4151850d061200ec0aa837900fa002c11e84ed008605bc36a403b8062000401d804980ca07d4035806500b60ddc1b88031009217e41c481e50b5a120425c82b90f9e1ebc04b85c505ee1b241e78101094e06b413580b0812f0ddc0ec861080d7019404b80e8809303f42fc801300921ce2032c06b015e019407040af80d60384034834080d701ac0578102811b0a447e1406b85460c34184869505721f3c17b806b0b4e1ebc054867c80d701ac1518695061a1f3c17b82cd05720ee404380af00d200c4000814b0bf207942e281f7016e0f5421381f90cf6122407382790f5a093c36d820d0119039e0f8875d0f220b2a05bc2a30bf213e433d8419094e16142e540af8062079405781110546149c34a83ad090e02c42e281f709260ae434b40b18d4e17b2046c1370cd60d7a035c08d0062021c2fc84810002052c05880b70cce3b140ea806b1b2102de01885f90902023405880870002052c76181d500d6363a058c08d0062021c000814b00de1b8c0ea80b10cce01ac6be40b1806200040a58087011a01bc37181d500d635ea046c5f9090206040da406b822214340188001089e149c31d80b100d5021e04385f9027204b2043c1390292014a02fc1a5011a017c739808d010e01cc6bf80691bd90236333805f010e360473a806900e637ba02fc05f011a199c05b8e7c811b023405bc1110a1a169c151830d06121ebc0fa82e8811b017c73d4087806204e400082850026023473880871cd9023600986671cde199c09c8e6b006200041428087824200c202fc1a500620004142820f09be07bc825801304660b2409c80871cd901163e384970e7900c601881e3008900e6189814d0072038c0ac846303d9011604180ab008a004c0b640458272011202ac6850ba501163f88055008a17dc1264055811a017c2288055016e03d46d740b7808a0ec4127828b0bb6023435683e702d201cc71182651ece10a405b80e680ab01141d8824f011a1ab402a82c920721f4c03b813304be1b6405c41338db2189202ac08d0d5a011414583b1049e01cc2ed832b00aa1cfc3c78797026601a41328db10c16182435e86530d060c342cb87ae80ab0ec404686ad0856015413281339c5204c633380aa80bf01141d8808d0d5a01cc03b8131149a017c0de86d9031d017e04686ad085204cc704826100bd04ce12f82651dcd04c604686ad1c4601a41328daf02663d9a07ac0690d5a01cc7114045808a02ac3338f6e80ab10a402f80691b61011602a8013026203d4022413182620234356845500aa02ac240831306c617cc28482af057e033c3bd824f038e199c3a687510eca1ea47f884a9084a13f420a8f6a826302ac09c84f280ab023435680550ed602e202ac08d01a2063a01dc03b03d601a402a40f780d238a2046c08d02620444151852709f20c34249848309d612ac33d408d81ee023404141498bf211cc2d98216826303dc0468131010503a62d780e88263023405582bd0796023407e80ab00de1ba2092c4930cfa13ac24140f783c611f40a4801081d311cc2fc843b05ce040429d86c90a6208ba055c2111ea2081c0098f5501561ab407481311c5503a60a780ab8156076c71540ab845a081c0748f5100d236d413d8eb700d236d40748f5107ce01d47a2810702220a8c73285270a0e0eb427680ab01923a22055c0ff024a055c05540e981ee03a47b2413180d204c46da408b88fa022a12ac599076508d60148234810311d4040416b873e0e920a1c00102d5033683d8379019a00441c580290df2002a098c13100f23d12098c3e702623dc422a807300ee17bc7158eb70f2a402c3ee81431ed904c636c8130845b08b47aa424d8b7209b2116c013040d085e81a843d08320402108c139040f03dc7b241db80e201bc7a284731d6d075e25f8f8500ee3afa0eac5f906f5068e1a884bf0e1106863ed8216832317e42f5837b043902c60588280830301bc02940a7842211141d38265095a029a026c04d20dd05fe02685c482e33d540b6c6671ea500e60158013070e00e41ed84f7215d006e114830f0036000a0a8c76109a904e624d848503221f240a882bf0e3e120c2d981390b160eb4275867705d2095429184aa82c31ab40608f7c8273054415c849b090a120c2b0877302e2064400984d5027212dc25541518936121424185b30cfe)))) (q (q (ReplayFast.packedGroup 6 0x11041ac40278cde039a004c047004e0024403402780461dac0a5825301e219bc409876b0296008c129804707ca002c0148055004e0d5c0b4876b029601ec24184930a4d01ee0b382c92072071c15786970cf9015639b80130a3203f42428425066a139c0dc8099083d011e01180470ed6052c00583e500d201f4214873f05321e340818dbf0f120d6c10c8054808f008c3b5814b04a601e40788069058d008e03580210046000403d80470ed63892023c3e500420e2c04e868f1cae07846f584a320ea084c6bc82cd008e37c203dc02300d600843b58e5080470084035802300f6052c04a866f004215e204ac3e504e600a404f869903f6025410c80f1059206ac12787132072144c01f84a5018a0abc15584410a0e037c1ac409f80421a2a04ac021021d008e010800b0e92008403c80231fa901ee7f286671fcd01ae039807100de002c035809500e201ec1c6807d092e124c010858d0e610256038806f090a01cc005806b9056002c28c8226805b0ac424687b70ee1008e3338fd28043002c011806b004200b407d8323020200b2035c023020e00b412b800b0b5a04e42f882bd0e4205e4013801d01ba0254064812502ee0afc07640238046002c016806904ae0af4013812d01ea0b6c09f4023804612fc083802d00d203a4014819d021a03ec088406381ee36ca016c023018202a415e8023018202ac03a83ca804f0dc41bb83150a11008e011819d00c6039a011c063024e04c401385ad0045009e0358069057a002c077402380d601a4005809f004e00b416d805b004603be0798226804703bc011800b071617c404a85a30402030a016c06901de008c005801305520ca4156823f04de03fc18a834d0b3a0e0c33987f7012a030a013c06b00d2027c09c82df004e047c2118266804f01a4005822b05be00b42208329004e09bc26383830ce6061411c412780d6002c0348e3701e601bc11382bd1d7d027e031800b013e3d0c04f85a500d6002c1c585bd00d2168c71b85f100e63e12081c00b1f29027e33385a500d6018c005838b015616f403485a31c7217c4120406b80c6002c400819d00c6002c400806b04ae052c01480cd01d2040c04f800b103d027e00583d700d6033409c800b048e199c1f38e69008e027c166818b1005040e066813900d6002c7bc8dc11cce040c746809f100503a60be80e88207002c14185f10462075a077c1730442008c14687b080c703bc00580630272040c3338f790b8e01ac00081e5002619bc0398036820703bc000806b00163dec3378efa80c703bc2e3800103ca01ac00580130272018c01b866f048d018e09c80ef00d60004005838b08220064050866f041e0db40319055122e0cb2077c00b1006002c08180f3044e0af41c0866701dd03ce00580f282070004035800b024e0284034806b00160f5c09c80978242091a03ec00b044d01ae035810300fa025c009812b00d203d416b82db027e0c1c096c5ad033a17c42218283091e188a074c02901d104ae12b807c820701f412b841100fa0674014810301f603f40868111861603fc088832301d9044600980c303be0cd2086c0fb0d9d040e20880130016068a07ac02905520ca415c80ed213e080a074c00b0026110416f80e9004e032409782bf055a05441a78314812f03d4009809682031fac07d805881ff06fc0ab80b281fb03ec22082df033e1e7c194805881f70c3c84740f581ea0af4009830681eb004c00581e881e31f4c81c82c881df04ac03a80711c0903b6146805881bb144c13340b9801a201a04ec0290791006600c809d04260004356876b20ea0b7409780dd017103a60df84c707c503760568058816f002c79c80a380e2387204ec00b016e089c04e80190146066a05bc019040a0304054c0790d59028e0db80ee8033006403c80a8803302dc00587ff0146006406a800b002600d406e80e78016200206ec00b0cde200c2d3812701ba1bfc15481cd06cd037609385a70fce0434073867709260372073c0130d4219c424184850a2a135206ec05d075e12aa06ac13901a3002c12340b780020064005821501631dac0e540a98016089c05180c10d59028e2e0828f005214e4323801905b6037200cc0190002028c05480d08147006400584bf00020e2c0518eb081530d8437240a380520f24010401986a204e4005801900ea091a00cc01906a2028c03480770016004c356816101823bbc0908db88147002c010405b837e06a200cc019024e169c00980290c8e0a3c16d87f709561b3c24b80a90c7e19e406184670ecd006600c805b012301ac03ec01302e101ae0058013018200d601a8f8080b704e400c835100ee002c00986ad006e03047ba866f1f05006601485c10c8e1b9414789b105b618e402882348017002c20880310002079c035800b0822027409c801900620244000807706a20d8c86f82af05e20b3409a839b00b6360a00cc07d006201ac00c8363055e437c1668349041605343f782bf0572028c06a8091001600041c580ed019e01a47ff81350ef60d1412786fb07e2198203ec019006201f40358121012203b41fd40af8002066a051c03100fa01ac337800b08220e2c04e805f010a08ec73e409780e60632033c0310822000403b8066812300c400584110002024436c819a812300c4000800b082201dc1a883630626142415f80cf0062) (ReplayFast.packedGroup 6 0x12343dc8a8f010100d61f380310046009c01783950a5e11ac10687650e1e3fcc1e0804103de12a426c8557024606c408282cd006a1a443b4403580061f9462f402f841a0f9c3c687930eca1c3c7f99039078201040f781c5038613642ab80db020a0b8c348831d097a1aec158402780460f9c01880270d6208341c8878b0f1a155c3878ff30082198c0f784dd020a0b8c1a18691097a0b543bc87be804f000c0188001028d008e00180310002009c01183e70ae61ac4106839109621e2c089878d0e1e3fcc020803f0cc607bc171829708e201fc1a182d501961c143ba40278062009c23f84d7016a1e541669025096a0712013c00300620004011c14b0bee0a2c0d3866b032e050c03b8f1e804319ac017401f80061a1a00ec1e30006020a00cc66b0d6900162cf859b000a006416d823e80330ad40b140138112000c2f540098026002400c8003003601a4006401b8006087200cc00307e9004e3348012802f000c00081e500c209f40bf401380120b44034825900060036039805280130024006801701820064168800301820e241fb80128033000c1c48f890016376200bc003002e3d8c00c8dd8802f005c05c82d0802f000c01880110041003600b866900060894001803100d2201c0068011003500660ae8010802f000c0608687000619a41c4803b07ee0892009c03b0d0d002e1fb803a8013002c004801d0026005c6e58db30096030401d8dc0802f139406080030cd236ec0438dc68027000c00e800b0012007c00b8003003a007c06080130006002c004801d0822006401b801f0cd2064200fc00305a2376200ec003001600241c4806907ee00ec00e801f1ec603047c4401f80160024034838907ee00ec00e801f011600860948062803f3d4c0608f7e803b000c12d80030cd2006e0498f3c803302e400180010239005e3348dac8013000c1c4801100521c84192809d001a005c6bb800900de363200bc0030022003400b858f000600443348d7f1b9615541098d86802719a46dd400b8016000c0e4800307120fdc40181a70091002e00180c10026000c008800b0e41004e7b486691ec1002e00681c88013000c10a8010800704e400480030042006419f86df0a1a113a004c0090032000a004c1450007002400182ad0552002c2de82088017006c00580030552007409c82c30296004c0608027006a36da009c1390036004c023401b8036007c00980a8803f039c00dc01b0027008c0138013003d009e00080c1001604e400e80970295007e060800b07ad004e0048003055a04e419480210016004c034801f100e06bc21183b5062a0d3c05d804f02a60144243811b0bda02cc35085268047000c15482af003a008405580e70cce04e41618f4f02963dac1298075038e3ad40e887508007000c09c800b0046030400e814b048e04841eb806900d61b82011c0230016200401380230155009e0118027006604e43338f4f00d6018a013c0231026008c00e8045004e0f9c0b480ab0cce14640ff40458272008c3f840278272008c0138045008f1ab403c801d0042002c79f8f411e7209146d34045804e04e400e800302960304068803581820074005812107ad009e011801b0d5a04e403c80690089006e00580c1044e01cc03486e0800704e401180030002002c0584003801216ac0008023003a002c3b581990586128c15580ab03a60d2c00182290232006c1b38449062a0cbc59d85d70bc2177c0528027006a109420e81b309e60f9c408404580163ce40358e1a806b045c1ee40279e9a01ac713400385860aac1a580030ed60784010800b018e0cac17b8315008a0d9c28c8457084a045c0ad4023801200840058013032a0b6c16b802900b20c6c15580ff0272169c1418027066e04942fd858d018607cc2048254803b007400480910b7a008a00ec091003a009e00482ff00d20b6c16b80590042002c2d3828309560cdc09285fb0846017200ec09105b60b5c004802700b200a40ca8021001604e42d38283019a08c4255833700b604942fd87210b1a007405e808f0c99009e1bf800880470ab410482a8801304e40048013008e002402a806d0026009c01a802300120e2c034809d04d20eac2be8fbd0cce3efa036c01300123e6c3338f9c80ab0084009808c808f0c447e24035806a008c00480710026390a01ac0230012004c3338658804f008c0048013018205c2011c00b002600d4004c139008e00241c58023013a009c71e806f042a3b0a013c66700a9008e02a802700460024010814b00da01ec03486671f4e07f46e5407b801605ac00981af0cce039202ac0270046002402a814b00f601a40bd407b80423ea47d681fd1b990156023802300120e2c04e817a808f002c02380a10046002400081390ed6028a023c02700460024010804702723d247a581fd1b5201a405b40478182008a013c13900123ebc3338fb080470354004c0090016200c0608009004e008c03c86ad008e01a46d740478356146403a8eb2804f008c0048029004e015403a869a804f01e47e786671fa1008e004806b1ca6199c72a400980d6002401182ef00d6002401183e502d2146401380751c0d009e33380751c09008e0058e3700161b5a004c023008e1dac004814b07ca002c16481690e2640e428c8513004e00a40fd83d7063208642528655073a00fc1578451018a)) (q (ReplayFast.packedGroup 5 0x7cc1ee4009856a002416d80d68013002419c85b509e100260048275000b001404e40018006002c00082070006002c00080188017001c00183330022164a003c0c1000d002611b80078006001c00f8009001a00c401080030012007c0068839002a004c0258027001600e412880310096009c057400b8012007c41c8015001a003c01880010096009c0058839002a004c0188001009600ac02f80270cd604dc00b819b00e6053486f8d7d1be60b3408440178096009c1284013870e1caa007c01f03260022006c01f001200c40258027000200341a88193000605340c3800f006200040ba836321be0abc166839b003500360048839002a00ca004c01f00120034001804b00760e1400985b30046005c01282511f99005e00980310002052c106802d007601dc00b4025805e14ac3678309000600c400083850b66008c0a5804b00760094106802d005e00d4295866b0f5e39140538316806b00c4025803b041a0e142d9802300be092c124830904f2198c3ae87110cd600d2017c7d50062012c1c285b30046017c01d859d0002052c106802d00c2009416681ef0eba1d5403b8711204a00bc15583090486094401ac0031c8a0e8c00a8e930312031401e402f855e0a9415f82b90382033c35c402d843600c2012c0310002008c0a5820d004a1674037821b00c10096018800109020192011c0030099003600180078596007c01180068017068407c8114800f002c016802f002600d41288003004a001c0064035802600d40128007006200040f28033101e015a01ac01300060094003838707ee00cc02b8313029a038c39481590996060c28d4033800604ec06c402f87720022005c02d0712002a016c2d10035009e0a080488047007c011802d04a2009a011c0330bee009c011848b00be16740168031000201dc0dd8060804700cc2ce8031004e008c0098387006a00bc3a986691ffa0baa01ac0330bee00c405f80268067000c0168027090204f2016c023002600cc07040278046004c01980e10006009c01683f500ce1602016c00307ea000c0118013070e16ec25c802d08520c0a016c02d0046004c0138031005e1d4c1ca83e10056224a017c20d0d8d00b60188027041a1b1c001802300260e1c04285bb09720c0c22887530f520e541cc841507c2122427e80770086015c015876f0679009e001810b0061008e00180310002051c013802307ce00c4106802f0baa17bc30287950f3a14bc3869025209601040e281c303de1384171831d005900be0188027004600d43a681c5055e00bc3cc80b4805f0f9c01783950a5e1d340e282af041a070c26c879903de026c3aa829b01d6) (q (ReplayFast.packedGroup 1 0x60de800b000241d416182b5000a088c0b2400585be00240028029094600341aa85b503ba07cc10f80ad01a618e2006c009000a128c2da802903ba) (ReplayFast.packedGroup 0 0xe007400080030021)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34322 : (runProg 6 (evenMask 217) (s34322,get4 s34322 0) p34322).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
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
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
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
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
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
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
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
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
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
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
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
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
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
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h5 h9 h50 h57 h71 h73 h88 h89 h104 h122 h123 h125
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u3 := (R u5 (R u1 Z8 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u7 := (R u71 Z300 71)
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
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s34322 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z980,Z5415,Z980,Z980⟩,⟨Z1854,Z6080,Z1854,Z1854⟩,⟨Z2749,Z6941,Z2749,Z2749⟩⟩,⟨⟨(R u5 Z251 5),Z4865,(R u5 Z251 5),(R u5 Z251 5)⟩,⟨Z1163,Z5584,Z1163,Z1163⟩,⟨Z2110,Z6314,Z2110,Z2110⟩,⟨(R u122 Z2998 122),(R Z7305 u123 123),(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨Z518,Z5065,Z518,Z518⟩,⟨Z1466,Z5764,Z1466,Z1466⟩,⟨Z2312,(R Z6486 u123 123),Z2312,Z2312⟩,⟨Z3331,Z7525,Z3331,Z3331⟩⟩,⟨⟨Z706,Z5264,Z706,Z706⟩,⟨(R u96 Z1657 96),Z5866,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2471 48),(R Z6763 u125 125),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3616,(R Z7659 u125 125),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4512,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1018,Z5473,Z1018,Z1018⟩,⟨(R Z1920 u69 69),Z6186,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2782,Z6964,Z2782,Z2782⟩⟩,⟨⟨(R Z295 u69 69),Z4911,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u32 Z1219 32),Z5671,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u122 Z2176 122),Z6350,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R u122 Z3092 122),(R (R Z7397 u123 123) u125 125),(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨(R Z564 u73 73),Z5116,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u32 Z1532 32),Z5788,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R Z2345 u125 125),Z6570,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3420,Z7546,Z3420,Z3420⟩⟩,⟨⟨(R u71 Z764 71),Z5306,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1752,Z5964,Z1752,Z1752⟩,⟨(R u113 Z2516 113),Z6802,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3654,(R Z7747 u125 125),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4741,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1072,Z5505,Z1072,Z1072⟩,⟨Z1959,(R Z6232 u125 125),Z1959,Z1959⟩,⟨Z2822,(R Z7007 u123 123),Z2822,Z2822⟩⟩,⟨⟨(R u71 (R Z350 u69 69) 71),Z4960,(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,⟨(R u89 Z1341 89),Z5712,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨Z2219,(R Z6394 u123 123),Z2219,Z2219⟩,⟨(R Z3180 u58 58),(R Z7433 u125 125),(R Z3180 u58 58),(R Z3180 u58 58)⟩⟩,⟨⟨Z622,Z5156,Z622,Z622⟩,⟨(R u32 Z1576 32),Z5816,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2378 112),Z6616,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3460,Z7574,Z3460,Z3460⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5360,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6002,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2614 113),(R Z6827 u123 123),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3733,(R Z7789 u123 123),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z187,Z4783,Z187,Z187⟩,⟨Z1128,Z5548,Z1128,Z1128⟩,⟨(R u71 Z2019 71),Z6268,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2890 u88 88) u104 104),Z7211,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z496,Z5035,Z496,Z496⟩,⟨(R Z1411 u123 123),Z5740,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨(R u48 Z2255 48),Z6436,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R (R Z3260 u123 123) u125 125),Z7491,(R (R Z3260 u123 123) u125 125),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5198,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1628 32),Z5848,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2428 112),Z6676,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3510,Z7612,Z3510,Z3510⟩⟩,⟨⟨(R Z933 u81 81),Z5387,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1818,Z6044,Z1818,Z1818⟩,⟨Z2674,(R Z6876 u123 123),Z2674,Z2674⟩,⟨Z3824,(R Z7828 u123 123),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3875,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z988 u81 81),Z5423,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1866 u104 104),(R Z6094 u123 123),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R Z2757 u50 50) u53 53),Z6946,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z267,Z4874,Z267,Z267⟩,⟨(R u71 Z1188 71),Z5603,(R u71 Z1188 71),(R u71 Z1188 71)⟩,⟨Z2136,Z6322,Z2136,Z2136⟩,⟨Z3006,(R Z7331 u125 125),Z3006,Z3006⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5069,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u89 Z1497 89),Z5775,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2317,Z6534,Z2317,Z2317⟩,⟨Z3339,(R Z7530 u125 125),Z3339,Z3339⟩⟩,⟨⟨Z720,Z5271,Z720,Z720⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5870,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2476 112),(R Z6778 u125 125),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3620,(R Z7671 u123 123),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4628,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1030,Z5479,Z1030,Z1030⟩,⟨Z1930,Z6198,Z1930,Z1930⟩,⟨Z2786,(R Z6969 u123 123),Z2786,Z2786⟩⟩,⟨⟨(R u71 Z331 71),Z4921,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5686,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2189,Z6362,Z2189,Z2189⟩,⟨(R Z3103 u123 123),Z7406,(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨Z590,Z5137,Z590,Z590⟩,⟨(R u96 Z1546 96),Z5801,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2350 48),Z6580,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3430,(R Z7551 u125 125),Z3430,Z3430⟩⟩,⟨⟨Z773,Z5312,Z773,Z773⟩,⟨Z1756,Z5974,Z1756,Z1756⟩,⟨(R u113 Z2551 113),Z6808,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3668,(R Z7758 u125 125),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z175,Z4751,Z175,Z175⟩,⟨(R (R Z1091 u69 69) u81 81),Z5526,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R Z1971 u104 104),Z6240,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2834,(R Z7015 u125 125),Z2834,Z2834⟩⟩,⟨⟨(R Z374 u7 7),Z5001,(R Z374 u7 7),(R Z374 u7 7)⟩,⟨(R u122 Z1351 122),Z5716,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨Z2230,Z6402,Z2230,Z2230⟩,⟨(R u122 Z3201 122),(R Z7460 u125 125),(R u122 Z3201 122),(R u122 Z3201 122)⟩⟩,⟨⟨(R u5 Z632 5),Z5177,(R u5 Z632 5),(R u5 Z632 5)⟩,⟨(R u32 Z1582 32),Z5826,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2388 112),(R Z6628 u125 125),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3467,Z7591,Z3467,Z3467⟩⟩,⟨⟨Z920,Z5369,Z920,Z920⟩,⟨Z1798,Z6012,Z1798,Z1798⟩,⟨Z2645,Z6842,Z2645,Z2645⟩,⟨Z3760,(R (R Z7796 u123 123) u125 125),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z191,Z4804,Z191,Z191⟩,⟨Z1139,Z5558,Z1139,Z1139⟩,⟨(R Z2024 u104 104),Z6280,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 (R u49 Z2907 49) 57),(R Z7237 u125 125),(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩⟩,⟨⟨Z500,Z5046,Z500,Z500⟩,⟨(R u32 Z1426 32),Z5744,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2273 112),(R Z6448 u125 125),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7499 u123 123),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z678,Z5211,Z678,Z678⟩,⟨(R u32 Z1636 32),Z5852,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2432 112),(R Z6696 u123 123),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3531,(R Z7621 u123 123),Z3531,Z3531⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5393,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1825,Z6052,Z1825,Z1825⟩,⟨Z2678,Z6905,Z2678,Z2678⟩,⟨Z3829,(R (R Z7842 u123 123) u125 125),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3879,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z995,Z5453,Z995,Z995⟩,⟨Z1871,Z6170,Z1871,Z1871⟩,⟨Z2770,Z6952,Z2770,Z2770⟩⟩,⟨⟨Z287,Z4899,Z287,Z287⟩,⟨(R u71 Z1194 71),Z5631,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨Z2164,Z6330,Z2164,Z2164⟩,⟨(R u57 Z3015 57),Z7354,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z546,Z5077,Z546,Z546⟩,⟨Z1506,Z5779,Z1506,Z1506⟩,⟨Z2330,Z6542,Z2330,Z2330⟩,⟨Z3357,(R Z7537 u123 123),Z3357,Z3357⟩⟩,⟨⟨Z737,Z5288,Z737,Z737⟩,⟨(R (R Z1733 u33 33) u50 50),Z5875,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2482 112),(R Z6792 u125 125),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3639,(R Z7680 u123 123),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4708,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1038 u88 88),Z5487,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1941,Z6208,Z1941,Z1941⟩,⟨Z2797,Z6974,Z2797,Z2797⟩⟩,⟨⟨(R u71 Z336 71),Z4940,(R u71 Z336 71),(R u71 Z336 71)⟩,⟨(R (R Z1330 u25 25) u58 58),Z5695,(R (R Z1330 u25 25) u58 58),(R (R Z1330 u25 25) u58 58)⟩,⟨Z2203,Z6372,Z2203,Z2203⟩,⟨(R u57 Z3111 57),Z7411,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z611,Z5144,Z611,Z611⟩,⟨(R u96 Z1556 96),Z5808,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2360 48),(R Z6596 u123 123),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3437,(R Z7560 u125 125),Z3437,Z3437⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5334,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1760,Z5982,Z1760,Z1760⟩,⟨(R u113 Z2555 113),Z6813,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3680,(R Z7765 u125 125),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z179,Z4763,Z179,Z179⟩,⟨Z1101,Z5536,Z1101,Z1101⟩,⟨Z1977,Z6248,Z1977,Z1977⟩,⟨Z2838,Z7022,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z380 71),Z5014,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨Z1380,Z5726,Z1380,Z1380⟩,⟨(R Z2238 u123 123),Z6414,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3222,(R Z7473 u125 125),Z3222,Z3222⟩⟩,⟨⟨Z647,Z5184,Z647,Z647⟩,⟨(R u96 Z1602 96),Z5830,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2403 48),(R Z6646 u123 123),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3495,(R Z7596 u125 125),Z3495,Z3495⟩⟩,⟨⟨Z924,Z5374,Z924,Z924⟩,⟨Z1808,(R Z6024 u123 123),Z1808,Z1808⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6855 u125 125),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3764,(R Z7807 u125 125),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z200 1) 5),Z4843,(R u5 (R u1 Z200 1) 5),(R u5 (R u1 Z200 1) 5)⟩,⟨(R Z1143 u88 88),Z5563,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u48 Z2039 48),Z6294,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u122 Z2988 122),(R Z7264 u125 125),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z504,Z5055,Z504,Z504⟩,⟨(R u96 Z1440 96),Z5748,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2280 112),Z6460,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7505,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z692,Z5230,Z692,Z692⟩,⟨(R u96 Z1644 96),Z5857,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2436 112),Z6716,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3569,(R Z7629 u125 125),Z3569,Z3569⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5405,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1839,Z6064,Z1839,Z1839⟩,⟨(R u113 Z2713 113),Z6927,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3884,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1005,Z5464,Z1005,Z1005⟩,⟨Z1900,Z6178,Z1900,Z1900⟩,⟨Z2776,(R Z6958 u125 125),Z2776,Z2776⟩⟩,⟨⟨Z291,Z4903,Z291,Z291⟩,⟨(R u32 Z1210 32),Z5659,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2169,(R Z6342 u123 123),Z2169,Z2169⟩,⟨(R Z3074 u58 58),Z7377,(R Z3074 u58 58),(R Z3074 u58 58)⟩⟩,⟨⟨Z558,Z5092,Z558,Z558⟩,⟨(R u32 Z1522 32),Z5784,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2339,Z6556,Z2339,Z2339⟩,⟨Z3394,Z7541,Z3394,Z3394⟩⟩,⟨⟨Z747,Z5302,Z747,Z747⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z5951 u125 125),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2507 113),Z6798,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3645,(R (R Z7687 u123 123) u125 125),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z160,Z4732,Z160,Z160⟩,⟨Z1044,Z5501,Z1044,Z1044⟩,⟨Z1955,Z6218,Z1955,Z1955⟩,⟨Z2817,(R Z6981 u125 125),Z2817,Z2817⟩⟩,⟨⟨(R u71 Z346 71),Z4948,(R u71 Z346 71),(R u71 Z346 71)⟩,⟨(R u122 (R u89 Z1337 89) 122),Z5704,(R u122 (R u89 Z1337 89) 122),(R u122 (R u89 Z1337 89) 122)⟩,⟨Z2208,Z6382,Z2208,Z2208⟩,⟨(R u57 Z3118 57),Z7424,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z617,Z5148,Z617,Z617⟩,⟨(R u96 Z1560 96),Z5812,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2364 48),Z6604,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3454,Z7568,Z3454,Z3454⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5342,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1765,Z5994,Z1765,Z1765⟩,⟨(R u113 Z2602 113),Z6821,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3715,(R Z7780 u123 123),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z183,Z4773,Z183,Z183⟩,⟨Z1114,Z5540,Z1114,Z1114⟩,⟨Z2015,Z6262,Z2015,Z2015⟩,⟨Z2864,(R Z7030 u125 125),Z2864,Z2864⟩⟩,⟨⟨Z472,Z5020,Z472,Z472⟩,⟨(R u89 Z1389 89),Z5731,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R u48 Z2243 48),Z6424,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3234,(R Z7482 u125 125),Z3234,Z3234⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5191,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1606 96),Z5834,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2408 48),Z6656,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3501,Z7606,Z3501,Z3501⟩⟩,⟨⟨Z928,Z5378,Z928,Z928⟩,⟨Z1813,Z6036,Z1813,Z1813⟩,⟨Z2664,(R Z6867 u123 123),Z2664,Z2664⟩,⟨Z3800,(R Z7821 u123 123),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z213 1) 5),Z4859,(R u5 (R u1 Z213 1) 5),(R u5 (R u1 Z213 1) 5)⟩,⟨Z1148,Z5576,Z1148,Z1148⟩,⟨(R u48 Z2048 48),Z6302,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u122 (R Z2994 u121 121) 122),(R Z7277 u125 125),(R u122 (R Z2994 u121 121) 122),(R u122 (R Z2994 u121 121) 122)⟩⟩,⟨⟨(R Z508 u73 73),Z5060,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u96 Z1450 96),Z5757,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2287 112),Z6468,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3318,(R Z7510 u123 123),Z3318,Z3318⟩⟩,⟨⟨Z697,Z5257,Z697,Z697⟩,⟨(R u96 Z1650 96),Z5862,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2458 48),Z6726,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3579,(R Z7650 u123 123),Z3579,Z3579⟩⟩,⟨⟨Z970,Z5409,Z970,Z970⟩,⟨Z1847,Z6072,Z1847,Z1847⟩,⟨(R u113 Z2726 113),Z6934,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z983 u81 81),Z5416,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1858,Z6084,Z1858,Z1858⟩,⟨Z2750,Z6942,Z2750,Z2750⟩⟩,⟨⟨Z261,Z4866,Z261,Z261⟩,⟨Z1185,Z5585,Z1185,Z1185⟩,⟨(R (R Z2133 u73 73) u121 121),Z6316,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R u57 Z3000 57),(R Z7306 u125 125),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z519,Z5066,Z519,Z519⟩,⟨Z1475,Z5765,Z1475,Z1475⟩,⟨Z2313,(R Z6488 u123 123),Z2313,Z2313⟩,⟨Z3333,Z7526,Z3333,Z3333⟩⟩,⟨⟨Z707,Z5265,Z707,Z707⟩,⟨(R u96 (R Z1658 u88 88) 96),Z5867,(R u96 (R Z1658 u88 88) 96),(R u96 (R Z1658 u88 88) 96)⟩,⟨(R u112 Z2472 112),Z6769,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3617,Z7661,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4536,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1019,Z5476,Z1019,Z1019⟩,⟨(R Z1922 u69 69),Z6188,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2783,Z6965,Z2783,Z2783⟩⟩,⟨⟨(R Z296 u69 69),Z4915,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u32 Z1221 32),Z5679,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u122 Z2179 122),Z6352,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u122 Z3093 122),Z7399,(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩,⟨⟨Z565,Z5117,Z565,Z565⟩,⟨(R u32 Z1533 32),Z5792,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2346 u125 125),Z6572,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3422,Z7547,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z765 71),Z5308,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1753,Z5966,Z1753,Z1753⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),(R Z6804 u123 123),(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩,⟨Z3656,(R Z7752 u123 123),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z172,Z4745,Z172,Z172⟩,⟨Z1077,Z5506,Z1077,Z1077⟩,⟨Z1960,Z6234,Z1960,Z1960⟩,⟨Z2823,(R Z7008 u125 125),Z2823,Z2823⟩⟩,⟨⟨(R u71 (R Z352 u69 69) 71),Z4969,(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨(R u122 (R u89 Z1342 89) 122),Z5713,(R u122 (R u89 Z1342 89) 122),(R u122 (R u89 Z1342 89) 122)⟩,⟨Z2224,(R Z6396 u123 123),Z2224,Z2224⟩,⟨(R Z3181 u58 58),(R Z7451 u123 123),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨(R u5 Z626 5),Z5160,(R u5 Z626 5),(R u5 Z626 5)⟩,⟨(R u32 Z1577 32),Z5823,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2385 112),(R Z6622 u123 123),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3462,(R Z7576 u123 123),Z3462,Z3462⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5362,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6004,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2617 113),(R Z6828 u125 125),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3756,(R Z7790 u125 125),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z188,Z4789,Z188,Z188⟩,⟨Z1130,Z5550,Z1130,Z1130⟩,⟨(R u71 Z2021 71),Z6270,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z7214 u125 125),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z497,Z5037,Z497,Z497⟩,⟨(R u32 Z1419 32),Z5741,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2259 48),(R Z6442 u123 123),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3261 u125 125),Z7492,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z671,Z5202,Z671,Z671⟩,⟨(R u32 Z1629 32),Z5849,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2429 112),(R Z6684 u123 123),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3512,(R Z7616 u123 123),Z3512,Z3512⟩⟩,⟨⟨(R Z934 u81 81),Z5388,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1819,Z6046,Z1819,Z1819⟩,⟨Z2675,(R Z6877 u125 125),Z2675,Z2675⟩,⟨Z3825,(R Z7829 u125 125),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3876,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z989,Z5427,Z989,Z989⟩,⟨(R Z1867 u104 104),(R Z6096 u123 123),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R (R Z2759 u50 50) u53 53),Z6947,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z284,Z4875,Z284,Z284⟩,⟨(R u71 Z1190 71),Z5610,(R u71 Z1190 71),(R u71 Z1190 71)⟩,⟨Z2145,Z6324,Z2145,Z2145⟩,⟨Z3009,Z7336,Z3009,Z3009⟩⟩,⟨⟨Z543,Z5070,Z543,Z543⟩,⟨(R u89 Z1498 89),Z5776,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2319,Z6536,Z2319,Z2319⟩,⟨Z3341,Z7531,Z3341,Z3341⟩⟩,⟨⟨Z721,Z5272,Z721,Z721⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5871,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2477 112),Z6781,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3632,(R Z7672 u125 125),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4632,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1031,Z5480,Z1031,Z1031⟩,⟨Z1931,Z6200,Z1931,Z1931⟩,⟨Z2787,(R Z6970 u125 125),Z2787,Z2787⟩⟩,⟨⟨(R u71 Z332 71),Z4926,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5692,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2193,Z6366,Z2193,Z2193⟩,⟨(R u57 Z3106 57),Z7407,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z591,Z5138,Z591,Z591⟩,⟨(R u96 Z1547 96),Z5803,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2351 48),Z6584,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3433,(R Z7555 u123 123),Z3433,Z3433⟩⟩,⟨⟨Z777,Z5318,Z777,Z777⟩,⟨Z1757,Z5976,Z1757,Z1757⟩,⟨(R u113 Z2552 113),Z6810,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3672,(R Z7761 u123 123),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z176,Z4752,Z176,Z176⟩,⟨(R (R Z1093 u69 69) u81 81),Z5529,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R Z1972 u104 104),Z6242,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2835,Z7017,Z2835,Z2835⟩⟩,⟨⟨(R Z377 u7 7),Z5002,(R Z377 u7 7),(R Z377 u7 7)⟩,⟨(R u122 Z1353 122),Z5720,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨Z2233,Z6404,Z2233,Z2233⟩,⟨(R u122 Z3202 122),(R Z7466 u123 123),(R u122 Z3202 122),(R u122 Z3202 122)⟩⟩,⟨⟨(R u5 Z633 5),Z5178,(R u5 Z633 5),(R u5 Z633 5)⟩,⟨(R u96 Z1599 96),Z5827,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2389 112),Z6632,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3488,Z7592,Z3488,Z3488⟩⟩,⟨⟨Z921,Z5370,Z921,Z921⟩,⟨Z1799,Z6014,Z1799,Z1799⟩,⟨Z2646,(R Z6846 u123 123),Z2646,Z2646⟩,⟨Z3761,(R Z7801 u123 123),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z192,Z4812,Z192,Z192⟩,⟨Z1140,Z5560,Z1140,Z1140⟩,⟨(R u48 Z2032 48),(R Z6288 u123 123),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u57 (R u49 Z2910 49) 57),(R Z7255 u123 123),(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨Z501,Z5051,Z501,Z501⟩,⟨(R u32 Z1430 32),Z5745,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2274 112),Z6454,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7500 u125 125),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z679,Z5217,Z679,Z679⟩,⟨(R u32 Z1638 32),Z5853,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2433 112),(R Z6700 u125 125),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3533,(R Z7625 u123 123),Z3533,Z3533⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5394,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1827,Z6054,Z1827,Z1827⟩,⟨Z2679,Z6912,Z2679,Z2679⟩,⟨Z3830,(R (R Z7848 u123 123) u125 125),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3880,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z997,Z5459,Z997,Z997⟩,⟨(R u5 Z1875 5),Z6172,(R u5 Z1875 5),(R u5 Z1875 5)⟩,⟨Z2773,Z6953,Z2773,Z2773⟩⟩,⟨⟨Z288,Z4900,Z288,Z288⟩,⟨(R Z1196 u88 88),Z5648,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u122 Z2165 122),Z6332,(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨Z3018,Z7370,Z3018,Z3018⟩⟩,⟨⟨Z547,Z5078,Z547,Z547⟩,⟨(R u89 Z1509 89),Z5780,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨Z2332,Z6544,Z2332,Z2332⟩,⟨Z3359,(R Z7538 u125 125),Z3359,Z3359⟩⟩,⟨⟨Z740,Z5293,Z740,Z740⟩,⟨(R (R Z1734 u2 2) u33 33),Z5879,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2483 112),Z6794,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3641,(R Z7681 u125 125),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z141,Z4716,Z141,Z141⟩,⟨(R Z1040 u88 88),Z5493,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1943,Z6210,Z1943,Z1943⟩,⟨Z2807,Z6975,Z2807,Z2807⟩⟩,⟨⟨(R u71 Z343 71),Z4942,(R u71 Z343 71),(R u71 Z343 71)⟩,⟨(R Z1333 u58 58),Z5697,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨Z2204,Z6374,Z2204,Z2204⟩,⟨(R u57 Z3112 57),Z7417,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z613,Z5145,Z613,Z613⟩,⟨(R u96 Z1557 96),Z5809,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2361 48),(R Z6598 u125 125),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3439,(R Z7562 u123 123),Z3439,Z3439⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5336,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1761,Z5984,Z1761,Z1761⟩,⟨(R u122 (R u113 Z2556 113) 122),(R Z6816 u123 123),(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩,⟨Z3708,(R (R Z7768 u123 123) u125 125),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z180,Z4767,Z180,Z180⟩,⟨Z1102,Z5537,Z1102,Z1102⟩,⟨Z1978,Z6254,Z1978,Z1978⟩,⟨Z2840,(R Z7025 u123 123),Z2840,Z2840⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z5015,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1381 u25 25),Z5727,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R Z2239 u123 123),Z6416,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3225,(R Z7477 u123 123),Z3225,Z3225⟩⟩,⟨⟨Z648,Z5185,Z648,Z648⟩,⟨(R u96 Z1603 96),Z5831,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2404 48),(R Z6648 u123 123),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3496,(R Z7603 u123 123),Z3496,Z3496⟩⟩,⟨⟨Z925,Z5375,Z925,Z925⟩,⟨Z1809,(R Z6026 u125 125),Z1809,Z1809⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6861 u123 123),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3793,(R Z7810 u123 123),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z4848,(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨(R Z1144 u88 88),Z5572,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u48 Z2044 48),Z6296,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u122 Z2991 122),(R Z7270 u123 123),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z505,Z5056,Z505,Z505⟩,⟨(R u96 Z1444 96),Z5749,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2281 112),Z6462,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7506,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z693,Z5236,Z693,Z693⟩,⟨(R u96 Z1646 96),Z5858,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2437 112),Z6717,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3572,(R (R Z7632 u123 123) u125 125),Z3572,Z3572⟩⟩,⟨⟨Z967,Z5406,Z967,Z967⟩,⟨Z1843,Z6066,Z1843,Z1843⟩,⟨(R u113 Z2714 113),(R Z6931 u125 125),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3885,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1014,Z5469,Z1014,Z1014⟩,⟨Z1905,Z6180,Z1905,Z1905⟩,⟨Z2779,Z6959,Z2779,Z2779⟩⟩,⟨⟨Z292,Z4904,Z292,Z292⟩,⟨(R u32 Z1215 32),Z5662,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u122 Z2170 122),(R Z6344 u123 123),(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R Z3075 u58 58),Z7378,(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨(R Z559 u73 73),Z5097,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R u32 Z1523 32),Z5785,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2342 u125 125),(R Z6564 u123 123),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3395,Z7542,Z3395,Z3395⟩⟩,⟨⟨(R Z748 u7 7),Z5303,(R Z748 u7 7),(R Z748 u7 7)⟩,⟨Z1749,Z5954,Z1749,Z1749⟩,⟨(R u113 Z2509 113),Z6799,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3649,(R Z7739 u123 123),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z161,Z4733,Z161,Z161⟩,⟨(R u5 Z1045 5),Z5502,(R u5 Z1045 5),(R u5 Z1045 5)⟩,⟨Z1956,Z6220,Z1956,Z1956⟩,⟨Z2819,Z6993,Z2819,Z2819⟩⟩,⟨⟨(R u71 (R Z347 u69 69) 71),Z4951,(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨(R u89 Z1338 89),Z5706,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2209,Z6384,Z2209,Z2209⟩,⟨Z3121,Z7425,Z3121,Z3121⟩⟩,⟨⟨Z618,Z5150,Z618,Z618⟩,⟨(R u96 Z1561 96),Z5813,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2375 112),Z6606,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3455,Z7570,Z3455,Z3455⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5353,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1770,Z5996,Z1770,Z1770⟩,⟨(R u113 Z2604 113),Z6822,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3719,(R Z7781 u125 125),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z184,Z4774,Z184,Z184⟩,⟨Z1119,Z5541,Z1119,Z1119⟩,⟨(R u71 Z2016 71),Z6264,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2865,(R (R Z7036 u123 123) u125 125),Z2865,Z2865⟩⟩,⟨⟨Z475,Z5025,Z475,Z475⟩,⟨(R u89 Z1397 89),Z5733,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u48 Z2248 48),Z6426,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3235,(R Z7484 u123 123),Z3235,Z3235⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5192,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1607 96),Z5835,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2409 48),Z6660,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3503,Z7608,Z3503,Z3503⟩⟩,⟨⟨(R Z930 u81 81),Z5379,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1814,Z6038,Z1814,Z1814⟩,⟨Z2670,(R Z6868 u125 125),Z2670,Z2670⟩,⟨Z3813,(R Z7822 u125 125),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z247,Z4861,Z247,Z247⟩,⟨Z1152,Z5580,Z1152,Z1152⟩,⟨(R u48 Z2050 48),Z6304,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u122 (R Z2995 u121 121) 122),(R Z7281 u123 123),(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨(R Z509 u73 73),Z5062,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u96 Z1451 96),Z5758,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2292,Z6472,Z2292,Z2292⟩,⟨Z3322,(R Z7511 u125 125),Z3322,Z3322⟩⟩,⟨⟨Z702,Z5258,Z702,Z702⟩,⟨(R u96 Z1651 96),Z5863,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2461 48),(R Z6729 u123 123),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3613,(R Z7651 u125 125),Z3613,Z3613⟩⟩,⟨⟨Z971,Z5411,Z971,Z971⟩,⟨Z1848,Z6074,Z1848,Z1848⟩,⟨(R Z2731 u125 125),Z6936,(R Z2731 u125 125),(R Z2731 u125 125)⟩,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3873,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z985 u81 81),Z5417,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1860,Z6086,Z1860,Z1860⟩,⟨Z2754,(R Z6944 u123 123),Z2754,Z2754⟩⟩,⟨⟨Z262,Z4867,Z262,Z262⟩,⟨(R u71 Z1186 71),Z5586,(R u71 Z1186 71),(R u71 Z1186 71)⟩,⟨(R (R Z2134 u73 73) u121 121),Z6318,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R u57 Z3002 57),Z7316,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z522,Z5067,Z522,Z522⟩,⟨Z1482,Z5767,Z1482,Z1482⟩,⟨Z2314,(R Z6490 u125 125),Z2314,Z2314⟩,⟨Z3335,Z7527,Z3335,Z3335⟩⟩,⟨⟨Z715,Z5266,Z715,Z715⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5868,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2473 112),Z6772,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3618,(R Z7665 u123 123),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4572,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1023,Z5477,Z1023,Z1023⟩,⟨(R Z1923 u69 69),Z6194,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2784,Z6966,Z2784,Z2784⟩⟩,⟨⟨(R Z297 u69 69),Z4916,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u89 Z1281 89),Z5681,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u122 Z2182 122),Z6354,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u122 Z3094 122),Z7401,(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩,⟨⟨Z567,Z5128,Z567,Z567⟩,⟨(R u32 Z1534 32),Z5794,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2347 u125 125),Z6574,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3427,Z7548,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z767 71),Z5309,(R u71 Z767 71),(R u71 Z767 71)⟩,⟨Z1754,Z5968,Z1754,Z1754⟩,⟨(R u113 Z2549 113),(R Z6805 u125 125),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3658,(R Z7753 u125 125),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z173,Z4746,Z173,Z173⟩,⟨Z1083,Z5507,Z1083,Z1083⟩,⟨Z1969,Z6236,Z1969,Z1969⟩,⟨Z2832,Z7009,Z2832,Z2832⟩⟩,⟨⟨Z353,Z4981,Z353,Z353⟩,⟨(R u122 (R u89 Z1343 89) 122),Z5714,(R u122 (R u89 Z1343 89) 122),(R u122 (R u89 Z1343 89) 122)⟩,⟨Z2226,(R Z6398 u125 125),Z2226,Z2226⟩,⟨Z3182,(R Z7452 u125 125),Z3182,Z3182⟩⟩,⟨⟨(R u5 Z627 5),Z5164,(R u5 Z627 5),(R u5 Z627 5)⟩,⟨(R u32 Z1578 32),Z5824,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2386 112),(R Z6624 u123 123),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3463,(R Z7577 u125 125),Z3463,Z3463⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5363,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1796,Z6006,Z1796,Z1796⟩,⟨(R Z2626 u123 123),Z6840,(R Z2626 u123 123),(R Z2626 u123 123)⟩,⟨Z3758,(R Z7792 u123 123),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z189,Z4794,Z189,Z189⟩,⟨Z1131,Z5555,Z1131,Z1131⟩,⟨(R u71 Z2022 71),Z6272,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z7226 u125 125),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z498,Z5042,Z498,Z498⟩,⟨(R u32 Z1420 32),Z5742,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2261 48),(R Z6444 u123 123),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3262 u123 123),Z7494,(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨Z676,Z5203,Z676,Z676⟩,⟨(R u32 Z1632 32),Z5850,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2430 112),(R Z6686 u125 125),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3521,(R Z7617 u125 125),Z3521,Z3521⟩⟩,⟨⟨Z936,Z5389,Z936,Z936⟩,⟨Z1821,Z6048,Z1821,Z1821⟩,⟨Z2676,(R (R Z6883 u123 123) u125 125),Z2676,Z2676⟩,⟨Z3827,(R Z7835 u123 123),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3877,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z992,Z5430,Z992,Z992⟩,⟨(R Z1869 u104 104),(R Z6098 u125 125),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2764,Z6949,Z2764,Z2764⟩⟩,⟨⟨Z285,Z4889,Z285,Z285⟩,⟨(R u71 Z1191 71),Z5621,(R u71 Z1191 71),(R u71 Z1191 71)⟩,⟨(R Z2159 u58 58),Z6326,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u57 Z3011 57),(R Z7341 u123 123),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z544,Z5071,Z544,Z544⟩,⟨(R u89 Z1503 89),Z5777,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2326,Z6538,Z2326,Z2326⟩,⟨Z3351,Z7532,Z3351,Z3351⟩⟩,⟨⟨Z723,Z5280,Z723,Z723⟩,⟨Z1712,Z5872,Z1712,Z1712⟩,⟨(R u112 Z2479 112),Z6786,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3633,(R Z7676 u123 123),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4676,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1036 u88 88),Z5484,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1934,Z6202,Z1934,Z1934⟩,⟨Z2795,Z6972,Z2795,Z2795⟩⟩,⟨⟨(R u71 Z333 71),Z4927,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5693,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2201,Z6368,Z2201,Z2201⟩,⟨Z3108,(R Z7409 u123 123),Z3108,Z3108⟩⟩,⟨⟨Z593,Z5141,Z593,Z593⟩,⟨(R u96 Z1548 96),Z5805,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2352 48),Z6588,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3434,(R Z7556 u125 125),Z3434,Z3434⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5329,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1758,Z5978,Z1758,Z1758⟩,⟨(R u122 (R u113 Z2553 113) 122),Z6811,(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩,⟨Z3675,(R Z7762 u125 125),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z177,Z4757,Z177,Z177⟩,⟨(R (R Z1094 u69 69) u81 81),Z5531,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R Z1974 u104 104),Z6244,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2836,(R Z7020 u123 123),Z2836,Z2836⟩⟩,⟨⟨(R Z378 u7 7),Z5007,(R Z378 u7 7),(R Z378 u7 7)⟩,⟨Z1360,Z5721,Z1360,Z1360⟩,⟨(R Z2236 u123 123),Z6410,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u122 Z3203 122),(R Z7467 u125 125),(R u122 Z3203 122),(R u122 Z3203 122)⟩⟩,⟨⟨Z634,Z5182,Z634,Z634⟩,⟨(R u96 Z1600 96),Z5828,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2390 112),Z6636,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3489,Z7593,Z3489,Z3489⟩⟩,⟨⟨Z922,Z5372,Z922,Z922⟩,⟨Z1800,Z6016,Z1800,Z1800⟩,⟨Z2647,(R Z6847 u125 125),Z2647,Z2647⟩,⟨Z3762,(R Z7802 u125 125),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z193,Z4828,Z193,Z193⟩,⟨Z1141,Z5561,Z1141,Z1141⟩,⟨(R u48 Z2035 48),(R Z6290 u125 125),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u122 Z2984 122),(R Z7256 u125 125),(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z502,Z5053,Z502,Z502⟩,⟨(R u32 Z1431 32),Z5746,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2275 112),Z6456,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7502,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z680,Z5218,Z680,Z680⟩,⟨(R u32 Z1642 32),Z5855,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2434 112),(R (R Z6710 u123 123) u125 125),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3564,(R Z7626 u125 125),Z3564,Z3564⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5396,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1828,Z6056,Z1828,Z1828⟩,⟨Z2680,(R Z6915 u123 123),Z2680,Z2680⟩,⟨Z3831,(R (R Z7851 u123 123) u125 125),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3881,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z999,Z5460,Z999,Z999⟩,⟨(R (R Z1892 u33 33) u53 53),Z6174,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2774,Z6955,Z2774,Z2774⟩⟩,⟨⟨Z289,Z4901,Z289,Z289⟩,⟨(R u32 Z1203 32),Z5649,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2167,Z6334,Z2167,Z2167⟩,⟨Z3052,(R Z7375 u123 123),Z3052,Z3052⟩⟩,⟨⟨Z548,Z5083,Z548,Z548⟩,⟨(R Z1516 u125 125),Z5781,(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨Z2334,Z6548,Z2334,Z2334⟩,⟨Z3392,Z7539,Z3392,Z3392⟩⟩,⟨⟨(R Z745 u7 7),Z5298,(R Z745 u7 7),(R Z745 u7 7)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5922,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 (R Z2487 u104 104) 112),Z6796,(R u112 (R Z2487 u104 104) 112),(R u112 (R Z2487 u104 104) 112)⟩,⟨Z3642,(R Z7683 u123 123),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z158,Z4720,Z158,Z158⟩,⟨(R Z1041 u88 88),Z5494,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1948,Z6212,Z1948,Z1948⟩,⟨(R (R Z2810 u51 51) u53 53),Z6976,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R u71 Z344 71),Z4946,(R u71 Z344 71),(R u71 Z344 71)⟩,⟨(R u89 Z1335 89),Z5701,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2205,Z6378,Z2205,Z2205⟩,⟨Z3115,(R Z7421 u123 123),Z3115,Z3115⟩⟩,⟨⟨Z614,Z5146,Z614,Z614⟩,⟨(R u96 Z1558 96),Z5810,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2362 48),(R Z6600 u125 125),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3451,(R Z7563 u125 125),Z3451,Z3451⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5337,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1762,Z5990,Z1762,Z1762⟩,⟨(R u122 (R u113 Z2557 113) 122),(R Z6817 u125 125),(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩,⟨Z3710,(R Z7774 u123 123),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z181,Z4768,Z181,Z181⟩,⟨Z1105,Z5538,Z1105,Z1105⟩,⟨Z1989,Z6258,Z1989,Z1989⟩,⟨Z2841,(R Z7026 u125 125),Z2841,Z2841⟩⟩,⟨⟨Z459,Z5016,Z459,Z459⟩,⟨(R Z1383 u25 25),Z5728,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R Z2240 u123 123),Z6420,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3226,(R Z7478 u125 125),Z3226,Z3226⟩⟩,⟨⟨Z654,Z5186,Z654,Z654⟩,⟨(R u96 Z1604 96),Z5832,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2405 48),(R Z6650 u125 125),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3498,(R Z7604 u125 125),Z3498,Z3498⟩⟩,⟨⟨Z926,Z5376,Z926,Z926⟩,⟨Z1811,(R Z6028 u125 125),Z1811,Z1811⟩,⟨Z2662,(R Z6862 u125 125),Z2662,Z2662⟩,⟨Z3794,(R Z7811 u125 125),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z211 1) 5),Z4849,(R u5 (R u1 Z211 1) 5),(R u5 (R u1 Z211 1) 5)⟩,⟨(R Z1145 u88 88),Z5573,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u48 Z2045 48),Z6298,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u122 Z2992 122),(R Z7271 u125 125),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R Z506 u73 73),Z5057,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u96 Z1445 96),Z5751,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2285 112),Z6464,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7507,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z694,Z5242,Z694,Z694⟩,⟨(R u96 Z1647 96),Z5859,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2456 48),Z6719,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3577,Z7644,Z3577,Z3577⟩⟩,⟨⟨Z968,Z5407,Z968,Z968⟩,⟨Z1844,Z6068,Z1844,Z1844⟩,⟨(R u113 Z2719 113),Z6932,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨Z87,Z3886,Z87,Z87⟩,⟨Z1015,Z5470,Z1015,Z1015⟩,⟨Z1911,Z6182,Z1911,Z1911⟩,⟨Z2780,Z6961,Z2780,Z2780⟩⟩,⟨⟨Z293,Z4905,Z293,Z293⟩,⟨(R u32 Z1216 32),Z5668,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2171,(R Z6346 u125 125),Z2171,Z2171⟩,⟨Z3077,(R Z7381 u123 123),Z3077,Z3077⟩⟩,⟨⟨(R Z560 u73 73),Z5101,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u32 Z1530 32),Z5786,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2343,(R Z6566 u125 125),Z2343,Z2343⟩,⟨Z3397,(R Z7544 u123 123),Z3397,Z3397⟩⟩,⟨⟨(R Z749 u7 7),Z5304,(R Z749 u7 7),(R Z749 u7 7)⟩,⟨Z1750,Z5956,Z1750,Z1750⟩,⟨(R u113 Z2511 113),Z6800,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3651,(R Z7740 u125 125),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4734,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R (R Z1064 u17 17) u53 53),Z5503,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1957,(R Z6226 u123 123),Z1957,Z1957⟩,⟨Z2820,(R Z6999 u123 123),Z2820,Z2820⟩⟩,⟨⟨(R u71 (R Z348 u69 69) 71),Z4956,(R u71 (R Z348 u69 69) 71),(R u71 (R Z348 u69 69) 71)⟩,⟨(R u89 Z1339 89),Z5707,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨Z2212,Z6386,Z2212,Z2212⟩,⟨Z3158,Z7429,Z3158,Z3158⟩⟩,⟨⟨(R u5 Z620 5),Z5151,(R u5 Z620 5),(R u5 Z620 5)⟩,⟨(R u32 Z1574 32),Z5814,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2376 112),Z6608,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3456,Z7571,Z3456,Z3456⟩⟩,⟨⟨Z883,Z5357,Z883,Z883⟩,⟨(R (R Z1787 u3 3) u33 33),Z5998,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u113 Z2605 113),Z6823,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3722,(R Z7785 u123 123),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z185,Z4778,Z185,Z185⟩,⟨Z1121,Z5543,Z1121,Z1121⟩,⟨Z2017,Z6266,Z2017,Z2017⟩,⟨Z2866,(R Z7200 u123 123),Z2866,Z2866⟩⟩,⟨⟨Z478,Z5027,Z478,Z478⟩,⟨(R u89 Z1398 89),Z5738,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R u48 Z2249 48),Z6428,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3236,(R Z7485 u125 125),Z3236,Z3236⟩⟩,⟨⟨(R Z668 u69 69),Z5196,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1608 96),Z5836,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2410 48),(R Z6668 u123 123),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3505,(R Z7610 u123 123),Z3505,Z3505⟩⟩,⟨⟨(R Z931 u81 81),Z5381,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1815,Z6040,Z1815,Z1815⟩,⟨Z2671,(R Z6872 u123 123),Z2671,Z2671⟩,⟨Z3821,(R Z7825 u123 123),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u5 Z249 5),Z4862,(R u5 Z249 5),(R u5 Z249 5)⟩,⟨Z1159,Z5581,Z1159,Z1159⟩,⟨Z2083,Z6310,Z2083,Z2083⟩,⟨(R u122 (R Z2996 u121 121) 122),(R Z7282 u125 125),(R u122 (R Z2996 u121 121) 122),(R u122 (R Z2996 u121 121) 122)⟩⟩,⟨⟨(R Z510 u73 73),Z5063,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u96 Z1452 96),Z5759,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2295,Z6476,Z2295,Z2295⟩,⟨Z3326,Z7523,Z3326,Z3326⟩⟩,⟨⟨Z703,Z5261,Z703,Z703⟩,⟨(R u96 Z1653 96),Z5864,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2462 48),(R Z6730 u125 125),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3614,Z7652,Z3614,Z3614⟩⟩,⟨⟨Z972,Z5413,Z972,Z972⟩,⟨Z1852,Z6076,Z1852,Z1852⟩,⟨Z2734,Z6937,Z2734,Z2734⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3874,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨(R Z986 u81 81),Z5422,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z1865 u104 104),Z6088,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z6945 u125 125),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z263,Z4872,Z263,Z263⟩,⟨Z1187,Z5597,Z1187,Z1187⟩,⟨(R (R Z2135 u73 73) u121 121),Z6320,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z3005,(R Z7319 u125 125),Z3005,Z3005⟩⟩,⟨⟨Z531,Z5068,Z531,Z531⟩,⟨Z1486,Z5774,Z1486,Z1486⟩,⟨Z2315,(R Z6492 u125 125),Z2315,Z2315⟩,⟨Z3337,(R Z7529 u123 123),Z3337,Z3337⟩⟩,⟨⟨Z719,Z5267,Z719,Z719⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5869,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2475 112),(R Z6777 u123 123),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3619,(R Z7666 u125 125),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4620,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1025,Z5478,Z1025,Z1025⟩,⟨Z1924,Z6196,Z1924,Z1924⟩,⟨Z2785,Z6967,Z2785,Z2785⟩⟩,⟨⟨(R Z298 u69 69),Z4920,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5684,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2184,Z6356,Z2184,Z2184⟩,⟨Z3098,Z7404,Z3098,Z3098⟩⟩,⟨⟨Z588,Z5132,Z588,Z588⟩,⟨(R u32 Z1535 32),Z5798,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2349 48),Z6576,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3428,(R Z7550 u123 123),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z768 71),Z5311,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1755,Z5970,Z1755,Z1755⟩,⟨(R u122 (R u113 Z2550 113) 122),Z6806,(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩,⟨Z3665,(R Z7757 u123 123),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z174,Z4750,Z174,Z174⟩,⟨(R (R Z1089 u69 69) u81 81),Z5508,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1970,Z6238,Z1970,Z1970⟩,⟨Z2833,(R Z7014 u123 123),Z2833,Z2833⟩⟩,⟨⟨Z366,Z4992,Z366,Z366⟩,⟨(R u122 Z1348 122),Z5715,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨Z2228,(R Z6400 u125 125),Z2228,Z2228⟩,⟨(R Z3184 u58 58),(R Z7459 u123 123),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨Z628,Z5171,Z628,Z628⟩,⟨(R u32 Z1580 32),Z5825,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2387 112),(R Z6626 u125 125),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3465,Z7589,Z3465,Z3465⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5368,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1797,Z6008,Z1797,Z1797⟩,⟨Z2628,Z6841,Z2628,Z2628⟩,⟨Z3759,(R Z7793 u125 125),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z190,Z4803,Z190,Z190⟩,⟨Z1138,Z5557,Z1138,Z1138⟩,⟨(R u71 Z2023 71),Z6276,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 (R u49 Z2904 49) 57),(R Z7236 u123 123),(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩⟩,⟨⟨Z499,Z5043,Z499,Z499⟩,⟨(R u32 Z1425 32),Z5743,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2269 112),(R Z6446 u125 125),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3264,Z7496,Z3264,Z3264⟩⟩,⟨⟨Z677,Z5204,Z677,Z677⟩,⟨(R u32 Z1633 32),Z5851,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2431 112),(R Z6688 u125 125),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3528,Z7618,Z3528,Z3528⟩⟩,⟨⟨Z941,Z5391,Z941,Z941⟩,⟨Z1822,Z6050,Z1822,Z1822⟩,⟨Z2677,Z6903,Z2677,Z2677⟩,⟨Z3828,(R Z7836 u125 125),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3878,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z993,Z5433,Z993,Z993⟩,⟨(R Z1870 u104 104),(R Z6100 u125 125),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2769,Z6951,Z2769,Z2769⟩⟩,⟨⟨Z286,Z4893,Z286,Z286⟩,⟨(R u71 Z1193 71),Z5624,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R Z2162 u58 58),Z6328,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u57 Z3012 57),(R Z7342 u125 125),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z545,Z5072,Z545,Z545⟩,⟨(R u89 Z1504 89),Z5778,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2328,Z6540,Z2328,Z2328⟩,⟨Z3352,Z7535,Z3352,Z3352⟩⟩,⟨⟨Z736,Z5283,Z736,Z736⟩,⟨Z1723,Z5874,Z1723,Z1723⟩,⟨(R u112 Z2480 112),(R Z6791 u123 123),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3635,(R Z7677 u125 125),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4692,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1037 u88 88),Z5486,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1936,Z6206,Z1936,Z1936⟩,⟨Z2796,Z6973,Z2796,Z2796⟩⟩,⟨⟨(R u71 Z335 71),Z4932,(R u71 Z335 71),(R u71 Z335 71)⟩,⟨Z1307,Z5694,Z1307,Z1307⟩,⟨Z2202,Z6370,Z2202,Z2202⟩,⟨Z3109,(R Z7410 u125 125),Z3109,Z3109⟩⟩,⟨⟨Z600,Z5143,Z600,Z600⟩,⟨(R u96 Z1549 96),Z5807,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2359 48),(R Z6594 u123 123),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3436,(R Z7559 u123 123),Z3436,Z3436⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5330,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1759,Z5980,Z1759,Z1759⟩,⟨(R u113 Z2554 113),Z6812,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3677,(R Z7764 u123 123),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z178,Z4758,Z178,Z178⟩,⟨Z1095,Z5534,Z1095,Z1095⟩,⟨(R Z1976 u104 104),Z6246,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2837,(R Z7021 u125 125),Z2837,Z2837⟩⟩,⟨⟨Z379,Z5012,Z379,Z379⟩,⟨Z1377,Z5724,Z1377,Z1377⟩,⟨Z2237,Z6412,Z2237,Z2237⟩,⟨(R Z3208 u125 125),(R Z7472 u123 123),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨(R u5 Z638 5),Z5183,(R u5 Z638 5),(R u5 Z638 5)⟩,⟨(R u96 Z1601 96),Z5829,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2402 48),Z6640,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3491,(R Z7595 u123 123),Z3491,Z3491⟩⟩,⟨⟨Z923,Z5373,Z923,Z923⟩,⟨Z1801,(R Z6022 u123 123),Z1801,Z1801⟩,⟨Z2648,(R Z6854 u123 123),Z2648,Z2648⟩,⟨Z3763,(R Z7806 u123 123),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z4839,(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,⟨(R Z1142 u88 88),Z5562,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u48 Z2038 48),(R Z6292 u125 125),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u122 Z2985 122),(R Z7263 u123 123),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z503,Z5054,Z503,Z503⟩,⟨(R u32 Z1432 32),Z5747,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2279 112),Z6458,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7504,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z689,Z5221,Z689,Z689⟩,⟨(R u96 Z1643 96),Z5856,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2435 112),(R (R Z6712 u123 123) u125 125),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3566,(R Z7628 u123 123),Z3566,Z3566⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5404,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1834,Z6062,Z1834,Z1834⟩,⟨(R u113 Z2708 113),(R Z6916 u125 125),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3883,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1003,Z5463,Z1003,Z1003⟩,⟨Z1899,Z6176,Z1899,Z1899⟩,⟨Z2775,(R Z6957 u123 123),Z2775,Z2775⟩⟩,⟨⟨Z290,Z4902,Z290,Z290⟩,⟨(R u32 Z1209 32),Z5652,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u122 Z2168 122),Z6336,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R Z3073 u58 58),(R Z7376 u125 125),(R Z3073 u58 58),(R Z3073 u58 58)⟩⟩,⟨⟨Z557,Z5087,Z557,Z557⟩,⟨(R u32 Z1521 32),Z5782,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2336,Z6552,Z2336,Z2336⟩,⟨Z3393,Z7540,Z3393,Z3393⟩⟩,⟨⟨(R Z746 u7 7),Z5299,(R Z746 u7 7),(R Z746 u7 7)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5930,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2506 113),Z6797,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3644,(R Z7684 u125 125),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z159,Z4724,Z159,Z159⟩,⟨Z1042,Z5499,Z1042,Z1042⟩,⟨Z1950,Z6216,Z1950,Z1950⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6980 u123 123),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R u71 Z345 71),Z4947,(R u71 Z345 71),(R u71 Z345 71)⟩,⟨(R u89 Z1336 89),Z5702,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨Z2207,Z6380,Z2207,Z2207⟩,⟨(R u57 Z3117 57),(R Z7422 u125 125),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z616,Z5147,Z616,Z616⟩,⟨(R u96 Z1559 96),Z5811,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2363 48),Z6602,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3452,(R (R Z7566 u123 123) u125 125),Z3452,Z3452⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5339,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1763,Z5992,Z1763,Z1763⟩,⟨(R u113 Z2558 113),Z6819,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3713,(R Z7775 u125 125),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z182,Z4771,Z182,Z182⟩,⟨Z1112,Z5539,Z1112,Z1112⟩,⟨(R Z2001 u7 7),Z6260,(R Z2001 u7 7),(R Z2001 u7 7)⟩,⟨Z2843,(R Z7029 u123 123),Z2843,Z2843⟩⟩,⟨⟨Z471,Z5017,Z471,Z471⟩,⟨(R u89 Z1388 89),Z5730,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R Z2241 u123 123),Z6422,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3228,(R Z7481 u123 123),Z3228,Z3228⟩⟩,⟨⟨Z660,Z5189,Z660,Z660⟩,⟨(R u96 Z1605 96),Z5833,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2406 48),(R Z6652 u125 125),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3500,Z7605,Z3500,Z3500⟩⟩,⟨⟨Z927,Z5377,Z927,Z927⟩,⟨Z1812,Z6034,Z1812,Z1812⟩,⟨Z2663,Z6863,Z2663,Z2663⟩,⟨Z3799,(R (R Z7817 u123 123) u125 125),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z4854,(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,⟨(R Z1147 u88 88),Z5574,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u48 Z2047 48),Z6300,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u122 (R Z2993 u121 121) 122),(R Z7276 u123 123),(R u122 (R Z2993 u121 121) 122),(R u122 (R Z2993 u121 121) 122)⟩⟩,⟨⟨(R Z507 u73 73),Z5058,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u96 Z1446 96),Z5752,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2286 112),Z6466,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7508,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z695,Z5248,Z695,Z695⟩,⟨(R u96 Z1648 96),Z5861,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2457 48),Z6724,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3578,Z7648,Z3578,Z3578⟩⟩,⟨⟨Z969,Z5408,Z969,Z969⟩,⟨Z1846,Z6070,Z1846,Z1846⟩,⟨(R u113 Z2720 113),Z6933,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4236,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1017,Z5472,Z1017,Z1017⟩,⟨(R Z1919 u69 69),Z6184,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2781,Z6963,Z2781,Z2781⟩⟩,⟨⟨(R Z294 u69 69),Z4910,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u32 Z1218 32),Z5669,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u122 Z2172 122),(R Z6348 u125 125),(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R Z3078 u58 58),(R Z7382 u125 125),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨(R Z562 u73 73),Z5114,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u32 Z1531 32),Z5787,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2344 u125 125),(R Z6568 u125 125),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3399,(R Z7545 u125 125),Z3399,Z3399⟩⟩,⟨⟨(R u71 Z761 71),Z5305,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1751,Z5962,Z1751,Z1751⟩,⟨(R u113 Z2513 113),Z6801,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3652,(R Z7746 u123 123),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4740,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1070,Z5504,Z1070,Z1070⟩,⟨Z1958,(R Z6230 u125 125),Z1958,Z1958⟩,⟨Z2821,(R Z7000 u125 125),Z2821,Z2821⟩⟩,⟨⟨(R u71 (R Z349 u69 69) 71),Z4957,(R u71 (R Z349 u69 69) 71),(R u71 (R Z349 u69 69) 71)⟩,⟨(R u122 (R u89 Z1340 89) 122),Z5709,(R u122 (R u89 Z1340 89) 122),(R u122 (R u89 Z1340 89) 122)⟩,⟨Z2217,Z6388,Z2217,Z2217⟩,⟨(R Z3179 u58 58),(R Z7432 u123 123),(R Z3179 u58 58),(R Z3179 u58 58)⟩⟩,⟨⟨Z621,Z5152,Z621,Z621⟩,⟨(R u32 Z1575 32),Z5815,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2377 112),Z6612,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3458,Z7573,Z3458,Z3458⟩⟩,⟨⟨Z894,Z5359,Z894,Z894⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6000,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2613 113),Z6825,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3724,(R Z7786 u125 125),Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z186,Z4779,Z186,Z186⟩,⟨Z1127,Z5547,Z1127,Z1127⟩,⟨(R u71 Z2018 71),Z6267,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2867,(R Z7201 u125 125),Z2867,Z2867⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5028,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u89 Z1400 89),Z5739,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u48 Z2254 48),Z6432,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R (R Z3258 u123 123) u125 125),(R (R Z7488 u123 123) u125 125),(R (R Z3258 u123 123) u125 125),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5197,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1627 32),Z5837,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2411 48),(R Z6672 u125 125),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3506,(R Z7611 u125 125),Z3506,Z3506⟩⟩,⟨⟨(R Z932 u81 81),Z5386,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1817,Z6042,Z1817,Z1817⟩,⟨Z2672,(R Z6873 u125 125),Z2672,Z2672⟩,⟨Z3823,(R Z7826 u125 125),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u5 Z250 5),Z4863,(R u5 Z250 5),(R u5 Z250 5)⟩,⟨Z1161,Z5583,Z1161,Z1161⟩,⟨(R u57 Z2086 57),Z6312,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u122 (R Z2997 u121 121) 122),(R (R Z7292 u123 123) u125 125),(R u122 (R Z2997 u121 121) 122),(R u122 (R Z2997 u121 121) 122)⟩⟩,⟨⟨Z512,Z5064,Z512,Z512⟩,⟨(R u96 Z1458 96),Z5760,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2303,Z6480,Z2303,Z2303⟩,⟨Z3328,Z7524,Z3328,Z3328⟩⟩,⟨⟨Z705,Z5263,Z705,Z705⟩,⟨(R u96 Z1654 96),Z5865,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2465 48),(R Z6762 u123 123),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3615,(R Z7658 u123 123),Z3615,Z3615⟩⟩,⟨⟨Z979,Z5414,Z979,Z979⟩,⟨Z1853,Z6078,Z1853,Z1853⟩,⟨Z2748,Z6939,Z2748,Z2748⟩,Z3864⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34322 ok34322)
