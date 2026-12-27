import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s25427 : Store4 := (node (node (node (node (node (node (lf 188431) (lf 6862999530218191224862) (lf 188431) (lf 188431)) (node (lf 8120639529) (lf 909815644944941070) (lf 8120639529) (lf 8120639529)) (node (lf 17114587343) (lf 9002920913168100835342) (lf 17114587343) (lf 17114587343)) (node (lf 3178773) (lf 9224471026222716846154) (lf 3178773) (lf 3178773))) (node (node (lf 1253401) (lf 9298239969427482083368) (lf 1253401) (lf 1253401)) (node (lf 499769) (lf 747687708901818404) (lf 499769) (lf 499769)) (node (lf 16846282987) (lf 1098989367538040852) (lf 16846282987) (lf 16846282987)) (lf 3539277)) (node (node (lf 11678318759) (lf 9150539922645040398388) (lf 11678318759) (lf 11678318759)) (node (lf 44535388872717) (lf 141303753916498) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727597867061) (lf 882795691481792538) (lf 68727597867061) (lf 68727597867061)) (lf 5756068777307456864272)) (node (node (lf 96218744414351) (lf 9372062995410194464846) (lf 96218744414351) (lf 96218744414351)) (node (lf 16577716439) (lf 747675606019375118) (lf 16577716439) (lf 16577716439)) (node (lf 69827243499579) (lf 9224281854147646013476) (lf 69827243499579) (lf 69827243499579)) (lf 6420178592157042720796))) (node (node (node (lf 1207006483456327693) (lf 9371783745845017919518) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 67624193450011) (lf 127554154201108) (lf 67624193450011) (lf 67624193450011)) (node (lf 1810593) (lf 91262015422484) (lf 1810593) (lf 1810593)) (lf 3359007)) (node (node (lf 33537051025421) (lf 8855419034664868462636) (lf 33537051025421) (lf 33537051025421)) (node (lf 2105529) (lf 1157562554194542628) (lf 2105529) (lf 2105529)) (node (lf 16174915757) (lf 135247849275414) (lf 16174915757) (lf 16174915757)) (lf 3539297)) (node (node (lf 12416524453) (lf 9372062982216054931510) (lf 12416524453) (lf 12416524453)) (node (lf 14027448463) (lf 6124958620587021942796) (lf 14027448463) (lf 14027448463)) (node (lf 9298276040563618382004) (lf 93463991631898) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 8043555114444149587984)) (node (node (lf 7583703085) (lf 9298239996915272777818) (lf 7583703085) (lf 7583703085)) (node (lf 16711885001) (lf 1044913185855029262) (lf 16711885001) (lf 16711885001)) (node (lf 14020102025499227619420) (lf 909818389697478694) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 9297915703657241051164))) (node (node (node (lf 3154370575) (lf 8043555127638289121320) (lf 3154370575) (lf 3154370575)) (node (lf 4094009373) (lf 111061479538710) (lf 4094009373) (lf 4094009373)) (node (lf 2007269) (lf 130849265893396) (lf 2007269) (lf 2007269)) (lf 3326251)) (node (node (lf 86441664369572614550798350) (lf 9297996778346138517550) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 14430101705) (lf 1157532867782803498) (lf 14430101705) (lf 14430101705)) (node (lf 69826438324271) (lf 1098969576328445974) (lf 69826438324271) (lf 69826438324271)) (lf 3457393)) (node (node (lf 128655344124075) (lf 8855419042361449857082) (lf 128655344124075) (lf 128655344124075)) (node (lf 7583965201) (lf 765688905285681164) (lf 7583965201) (lf 7583965201)) (node (lf 140204444672183) (lf 135247849734170) (lf 140204444672183) (lf 140204444672183)) (lf 9372026932528314974224)) (node (node (lf 1532085) (lf 725157614727577612) (lf 1532085) (lf 1532085)) (node (lf 137453719216330) (lf 6272631653468280750094) (lf 137453719216330) (lf 137453719216330)) (node (lf 140204578889967) (lf 8560199070791429079082) (lf 140204578889967) (lf 140204578889967)) (lf 7527109337371195686940))) (node (node (node (lf 7674638256168252850316) (lf 8043618178033072422952) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4228309023) (lf 107762944606234) (lf 4228309023) (lf 4228309023)) (node (lf 132506789159081) (lf 1125991174495322132) (lf 132506789159081) (lf 132506789159081)) (lf 3195205)) (node (node (lf 160531650773029) (lf 9150548926545760272430) (lf 160531650773029) (lf 160531650773029)) (node (lf 15638012101) (lf 1157560357318737988) (lf 15638012101) (lf 15638012101)) (node (lf 1974385) (lf 1071967769371164694) (lf 1974385) (lf 1974385)) (lf 3187075)) (node (node (lf 12684992677) (lf 9372026963314640552008) (lf 12684992677) (lf 12684992677)) (node (lf 64327135158341) (lf 8781532961585907662860) (lf 64327135158341) (lf 64327135158341)) (node (lf 113643749955258445145505848) (lf 7231889378995314442276) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 9371765728147973521432)) (node (node (lf 16443154597) (lf 1157559254048997388) (lf 16443154597) (lf 16443154597)) (node (lf 16980353229) (lf 9224119712466432475150) (lf 16980353229) (lf 16980353229)) (node (lf 3252619) (lf 1044942872669470788) (lf 3252619) (lf 3252619)) (lf 9150566931048665137180)))) (node (node (node (node (lf 13490266257) (lf 7527091324072197799966) (lf 13490266257) (lf 13490266257)) (node (lf 12416639129) (lf 1071945231530573838) (lf 12416639129) (lf 12416639129)) (node (lf 778321) (lf 1071934784022396942) (lf 778321) (lf 778321)) (node (lf 3408153) (lf 1126030756914511954) (lf 3408153) (lf 3408153))) (node (node (lf 10330573028833030774804) (lf 9372080988917983051816) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 1056817) (lf 882795697723179044) (lf 1056817) (lf 1056817)) (node (lf 16846250155) (lf 137447141425172) (lf 16846250155) (lf 16846250155)) (lf 3277139)) (node (node (lf 57727112241189) (lf 9298239976024551850036) (lf 57727112241189) (lf 57727112241189)) (node (lf 13758980237) (lf 1157559260223012968) (lf 13758980237) (lf 13758980237)) (node (lf 1675407239156768820) (lf 1098968476816801818) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 5829873768000938803216)) (node (node (lf 131403384971407) (lf 9150566961834990714964) (lf 131403384971407) (lf 131403384971407)) (node (lf 8120901717) (lf 78070828662798) (lf 8120901717) (lf 8120901717)) (node (lf 13946306040904549089338) (lf 9224443983734231646244) (lf 13946306040904549089338) (lf 13946306040904549089338)) (lf 7379409283991684235292))) (node (node (node (lf 112711552868493) (lf 8043708244528061857822) (lf 112711552868493) (lf 112711552868493)) (node (lf 138001394393259) (lf 141303619682324) (lf 138001394393259) (lf 138001394393259)) (node (lf 2105553) (lf 5503107092) (lf 2105553) (lf 2105553)) (lf 3178789)) (node (node (lf 85837127663781805736280076) (lf 9298239971626505338924) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9445588753034933305504) (lf 1157532867514368038) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16980222125) (lf 882795691481792534) (lf 16980222125) (lf 16980222125)) (lf 3260771)) (node (node (lf 32438747504683) (lf 9298059835337991585850) (lf 32438747504683) (lf 32438747504683)) (node (lf 131405532717199) (lf 8559928838321111941132) (lf 131405532717199) (lf 131405532717199)) (node (lf 69827109511255) (lf 909834881834975258) (lf 69827109511255) (lf 69827109511255)) (lf 8043591143241168617488)) (node (node (lf 11879702701) (lf 9372081016405773746266) (lf 11879702701) (lf 11879702701)) (node (lf 52232909905947) (lf 1125977980355657742) (lf 52232909905947) (lf 52232909905947)) (node (lf 14020102025498824769596) (lf 1071947978161930278) (lf 14020102025498824769596) (lf 14020102025498824769596)) (lf 9371720694350722990108))) (node (node (node (lf 95668115996815) (lf 7600842277067709333544) (lf 95668115996815) (lf 95668115996815)) (node (lf 12685107373) (lf 127554154201110) (lf 12685107373) (lf 12685107373)) (node (lf 16443547813) (lf 747687700647411732) (lf 16443547813) (lf 16443547813)) (lf 3522861)) (node (node (lf 122058542678175) (lf 9371846805035894243374) (lf 122058542678175) (lf 122058542678175)) (node (lf 1753294) (lf 141298653347882) (lf 1753294) (lf 1753294)) (node (lf 13503584176538449985582) (lf 93463991631894) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3178869)) (node (node (lf 11068316686594672459788) (lf 9150666026733141884986) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14027448465) (lf 1098955282677153804) (lf 14027448465) (lf 14027448465)) (node (lf 140204310192311) (lf 1108013059601661978) (lf 140204310192311) (lf 140204310192311)) (lf 6862891440528599253016)) (node (node (lf 16308986039) (lf 738678858970333196) (lf 16308986039) (lf 16308986039)) (node (lf 8389369947) (lf 8781388847497343172622) (lf 8389369947) (lf 8389369947)) (node (lf 9445881521099197104318) (lf 1071950177185185834) (lf 9445881521099197104318) (lf 9445881521099197104318)) (lf 8855274910680699322396))) (node (node (node (lf 1243039678521868309) (lf 9371783751342576058408) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 8523341855) (lf 10805198874) (lf 8523341855) (lf 8523341855)) (node (lf 1117020815994978472) (lf 1071950177184858132) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3342661)) (node (node (lf 125905692598437) (lf 9371927869829187059758) (lf 125905692598437) (lf 125905692598437)) (node (lf 1486246156383649867) (lf 1157552661139882058) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 111225898279995991730552880) (lf 127550328815638) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3342715)) (node (node (lf 1433647) (lf 9371873843126332932172) (lf 1433647) (lf 1433647)) (node (lf 64327135043605) (lf 8560199054298754662412) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445854497302812229816) (lf 9002776810074652622884) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 7822338305145354944536)) (node (node (lf 11437512784544570728486) (lf 88520215674894) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 6376087631) (lf 8560054940210190172174) (lf 6376087631) (lf 6376087631)) (node (lf 3449251) (lf 8781695121958818873412) (lf 3449251) (lf 3449251)) (lf 9372026939125384740892)))) (node (node (node (node (lf 13423149200) (lf 7527109338470707314718) (lf 13423149200) (lf 13423149200)) (node (lf 12416524441) (lf 1107974028549603342) (lf 12416524441) (lf 12416524441)) (node (lf 1056849) (lf 9003056021156922195982) (lf 1056849) (lf 1056849)) (lf 3522841)) (node (node (lf 50031738724379) (lf 7822230229749414133804) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564849) (lf 90170758676516) (lf 1564849) (lf 1564849)) (node (lf 16175161517) (lf 90162369609750) (lf 16175161517) (lf 16175161517)) (lf 3359063)) (node (node (lf 101716168335525) (lf 8043618185729653817398) (lf 101716168335525) (lf 101716168335525)) (node (lf 8117504253868195217548) (lf 1157560360137310318) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 134706483601589) (lf 909818389160312858) (lf 134706483601589) (lf 134706483601589)) (lf 7822122127965194256400)) (node (node (lf 8781505959783715651750) (lf 9372026969911710318676) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8120901657) (lf 1107963581577723918) (lf 8120901657) (lf 8120901657)) (node (lf 9372081034555501134010) (lf 8781415882289246978086) (lf 9372081034555501134010) (lf 9372081034555501134010)) (lf 7895918118056491204636))) (node (node (node (lf 112161729937549) (lf 8043744273325080887326) (lf 112161729937549) (lf 112161729937549)) (node (lf 1126004373065261226) (lf 17247191062) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 1925349) (lf 137447140933652) (lf 1925349) (lf 1925349)) (lf 3326245)) (node (node (lf 990895282853224588) (lf 7822230230848925761582) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 178126521434181) (lf 141298384912422) (lf 178126521434181) (lf 178126521434181)) (node (lf 1135039063197843628) (lf 1098968476816801814) (lf 1135039063197843628) (lf 1135039063197843628)) (lf 3211625)) (node (node (lf 1342130966965370923) (lf 9371864826031473524794) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 8781650092566125297806) (lf 9224011624975863758860) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1684415537923154006) (lf 1098986069003108378) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 9371783738148436525072)) (node (node (lf 11879686313) (lf 9372081032898448162936) (lf 11879686313) (lf 11879686313)) (node (lf 67626072694859) (lf 909805195020681230) (lf 67626072694859) (lf 67626072694859)) (node (lf 2089087) (lf 9003083055948826001446) (lf 2089087) (lf 2089087)) (lf 9371729701549977747484))) (node (node (node (lf 113261375897743) (lf 8855220874082240544808) (lf 113261375897743) (lf 113261375897743)) (node (lf 12685058205) (lf 141303753916438) (lf 12685058205) (lf 12685058205)) (node (lf 66528037642281) (lf 90165456699412) (lf 66528037642281) (lf 66528037642281)) (lf 3350935)) (node (node (lf 270365) (lf 9150512897748741242926) (lf 270365) (lf 270365)) (node (lf 12101532535098593321028) (lf 1098971778372239402) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 140203773485263) (lf 909834881834975254) (lf 140203773485263) (lf 140203773485263)) (lf 3252619)) (node (node (lf 103915460059301) (lf 9372062984415078187066) (lf 103915460059301) (lf 103915460059301)) (node (lf 16174948553) (lf 6272631652368769122316) (lf 16174948553) (lf 16174948553)) (node (lf 1144050111280234678) (lf 1126035154961088538) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 7526983234382605828120)) (node (node (lf 1482805) (lf 765700456734605324) (lf 1482805) (lf 1482805)) (node (lf 8389369933) (lf 6272640660667535507470) (lf 8389369933) (lf 8389369933)) (node (lf 1056893) (lf 9224443987032766529578) (lf 1056893) (lf 1056893)) (lf 7822338307344378200092))) (node (node (node (lf 30238650343447) (lf 8855392010868080934952) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819292335) (lf 130852689133594) (lf 12819292335) (lf 12819292335)) (node (lf 7449960491) (lf 909834881834975252) (lf 7449960491) (lf 7449960491)) (lf 3195211)) (node (node (lf 125356406538405) (lf 9298276001523035996206) (lf 125356406538405) (lf 125356406538405)) (node (lf 129207314784459) (lf 1126010965704917025) (lf 129207314784459) (lf 129207314784459)) (node (lf 16577896691) (lf 137447141425174) (lf 16577896691) (lf 16577896691)) (lf 3441021)) (node (node (lf 61026049810471) (lf 9371927886321861476428) (lf 61026049810471) (lf 61026049810471)) (node (lf 120960776315076) (lf 1071933684510769164) (lf 120960776315076) (lf 120960776315076)) (node (lf 69827377979499) (lf 8781532974780047196196) (lf 69827377979499) (lf 69827377979499)) (lf 9298140881439586730008)) (node (node (lf 16577388711) (lf 738678859104550926) (lf 16577388711) (lf 16577388711)) (node (lf 6375989279) (lf 7453367389375915655182) (lf 6375989279) (lf 6375989279)) (node (lf 3244301) (lf 9224471022924181962820) (lf 3244301) (lf 3244301)) (lf 8043537107742221467678)))) (node (node (node (node (lf 24740957921293) (lf 8043618172535514284062) (lf 24740957921293) (lf 24740957921293)) (node (lf 67624059232299) (lf 10804707348) (lf 67624059232299) (lf 67624059232299)) (node (lf 1826977) (lf 9076897040647423164430) (lf 1826977) (lf 1826977)) (lf 3326235)) (node (node (lf 1286173) (lf 9150503889449974857772) (lf 1286173) (lf 1286173)) (node (lf 1548449) (lf 1157555957124677668) (lf 1548449) (lf 1548449)) (node (lf 16980517093) (lf 111055640674326) (lf 16980517093) (lf 16980517093)) (lf 3440993)) (node (node (lf 12416524455) (lf 9371900852629469298742) (lf 12416524455) (lf 12416524455)) (node (lf 52232104534031) (lf 1126035157578367094) (lf 52232104534031) (lf 52232104534031)) (node (lf 139104664461525) (lf 1107976775717404698) (lf 139104664461525) (lf 139104664461525)) (lf 6862900443329807499280)) (node (node (lf 8781505959233624260750) (lf 9298140915524447191126) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14564384921) (lf 765690004797308942) (lf 14564384921) (lf 14564384921)) (node (lf 9372076526007534436538) (lf 8781532975879558823974) (lf 9372076526007534436538) (lf 9372076526007534436538)) (lf 9297870667660967264284))) (node (node (node (lf 2080514063) (lf 9371927861033094037534) (lf 2080514063) (lf 2080514063)) (node (lf 8389107771) (lf 141298653020182) (lf 8389107771) (lf 8389107771)) (node (lf 1908965) (lf 107756703137812) (lf 1908965) (lf 1908965)) (lf 3162411)) (node (node (lf 52228882915351) (lf 7600896323561772761134) (lf 52228882915351) (lf 52228882915351)) (node (lf 116561924391109) (lf 1157560355305472038) (lf 116561924391109) (lf 116561924391109)) (node (lf 69826572574827) (lf 882796790993436694) (lf 69826572574827) (lf 69826572574827)) (lf 3285391)) (node (node (lf 102266259734699) (lf 9298113878533520130106) (lf 102266259734699) (lf 102266259734699)) (node (lf 7583965261) (lf 1098955282677137420) (lf 7583965261) (lf 7583965261)) (node (lf 140204444672243) (lf 1098989367538040858) (lf 140204444672243) (lf 140204444672243)) (lf 8043708236831480463376)) (node (node (lf 16174686377) (lf 141303619682337) (lf 16174686377) (lf 16174686377)) (node (lf 1126021967399051466) (lf 1098956382188814350) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 69826975227999) (lf 8781532978078582079530) (lf 69826975227999) (lf 69826975227999)) (lf 6863008536317934354460))) (node (node (node (lf 82209907429036952849072140) (lf 8043591156435308150824) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4228341815) (lf 141298250317850) (lf 4228341815) (lf 4228341815)) (node (lf 1621361844068098088) (lf 91264968343572) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3506497)) (node (node (lf 1319069) (lf 9150539919346505515054) (lf 1319069) (lf 1319069)) (node (lf 1777865) (lf 1157536168062566468) (lf 1777865) (lf 1777865)) (node (lf 1144046262788374702) (lf 1098986069003108374) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3424633)) (node (node (lf 12684992683) (lf 9150539933640156676168) (lf 12684992683) (lf 12684992683)) (node (lf 185823505580115) (lf 747674509460684812) (lf 185823505580115) (lf 185823505580115)) (node (lf 66528440393785) (lf 8781397866791225835556) (lf 66528440393785) (lf 66528440393785)) (lf 7527046284777389129752)) (node (node (lf 12416622757) (lf 141296640081932) (lf 12416622757) (lf 12416622757)) (node (lf 14832853197) (lf 8560036925811680657422) (lf 14832853197) (lf 14832853197)) (node (lf 2105597) (lf 8781560013969997512772) (lf 2105597) (lf 2105597)) (lf 8043708243428550230044))) (node (node (node (lf 47832447000599) (lf 9150566937645734903848) (lf 47832447000599) (lf 47832447000599)) (node (lf 17114325167) (lf 135250735710234) (lf 17114325167) (lf 17114325167)) (node (lf 1958123) (lf 1126007667169984532) (lf 1958123) (lf 1958123)) (lf 3342667)) (node (node (lf 3154452519) (lf 7822257255745224917044) (lf 3154452519) (lf 3154452519)) (node (lf 128657491869899) (lf 141303216980050) (lf 128657491869899) (lf 128657491869899)) (node (lf 2023667) (lf 1108019656671526934) (lf 2023667) (lf 2023667)) (lf 3359103)) (node (node (lf 97318524510375) (lf 9298140911126400680014) (lf 97318524510375) (lf 97318524510375)) (node (lf 1098999269854716100) (lf 9224470992137856385036) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 68727732002875) (lf 909817290185850916) (lf 68727732002875) (lf 68727732002875)) (lf 9298275989428408090648)) (node (node (lf 3825639465) (lf 765700456868823054) (lf 3825639465) (lf 3825639465)) (node (lf 17114587355) (lf 9002893891570336563214) (lf 17114587355) (lf 17114587355)) (node (lf 3440913) (lf 1126010965704982602) (lf 3440913) (lf 3440913)) (lf 6862972508620426952734))))) (node (node (node (node (node (lf 319503) (lf 7822230222052832739358) (lf 319503) (lf 319503)) (node (lf 8120639513) (lf 1157536164438687758) (lf 8120639513) (lf 8120639513)) (node (lf 14966972575) (lf 9076707889463073259534) (lf 14966972575) (lf 14966972575)) (node (lf 3277077) (lf 9224480033421971603530) (lf 3277077) (lf 3277077))) (node (node (lf 10330428900450345598996) (lf 9372026945722454507560) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 499761) (lf 1157516374705487908) (lf 499761) (lf 499761)) (node (lf 16040943819) (lf 1107996566926999572) (lf 16040943819) (lf 16040943819)) (lf 3162451)) (node (node (lf 12215189671) (lf 8855419039062914973748) (lf 12215189671) (lf 12215189671)) (node (lf 12249052440094493458444) (lf 137449758998610) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 66528305913909) (lf 909817289648668698) (lf 66528305913909) (lf 66528305913909)) (lf 6346364587667236257808)) (node (node (lf 131403384971431) (lf 9372081009808703979598) (lf 131403384971431) (lf 131403384971431)) (node (lf 135254830153943) (lf 765690004797292558) (lf 135254830153943) (lf 135254830153943)) (node (lf 67627146502203) (lf 1071946878650302500) (lf 67627146502203) (lf 67627146502203)) (lf 6641539521041959993372))) (node (node (node (lf 1207006484530069517) (lf 8043681222930297585694) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 67623924883483) (lf 141302814277652) (lf 67623924883483) (lf 67623924883483)) (node (lf 1777873) (lf 93461307113492) (lf 1777873) (lf 1777873)) (lf 3408159)) (node (node (lf 51129237069837) (lf 9150566939844758159404) (lf 51129237069837) (lf 51129237069837)) (node (lf 1450145) (lf 765703206922960934) (lf 1450145) (lf 1450145)) (node (lf 16980418765) (lf 137447140966422) (lf 16980418765) (lf 16980418765)) (lf 3162467)) (node (node (lf 15637749925) (lf 9372080996614564446262) (lf 15637749925) (lf 15637749925)) (node (lf 14966972619) (lf 7231763265011608305676) (lf 14966972619) (lf 14966972619)) (node (lf 9298262528114529304756) (lf 1071950177184858138) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 9371720687753653223440)) (node (node (lf 3288670225) (lf 9372026973210245202010) (lf 3288670225) (lf 3288670225)) (node (lf 16711884953) (lf 1071934784021905422) (lf 16711884953) (lf 16711884953)) (node (lf 14020102025499227619388) (lf 8781559997477323096102) (lf 14020102025499227619388) (lf 14020102025499227619388)) (lf 6862963500321660567580))) (node (node (node (lf 43433863667727) (lf 9297933724652820332584) (lf 43433863667727) (lf 43433863667727)) (node (lf 8389107757) (lf 141300800765974) (lf 8389107757) (lf 8389107757)) (node (lf 1876165) (lf 134148203429908) (lf 1876165) (lf 1876165)) (lf 3391789)) (node (node (lf 86441664369572614550765582) (lf 9371783754641110941742) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 14362984648) (lf 909820594022334506) (lf 14362984648) (lf 14362984648)) (node (lf 69826438094895) (lf 1125991174495322134) (lf 69826438094895) (lf 69826438094895)) (lf 3482023)) (node (node (lf 1417261) (lf 9150566947541339553850) (lf 1417261) (lf 1417261)) (node (lf 14027448525) (lf 882782497342144524) (lf 14027448525) (lf 14027448525)) (node (lf 136905775308983) (lf 137447141425178) (lf 136905775308983) (lf 136905775308983)) (lf 9372080975723843518480)) (node (node (lf 16308986037) (lf 1157503178955145228) (lf 16308986037) (lf 16308986037)) (node (lf 137453853434058) (lf 7231862345302922264590) (lf 137453853434058) (lf 137453853434058)) (node (lf 9445881521099734106334) (lf 8781559999676346351658) (lf 9445881521099734106334) (lf 9445881521099734106334)) (lf 7600896313666168111132))) (node (node (node (lf 29139004497941) (lf 8855274917277769089064) (lf 29139004497941) (lf 29139004497941)) (node (lf 8523341879) (lf 141300398063642) (lf 8523341879) (lf 8523341879)) (node (lf 136904835670185) (lf 882798990016725012) (lf 136904835670185) (lf 136904835670185)) (lf 3227973)) (node (node (lf 160532187643941) (lf 9371909855430677545006) (lf 160532187643941) (lf 160532187643941)) (node (lf 1663051) (lf 1157562556342026308) (lf 1663051) (lf 1663051)) (node (lf 62129856913489) (lf 1098989367538040854) (lf 62129856913489) (lf 62129856913489)) (lf 3219847)) (node (node (lf 11611185293) (lf 9372062992111659581512) (lf 11611185293) (lf 11611185293)) (node (lf 46734814781461) (lf 9002893890470824935436) (lf 46734814781461) (lf 46734814781461)) (node (lf 113643749955257345633878072) (lf 7453250307880231714852) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 8043618169236979400728)) (node (node (lf 1098981675520925860) (lf 1125988426924900364) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14832738461) (lf 7231889366900686536718) (lf 14832738461) (lf 14832738461)) (node (lf 3285391) (lf 1071964470836346948) (lf 3285391) (lf 3285391)) (lf 9298140883638609985564)))) (node (node (node (node (lf 13490266265) (lf 7822239229252087496734) (lf 13490266265) (lf 13490266265)) (node (lf 16711622839) (lf 1157555955648282638) (lf 16711622839) (lf 16711622839)) (node (lf 761945) (lf 1098956382189273102) (lf 761945) (lf 761945)) (node (lf 3424537) (lf 1126034055449444434) (lf 3424537) (lf 3424537))) (node (node (lf 118759605141657) (lf 7600842279266732589100) (lf 118759605141657) (lf 118759605141657)) (node (lf 96718788214909369626001440) (lf 1157532867380150308) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 15772246187) (lf 1099009158747635732) (lf 15772246187) (lf 15772246187)) (lf 3293523)) (node (node (lf 10920940896786848227366) (lf 9372026952319524274228) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 14027432077) (lf 1157560359734657128) (lf 14027432077) (lf 14027432077)) (node (lf 1675405039931916340) (lf 1107975676205760538) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 6420169578360718196752)) (node (node (lf 105015105872015) (lf 9371927890719907987540) (lf 105015105872015) (lf 105015105872015)) (node (lf 5973385241) (lf 1044913185855012878) (lf 5973385241) (lf 5973385241)) (node (lf 140204713140467) (lf 7231889380094826070054) (lf 140204713140467) (lf 140204713140467)) (lf 7526983236581629083676))) (node (node (node (lf 112711552966797) (lf 8855364983772758523934) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819325099) (lf 137449758998548) (lf 12819325099) (lf 12819325099)) (node (lf 1712289) (lf 130849265860628) (lf 1712289) (lf 1712289)) (lf 3227941)) (node (node (lf 85837127663781805736230924) (lf 9372026947921477763116) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1613893) (lf 909818394999078950) (lf 1613893) (lf 1613893)) (node (lf 1135039063198040268) (lf 909817289648668694) (lf 1135039063198040268) (lf 1135039063198040268)) (lf 3309923)) (node (node (lf 58827026571307) (lf 9371846811632964010042) (lf 58827026571307) (lf 58827026571307)) (node (lf 16040845519) (lf 8781289767206029213708) (lf 16040845519) (lf 16040845519)) (node (lf 69827109511223) (lf 107757643005978) (lf 69827109511223) (lf 69827109511223)) (lf 7527109330774125920272)) (node (node (lf 11879702697) (lf 9298276037806919712880) (lf 11879702697) (lf 11879702697)) (node (lf 67626341195851) (lf 738668406630465550) (lf 67626341195851) (lf 67626341195851)) (node (lf 16980599029) (lf 1098969576328806438) (lf 16980599029) (lf 16980599029)) (lf 6862972507520915324956))) (node (node (node (lf 113260302041231) (lf 7822203205952626606120) (lf 113260302041231) (lf 113260302041231)) (node (lf 12685107357) (lf 141302814277654) (lf 12685107357) (lf 12685107357)) (node (lf 15369543845) (lf 765702099425329172) (lf 15369543845) (lf 15369543845)) (lf 3391797)) (node (node (lf 999903581619609742) (lf 9371864819434403758126) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1646665) (lf 1157552658992398378) (lf 1646665) (lf 1646665)) (node (lf 140203907735759) (lf 1071950177184858134) (lf 140203907735759) (lf 140203907735759)) (lf 3277173)) (node (node (lf 97318390292645) (lf 9298239979323086733370) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027432137) (lf 1125976880844029964) (lf 14027432137) (lf 14027432137)) (node (lf 1144050661371822294) (lf 1126027458379579418) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 7526974227183351070744)) (node (node (lf 1990839) (lf 1157515273583230988) (lf 1990839) (lf 1990839)) (node (lf 6241869853) (lf 9002749776382260445198) (lf 6241869853) (lf 6241869853)) (node (lf 9445881518900173848766) (lf 1098971775352061994) (lf 9445881518900173848766) (lf 9445881518900173848766)) (lf 9150422815860589019164))) (node (node (node (lf 1243039680132481045) (lf 9371846801737359360040) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12819325111) (lf 17247649818) (lf 12819325111) (lf 12819325111)) (node (lf 1925227) (lf 1098971775351734292) (lf 1925227) (lf 1925227)) (lf 3424585)) (node (node (lf 125906229469349) (lf 9150666020136072118318) (lf 125906229469349) (lf 125906229469349)) (node (lf 1486246157188956235) (lf 1157555959674814538) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 13577380161131920359472) (lf 130849266352150) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3375485)) (node (node (lf 26941189349415) (lf 8043735291414593568844) (lf 26941189349415) (lf 26941189349415)) (node (lf 102762974726248130400632852) (lf 8781559983183671934988) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9445854497302006923448) (lf 9224137738959569895460) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 8043699234030272217112)) (node (node (lf 12416639143) (lf 141296773808142) (lf 12416639143) (lf 12416639143)) (node (lf 8523604059) (lf 8781415869095107444750) (lf 8523604059) (lf 8523604059)) (node (lf 3482023) (lf 9003083072441500418116) (lf 3482023) (lf 3482023)) (lf 9298275991627431346204)))) (node (node (node (node (lf 13423149208) (lf 7600896314765679738910) (lf 13423149208) (lf 13423149208)) (node (lf 16711622825) (lf 1157560353694859278) (lf 16711622825) (lf 16711622825)) (node (lf 106390194915959185433296928) (lf 9224416950041839468558) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3244315)) (node (node (lf 50031738740763) (lf 9371765739143089799212) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564833) (lf 141298250694692) (lf 1564833) (lf 1564833)) (node (lf 16980467917) (lf 91262015455254) (lf 16980467917) (lf 16980467917)) (lf 3318163)) (node (node (lf 11342766245) (lf 9297996782744185028662) (lf 11342766245) (lf 11342766245)) (node (lf 1695823) (lf 1157562559160598638) (lf 1695823) (lf 1695823)) (node (lf 139104933028053) (lf 91264968343578) (lf 139104933028053) (lf 139104933028053)) (lf 8043483056850111528976)) (node (node (lf 8781442908838841073806) (lf 9298276022413756923988) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14564384981) (lf 1125977980355641358) (lf 14564384981) (lf 14564384981)) (node (lf 9372081034555501002938) (lf 7453367402570055188518) (lf 9372081034555501002938) (lf 9372081034555501002938)) (lf 8043492070646436053020))) (node (node (node (lf 112161730035853) (lf 8855419026968287068190) (lf 112161730035853) (lf 112161730035853)) (node (lf 4094124085) (lf 90170758299670) (lf 4094124085) (lf 4094124085)) (node (lf 1990885) (lf 90162369609748) (lf 1990885) (lf 1990885)) (lf 3424553)) (node (node (lf 990895282853224588) (lf 9371756733043346669614) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 178126521466949) (lf 1157552658723962918) (lf 178126521466949) (lf 178126521466949)) (node (lf 1135035764260307116) (lf 1107975676205760534) (lf 1135035764260307116) (lf 1135035764260307116)) (lf 3309929)) (node (node (lf 102816082665643) (lf 8043708259921224646714) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436465229) (lf 76967290503180) (lf 5436465229) (lf 5436465229)) (node (lf 1684415537923153974) (lf 1126007667169984538) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 7822338300747308433424)) (node (node (lf 11879686289) (lf 88520082333708) (lf 11879686289) (lf 11879686289)) (node (lf 50033349713947) (lf 78070828711950) (lf 50033349713947) (lf 50033349713947)) (node (lf 69827243729007) (lf 9224443984833743274022) (lf 69827243729007) (lf 69827243729007)) (lf 6862999529118679597084))) (node (node (node (lf 1187857) (lf 9150368779262130241576) (lf 1187857) (lf 1187857)) (node (lf 16980091061) (lf 137449758998550) (lf 16980091061) (lf 16980091061)) (node (lf 62129453998121) (lf 1098968476816801812) (lf 62129453998121) (lf 62129453998121)) (lf 3408193)) (node (node (lf 270361) (lf 9298086850338686091310) (lf 270361) (lf 270361)) (node (lf 14027399365) (lf 1157559256062263338) (lf 14027399365) (lf 14027399365)) (node (lf 140203773485231) (lf 107757643005974) (lf 140203773485231) (lf 140203773485231)) (lf 3277175)) (node (node (lf 95119232770189) (lf 9372080998813587701818) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027399313) (lf 738667310205927436) (lf 14027399313) (lf 14027399313)) (node (lf 2039929) (lf 7231871364596804927524) (lf 2039929) (lf 2039929)) (lf 8043492068447412797464)) (node (node (lf 33538661720085) (lf 882794047046451212) (lf 33538661720085) (lf 33538661720085)) (node (lf 6241755165) (lf 7231871352502177021966) (lf 6241755165) (lf 6241755165)) (node (lf 1056889) (lf 9224471008630530801706) (lf 1056889) (lf 1056889)) (lf 8043699236229295472668))) (node (node (node (lf 47830836387863) (lf 9150539916047970631720) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819292319) (lf 141303216979994) (lf 12819292319) (lf 12819292319)) (node (lf 8255266891) (lf 107757643005972) (lf 8255266891) (lf 8255266891)) (lf 3244363)) (node (node (lf 125356406571173) (lf 9372062977818008420398) (lf 125356406571173) (lf 125356406571173)) (node (lf 1053962173398221003) (lf 1126010966175072330) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16846332147) (lf 1099005860212703254) (lf 16846332147) (lf 16846332147)) (lf 3473789)) (node (node (lf 61027123585067) (lf 9372026965513663807564) (lf 61027123585067) (lf 61027123585067)) (node (lf 134155184308437) (lf 1098955282677645324) (lf 134155184308437) (lf 134155184308437)) (node (lf 69827377979483) (lf 9002893903664964468772) (lf 69827377979483) (lf 69827377979483)) (lf 9371927857734559154200)) (node (node (lf 135802505322663) (lf 1157515273717448718) (lf 135802505322663) (lf 135802505322663)) (node (lf 8523603999) (lf 882783597793673230) (lf 8523603999) (lf 8523603999)) (node (lf 3293453) (lf 9224480030123436720196) (lf 3293453) (lf 3293453)) (lf 6862963501421172195358)))) (node (node (node (node (lf 42333143965709) (lf 8855274911780210950174) (lf 42333143965709) (lf 42333143965709)) (node (lf 67624059232283) (lf 10804740116) (lf 67624059232283) (lf 67624059232283)) (node (lf 1810649) (lf 9224470993237368012814) (lf 1810649) (lf 1810649)) (lf 3391773)) (node (node (lf 15944730714125) (lf 8043708252224643252268) (lf 15944730714125) (lf 15944730714125)) (node (lf 2105533) (lf 1157559255659610148) (lf 2105533) (lf 2105533)) (node (lf 16175112365) (lf 5503139862) (lf 16175112365) (lf 16175112365)) (lf 3473761)) (node (node (lf 128105521160359) (lf 9298140897932261146678) (lf 128105521160359) (lf 128105521160359)) (node (lf 61028197556239) (lf 1157562559697469558) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104664330421) (lf 1125991174495322138) (lf 139104664330421) (lf 139104664330421)) (lf 7526983229984559317008)) (node (node (lf 3288719377) (lf 9371927891819419615318) (lf 3288719377) (lf 3288719377)) (node (lf 14564368585) (lf 882783596853772302) (lf 14564368585) (lf 14564368585)) (node (lf 2072701) (lf 9002893904764476096550) (lf 2072701) (lf 2072701)) (lf 9371657643955939688476))) (node (node (node (lf 25840603766799) (lf 9372026940224896368670) (lf 25840603766799) (lf 25840603766799)) (node (lf 4094074925) (lf 107762944606230) (lf 4094074925) (lf 4094074925)) (node (lf 16443580645) (lf 111055640674324) (lf 16443580645) (lf 16443580645)) (lf 3244331)) (node (node (lf 34636696870927) (lf 8043618181331607306286) (lf 34636696870927) (lf 34636696870927)) (node (lf 125358017413317) (lf 1125991177113255974) (lf 125358017413317) (lf 125358017413317)) (node (lf 69826572574799) (lf 909818389160312854) (lf 69826572574799) (lf 69826572574799)) (lf 3309935)) (node (node (lf 1053944579064430763) (lf 8043744288718243676218) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 5436448785) (lf 1125976880844013580) (lf 5436448785) (lf 5436448785)) (node (lf 136905775538391) (lf 127550328815642) (lf 136905775538391) (lf 136905775538391)) (lf 8043735258429244735504)) (node (node (lf 12550856885) (lf 134151224172660) (lf 12550856885) (lf 12550856885)) (node (lf 122060556427466) (lf 1107963581577773070) (lf 122060556427466) (lf 122060556427466)) (node (lf 115457138711704186634616894) (lf 9002893906963499352106) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 8043600157037493141532))) (node (node (node (lf 10035389090458612408334) (lf 9297969753449839362088) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 4228341807) (lf 91270269943834) (lf 4228341807) (lf 4228341807)) (node (lf 1621361843598065704) (lf 1044926379994693652) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3522881)) (node (node (lf 1319065) (lf 9298113871936450363438) (lf 1319065) (lf 1319065)) (node (lf 1908937) (lf 1157552660737228868) (lf 1908937) (lf 1908937)) (node (lf 1080995317913600174) (lf 1107993268392067094) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 3449251)) (node (node (lf 11611234445) (lf 9298140907827865796680) (lf 11611234445) (lf 11611234445)) (node (lf 185823505596499) (lf 8560036924712169029644) (lf 185823505596499) (lf 185823505596499)) (node (lf 66528306077785) (lf 9002758795676143108132) (lf 66528306077785) (lf 66528306077785)) (lf 6862972505321892069400)) (node (node (lf 16443187381) (lf 1157552656979132428) (lf 16443187381) (lf 16443187381)) (node (lf 16980353243) (lf 8781397854696597929998) (lf 16980353243) (lf 16980353243)) (node (lf 2105593) (lf 9002920942854914785348) (lf 2105593) (lf 2105593)) (lf 8043735265026314502172))) (node (node (node (lf 3691241495) (lf 9298140890235679752232) (lf 3691241495) (lf 3691241495)) (node (lf 516157) (lf 141303753916442) (lf 516157) (lf 516157)) (node (lf 2056427) (lf 111056177938452) (lf 2056427) (lf 2056427)) (lf 3391821)) (node (node (lf 3691323431) (lf 8043618184630142189620) (lf 3691323431) (lf 3691323431)) (node (lf 1679437) (lf 134151224066130) (lf 1679437) (lf 1679437)) (node (lf 2056435) (lf 1126034055449444374) (lf 2056435) (lf 2056435)) (lf 3383707)) (node (node (lf 131403519221931) (lf 9371927887421373104206) (lf 131403519221931) (lf 131403519221931)) (node (lf 1761367) (lf 78066802130958) (lf 1761367) (lf 1761367)) (node (lf 68727731871803) (lf 8781559996377811468324) (lf 68727731871803) (lf 68727731871803)) (lf 9372080980121890029592)) (node (node (lf 3825639449) (lf 1157518572252381198) (lf 3825639449) (lf 3825639449)) (node (lf 14967038159) (lf 9076680867865308987406) (lf 14967038159) (lf 14967038159)) (node (lf 3457297) (lf 9224416983027188301898) (lf 3457297) (lf 3457297)) (lf 7600842271570151194654))))) (node (node (node (node (node (lf 319511) (lf 8043591150937750011934) (lf 319511) (lf 319511)) (node (lf 12416639157) (lf 88520216166414) (lf 12416639157) (lf 12416639157)) (node (lf 778333) (lf 9224281842053018107918) (lf 778333) (lf 778333)) (node (lf 3293461) (lf 1099005860212703314) (lf 3293461) (lf 3293461))) (node (node (lf 84628054252200188107210772) (lf 9298275998224501112872) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 466993) (lf 765702107411333156) (lf 466993) (lf 466993)) (node (lf 16040943787) (lf 1126010965704917012) (lf 16040943787) (lf 16040943787)) (lf 3195219)) (node (node (lf 12215238823) (lf 9150566944242804670516) (lf 12215238823) (lf 12215238823)) (node (lf 12249052440094493409292) (lf 141304022384722) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 68727329169461) (lf 90165456699418) (lf 68727329169461) (lf 68727329169461)) (lf 7526956208386795044880)) (node (node (lf 105015105904783) (lf 9150548947436481200212) (lf 105015105904783) (lf 105015105904783)) (node (lf 5973401673) (lf 882783596853755918) (lf 5973401673) (lf 5973401673)) (node (lf 13946306041455445885018) (lf 1098968476817178660) (lf 13946306041455445885018) (lf 13946306041455445885018)) (lf 6715326497336932417564))) (node (node (node (lf 1207006484530167821) (lf 7822338308443889827870) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 94905178124558541550600218) (lf 141303216979988) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2105561) (lf 107756703105044) (lf 2105561) (lf 2105561)) (lf 3440927)) (node (node (lf 85835946946058649289785356) (lf 9298140892434703007788) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 2105521) (lf 1157518573862993958) (lf 2105521) (lf 2105521)) (node (lf 16980418733) (lf 747687700647411734) (lf 16980418733) (lf 16980418733)) (lf 3195235)) (node (node (lf 8560118009301034123428) (lf 8043681238323460374586) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 16040714443) (lf 7453124193896525578252) (lf 16040714443) (lf 16040714443)) (node (lf 9298276040562678857908) (lf 1098971775351734298) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 6862972500923845558288)) (node (node (lf 7583703081) (lf 9298276025712291807322) (lf 7583703081) (lf 7583703081)) (node (lf 1794139) (lf 1098956382188781582) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658288700) (lf 9002920926362240368678) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 8043555121041219354652))) (node (node (node (lf 113811198713999) (lf 6715398561528040243240) (lf 113811198713999) (lf 113811198713999)) (node (lf 8389107741) (lf 10805198870) (lf 8389107741) (lf 8389107741)) (node (lf 1876133) (lf 135247849275412) (lf 1876133) (lf 1876133)) (lf 3457325)) (node (node (lf 104464343359630) (lf 8855337970971087274030) (lf 104464343359630) (lf 104464343359630)) (node (lf 1687752) (lf 1157536166317735978) (lf 1687752) (lf 1687752)) (node (lf 13503584177088541573166) (lf 882798990016725014) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3506545)) (node (node (lf 24741897609229) (lf 9298140900131284402234) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448521) (lf 909804095509020684) (lf 14027448521) (lf 14027448521)) (node (lf 140204310421719) (lf 1071984262045827098) (lf 140204310421719) (lf 140204310421719)) (lf 5829873772398985314328)) (node (node (lf 1990837) (lf 88520081489932) (lf 1990837) (lf 1990837)) (node (lf 6241869909) (lf 7453223274187839537166) (lf 6241869909) (lf 6241869909)) (node (lf 9445881521099734106302) (lf 9002920928561263624234) (lf 9445881521099734106302) (lf 9445881521099734106302)) (lf 7822257242551085383708))) (node (node (node (lf 46731190542357) (lf 9150422822457658785832) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228243487) (lf 111061479538714) (lf 4228243487) (lf 4228243487)) (node (lf 1117024664621449416) (lf 909820588183601172) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3260741)) (node (node (lf 160532187676709) (lf 8855419035764380090414) (lf 160532187676709) (lf 160532187676709)) (node (lf 50033081294923) (lf 111061479604298) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129856913457) (lf 1107996566926999574) (lf 62129856913457) (lf 62129856913457)) (lf 3244411)) (node (node (lf 12684992653) (lf 9372081006510169096264) (lf 12684992653) (lf 12684992653)) (node (lf 64327135158293) (lf 9076680866765797359628) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775554793) (lf 765702102109732900) (lf 136905775554793) (lf 136905775554793)) (lf 9297996766251510611992)) (node (node (lf 1499191) (lf 1157562552583929868) (lf 1499191) (lf 1499191)) (node (lf 16980353181) (lf 7453250295785603809294) (lf 16980353181) (lf 16980353181)) (node (lf 3350935) (lf 1098986069003223108) (lf 3350935) (lf 3350935)) (lf 9371927859933582409756)))) (node (node (node (node (lf 11275534480) (lf 8043600158137004769310) (lf 11275534480) (lf 11275534480)) (node (lf 12416622761) (lf 1098966829294845966) (lf 12416622761) (lf 12416622761)) (node (lf 761937) (lf 1107963581578231822) (lf 761937) (lf 761937)) (node (lf 3473689) (lf 9224444021117626990696) (lf 3473689) (lf 3473689))) (node (node (lf 32437673631771) (lf 8855220876281263800364) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564861) (lf 909817295487451172) (lf 1564861) (lf 1564861)) (node (lf 16980517099) (lf 1126030756914511892) (lf 16980517099) (lf 16980517099)) (lf 3342675)) (node (node (lf 10920940896786848227364) (lf 9298276004821570879540) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 13758931085) (lf 1157562558757945448) (lf 13758931085) (lf 13758931085)) (node (lf 1675407238955171892) (lf 1125990074983677978) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 6862891436130552741904)) (node (node (lf 131403384938639) (lf 9150666041026793046100) (lf 131403384938639) (lf 131403384938639)) (node (lf 8120901705) (lf 1071934784021889038) (lf 8120901705) (lf 8120901705)) (node (lf 139105067032763) (lf 7453250308979743342630) (lf 139105067032763) (lf 139105067032763)) (lf 7600770212876601507868))) (node (node (node (lf 94568470151309) (lf 9371873817837565493278) (lf 94568470151309) (lf 94568470151309)) (node (lf 138001528610987) (lf 141304022384660) (lf 138001528610987) (lf 138001528610987)) (node (lf 9445732885817342951584) (lf 134148203397140) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3260709)) (node (node (lf 103364831715468) (lf 9298276000423524368428) (lf 103364831715468) (lf 103364831715468)) (node (lf 1459212463857270853) (lf 1157536166049300518) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1135039063198040236) (lf 90165456699414) (lf 1135039063198040236) (lf 1135039063198040236)) (lf 3342691)) (node (node (lf 1342130966160048171) (lf 7822338323837052616762) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 14966972559) (lf 9002650696090946486284) (lf 14966972559) (lf 14966972559)) (node (lf 66528440148023) (lf 1044942872669356058) (lf 66528440148023) (lf 66528440148023)) (lf 8043618164838932889616)) (node (node (lf 11879702673) (lf 9372063014101892137072) (lf 11879702673) (lf 11879702673)) (node (lf 52232909840411) (lf 747675606019424270) (lf 52232909840411) (lf 52232909840411)) (node (lf 16980549821) (lf 1107976775717765158) (lf 16980549821) (lf 16980549821)) (lf 7822203199355556839452))) (node (node (node (lf 113261375783055) (lf 7895990182247599030312) (lf 113261375783055) (lf 113261375783055)) (node (lf 16980091067) (lf 141303216979990) (lf 16980091067) (lf 16980091067)) (node (lf 1908841) (lf 882795691481792532) (lf 1908841) (lf 1908841)) (lf 3424567)) (node (node (lf 1318945) (lf 8043708253324154880046) (lf 1318945) (lf 1318945)) (node (lf 57730333745221) (lf 1071950180607967274) (lf 57730333745221) (lf 57730333745221)) (node (lf 140203907735727) (lf 1098971775351734294) (lf 140203907735727) (lf 140203907735727)) (lf 3309941)) (node (node (lf 97318390292621) (lf 9372026955618059157562) (lf 97318390292621) (lf 97318390292621)) (node (lf 16174948557) (lf 76971317084172) (lf 16174948557) (lf 16174948557)) (node (lf 1144050661371822262) (lf 1108019656671526938) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 8043483061248158040088)) (node (node (lf 1990843) (lf 747686058225090572) (lf 1990843) (lf 1990843)) (node (lf 8389369941) (lf 9076536752677232869390) (lf 8389369941) (lf 8389369941)) (node (lf 2105473) (lf 1125993373518938154) (lf 2105473) (lf 2105473)) (lf 9297996768450533867548))) (node (node (node (lf 1243039680132513813) (lf 9371864816135868874792) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12819325103) (lf 127554154201114) (lf 12819325103) (lf 12819325103)) (node (lf 8255299691) (lf 1107978974740693012) (lf 8255299691) (lf 8255299691)) (lf 3457353)) (node (node (lf 125906229502117) (lf 9298239972726016966702) (lf 125906229502117) (lf 125906229502117)) (node (lf 1486246157188972619) (lf 1157559258209747018) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 16175194345) (lf 134148203888662) (lf 16175194345) (lf 16175194345)) (lf 3391869)) (node (node (lf 61026184060971) (lf 9150539935839179931724) (lf 61026184060971) (lf 61026184060971)) (node (lf 134704738771141) (lf 9224281840953506480140) (lf 134704738771141) (lf 134704738771141)) (node (lf 9445854496202495295672) (lf 7453367401470543560740) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 8855419023669752184856)) (node (node (lf 135802102669479) (lf 88520215707662) (lf 135802102669479) (lf 135802102669479)) (node (lf 6376087583) (lf 9002776797980024717326) (lf 6376087583) (lf 6376087583)) (node (lf 3514795) (lf 9224444001326417690692) (lf 3514795) (lf 3514795)) (lf 9372080982320913285148)))) (node (node (node (node (lf 109962438312080) (lf 7822257243650597011486) (lf 109962438312080) (lf 109962438312080)) (node (lf 16711622809) (lf 1125988427059118094) (lf 16711622809) (lf 16711622809)) (node (lf 1827037) (lf 9003083042754686468110) (lf 1827037) (lf 1827037)) (lf 3277083)) (node (node (lf 1270064576834273307) (lf 8043618180232095678508) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 2105535) (lf 1157552658589745188) (lf 2105535) (lf 2105535)) (node (lf 16980467885) (lf 93461307146262) (lf 16980467885) (lf 16980467885)) (lf 3375457)) (node (node (lf 128104447402149) (lf 9371846809433940754486) (lf 128104447402149) (lf 128104447402149)) (node (lf 61028331806795) (lf 1157560360539963508) (lf 61028331806795) (lf 61028331806795)) (node (lf 139104933028021) (lf 1071947978161569818) (lf 139104933028021) (lf 139104933028021)) (lf 9371648630159615164432)) (node (node (lf 8781505959783715651726) (lf 9372062998708729348180) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14564384969) (lf 738668406630432782) (lf 14564384969) (lf 14564384969)) (node (lf 9372081034554964132026) (lf 882796791933206566) (lf 9372081034554964132026) (lf 9372081034554964132026)) (lf 8855148809891132719132))) (node (node (node (lf 918828892453732493) (lf 9150566932148176764958) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 4094124077) (lf 91270269943830) (lf 4094124077) (lf 4094124077)) (node (lf 1990891) (lf 91262015455252) (lf 1990891) (lf 1990891)) (lf 3457321)) (node (node (lf 17044242358287) (lf 7896026214343152943150) (lf 17044242358287) (lf 17044242358287)) (node (lf 117111747322053) (lf 1157555957258895398) (lf 117111747322053) (lf 117111747322053)) (node (lf 1135039062795190444) (lf 1125990074983677974) (lf 1135039062795190444) (lf 1135039062795190444)) (lf 3211631)) (node (node (lf 129205167038635) (lf 8043735281518988918842) (lf 129205167038635) (lf 129205167038635)) (node (lf 7583965263) (lf 76967558938636) (lf 7583965263) (lf 7583965263)) (node (lf 1684412239320891446) (lf 111056177938458) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 9150503874056812068880)) (node (node (lf 16174686381) (lf 10805583898) (lf 16174686381) (lf 16174686381)) (node (lf 67626072694811) (lf 1044913185855062030) (lf 67626072694811) (lf 67626072694811)) (node (lf 69827243663455) (lf 7453367404769078444074) (lf 69827243663455) (lf 69827243663455)) (lf 7822230220953321111580))) (node (node (node (lf 44531361898509) (lf 9297942731852075089960) (lf 44531361898509) (lf 44531361898509)) (node (lf 12684992669) (lf 141304022384662) (lf 12684992669) (lf 12684992669)) (node (lf 66527500509225) (lf 882796790993436692) (lf 66527500509225) (lf 66527500509225)) (lf 3440961)) (node (node (lf 270353) (lf 9371873826633658515502) (lf 270353) (lf 270353)) (node (lf 15638012101) (lf 1157560355573907498) (lf 15638012101) (lf 15638012101)) (node (lf 140203773255855) (lf 1044942872669356054) (lf 140203773255855) (lf 140203773255855)) (lf 3309943)) (node (node (lf 11611234469) (lf 9371864833728054919240) (lf 11611234469) (lf 11611234469)) (node (lf 1522266157846528083) (lf 7231871351402665394188) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 66528440393833) (lf 7453232293481722200100) (lf 66528440393833) (lf 66528440393833)) (lf 8043537104443686584344)) (node (node (lf 64324987297813) (lf 909815644810723340) (lf 64324987297813) (lf 64324987297813)) (node (lf 8389369885) (lf 7453232281387094294542) (lf 8389369885) (lf 8389369885)) (node (lf 1056881) (lf 909834882371895364) (lf 1056881) (lf 1056881)) (lf 9150503880653881835548))) (node (node (node (lf 3691192343) (lf 9298113868637915480104) (lf 3691192343) (lf 3691192343)) (node (lf 17114325175) (lf 134151224066074) (lf 17114325175) (lf 17114325175)) (node (lf 8255266859) (lf 1071964470836232212) (lf 8255266859) (lf 8255266859)) (lf 3260747)) (node (node (lf 1368103) (lf 9372080992216517935150) (lf 1368103) (lf 1368103)) (node (lf 128656686547147) (lf 1157562556744679498) (lf 128656686547147) (lf 128656686547147)) (node (lf 2007283) (lf 1099009158747635734) (lf 2007283) (lf 2007283)) (lf 3506557)) (node (node (lf 61026049810447) (lf 9372062994310682837068) (lf 61026049810447) (lf 61026049810447)) (node (lf 134154915848388) (lf 1107962482066604044) (lf 134154915848388) (lf 134154915848388)) (node (lf 69827377979451) (lf 9076680879959936892964) (lf 69827377979451) (lf 69827377979451)) (lf 9298239960631389061144)) (node (node (lf 1107989974287311014) (lf 747686058359308302) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14967070935) (lf 8560172033800502018062) (lf 14967070935) (lf 14967070935)) (node (lf 3375377) (lf 1071967769371230282) (lf 3375377) (lf 3375377)) (lf 7527046288075924013086)))) (node (node (node (node (lf 42334217707533) (lf 9150422816960100646942) (lf 42334217707533) (lf 42334217707533)) (node (lf 34638576050203) (lf 141300398063636) (lf 34638576050203) (lf 34638576050203)) (node (lf 1810641) (lf 1745010708) (lf 1810641) (lf 1810641)) (lf 3473693)) (node (node (lf 33537051025429) (lf 8855364991469339918380) (lf 33537051025429) (lf 33537051025429)) (node (lf 1515697) (lf 1157560355171254308) (lf 1515697) (lf 1515697)) (node (lf 16980517069) (lf 127550328356886) (lf 16980517069) (lf 16980517069)) (lf 3490145)) (node (node (lf 15637749927) (lf 9371927874227233570870) (lf 15637749927) (lf 15637749927)) (node (lf 61029271330831) (lf 639588114242846732) (lf 61029271330831) (lf 61029271330831)) (node (lf 9298276040563618513108) (lf 882798990016725018) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 8043492064049366286352)) (node (node (lf 3288703017) (lf 9372026971011221946454) (lf 3288703017) (lf 3288703017)) (node (lf 16711885013) (lf 909805195020648462) (lf 16711885013) (lf 16711885013)) (node (lf 68727732084829) (lf 9076680881059448520742) (lf 68727732084829) (lf 68727732084829)) (lf 6862945485923151052828))) (node (node (node (lf 43432789811215) (lf 9298275992726942973982) (lf 43432789811215) (lf 43432789811215)) (node (lf 4094074909) (lf 107760797122582) (lf 4094074909) (lf 4094074909)) (node (lf 15638241477) (lf 5503139860) (lf 15638241477) (lf 15638241477)) (lf 3260715)) (node (node (lf 52228882915343) (lf 8855274920576303972398) (lf 52228882915343) (lf 52228882915343)) (node (lf 125358554284229) (lf 1157562554328760358) (lf 125358554284229) (lf 125358554284229)) (node (lf 69826572574767) (lf 91264968343574) (lf 69826572574767) (lf 69826572574767)) (lf 3408241)) (node (node (lf 128654538801323) (lf 9298122885732774887482) (lf 128654538801323) (lf 128654538801323)) (node (lf 7583965257) (lf 738667307118805004) (lf 7583965257) (lf 7583965257)) (node (lf 136905775538359) (lf 130849266352154) (lf 136905775538359) (lf 136905775538359)) (lf 9298140877041540218896)) (node (node (lf 1499317) (lf 141303753916449) (lf 1499317) (lf 1499317)) (node (lf 137453853442267) (lf 1125977980355690510) (lf 137453853442267) (lf 137453853442267)) (node (lf 115457138711704186097745982) (lf 9224254835848416624682) (lf 115457138711704186097745982) (lf 115457138711704186097745982)) (lf 9371765730346996776988))) (node (node (node (lf 10035389090458612408332) (lf 9371765736944066543656) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 4228341791) (lf 93469293232154) (lf 4228341791) (lf 4228341791)) (node (lf 136905372803273) (lf 1071947978161569812) (lf 136905372803273) (lf 136905372803273)) (lf 3547567)) (node (node (lf 1319057) (lf 9371900848231422787630) (lf 1319057) (lf 1319057)) (node (lf 128107132035269) (lf 1157555959272161348) (lf 128107132035269) (lf 128107132035269)) (node (lf 1144046262788145326) (lf 1126007667169984534) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3473785)) (node (node (lf 11879686309) (lf 9371927884122838220872) (lf 11879686309) (lf 11879686309)) (node (lf 1744981) (lf 765688907970199564) (lf 1744981) (lf 1744981)) (node (lf 66528306077753) (lf 9076545771971115532324) (lf 66528306077753) (lf 66528306077753)) (lf 7822230218754297856024)) (node (node (lf 12685058213) (lf 1157555955514064908) (lf 12685058213) (lf 12685058213)) (node (lf 14832804045) (lf 9002758783581515202574) (lf 14832804045) (lf 14832804045)) (node (lf 2105585) (lf 9076707919149887209540) (lf 2105585) (lf 2105585)) (lf 8043744272225569259548))) (node (node (node (lf 5838725143) (lf 9371927866530652176424) (lf 5838725143) (lf 5838725143)) (node (lf 516153) (lf 137449758998554) (lf 516153) (lf 516153)) (node (lf 1925323) (lf 1044946171204288532) (lf 1925323) (lf 1925323)) (lf 3457357)) (node (node (lf 100617059377319) (lf 9371864822732938641460) (lf 100617059377319) (lf 100617059377319)) (node (lf 51132458688581) (lf 134149076582482) (lf 51132458688581) (lf 51132458688581)) (node (lf 2007157) (lf 747687700647411738) (lf 2007157) (lf 2007157)) (lf 3506559)) (node (node (lf 97318524477583) (lf 9150666037728258162766) (lf 97318524477583) (lf 97318524477583)) (node (lf 65426781003799) (lf 78067070566414) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827243630683) (lf 9002920925262728740900) (lf 69827243630683) (lf 69827243630683)) (lf 6198817663272125448220)) (node (node (lf 8120639541) (lf 882794047180668942) (lf 8120639541) (lf 8120639541)) (node (lf 17114587351) (lf 9224254820455253835790) (lf 17114587351) (lf 17114587351)) (node (lf 3490065) (lf 9003083075740035301450) (lf 3490065) (lf 3490065)) (lf 8043564129339985739806))))) (node (node (node (node (node (lf 13490135185) (lf 6863008537417445982238) (lf 13490135185) (lf 13490135185)) (node (lf 12416639145) (lf 1157552657113350158) (lf 12416639145) (lf 12416639145)) (node (lf 778329) (lf 1044913185855520782) (lf 778329) (lf 778329)) (node (lf 3326229) (lf 1099009158747635794) (lf 3326229) (lf 3326229))) (node (node (lf 10330573028833030774806) (lf 9372062974519473537064) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1056825) (lf 1157518573728776228) (lf 1056825) (lf 1056825)) (node (lf 16846250187) (lf 130849266352148) (lf 16846250187) (lf 16846250187)) (lf 3227987)) (node (node (lf 1384489) (lf 9371927873127721943092) (lf 1384489) (lf 1384489)) (node (lf 13758980293) (lf 1157555961688080488) (lf 13758980293) (lf 13758980293)) (node (lf 1675407239156768852) (lf 1071946878649925658) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 8043465042451602014224)) (node (node (lf 131404458746027) (lf 8855419056655101018196) (lf 131404458746027) (lf 131404458746027)) (node (lf 5973401625) (lf 909805195020632078) (lf 5973401625) (lf 5973401625)) (node (lf 13946297033705294348346) (lf 1125990074984054820) (lf 13946297033705294348346) (lf 13946297033705294348346)) (lf 6862900449926877265948))) (node (node (node (lf 95118293082253) (lf 8043699237328807100446) (lf 95118293082253) (lf 95118293082253)) (node (lf 12685107371) (lf 134151224066068) (lf 12685107371) (lf 12685107371)) (node (lf 1777825) (lf 111055640641556) (lf 1777825) (lf 1777825)) (lf 3490079)) (node (node (lf 85837127663781805736280084) (lf 9371927868729675431980) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 2105505) (lf 882796797234806822) (lf 2105505) (lf 2105505)) (node (lf 15369609389) (lf 765702099425329174) (lf 15369609389) (lf 15369609389)) (lf 3228003)) (node (node (lf 1400875) (lf 8855337977568157040698) (lf 1400875) (lf 1400875)) (node (lf 13893197967) (lf 639588118403596300) (lf 13893197967) (lf 13893197967)) (node (lf 2023543) (lf 1125993373518610458) (lf 2023543) (lf 2023543)) (lf 9297942718657935556624)) (node (node (lf 7583703057) (lf 9372063002007264231514) (lf 7583703057) (lf 7583703057)) (node (lf 51133398278219) (lf 1107963581577740302) (lf 51133398278219) (lf 51133398278219)) (node (lf 14020102025499227422780) (lf 9224281855247157641254) (lf 14020102025499227422780) (lf 14020102025499227422780)) (lf 9297933718055750565916))) (node (node (node (lf 113811198828687) (lf 7379481348182792060968) (lf 113811198828687) (lf 113811198828687)) (node (lf 12685107381) (lf 17247649814) (lf 12685107381) (lf 12685107381)) (node (lf 16443547845) (lf 137447140966420) (lf 16443547845) (lf 16443547845)) (lf 3506477)) (node (node (lf 122056529404046) (lf 9150485876150976970798) (lf 122056529404046) (lf 122056529404046)) (node (lf 1753288) (lf 93469293559850) (lf 1753288) (lf 1753288)) (node (lf 13503521126143666798638) (lf 909820588183601174) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3539313)) (node (node (lf 11068316686594672508940) (lf 9371927876426256826426) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 16174948559) (lf 76971317051404) (lf 16174948559) (lf 16174948559)) (node (lf 135805995245751) (lf 1099005860212703258) (lf 135805995245751) (lf 135805995245751)) (lf 6346382606463792283672)) (node (node (lf 1532087) (lf 141296639623180) (lf 1532087) (lf 1532087)) (node (lf 6241869901) (lf 738668409717555214) (lf 6241869901) (lf 6241869901)) (node (lf 9445881521099733975230) (lf 9224281857446180896810) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 8043618171436002656284))) (node (node (node (lf 46732801155093) (lf 9297996775047603634216) (lf 46732801155093) (lf 46732801155093)) (node (lf 8523341871) (lf 141300800765978) (lf 8523341871) (lf 8523341871)) (node (lf 1117024664621449384) (lf 93463991631892) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3293509)) (node (node (lf 99517413531813) (lf 9298140893534214635566) (lf 99517413531813) (lf 99517413531813)) (node (lf 1486237360290627659) (lf 141300800831562) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 13577380161132323012656) (lf 1126010965704917014) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3309947)) (node (node (lf 6936768500368374268044) (lf 8043708269816829296716) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48933972254741) (lf 909804096046317580) (lf 48933972254741) (lf 48933972254741)) (node (lf 9445854497302812360888) (lf 8781415881189735350308) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 9371783742546483036184)) (node (node (lf 65424633159703) (lf 88520215658510) (lf 65424633159703) (lf 65424633159703)) (node (lf 6376087639) (lf 765690007481827342) (lf 6376087639) (lf 6376087639)) (node (lf 3416479) (lf 1126007667170099268) (lf 3416479) (lf 3416479)) (lf 9298239962830412316700)))) (node (node (node (node (lf 13423018128) (lf 7379535385880762466334) (lf 13423018128) (lf 13423018128)) (node (lf 16711622837) (lf 1157559254183215118) (lf 16711622837) (lf 16711622837)) (node (lf 1056857) (lf 1125977980356149262) (lf 1056857) (lf 1056857)) (node (lf 3490073) (lf 9224471046013926146158) (lf 3490073) (lf 3490073))) (node (node (lf 50029859676187) (lf 9371729710346070769708) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564857) (lf 1157536165915082788) (lf 1564857) (lf 1564857)) (node (lf 16175161549) (lf 1108019656671526932) (lf 16175161549) (lf 16175161549)) (lf 3539285)) (node (node (lf 97318121824421) (lf 9372080995515052818484) (lf 97318121824421) (lf 97318121824421)) (node (lf 14832738445) (lf 1157559260625666158) (lf 14832738445) (lf 14832738445)) (node (lf 139104664576213) (lf 882796790993436698) (lf 139104664576213) (lf 139104664576213)) (lf 7600761199080276983824)) (node (node (lf 7010555477762724118670) (lf 9298239993616737894484) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5973286937) (lf 1098956382188765198) (lf 5973286937) (lf 5973286937)) (node (lf 9372081034555501134042) (lf 765703201621360678) (lf 9372081034555501134042) (lf 9372081034555501134042)) (lf 7822131141761518780444))) (node (node (node (lf 112160656195725) (lf 8043735266125826129950) (lf 112160656195725) (lf 112160656195725)) (node (lf 16845856939) (lf 10804740118) (lf 16845856939) (lf 16845856939)) (node (lf 2900074) (lf 135247849242644) (lf 2900074) (lf 2900074)) (lf 3309861)) (node (node (lf 120958896832669) (lf 9372080991117006307372) (lf 120958896832669) (lf 120958896832669)) (node (lf 178125984563269) (lf 91270270304294) (lf 178125984563269) (lf 178125984563269)) (node (lf 1080992568731861164) (lf 1071946878649925654) (lf 1080992568731861164) (lf 1080992568731861164)) (lf 3178857)) (node (node (lf 1342130966965354539) (lf 8043699252721969889338) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 16040714383) (lf 9076437672385918910476) (lf 16040714383) (lf 16040714383)) (node (lf 69826975031351) (lf 1071964470836232218) (lf 69826975031351) (lf 69826975031351)) (lf 9297996761853464100880)) (node (node (lf 16174686383) (lf 9372081028500401651824) (lf 16174686383) (lf 16174686383)) (node (lf 67626341195803) (lf 882783596853805070) (lf 67626341195803) (lf 67626341195803)) (node (lf 9445872513900345000124) (lf 1125991174495682598) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 8043564128240474112028))) (node (node (node (lf 927837191354318991) (lf 8043564134837543878696) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12685058221) (lf 134151224066070) (lf 12685058221) (lf 12685058221)) (node (lf 66528037642313) (lf 909817289648668692) (lf 66528037642313) (lf 66528037642313)) (lf 3506491)) (node (node (lf 270367) (lf 8855364992568851546158) (lf 270367) (lf 270367)) (node (lf 1477237858288402505) (lf 1157555957527330858) (lf 1477237858288402505) (lf 1477237858288402505)) (node (lf 132507191861423) (lf 1125993373518610454) (lf 132507191861423) (lf 132507191861423)) (lf 3211639)) (node (node (lf 11879686315) (lf 9298276008120105762874) (lf 11879686315) (lf 11879686315)) (node (lf 14027432081) (lf 6125057699778824273932) (lf 14027432081) (lf 14027432081)) (node (lf 1117028513516011702) (lf 1126034055449444378) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 6862900447727854010392)) (node (node (lf 133053390700724) (lf 1157516373094875148) (lf 133053390700724) (lf 133053390700724)) (node (lf 6241820701) (lf 9224110705267177717774) (lf 6241820701) (lf 6241820701)) (node (lf 1056895) (lf 9003083058147849257002) (lf 1056895) (lf 1056895)) (lf 9371783744745506291740))) (node (node (node (lf 2080579607) (lf 8043735271623384268840) (lf 2080579607) (lf 2080579607)) (node (lf 12819325087) (lf 141302814277658) (lf 12819325087) (lf 12819325087)) (node (lf 7449960523) (lf 1125993373518610452) (lf 7449960523) (lf 7449960523)) (lf 3162443)) (node (node (lf 125355869667493) (lf 9372026949020989390894) (lf 125355869667493) (lf 125355869667493)) (node (lf 120410416455883) (lf 1157560357721391178) (lf 120410416455883) (lf 120410416455883)) (node (lf 9445818464106941382832) (lf 135247849734166) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3416479)) (node (node (lf 25841409253391) (lf 9371900864724097204300) (lf 25841409253391) (lf 25841409253391)) (node (lf 1098999269854716100) (lf 1044912086343893004) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 2056315) (lf 882795692421578788) (lf 2056315) (lf 2056315)) (lf 9150566928849641881624)) (node (node (lf 12819292327) (lf 141296773840910) (lf 12819292327) (lf 12819292327)) (node (lf 8523604055) (lf 9224137726864941989902) (lf 8523604055) (lf 8523604055)) (node (lf 3547567) (lf 9076897070334237114436) (lf 3547567) (lf 3547567)) (lf 6862945487022662680606)))) (node (node (node (node (lf 1155085) (lf 7896044219945569435678) (lf 1155085) (lf 1155085)) (node (lf 1531963) (lf 1157562552718147598) (lf 1531963) (lf 1531963)) (node (lf 2105567) (lf 9224443971639603740686) (lf 2105567) (lf 2105567)) (lf 3293467)) (node (node (lf 1270064576834289691) (lf 9371783753541599313964) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1548465) (lf 1071946882073083940) (lf 1548465) (lf 1548465)) (node (lf 15772262573) (lf 107756703137814) (lf 15772262573) (lf 15772262573)) (lf 3408225)) (node (node (lf 11879653543) (lf 9371864823832450269238) (lf 11879653543) (lf 11879653543)) (node (lf 61029271330891) (lf 1157562559563251828) (lf 61029271330891) (lf 61029271330891)) (node (lf 136905641074869) (lf 1098969576328445978) (lf 136905641074869) (lf 136905641074869)) (lf 6346391609265000529936)) (node (node (lf 8781505959783715618958) (lf 9372081013107238862932) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16711885015) (lf 747675606019391502) (lf 16711885015) (lf 16711885015)) (node (lf 9298289549712696230074) (lf 8560172046994641551398) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 9150296715071022415900))) (node (node (node (lf 1171471) (lf 9298140884738121613342) (lf 1171471) (lf 1171471)) (node (lf 4094124061) (lf 141298384551958) (lf 4094124061) (lf 4094124061)) (node (lf 16242262244) (lf 93461307146260) (lf 16242262244) (lf 16242262244)) (lf 3522857)) (node (node (lf 34636696870935) (lf 9150404811357684154414) (lf 34636696870935) (lf 34636696870935)) (node (lf 125907840344261) (lf 1157559255793827878) (lf 125907840344261) (lf 125907840344261)) (node (lf 1957999) (lf 765703198936973334) (lf 1957999) (lf 1957999)) (lf 3244399)) (node (node (lf 129205167055019) (lf 9150539925943575281722) (lf 129205167055019) (lf 129205167055019)) (node (lf 5436465169) (lf 76971317035020) (lf 5436465169) (lf 5436465169)) (node (lf 1684415537855774774) (lf 1071967769371164698) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 9371864802941729341456)) (node (node (lf 11879653521) (lf 141302814277665) (lf 11879653521) (lf 11879653521)) (node (lf 67626072629275) (lf 1071934784021938190) (lf 67626072629275) (lf 67626072629275)) (node (lf 69827243663423) (lf 882798990956462122) (lf 69827243663423) (lf 69827243663423)) (lf 8043591149838238384156))) (node (node (node (lf 10035244966473436872716) (lf 9371729708147047514152) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 16980091053) (lf 90170758299674) (lf 16980091053) (lf 16980091053)) (node (lf 1621361844068098120) (lf 909818389160312852) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3473729)) (node (node (lf 1319071) (lf 8855392014166615818286) (lf 1319071) (lf 1319071)) (node (lf 1646789) (lf 1157562554597195818) (lf 1646789) (lf 1646789)) (node (lf 1144046262788374734) (lf 1071964470836232214) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3408249)) (node (node (lf 103915460059277) (lf 8855392028460266979400) (lf 103915460059277) (lf 103915460059277)) (node (lf 185823237144659) (lf 7453232280287582666764) (lf 185823237144659) (lf 185823237144659)) (node (lf 66528440393817) (lf 747687703600218148) (lf 66528440393817) (lf 66528440393817)) (lf 9297915701458217795608)) (node (node (lf 11363716799950966136852) (lf 88520081948684) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 14832853205) (lf 747675608972312590) (lf 14832853205) (lf 14832853205)) (node (lf 2105599) (lf 8560199085085080240196) (lf 2105599) (lf 2105599)) (lf 9371864809538799108124))) (node (node (node (lf 5838675991) (lf 9371900844932887904296) (lf 5838675991) (lf 5838675991)) (node (lf 12819226783) (lf 141303619682330) (lf 12819226783) (lf 12819226783)) (node (lf 7181262891) (lf 1107993268392067092) (lf 7181262891) (lf 7181262891)) (lf 3293515)) (node (node (lf 30239724216359) (lf 9371765743541136310324) (lf 30239724216359) (lf 30239724216359)) (node (lf 128657491853515) (lf 141302814277714) (lf 128657491853515) (lf 128657491853515)) (node (lf 16846348531) (lf 1126030756914511894) (lf 16846348531) (lf 16846348531)) (lf 3539325)) (node (node (lf 61026049777679) (lf 9372081008709192351820) (lf 61026049777679) (lf 61026049777679)) (node (lf 134155184283844) (lf 1125976880844521484) (lf 134155184283844) (lf 134155184283844)) (node (lf 68727732002907) (lf 9224254832549881741348) (lf 68727732002907) (lf 68727732002907)) (lf 9372026936926361485336)) (node (node (lf 3825655833) (lf 1157516373229092878) (lf 3825655833) (lf 3825655833)) (node (lf 14967070927) (lf 8781532962685419290638) (lf 14967070927) (lf 14967070927)) (node (lf 3408145) (lf 1098989367538106442) (lf 3408145) (lf 3408145)) (lf 8043555122140730982430)))) (node (node (node (node (lf 42334217805837) (lf 9297996769550045495326) (lf 42334217805837) (lf 42334217805837)) (node (lf 67624193450027) (lf 17247649812) (lf 67624193450027) (lf 67624193450027)) (node (lf 2105565) (lf 90162369576980) (lf 2105565) (lf 2105565)) (lf 3490077)) (node (node (lf 51129237069845) (lf 9371873825534146887724) (lf 51129237069845) (lf 51129237069845)) (node (lf 1515681) (lf 1125990077601628196) (lf 1515681) (lf 1515681)) (node (lf 16980517037) (lf 134148203429910) (lf 16980517037) (lf 16980517037)) (lf 3514795)) (node (node (lf 11879653541) (lf 9372026953419035902006) (lf 11879653541) (lf 11879653541)) (node (lf 14027448523) (lf 6051171644292049518604) (lf 14027448523) (lf 14027448523)) (node (lf 9298276040563618513076) (lf 909820588183601178) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 7822194185559232315408)) (node (node (lf 3288702993) (lf 9150666044325327929434) (lf 3288702993) (lf 3288702993)) (node (lf 14564368537) (lf 78070828679182) (lf 14564368537) (lf 14564368537)) (node (lf 68727732084797) (lf 9224254833649393369126) (lf 68727732084797) (lf 68727732084797)) (lf 8043537106642709839900))) (node (node (node (lf 43433863553039) (lf 9372080983420424912926) (lf 43433863553039) (lf 43433863553039)) (node (lf 8389107765) (lf 141300398063638) (lf 8389107765) (lf 8389107765)) (node (lf 15638241445) (lf 127550328356884) (lf 15638241445) (lf 15638241445)) (lf 3309867)) (node (node (lf 52231030431771) (lf 9150422825756193669166) (lf 52231030431771) (lf 52231030431771)) (node (lf 125358554316997) (lf 882798996258062378) (lf 125358554316997) (lf 125358554316997)) (node (lf 62129856700463) (lf 1071947978161569814) (lf 62129856700463) (lf 62129856700463)) (lf 3441009)) (node (node (lf 128655344107691) (lf 9371909862027747311674) (lf 128655344107691) (lf 128655344107691)) (node (lf 5436416017) (lf 747674506507763724) (lf 5436416017) (lf 5436416017)) (node (lf 140204444672215) (lf 134148203888666) (lf 140204444672215) (lf 140204444672215)) (lf 9371927853336512643088)) (node (node (lf 16308953269) (lf 137449759055994) (lf 16308953269) (lf 16308953269)) (node (lf 1126021967399051466) (lf 6125057700878335901710) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 115457138711701987074490430) (lf 909820588720734250) (lf 115457138711701987074490430) (lf 115457138711701987074490430)) (lf 7379535384781250838556))) (node (node (node (lf 9731956877) (lf 7379535391378320605224) (lf 9731956877) (lf 9731956877)) (node (lf 8523341883) (lf 141298653020186) (lf 8523341883) (lf 8523341883)) (node (lf 136905372803241) (lf 1098969576328445972) (lf 136905372803241) (lf 136905372803241)) (lf 3178821)) (node (node (lf 1351717) (lf 8855401021365870575662) (lf 1351717) (lf 1351717)) (node (lf 14564270277) (lf 1157559257807093828) (lf 14564270277) (lf 14564270277)) (node (lf 1144045712696787118) (lf 111056177938454) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3539321)) (node (node (lf 11879686285) (lf 9298239987019668127816) (lf 11879686285) (lf 11879686285)) (node (lf 48933972369429) (lf 882782498282045452) (lf 48933972369429) (lf 48933972369429)) (node (lf 113643749955258445950812216) (lf 9224119724561060380708) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 7527091320773662916632)) (node (node (lf 16443220149) (lf 1098966829160628236) (lf 16443220149) (lf 16443220149)) (node (lf 16980353237) (lf 9076545759876487626766) (lf 16980353237) (lf 16980353237)) (node (lf 3187075) (lf 9224281871739832057924) (lf 3187075) (lf 3187075)) (lf 8855419025868775440412))) (node (node (node (lf 5838921751) (lf 9150666016837537234984) (lf 5838921751) (lf 5838921751)) (node (lf 516145) (lf 141304022384666) (lf 516145) (lf 516145)) (node (lf 1925291) (lf 1071967769371164692) (lf 1925291) (lf 1925291)) (lf 3490125)) (node (node (lf 100067236446375) (lf 8855392017465150701620) (lf 100067236446375) (lf 100067236446375)) (node (lf 42336231399437) (lf 141303619682386) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727597867093) (lf 765702099425329178) (lf 68727597867093) (lf 68727597867093)) (lf 3539327)) (node (node (lf 105015105904807) (lf 9298239990318203011150) (lf 105015105904807) (lf 105015105904807)) (node (lf 12618104422856315822102) (lf 738668406630416398) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 69827243630651) (lf 9076707901557701165092) (lf 69827243630651) (lf 69827243630651)) (lf 6346391615862070296604)) (node (node (lf 3825541145) (lf 1157532865903755278) (lf 3825541145) (lf 3825541145)) (node (lf 14967038111) (lf 909805195557945358) (lf 14967038111) (lf 14967038111)) (node (lf 3522833) (lf 9224444004624952574026) (lf 3522833) (lf 3522833)) (lf 9297942726354516951070))))))
set_option maxRecDepth 524288 in
private def p25427 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2462015c1a10bae176c49085dd0bb2109420f84ab00560e241c68919122a0ad41b8491f876e2b9a42ec0d301111ef60d3834109d51d8611f85a8805717742ec81a1095612b42eb841f054e0a6c76287610f7a00ac059476191ee175c2ed89210bba247c2ec89230b9a0f5412285a91d9e1bb414282010406179c42e87610d7a13ac005833d12293b162eb85db124217644918425083e3b12767c24507aa158c2d48ecd8dae3b2637786ec9cd710bc73586a29d8318bc333c6930ccd23de2ee81a10bb23b0476484ad11ee175c2ed89210bba247c22782d7122923de2eb85dd123e176c490845110ba0a8414d88f71d97039c0f14ec99d82175c2ed89210bb2248c212841f08860dbc48c84ff15fe3b0c56f46118bde184247bc5d70bb624842ec892311ee140457f8425083e0dbc56f89191d870d8c5144ec183423ad6220891789ea10da0d0ceb5034210c42ed84350bb211fc23d8ec30a3a13f42eb8425083e0dc41868ec1122d3ad621885db086a176423f847b03423b0c28e847d0bae24842ee891f0852107c20b82a50536059c75a84b51d4624541dc844f123a3b1e5868ae907622bda0d0c5d70bb624842ec8923084a107c0d08ec589fa13fc1b98918912711f421885dd0bb61764214846708ca039c75184b4834306844498e451451068672281a0912739142eb829b083e0a9c4f080b30f7a026c53b43cd812215ec53f40a7814e186c2f386090111068623d847f086a10c400b85d70bb624842ee891f0bb2248c2e68425083e3b0c06f8163112612d40d0824302920c3432283790bd6246437984ff079a16a2761c2a105360a540f18231039d3b062eb85dd123e0ce42ec8923002e176c20f82a70536147476080af0f793b061e885cd084a107c12285a90de617ac33e830505560dc275fc2af0cbf10bc32f8ebd8dc21a8a75ac5d70bb624842ec89230bba10a420f82a50536059c25684b5086a11f42328311056a147448c84ff1d693aee20f82a7053602ca75acad313c2175c152829b1d6a2a6a75cc3d5048a029c75bc61f0bda1bd42d44eb582ce05144494e45889213d47224eb38bba176423c84aa9d6307540724eaf8286388a756c5dd0bb211fc2554eab88be15b23d3ceab047208d43d34eab8f46090c3e64ea9852a105c0654ea784a23a9606c80ae9d470ad41ee83109d430f5c1ec82be8ca7194c1454e9f88e2388e2178e2302593a762f786a09d1b17a436c40a59d1a0292321c6ef0c851a762f6869d08253a6e12183d102920c14323867f8d3e19fa37cc6fb0df13a666c383b31b01192e377864a9d2f1a1c309c6d10c252a265458a8905513a5621e82bc9397118c2b649c9939627241544a9f953e2a841544e93891210da748c439086d031606b80c49d1f11ec21b4e8d8c3e0a2c2f686589d172a8c55282a88c7b185435c863c9c87390c0974e898ce61a1a373c6930dcd3a1e24284369d0b122c17c4e838b821542740c489045e050273fc481086d16fe2e785be9cfb17441ea828b0156194c73dc6ef0c3539e62ea84e91cef0a2c36086c30cad39b63438e178da21b924c1c4f9086d1a4637d86908d4b1a94217497f8bba17642eb8983097a25fa431c17102ee27ea42fc41f082e0ef22c1c429054e0a9401480608ae317642eb85710af215fc2c189a88afb17742ed886510be113c43145718bb2175c2b889470aee254a2b8c57d0ae2251270ac3131c7117962f286408bc7178c24085d90bae13ec2c8822f01ea1774152829509ae1364197818e9c2711dc43bc2ed1097390c09846a78bba175c26b46738da219ca2f1c5d90bae11ec2f184fb0b1d18ee09984ac8bc711ec2ec85d7074a39b473884330b2208bc2f186a68bc318ec07085e10c551aa61b08e5e8d4f2be456e80f50bb61764212841f054a0a84220844508720dbc5878a99024a2c1c1b0810910ea21cc1ac85010d1a038c318c5e50c61178e07a82170bc62b24709868988e238ba2f1c217083e1094220836f088a03d414a82a503220e942eb82a1087204943448ad3158238541b085e310ee1304425468988e2178e21786a70d5217842f1863b0d12385c1ac8ad306c22b0273ac5db0bb210bc35186a90bbe178c314868901c60d640e8835d0a4139ce17d82b29ce311ec737c4fb086d39b620f8417077611ec22189398bba176449c4e6b8bbe18a40724e698d0e0d62733c3590566399671a86829cb317742ec8e588c031b843004e6381360252730c37b06b51a2e349868a9cbb39742174e5f885e0d6472ec6a91cb71ae43444e5982aa12b272bc2d508c939562f1868906b524e618384aa926f176c2ec89370a0224e2523c005148d394e04d806c9ca31aa42174e4f8dc218a2726ce210ce5392e712812e9c930bec71e4e4788de11c4562452f8a5e23ca722c5db0bb2078428f4e399c720bb2721c63f1c831a4c33b4e3f951e04245744e3d9c720baa713c4711c4d38ee54d8109161121fe2ee85db0bae221c43f84bd10a538e671586729c6f19bc71ac6e10cbd38ce02f804c91cb17742eb88e511d212ec1764e3181360092717c42f1c4604c2716c6d10c7538ae2f08e298d4e10ba713ce171c4b10bc711c63b1c431b443534e1f949a05c451c4e1d8bba175c0c184d89c3705c470cc4710261385e0b881309c2b2b2c0848a869c272be40b88ab09c230a9415080fd0249) (q (ReplayFast.packedGroup 6 0x179e01385db0bae254422888688b2b02440468838879b175c1e687b08abf088c09743cd8bb2175c47a88e9079a230a0a9c1530e2a007c3914153803600743d440b386620b12013c5dd0bae107c153829b02a6009c05987e883430b5c00740a788f61652013c5e90bb2175c2ee89af048a0f540a985db135a17342148425082e029c4c881a10eee0e44101883b09fa242c0138ea30b521bb42f386d70abe149c4a6c383058d242e0a982fb10763914449483b8bae17740538a37132117b617d838985ae0aea053c5e90bae177420f8417054e0a5405380c91076023c1dd89a2814f175c2ed85dd135a17644d7824507aa109415382a1133a0e24068820300ca029a2f4c5e90bba17642eb8417054e0a54064883b0bda268c04781a10eee01c40158a5100c6242c4a68a7f090e06ec2ca494d8bb2175c2ee89af0af606ec4a64a518bae176c2ee89ad04060e442ec89af048a0f5406880a68bdb175c2ee8425054e0a842f6899d81161dda2f6c5d70bba0a5420b85e9054e032441d85d9084a107c0398071133a00ac2f683bd0706121c2a385908bdb175c2ee8295082e17a415380c9107617644d785db135a1734212841f0722080c0398071133a00ac1c183bd0a4e15bc2f685010376242a2f6c24507aa1694766855e8bd317a42f386ed0bb2175c2ee89af048a0f542ed89ad0b9a29442f689909c3b112c15e4a518bd2179c37685d90bae17744d7824507aa173451b84fd0b5128de212841f06e517b627f85a88bd3175c2ee80d10bb626b430481a10eee0e44101808682a717642eb85dd135e176c4d6801703421ddc0698391040617a448581530bda27ae20f82a7053602ba4bbc0d307aa018c49841538bba175c0d087770e8220ec039899d02a6232e212841712320e0a2f4c5d70bba054c0d08777123206f42f488cb005525be537855514f524662ed85d703e213e42a646358d8618d2477c0d31231232e2eb85db0bba26b4212841714a20e0c46546558516021c32a860b8db6182a2f6c7e907aa018c49885ed010922ae32a828a8e83105c15382950191054e2eb85dd03421ddc0a985d9135e176c4d6841f054e0a6c2f4890b0a021d045148063015e1fa23a0c1a102a6175c2ee87770bd2176c2ec8425083e14843a0851f088e0dc23a0c5dd0bae109420b82a1052a13c40fa838312dd17a62ee85d7082e0a9c14a81bd00560324038883a82a728dc0a9800313d5137621e846482a713742eb85db0bba26b40d0877704060e440698017054a0a8401b805f010e1d04006800f0c160b6c2f481250bf2054c02b819f1155137651b85dd0bae28e44bb89eb1c3a23bc70f832f09b9387651b8a3912ee27ac2eb85dd054a0a540c889b9865e25524bbc5dd0bae0a9414a803702de063c477497581a6022402e89738c161b6c2fc496f933a01e4015496982ea2ad2307c69f0c1d25865608add02e22aa24aac47909ad24c612280aa8ec314043b048838bba176c2ec84410a3a10d4256486b8bba175c435844f110521ae2ee85d710d62582491c4130182188631086948df7104c2fdc60b0db61a622f5c5eb0bf5188637d8620924311e426c4919811217b405546cf8dc61b3a48ac5df0c52038247ec3310591220e22a888290d7114443548cb8a5a2672449c5dd0bb20a9414d84b108823ab40b3486d95da0ec458b47d785c20aea336c2b30bff3b0407145ef8bde17fa319c4851c39045621f85dd0bb6045423343358cbe0aca076c6a3085d039e2178e4d05d1009e2ee85d9054a0a6c258802701ce11047568e4502cd039e01385d90bba12c42eb85db12ea25dc212841f054a0a6c33684ff12de039c0b38ead08860dba073c5d70bb625d42ec897709fe25bc3eb80270bba12c44b985cd054a0a5406f80e702aa03b443684ab1d6608040d2845108f6224c56589b7160e2c342cf810d0c6617a432a86bf051613ac0b983350682232c4b48737008a0652336c7d7004e17642ee84b10bae176c4ba89730cda039c076886d08a2119c58447d7804e17642ee84b10bae176c4ba897712e623f436e85010cda05542228eb301e2044c5878ad30bae0a9414a8191156e05c4465466d8bb217742588143054a0a6c0b38a9b1d5a10e42218b0915be113c228861b855e3b0407040278bb2177425885d70bb625d44bb89730b9a107c153829b002e058c30d80270cda23f411f86dd161226e4227845112aa21b40048737034e0d0402e85f70bce1bb42d483d50fad1b762ee85db0bb2110428f8435095519b600b85d90bba12c40b1861b02b6175c20f82a705361b7422084ab08f611f433687d7815e1f5a36ec5d90bba12c40b186c185420a6c0f1461b8bb6175c4ba85d912ee0a8414d84fd0a02078c47e45ed8c361bbc30440278bb21774258815b002e175c4b985cd0852105c1528295089a10e42558eb308f611f433687d7004e1cdc06a81a7068213ac36285ed0bfa016401b81950662232c01f89688cdb175c2ec89770b9a107c20b829b052a03441ea82450b521bd42f6861f015208c41df8931012225c225ac5eb0d8112c625a84310961002e2ee85db08ce002c23245258ac60b4436e86c30cd9148629284330a410b3e35f85e90cd60b3a47bc2ab06f118de2f786368343109415382a1011500ae2eb85db124217644918425083e23dc01584430872110458484ff06f2) (ReplayFast.packedGroup 6 0x3a7432d4ecd8516197432d4ec5800a32b2710c05f00611ade19782c8852304b407c80e0833310bc71086b68327064c14881988a5f11b42974ec1823a0402533c62901c11b9e2448a668cef162437386769d7b11fc0ad813e9d730604082457d88a615f275bc46d08e62baa19ec5d90bae0cf2754c4bb128d299e2ec85d709f6299a552c5550a69234627f88dc8da71ae436948538bba176c42488d108a2233a427c0031565211e5598ab915622ab455e83b10b6638aa374c5db0dd2213c429844f108d25a64b4816f02ee2b3a4b4c96915493a8e0f38a3894cf08bc2c84629885e3af4314491f94ce247c5354a67876a0ec45334e2b8bb6175c01389a708a221f2537c41f082e0efa4cdca6f1579244e4898e8f133529be0028a549337176401589130aea246a49fc5b30b2924f62ee85d9004e26842ba8940927717642eb893b1d1e24fc2b9893c93031b4435b497d88da16cc372496394de2ba44afc473076e0bb249dc5d90bae257c49d46e58b1238ac37249498d6a1a12493c3b513311ba62ee85db0dd1238608480e091bf260446884bd12f9231e0a2812e918b05a4717488790d617742ed88810aea15f44a48455124d22062ee85db0bb22202435c5db0bae009c435888708a6258a42ac5891cda0d6a320c5dd0bb61902427c45108a6231a426c5d90bae215c42a8573109d1ba6475885108aa2312320c8e1109a114446f457f8c82162432886e88af315e42bf800a933339741ad48e388ea38ba443c5db0bae21ac44348b582e22af2297c5b3099114b62ed85d70a5e14b42958529116914b62eb85db0a5e00ac29688e28d6b1b8c35a495f933215d44cd46ad8d5a10ba440c9ab110211544af49138bb200ac488857312253a3e2c0857b001523361118e2e911b3abc256488b88ee039a3fdc5d7001623a42bd88c28f63223425d888a854f05bc7114043854a00dc14a819505c6107c20b829b04620efc3d88043117224cc0ba8e5880870b8c20f8417077e0a9c01b8ea90636396440c804311751ec6171841f082e0efc15380371d5217642eb882d02ea0c6c3fd88d511a623342ba87b09cef0bec07348a5912a15d445244c3898612fc0134e5994e60edc589482d94e6088c589482b803e1c4a01fc03d007e1ff23fdc5dd0bae20b441584bd0ff539361db851988e638f2044c0d100ca07fc044450f8a1e146421b48b7836601821fcc3f90b9514be45b852f11c1131626284510a650d2e1a583d9085913a62ea84e894ff0d4c0304a598a360f7c2d74a518bb2083c28a8568946f09142d34a2989ee3a3a3ebc43d0fad271e104838c935b110c15d499d88860afa4cbc39507f60d14216499188f2137a4b2c0cf0666010c310c4130c42030a055c0d500360f4c055486981a2090400c80aa8bf7080c1c884130bf602121c6c3990115002e2ec85d713d6002c3f6433d89ee1642005c33d001617642eb8425083e0de44cb886900ca0e32434c5d90bae002c212833d083e0de443489968bfb2c1c0b88ab2867b17f417085fd087a0cf244bc443057917f601385d90bae176c4d882d712ca113c0058425083e225c2fe49318302050226ec5dd0bb60b5426e490f8bba176c485c43905b611922fec00b16122a542ec85d705420a6c2fe48af88fe111472c489786e63872434ca29143a0d8450f483b854e3aa236cc5dd0bb610e423343cf80ca0f3c47745fd9446078c0ea890e8a4b1a7c2fe40af834e0d0402c400b815e113422084fd0bb2175c2ed89b10bba1734292800b0ef6080c1c885630db21b6c35f883b089a009c2ec85d70b9a1ef43a1400b815e1104005483b8012119a19ec5db067914962ed80af08820cf62ee8464815f0a6c20f82a7015e0cf42eb85d90fda176c4d88027084a107c41d820307221494227845112ca222400481350e86005c0d3834112ea01941b889968a4b0cf4292483b8bb2175c1c6c2a7084a0a841c645258bb2175c212841f06e220ec4cb433d8bae176427e85db1362009c2e682a7084a0a8415582d712ca0cf4101838d81161dea19ec33d089e0e34292483b94462b6c1b18af6887710ec21b47e9886a147a3e7c3d51d6e24c23cdc0d11d71187e34f861e8d4713c421b42f185ae004a09ac29b052a0bc42ef823109ea04d22efc4f308f61ea209ac1350dd9164e2238436826b110409a843685e3107c14d82a70162175c178859310be1fa42198435027e050c41d82fb0e8216540aa85de8b2b16543f287cf01261e6a2efc5dd0bb629fc52c85df14de119c232810705960b5430d8a628bbf15c401385db0bb2175c21786a30bbe18a4070810708a2179c4d8857b134d16562ca8821011e251a41dc5dd0bb212aa3f4c2f108fe1ea622084368b2717642eb84f309121642178c5930bb2175c27a82f108f61642178c29b054a39140b3841f0bba176420b83bf09620bc438a4593883e0a6c15380b10bae105c14a85931c8a20ec3d489470fd21f3a3d4c29b1c8a107c15380b10bae1ea43f287410b291ea614d82a502ce17642eb82a1052a02443f687a90af62b5c4f28145153d20ee14d82a502ce17642eb89c714be29fc52c8145115e229c2bd88968b2717642eb84f30b251fa604780c910411ec60498a7e8eef17642eb80a68e47107c20b83ba8e2b17742ec844109591bb62ee85d9088211fc25646d79cee13aa2f4c2d70021))) (q (ReplayFast.packedGroup 6 0x2c6c58b830709ba2bd4586846f0aaa227407345fb804613e41e68029086617642ee84350956107c20b846d0b662b841838aef07720ec42178e410bf5284e45d89578aea239a438c5dd0bb621ac25e898d10e211544ab493f95ee0d8458448db91b63b0c57f48db86c20da450f48b1864e0134431c009058900a621a8029039a0502426c8d911b6140445843cd960216cc58240b1962e38ec426402980523d8419384330bb2177421a84ab05de13ec27c8309004612b40a180b081970a94150829b052a218c7ac8e8a8163175c20f841705360a54058823101960f3449f817514be3d8c2ca493f852a105c06585d7142e284c49f89ee941f2b4c0ba8a0e879b0a5414d8231083e02c41e68e9f1ec72b5c2d98ad49ec3105c21284f907060b22014c2ab0bba17642198435095a12ac4908429084a107c20b8311005213e43a0804911fb0e0c47e4f5b88de039a7a0c4b9085d008e49084330bb2177421a84ab00462bac49c8add05f613e427a8b11161e2be41b082b30cca396c7a08a4c8db31b64583402389f20b8c4908429082e008c19882c90393109420b83828047248417184330bb2177421a84ab05f612b47ad83130392008c0ad8f608047248417185dd0bb210cc21a84ad028612ac17d8429083e27741888023115e3d864458ace8047137458382a505422a64092888f01c218bc2f9802300a617a20e4c9210bba17642198435095a0a9414d81051e7a2a647b08167039205027b0c5dd0bb210cc21a84ad0286056c56784771dbd3d7e35286ab08b53d76080800900993d6e16284330bb2177421a84ab05ae10a420f8e3306213d660ba817113ed3d5e3a080508f6317742eb87b09eab050c0964e2382e2388a55ac2fb096123ae2b98e38913f17742ec847b1119227626185dd0bb6175c47584bb11e51fa62ee85db0bb20384071814303a21fa4256488f8212041c0808ab48f6322743d8888e913b130c2ee85d7113a12f444f4f5388fa0c2417a4f51828a299a49cc443127124862ee85d712413d3e23e82f49e9b017c064804a9e9713542e54f49841615aa0c9c193032a06ac0814f4784ee032a4ffc9fd13fe10b27a2c55508b1292e16582c69493292c52482a89e873b243294f4186fa0d5a79fc00119713cf608981009e77093c0d482a89e730b241628395070527664ec89d705513cde5358a6905513cd62aa845a9e670d8428645098aaa1422798c6731d560ba2797c2d705893cb61b08c5e9e570e7c0454f29862638ca793c143025d3c961a382c49e470ecc714842f0ce61a2c76e4f219db61b2a78fc37b05913aae16b8eaa9e3b0dec1ab4f1b86ae3c66165837b058d3bfe77f86789d2b0b241bd853685c30b8474a4f1785f60baa78ac00117853c4e0b4813087f3165c2c8827507f13c4610585689e1f0b5c16346e185961b82786ce35055d3b3e1ab86870d0619cc71a82e91d9e0ab2782c4811e093c2e1768f099d120d62783c36506ad3c16279843a9daf0ecc76b4f039d120bb2780c3b31cbd3bfe2f2812c9dfb0d7477dc2d705793be6101865a85a70b4c1624ef782ea04b277ac62705153bce16a82c6857f0bec1ae82be9de3074410b81ce9ddf05bc0964eed83a203ca775c1e51dd3041c0814ee78aaa142a772c6db085d3b8e18980e69cf30d0473c4ee18b1610da087c10f02011b8637082c49dbf38a4716812d02d203b47278101020e038276ec6cb05da3b6e1bd86e29db30ecc16282c706260dec76bc2ed1d121b2a76ac68b0c5d3b4e19782c49cfb04140818169020e39f2768c16902093b3e1658eab86260b1273ec5e1025938de317863f146f0384096810702d204022c9c4f30b25272e0a180f292cb155435286cf0a6923961b083568f9f09944b2476185960b12377c21702611b8e18982c88dc30c4c17446db8d160d5a368c2e91c6e0ab2365c3b306b51b2627386c3896a1a62068c53706b616c41d28598814b034405245fb88de2392021c1270085034e06985fa8d7303443e746b18ba23b3a34fc0d11cf90f3e1c583ce81130e2c04446938ba228da32ec5d30ec119462ed8eaa8b7b176c4e545638ba6158a2b0c5d30ac102a606880a88b77173c2dd40d58b9e16f202bc0d500ad168e2e885a280bb035402e405981aa0162275c5d509d5021606980848107034c041408781a6021a2d2c5d10b4916a62e885a88b4317442d045a78ba2169a273c5d509cd192632e86488c4f1a7c31346198ca21862303c6510c0d185e34986168c0b1a4c30245f38d2617ca33ec6c30cf9191636186448cd71b6c335464d8db6193233dc6ef0cf51abe35c86ca8c2b1ae430a46038d72180a2f8c6d10be11aae37186b08d431b84364469b8dc21aba217c6ab085d104e35084128d331a6c20946978d32104a34ac6970825196634a84128517196414546578cae0a2a060c0cf0181016e06a805a8187033c06143f98bae0fe252cc5d914b122de06e88b694ff037453f438d81b60e32057c0d5015d1ef62ea87bc92ff130c4bf406181ba0182056c0d9015902c606c80b08193035c06444ef8bba13ba74ec47705d5022e06d808a927311f449c456d8bb615b22e5c5d70b9515ae2ed856a8ad3176c2b445678bb6159a063c0d7018d032e06b80ca8b93175c2e445c78bae171a2e2c5d70b89170e2eb85c28b5f17642d749c781b6271a32dc28b0826) (q (ReplayFast.packedGroup 6 0xa941508b0d00522af4092817102121ba4428887f10ae12ec42982c10a9619042948b1a805304bc015802915c613745508af515ae391c2ee85d90202041c2728441162e10bc0768edf0cce393c0a180e309c612c2272c02909ba00ac5718aa115ea2b5c0978e470202041c2ee85d9085e03b476f86671c9e050c07187e909622c5c271c2fb01ce0acc281889c89bb3cf4015812f088a008c21b847b15ae391c01484dd1c5a2bd42ee85d90852107c55e8171025a050c25882fb0622000c0738f29142d13760978e471c5111962ee85d91c5a19cc1768e9d098605ca097c02b004624842ec85d715d62b3c589847b0b22163c10b83a5025e2a641d5c445086d04be23b80430756050c2f0812e875717742ec8e490961010e4908107111e1b62015c9210056010c1898aeb159e3adc2b785d90bae0a6c14a882d1cb208c4391894711d6251207bc09900be00b2021c9210ade00ac5678aeb01ee010c50540f781ee3d7416240f78056248407b89691eae282a07bc92100562b3c4908aeb1d6e03dc2ee85d9085e1ab472085e51d3a05ce0b9812c81ef3a3c717402b805615bc2ee85d905360a54118872301ee3a3c2b9894b097a230207bc5d9127a12f407b88ba82e7050c55a402b8ade0a6c14a8231005505b676486948057008c2ed85d7005605b42a6817282db00ac0b68173883e15bc20b83b9084a0e0c49d85d7123e251c1118a7b14d60df4518416d8056248475b856f083e105c0f883b90ff6130c0b88173155900ae4908eb70046176c2eb8ac50056152c564837b037500ae15282a105360a5456a816d020a00ac7518e8a82db2b540148ac1004e248475b80230bba176c2ec81e502da2b4c220851d06ba394421786d30cce14cc15882cb089e1194565416d80522b0427e816c862f197c158416d8ade175c212841f10be0dbc48f88db131503de25e89568053008c221843708f6137449085db0bae0a94150829b052a05b4082854d00522c1c5858b0d156616cc01581e7149100a60b681050bb6175c011854d088610dc23d846b0bba176418b802915de2b5458d8ab902e221b40b986ad097617944768575026100a618b816d020a008c221843708f6137415282a1005203dc43685b3162e2af47228aa1024a042443f852b108903de0b683171242176c2eb80230a9a0414221843708f611ac15282a105360a5426183ab0056138c0f38e1e8053176c2eb80230a9a0414221843708f611ac2aa889d005213943528339113a041435a80f70a5a14bc1608af51c523cc417d82ba81ef1b3c35583ab01ee14c478c845a89cb11ec23582a505420a6c14a84e3957a2ab40b98e8a87573d8c2d988b4867322742ee85db0bae237a18bc9210046110c21b847b08d62bac5678b131d5605ca0b6c023088610dc23d846b0bb6175c0b6854b03e20dec18b8a43000a2ab218bc99b1ca2396c0e18a471561070e1d8835a83770ec44cc416d83ca008c221843708f611ac26e892102da2bac5678b0716262c440dd8b0f0aaa05cc72883130da63c7c29a41bb9c8a2be454c83b1111e39d20b6c1e50046110c21b847b08d613742ed85d9083e105c014816d16122ba45658b0b161a147c2d981bb077205cc26187fa82db07940148023088610dc23d846b0bba176c2ec816d162e2b5c28f8e4503a22a847358143028a12c418689e482db008c221843708f60794014816d08d6176c2ec841f082e070c58a8b0115aa147c1d8817303760ee449e84c309761fea0e1c023088610dc23d846b083e105c2d981c315a639141dc8ac9150e0ec471581071ce9070e2d981731ca20c4c3698e9482db176c2ec8aed037a147a014c023088610dc23d846b09ba00a40e18aef02da2bd20e1c023088610dc23d846b03862c6c2aa889d0bda039a0e1c5dd0bb205b44de8ad50d5a17940b984c3113a0c5c098855d0ab6087c0e18575097623b20e1c5cd004e002c27284e30b3a167c32d4173885e390435685e50bba176407382ed05f63a3c79384b082db15542d985330da63942014c5cd136e2ba45658b0b161a16cc728802700161b4c2ce859f0a6614dc2ac855706f61b8c7148981085e390407382ed0a5e0ce41d5817302da196a011c02303960412011c1c30052008c2ee85d9086610d425684ab124210a4212841f082e17ec4b08aa902b605dc18889ff064e3d822fdc5fb004610cc2ec85dd086a12ac49085db0bae107c20b830709ba13e427d83b9119222cc55c8ab3155a2af455885550b660ec44d348c988de3adc57a48b389ba008c0e18171086617642ee843509560c1c45985dd0bb210cc21a84ad02862b140aa80ed1c7e245454748b3886617642ee84350956008c0e184c31ced17ee27a84330bb2177421a84ab00522b7c1838aed0046070c26182fb1eb5070e01484330bb2177421a84ab0bb6175c212841f0bf6002c47984fb038613c446885d7083e105c18384dd077223a4763886d8bb6175c479886d004d070e2ed85d70bf623cc013802903862b8426e886d1615070e27d85fb005210cc2ec85dd086a12ac50f830709ba070a436c44f05ae23220e1c5d7083e105c27a83b911d2070c4368afe8387176c2eb88f3001614042aa88b3161a070c3fd4a1f8bb6175c479800b084a107c27a88d195be0dbc46845fb89f600a401184330bb2177421a84ab05f613e427a85fb15c6) (ReplayFast.packedGroup 6 0x10dc2818557055e0acc1658361058a2c1417780ca8aaf155c014847d0bb2177425582fb095a050c261829b06120a940b384370a0619a43188eb10dce28b22abc02908fa17642ee84ab05f612b40a184c305360c241528167086e140c150829515262a7c1b080cb05660bbc33282c91cb63c72281c56f08da13e42818a9306c20cd2281c5db0bb2175c21780ed0cce393c15980e506c2140c28283cd1361130e23e80430bb2177425582fb00522be41b082b30cca396c23e804315f20d5c1bd82c9064e130a25cc3271ea5010e2ee85d7097100a602180b100460a9414a8029064a0c9c0cb8b0f08da0c4c0b48e29130214bc48c8b148a3f3abc25844e582860382014c043016211f43538b0f08da00a2271c57f0261130e50580011499010e02180b189ea11f43d44043962e11f42ee85d701622b4c0218b0f09730c9426b40b188fa032c19c82ef058a0b2c0584339804617742ec85d7096212ac09984330b21032e01185dd0bb2175c2c78777086618ea058c93915be3d3c74282c905f60e941bd82af15fe39543324043896e008c1528295024e11c40ca847d064e00a617c82c9074a0dec4cc8afe804717642eb8921004600a423e84c30756139421c804308822c3c569847101622c547148e2d13020ce419380cb141e14b458b43398086130c272844115a6008c014847d07562a6c4908b0f054a0a6c7a981670ab22782065c313064e283c29740b195a62bfc2eb85db0a960dec23885d9054a0a847288e5b06b60e942c78919156e04940b880b08087130c0148939004624842ed85d709c6032c09584b9159e2c44021854b15f20dec1b083570d06393c71a833901c112e606584c3054a0a8414d82950a3e12e4238846d15aa2b5c2f189191d15147e0118029019624e42728439025613f42ee85db0bae109420f8b0b0aae152c1b78af7127e0dec46e88d70db63d0225cc0230052032c49c84c30256176c2eb842f09721a2c56a854b15920dec47244b989c600a449c80cb025603b47278e35067239ac07081d1020e042425c8101157112e627e8425083e0dbc260836109720ac4165887089832464558433989c600a449c80cb025617742ec82a505420a6c14a8143028a12c417d830905660d844ec412b95c228fc48c80051551032e2728439098600a449c847d004624842ed85d90bae10a4212841f082e032c56e8ac115b611c42aa8339064e27fc0ba88f30b661ab457185e50a59032e27184e50872130c014893908fa008c49085dd0bb2032c5678b070086155409586ad0c6203840a1814509620c244ee412b89fa176c2ec85d7084a107c23a8b130b1e0e9457c836f06c22364015812b0c5e0382065c4fd09ca10e426180291272176c2eb8425083e032c2388acb0aaa0dbc5648361132a130446c40cb898600a40768e510d361b4c28f85570aaa0ce419380cb020a04040f281070a6612f47a2455789ca10e4261802912422b2c0ba85fd140e22c4080451f89ca138c71489810d5a179421c8023005211f41d584c3054a0a6c28f8acb0aae3d4c0b389db0ab305143d845578bb2175c189852f161a14b637785908a3f138c71489810d5a179429384c3005217742ed85d90bae155444e833911e614bc28f8f63025a050c0a284b10612279228fc5d90bb623c427184fd005224e423e80230bba175c212841f0b1e0bbc1b784b111b2050c2828e6a89c7139421c8023005211f41d584c3124217642eb82a505420a6c14a8a99150e11c42718a9d0d5a38a42f28981152a155444e8339064e27cc0ba81310a5e085c2c88a9e89cb00a423e8023086d138e4908023005211f41d58a9909862a1c23882a1053624e415282951512176c2eb854b15260dec26ec3611dc9130e014847d0046107c20b8437027a129c17b8e81077912e62ed85d9109900ae345866700550d561b0835480570d841588f1906a900a601189210bba1764214841f005211fc45784370886110409783110962050c01589dd15d62b7454c8b0f05fe010c070862f0cce0acc1b48a24805700a423f812f005605de0a081c7020904be23f815b027900ae01584c3005222bc011847f086e10e42208443124217742ec8429084a107c20b83110962050c0978331067225fc25c81770bc6285c50189ff13de270c1df83b705fe259a25ccaad15062adc23785011cd504be261812f09720b1c16584e30bc62aa45568ab308de137407644e38bae176c2a588c9083e105c1df84b9054a0a84092884701da10bc7278e4101c204244b18b0c825f04bc15282a1024a0a841c68012825f105c14a82c109c500ae011802908fe10dc2208443087222bc4908417052a00ac09e814302b604bc18984e381920142097c2a5054204942718ae915b604bc4ed44e38bb6175c374885305960b042a584b909c62bbc5568aed0aaa042443f44e389c6393c26e88e11551138e23780ec89bb393c71a80e1055e042417f89ce89730a94150829b052a2a2454789c9025f11bc17f80e680570a9415081250852105c19882c5059600ac54789f3152a0c6c429402b80560ce42ee85d90bae04bc42988d511a6233c56d8b09097213fc18b412f825e0424556831b13ed04be574831b140d00ae2ee85d710ae214425d88488053175c2ec8023005211ec391858e805317742ed890b09ba00ac5508ad7025e008c2ee85db0bae)))) (q (q (ReplayFast.packedGroup 6 0x11ec737844315820d8418b41c988ee0802021c1c90045001e02185050626001c15b802302e62b5c0e4c63303122af40018a1682e7008c0b485dd0bb211dc35680e70bca05ca021c503000e2c6c0058023162623240218b170aaa072435286ab0d9e116c08382ef03ca29541be8aa48393001c58d8043162e15540058b131192008c2148425082e22bc55086a50d56116c0848abd030223f2021c00b000e2c4c46482b70852107c220804315ae22bc3768ead1542050c0ad82fb0622039c735831303a207f41624043800e008c0058b131192105c0b484250d5a03b42f28e35025a050c0218ae3070607241634503800e140c58245058bba175c4aa4503856e13043738ac8898311ec01181690bb2175c23b889f1c5210cc716852c879b27ec0008a38856f002c0038af50487002c23d85d90bae107c20b84fb034b0eec2c7412b88f6110c7374007879a001c09581a5042e11d47128f13004507e623c8436834b11d4221800b004605a42ee85d903f200a45778555034a16cc57584791119080677f82e883fb176c2ec86dd056a14820fcc4750016008c0b486ad005217945768f55039317742ec84b1056a220a0d2c41f001615bc20b83b90a0904ae00381270ade002c011813514de140c05280fd122604ac00581c9034a14c20e4c00b0bb617647478573129e0696295802915dd04ae005856f000e29bc09385030a0a00a4095855515dd029629980a4826b008c2ee85d7054a0a540c889b9031d02962f38e8f1c55001e0e488af08fe0f342b7800b004617742ec8429083e29bc09a813309621bb425682b70d820c444f5802d00be002441d8007123e38aa003c0170bba176c2ec85cd005a002400382430ae607f4442890d115a26ac3f5883d0ef2069411d81f9011e09a403180a483fb176426082010f421d5c42d83cb048207f2100c5dd0bb2114410089090eea1f9c11d839100c60f2c47744c18bba176442184511151090e2ee84c10aae090c45084511081155e2ee85d91342114443d4243848615643cf88590eaa0f540fec1fd0aad156622882010fbe1db448183d50aaf0e4403188ee898317742ed85d9133e269443c88350fc2228c3b78905034a09a412081fb00c61a7a09ac00b0ade29bc0e488af089a008c15282a11d7a3aec3a08135098214cc0928e110c66244c5888aeb0a56396429845338bba176c2ec85331d1e15cc4a5894f08a2219a299c5d9127a14c4228887b0aea2182298c5db0bb2130e4d28575128513062b8800b0b662bbc53d83b7127a12ec71c4135826a14142eb859512de29da0e4c00b004605a45628ad508e6130456984c3159e072416483130333066429745058bb6175c4d38e8f12a1140e14d82950461130e2208eb305f6175c23c85dd09ae0c4c0058ac508e6039a260c00b158a11cc2ee85d7098216cc567847909ae0c4c0058ac508e638a433982ed07622b22260c555054a0a8414d82951ca21a9436986ab0a66116c0f28107020603ec74542ef854a0a540818190855b110c01185dd0bb211fc17784ad02660ab2177c4430ade002c01185dd0bb2107c20b847f095a04cc1dc82ee879b072416342ad9d1e17642eb82ac86ab15bc00580230bb2175c20f84170dda04cc1dc82ef1d1e0ab2177c5d90bae24944ae857512b50ab64958573125100a623a842f0d5a39042f28028825711d4005802302d203b421786ad1c6a39042f2802915b22bb47aa80438bba1764258888305f60d74156402988ea008c0b485dd0bb204b409881431d1e3c5c258400b927211f401181690bba1764021800b15ba00a422288af095a2b040a18e9e805324e4005847d00862b741778ae308da00a454585dd0bb21ab4318812b086612b40a18eb1143904ae49c847d0086002c56e82ef15c611b4014802302d20d5421c83cd0b6604aa1e6cadb0d4a1b3c35a804315ba132418982c906f604ac2aa853086ab11f421b42ef80160d5449c847d004605a42ec85d70d5a17941e684330b22085c09882ee879b11f42ee85d9054a0a6c25584ad06121b9c0b343559272002c23e804315ba11c4177c6e71581002e23e80430052140c00582c505920bd474282cb06f60bec1d282af0cca199c72d8355085e1b9c2ac400b883e24e4212802909fa0dbc26184450a0611f421c8023008605a4152829506260c9c0cb80f505de050c253813306720bdc1d2800b079a15641b0802b0c5e156c54c846d15410f36217802b0981002e2ed85d70aae10bc0158af915262bdc58083cd0aaa39ac00585051329155e2ac8361005618bc35d85570ab73ac407289370af228b2177c2a5052a11f40218023064e065c20f8939084a00a427e836f0986140c21c85dd0bb6176425882fb05de032c48c855d0cbe15641b0855b160e2c445898a730aaa0ed44c4455b88da156a2aec425082e0abc165894c8ab717742ed85d7160a2c3458d83610aaa0acc4ca898d0cce3d022accaf908da2c122abca99153a14bc550454788da10ba281c4c3088a00a4011847d008605a41528295032a0c9c7a982c505920bd417c82cb06f60bec1d282af0cc619947168e5b06aa0a94150829b052a2be454989d915920514238812c8987008c23e8043084a105c1528295098622bc1d5819503220c9c16481130206151c1c144c38052130c2ee85d908fa12b40a184ab06120bec152829b02ce) (q (ReplayFast.packedGroup 6 0x15342a883970ad917f620085c88bf7092c01645ed88023d2a2f4c181090a081e103893084930504124813c89bf121426f434b872a0d2a2f3c47f086d178e1058f490ada14f43d4415982b208a6114813e8bc3056c01845dd8916176e0a08207820204f4135820703611766245813e836306c412482a88baf0edc2c445cd86b2181c34645bd81ba036c089800c8b27037406b8583830201222bfce6506b10f8625684af04a60f842d7457d868e133c0d784ee869b0d342774579830604122b8c5c10a95157624382f68ab7082c788856d0a7a14722acc2130b79155e1ea8ec91cf6190c2d380a90446051a29ac3fd04ea15242e34533860e3d3a298c4f503be073a1d1c3a3011514b624d8491086d0156313869d00aa0302295c183025d148609e826d027d147e27684da8a3b11ec748411b823607b40814007800e3cea1a5c007069514160038996885b001c21642a9800e0aa20a7c4ef035e053c09e42a5854a20da281c08f0f991306245843688cf230446185731175119676a835888a717fc1584429864e0be2212c3651cbd107e27b8e92882f1f4c413808d125d0f363bf87f701221fca1aac7f500de1d6219ec05f001d0ce61be8ee485df1aac367845b1dd614d215bc37b1c2a0b22156c22302610a964a2808d0fc50a861db82231c25090e28081fd8c52038a0b9c3b306b104d61b082b0822b050c53340b38b662152052c37d1331010e40b880700f21d3a013c5731041008e29385ba80171a8407640078bba1764214841f0046002c00382cb121e010c574813508fe090c57a8027095612b40ad8133062202cc43581fd110e15d42be40278086002c1218af5121e2ba400385db0bb2175c212841f0886110456c8aed15ce0dbc1b080a5004e113c4c985731329009e2ee85d9004e15cc4c740a58086002c2218ad908822bb45738361083e10941b78243082e0ee44878ae9000e17742ed8989089e261a021c043022a029419781730799069627b83828087045405281a505f60c4c07384730dce010a0d2c007034a22bc48782a505420294319812503fa0b2c4358479004617742ed85d909620ce40998043110e15d4229844f10c9069608a80a5065e243c5038173159618cc42740a5814a001c16589ad05f60694771811482e7045418981728537212c17441a5814a110c00382cb00460b1c20b85dd0bb21094235847708de11cc2568acf162604cc19e8382814b04d4052846f08e61b9c58940a5826a10a408a800b082e0cc40118181062602947148a63155219cc2f182ed076e2b8a052c023026a10a408a800b082e0cc40c0890f014a001c45782a5054204940fe82cb10d611fc18985dd0bb238a433982e905da0bec17f857309620ce40ad89e4814b0454189890f15b602940d280e683fb0b2c2ed85d91102114c2278884826b04d400382cb11960b1a08ac761000d00a608980ee800f17742ed80290886395c00340cb83aa038a003c0290886001c00585db0bb22ba40658af7022a2b2c23b81fd086a11e423d851d160e2c341ae83b108ca39a20fec00b000e2ba408a8acb08ee00a40658af70886008c0b485dd0bb21c54255859302860bec586812d076218fc7208e9c822b001c01480cb08fe164c58682d706a9032e0038b090016001c5748029088617742ec811508fe22bc2568a950286032c2828b0708de18a40fe40cb800e04544578a950052110c75685dd0bb211fc256814305f60c4c065866f1c9e07f2065c47f00162ba417482e708e60e940658b0c83fb3ac4511411583fa0c4c0038114852b051475841fd9e5e00a60038023054a0a540fe802915960a6c1898505032a0ab40058ae908ee008c0b485dd0bb210a420f83110a3d0ab620b82951e990a6e003802903fa0456565800b02e62ba2014c02905f607f409a8115087217742ed8467020e002c2ec82ad08d612b40a182b70536186c23b8a8e856f2b6423b8ac0855b00a417d85db0bba10e4233802303fa04d407e81150016176475f8ad915822a2c73e8143095a11ec156429b8c362a1a014c5db0bba10e423381fd026a045408385d9096212ac0a1846b08f600a45338a868053002c0148a67151d00a60118169054a0a8414d8295025a18e472780e100522a7a156c02915c507f600585dd0bb210a420f847f03fa10e425684ab0403056c18841fd800e2b6c0d282af1c6a029407641a580162ba42ee85d905f60bfc258815b13b502960058ae908e61b9c58640078016008c2ee85db0bb2175c214841f089a001c0d2847f115e1c8c06581fd1d7a08041568311095610cc2a5854d06f638440528af5160a2b8c4f2836105fe0abc7328356855b069423f80070886260a059c8af0016008c2148417054a0a840928633016508060d281fd1d7a11fc00580070e46032c4578429083e08041888443086e13c458b82d70559080622680230bba176c2ec85d70956224c2198b170a9a384405241fd834a11fc00380230bba176c2ec85d7026612b421981c70a99069600389190269001e00585d90bae107c20b800708f607f427981a483fb001c37381fc81670b5c0c080b283fb0adc28180070982176c212841f15aa2b4c2aa81fd08de2b3c282820106de2b041b08959058226141be8a388403141423d85dd0bb2110c25684ab065e0a6c152830d02ce008c14a818f0b06044c2f441fd95a6) (ReplayFast.packedGroup 6 0xeac536856d0886295c0928a6106de04241b08875048621ca0f4c4190526054c2e484d30f5102a6293812701ae29f414c842105460a4c06d85b10e0e054c2d780a9043e15d43b8883707e6030431286270c9a1bf42df84b7032203d40f8891b03ee07a2054c0d701b229d440c87c7128a09a41f983d50b3e03043118e7b0152006400d8895125e125c253898282a713d40a9448d834e139a0a9c73d08821c1c53e847502a621dc21b848f09221c7c44a41538e7a11043838a7d03f2049c10c81530aea110421582a3052629c42d987e314f213bc2b2854d03e2296c0c8817111ce123421b4153888213f406c89b505320a8c06d87730fca10dc0a989a907aa1e6c2d480630dea241c30f81e10152005c00c8167114d054e06c80dd092612544b8803502a627123f1ca7108ea21dc2ba85b314f210dc53887e3111204a425e88a1092a26823f1c0d908fa299406e8e9d05da0bec25d89a10fbe125400d87e29113049c14f829905460a4c33a86791cb617940968889032207c42a88e611e6d22260a180d901ba239c3d7849300321f8a43bc947128210dc23e847914ca29c425e84bb10ed220e45e88bf07221b260d383410d911d0e08488888e7b1cf453e473f87223be239ec4f508821cee14f829905460a4c21b847d0e6d1cbe2d985368e5711f4394c30905ed1c7e0a180dd01b200d44e2801d00321f02383c299084229f406e87070e5e1cac213829f05460a4c79b83b11436299423e82f7109612a4530837106c61c7a383c0d914fa037414c80db0e261c1c396873f0aea1cf43948a5911061cea394c0db01ba1c1c06c87130e52018c50d472b8286036453e829f01ba0a6415182930e56295c0a289c5006a0c2439bc89f14c91cae14c842101b229f406e872f0b5e050c39889c50e861cac00f81530b021c32395c72b0b021cda3a1c0dd0e5e124c27a83aa8e63036406e802c8e5f1cbc2bd85730e611cbe39785810e8502fe06e80d7017d22a609180ee9147012c4f6489f87623cda327c1830201089612e80550c9e089244ec3b11c79224e0b781c8911f0c6c0ba81c8804f009c2bd85751071009e0138818910f013c4f6488380ca286a3f1c035138902fe0b48048815f18442f78882810b02fc1a081a70cb60a2c04f80a30a4a183c05780b5010902fe0d380be81a7069c1c88203048a034c05fc0bf017a02e414585250c1e1f8a069c24507aa0d040d383910406196c20980bb016e17bc057809b01a5098606b881901b209a413085950a822442442c60f0a4a0e3c4424881884e035c0ff81fb0fe2201428b855890a3109c14f80d70dfe1bdc2dd85270ad213f428988868a7f109c20c829f052614fc2b588510ad11dde06b80d904b2097c40685b98a8216522d2c1ff03460a2c3bb8525110113a606b80d9011a15042ca80dd0e3a0d0411b8427053e0334528856b1e22219c41b80a7089a13f458c85a50de61bd425a869d0b7213a22a0c42708320a7c14985410ad62144788488d88320a8c14985cb0b92064427b84890b2d221e2d28836910b0cfc441c85d1103026c02e477783461ddc42e487f8a2e1f6a43dc0d701b2024c048857b0f3121e606e80d70e32069c40d487181ae036440e808f0f95140e06b80d90a0521b606e80d70e320d0419b881b0996204a3a4c0d701b2036c3a4808f0e9d1f8e057809b01091f8606e80cd01b2036c3e387e30fc21c4c3a687df043608842e8820310d7069c1a08ecd0d8e139a41ac7e1011a20d2433c08d07aa20da3a9c0d701b2036c3a9808d0e99030e03881f71dea030a432c0d701b216042ba82a490bf035c06c85730a07140c40f485b838a10b242cc2c505920b2c1bd872290af215c62983631ae50a3e20180c9051a0a3c139826f03c6073a42bc36106ca3132070c14501c1214e0c0810090a3171c78285ca909f0ffc064484d841e145c2b6484b860e0bda424c48503120502423c2c7068a0b223d4c4f10f51211627b847b0b31210e23d84f30b56165a420c34709dd20f61b08ee6907711c4217482d86c60d623fdc48305f11fde0a28e5301ca18b6301862c8fe70df405947eb8b82135a3f4c0dd01b6003a059c46d01651f9e06e80d70f630c9c02547a181ba035c02447799d3a11dc72147778c1622aa3bac0dd01b61dbe08380148edb0c4c025445380ca018c229476180ca0d5a34dc3090962163417b434982321b6c00a420d86921a6a102c20d040a040a3abc16301e50d6e1da835a872b0b6c1624353802600341ca8353085913a60d3834109d11d561018391010e25cc02d4741876a0d620e2c39b07260b1a0b0c433038a03ca0aec16102ba0aa2391c3570e2b399415846ef8316012413981048d67199c35946ed864e0bd2282c2c10a0a0aec1ee8e1c8dd30d4479284ee8dcf06bc2be835105891b8e303866887cb0f9475246dd889603c236dc2090205082e10582a88d3706b40228060873b0e841ce8e1c848f09e42f641218896122c09080f301de04fc123869a8db3100413a85c68a0b14141fd8e1d072610b2360c48b05ea3a1435dc2c505920d2e1fa834a8d4f055422284b28d3f0ec4785465f827e04f407780f30242091c32f469b8916176409e865f84da06ac1544121824203ba320c12101e118ee30c867886a30d442774629822618a231cc18d020918ce1ee842c8c5303bc12780f08bff))) (q (q (ReplayFast.packedGroup 6 0x29944218a750b8229c421b846f0886298417f81e90669090e05f80a908f6115c17984fb0b32090c22c4467828a39aa22cc41905260c942e5445781520ca627d82e588f6165c2cc821f88f6128c770421989f616620fac597014e13dc2f640bf815211ec05f81f514ba3a140a085d905ee12a405384d5111907d605f80a9108629d423d81f5109629820fac1e90aba0bec1598667107629c419287fa83d30a7c14c82a305260d8479b416f88e2388a094c43908f607a205fca65017e297423b812901ce035c53280bf14ba11dc52d80a9108629d423d80dd05460a4c189816f0286051452b81f514da1a9472886ab0d5e086453c88450b8229c40c8831b110d086606e80db0aaa0864270845708b20b2c3b74219888a12b42cd8eed0a1107d6222831308f60a8c14981f5032213b426b84ad0b160eaa0fac31301ba035c027851f13da0c6c538416f862611dc71280dd01ae3bbc09689ed02d2013a094ca65017e296c17f8a6102de04a20f4c4ed1d2208642c584aa8253035c52e847701ba1ab42f2812902863bbc09689ed02d205c4027832f14e104a606c847701521ab417f8a6108860bec23d80dd08560a8c25784ef02520b940f4801d105507a606e80d90e42006c3d241298bca035c06e800313da04a40968169065e013a094c0dd01b2007400f870d0e1e04a4267870a817f299405480bf05fe2984221819989f63a4a0b7c2fb0fad02fe53280a9017e21142e08a7108de039c06e80d7062605ba05fc0a9108611ec14f829309f607d414f8299039e04fc0aa81e2815302a40cc8a5a815302a452e847f017e05a40a040bf8152297423f8931017e060c0a040bf93da02a452e8a7103d202fc53c80c114f907a6189831b1d0a29920ccc0d701ba000c4f6876d0152297423f8a7d017e29e44248a71028205a4060c46d033102fe0548a5d017e03040c4818313da000c52d40c18152297423f813f0182299417b84a702a711fc4c140c194e2106414985c90182054c1898a7d08da02fc0b482ed0ce2390435a84c91e82131a0a9c0d70152297475e89c514fa03747428a6502a605be18d88a282a7037406c873912f624cc3ec85750032006c4bc889b0952259a060c29314fa0a7c14c82a3018227b439b80a914ba0c9c74240c1852602fc0548a5d08fe0a8c01b8243032d02fe0548a5d08fe0502054c419052602fc23c80a902de054a054c0a9018202fc53e842708320a7c14c8421052616bc53a81e914f2171c2b4821914da155426189a6843311e410c41e9817e030453a8479084e0a7c14c842105460a4c27c824307563a4421b8a5b1e6e295c536812508860424530836f06c221ba060c29908421cf42d780c082df1ea42e340c194fa02fc054841901ba0a4c06087070b8e05bc392857b0e4d030605f80a914fa106414980c10b8e05bc10f81e913d9087e27c8479136a109c14f80d71d2215b410f857b00721ffa10fc4b701ae033406c80db0ff21d6c3d583ed007a0f2c45c84cb110505be23c81e913da05bc1218a5a83d3035c14f80dd05320a8c149804f06521cda060c4b703d229d423c89b5084e0a7c25e80c10ada086627684d88183066c06b80cd01b6134c10f82190af61dec41f89b107da00ec23380c089a7066c06b80cd01b620843b3895312a20fb401d82650182167c233c2031de907a606b8a75084e0a7c2d8858107d615cc233881f04ce00ec06086270dfa16fc29385690c4502fe0548a7d08320a6421082930b921c1c0a985af017e07a42338581097b119c2bd88f483d3035c53880dd02ea01244f640bf94e207a453c85b311d205d405f89ec83d329d406b8a7103d223a441c81710c4a07c452d41e994e207a40ba8a1283d3035c53885b50b6e26d406680db03d2119c40c8763128a066c0b8859f0186296c0f8891083d329c42ba88e7025212f40b888a51342296c24882428153049c53e829908420a8c14981e90e0e054c2d784d30c9a160438f8a71032a16cc01b80a88e3f0a6421081e902a616bc2698a7d0e0e19342c08575084e0a7c23c871f134a15a42b684f91d211c7e25b8299084207a40a985af09a629f4383864d0b02036c2ba87710432087c4da80cd04061c7c43589a08e3f035c14c842103d2054c2d784d314fa1c1c32685810aea20dc53a84cf09da25e4536803d0aaa02a60548a788c9b086410f80d714ea049c213829f019a036c3268a790ad21c7c2bd859d004e1dcc4d385550722080c536873b096e13b44d181a71cf11cee0b48475024e26d406682a3052629c40ca8199006e0fc419b89228e3f035c06c8a79136a0a7c06e80cd05320a8c14980db13521dec3f6883f13620f2c1f68555072229b479b83b114ca1c7c3d881948e3f12dc27686c9135d193627c864d13521c7c12184310e751c7e14f82a30526296c0c884791d220eac53681250e86295a326c4f901ae0a7c15182930af6009c31281f114b6064423c8e91075629b40928a57021221f2312c0db0ee624740388a2e89a7134c53e462381b229c44da80cd01b625143e68765129e0f2c2aa839114da1b24276894a89a705a447141e9824e106415182930b92171c26981e9031e090e14f829909f207c40e787a90756078a0f4c4190526171c14c842103d216bc20c82930b92063452d84d314fa11d4213829f0532108415184f903d229d479b8e91086e) (ReplayFast.packedGroup 6 0x33403282370ca6021476686f70cae12d42f580dd01ae0154046871d0832036414980a300b2101400c801b079a105c25484a1044a115c2d3848d0ade009c25b85c8810b037406b805500ca023438e823701b20cec1a0841708ae12742508225079a00642ab406580aa037406b80cd01b210ac15180db10321d8c39680a10502019406981e90ba60e4405584411086130c2ca8269010a2504130844d09de11e448b40a38cae196c2f580a300b102ae06d876301a607a41c885d300ca028406e872d01ae206402a80cd015625040d38341010a02ec05b87548157035c40c80550832036421582a3052602ac13482650b2a22ec26684ef02db17242e584f70a3902ae06d876301a607a41c885d300ca0a0405080dd0e5a033406c842b0546098422684ef02da3b3405586f7112a00644ef8035093a08941ea85a882db036c3b180d303d20e442e982810142037439680d71032015406680d9033e066c44a88bb047a12842668225125e16541ea85a906760fcc0b642618ba61ac42b189450dbe127c766819f1129034e03282810142037439680db00aa109c14f80cd04c2034c4dd856d089a13244a0865105dd034e02a826100ca0a0405080dd0e5a036c3b180d71032033406c84411086130c2ca85cf01a625040d380851d9a102c1c586f7126a16a4289894481a711041d340658502028406e872d01b61d8c06b881900aa033406c828703ee080c0fd80a903d223ec2a0859507e6034c28a8517044a24d41ea838b00ca16a435c86f50032006c34e8895082e0d04250894081a7036c3b1820303d207dc05481ff10c20a14213829f05321084328855b128216bc06982248503036c3b184270532108427e84cf128a16bc14081f7040602a42ad81e88503108427e80db0ec6109c14080dd0e5a0dbc44a819f0142036c3b18055019a135c207840b072221a40f4861f04c20a2a26bc0dd0e5a0dbc44a8019033e036c3b184d7081a25d226bc0dd0e5a036c3b1836f112a006405088ee899f135c0f484ff126a140447d80db0ec6080c26780dd0e5a0dbc44a8019033e13f40508055084e0a7c14c842103c60de406f82b502922494442864689af13f406e872d06de22540cf80d31282174405080db0ec60154213829f019a15b4130865108ba218449281ff110a0a2a267c4fd01ba1cb41b78895033e034c4a08427053e24bc26781e90ada194422e877510c1133e06e872d06760dbc44a8019033e13f4213829f0532108428084ff11f624d40f1837901be0aac74d436f89fa03743968427053e0a6411e82250156068c0d38861128219440f485011d9623ea055c23d044a0f5406e872d01ae206420c842b01a62504250892f0676006c05585eb0cfa01641818037007600f417188bb1266133c19840ab81ba1cb411e822501a62504250892f0142036c3b1842708421874055828180ca0dcc49a40d387aa174405080dd0e5a036c3b180d710320154213829f019a0364069834103d215b4130844d0f7a1b1436384b50a4a3b341b781f710c202a42ac8541124a16541c783f30d3108f614c8421092a16bc2528e6e8143015414082830482028411e809d048a225447d8945093e250406e872d0682036c3b1842700ba25d4292838b07221b1449a81e909d6113442644d38b520cec0b644c9834e0d0436b44c781b2037438987c700aa067c0d387a5093e115a261c419052617242e384f103f112f624e885e895b0d0436187bc86d70cec00d86950cf60c0a179c0d700aa210c22c8067011e0f2c3a484fd0a26145440a8801071601940fd836a80cf015422c8749108613f406b80d90486165417985130a2a1f143d983c5071607ec033836b94560ed41b5868f0c222172179c0d701b21e1c13483ed01ba1c34213829f01b6140c42f83c90b421bac37986f9096a16ec293856b089a1ef417987c888b3210c27e8055084e0a7c06e80d701b2036c04880930e12090c2ca858107d6097c22c87990472168c37586f30df212d42dd85270ad611343de82f30f29116606b80db01b21d1428985150f1e1e0c0338a2a83af035c06c80551086090c2ca879304ba1d4c27e80cd0436219428985150fb61edc0fd80670ca6192c0eb445781ae03643ef808d10650e9e152832886df07fc02e80a11d990ca6213829f0ad6037406d82f388be0bbe22e8014854b10ac15184f10aca07e4277424388320a4c2e485c708f21ea20f4c05503d2250a112c05501ae0364152413b82aa04ea0f4c0d701b220d2054c05501ae03644888807011e1ee202ac055138a02a423d81e909ee165c06e80d9005a12a401741e9853e02a44218a7900aa271475e8a5d08f61ca4532847714ea0a6415182931e6e28bc1be81e91dc902fe186838880ab02a419480bf0152210c53a829f05320a8c14982f3086613dc79b8a7900aa0aec0f4822506fa28ba112c2cb06ae1a1411287d714d908962aa82ee83d30d9450d4055853e109c054884301ae03641218a6505e613dc2b4829305320a8c79b8a750ade26d406e80cd0842036c530836f05fe07a4496896b0e661f444128769056625b411b83ed074e006412e83910cc6080c02a82251c5a0a2c23b819b02590bce054847b0b2e03641218a65108629d4213829f01ba0bcc53c85691d2210dc5368443094a155453082ff11321cd400c87d485e702a423d85990486)) (q (ReplayFast.packedGroup 6 0x156402b80dd01ae036438687870f92069c1a087bd0d8a149401c805a80af0a7c213802300ce15b4226805501ba035c06c80db01261c243a287950f120d043de838f059d013e06b80d910e2024c3cb40378046109c14f80d9006e1f2c0338650806f008c02a8427053e035c06c80930f2e1164328402380aa109c14f80dd01b200dc3e387130046067c0d181a70f4a1e7c22b849b009e07a4328845f054a15aa027c0370046015406c87c701ba1c4c0d38457098e08940cf87a509421f4c1e8833b09361244142828901ae1e4c06d874d019a0e4402b808700e202e43dd869d0dea197402787b680af00dc01184c7044a036406e8713033e1e9402a87c7034e115c25087d307a20cec141828901ae1e4c06686090c163b2434b85a707e2015c3ec4059816a02f437d8086807b0e4410186548077087c2ae402381b2037401b871301ae1e4c01c802300b2036401b87c700aa035c3c9825d01b61d3406e8713019a0a64210803b0ade086c2d78441098616542e781d7011900ee011805901b200dc3e380d70f26097406e8713084e0a7c066805b0a4a00f403281e90ad200ec52888430f6e26fc119828a80cb036406e80370e26016402d852500461f1c06b879304ba036c3a680cd0ba6080c3aa828b00e208d411987bb0f4a1edc24a84a5009f06fc21b403d81b2037401b871300b2016c2fa86f90a4a1f1c06b879304ba036c3a680550a4e00f40f4875500e201cc05c87bb0fba16ec2a48594807b008c06c80370f8e035c3c9825d019a00ec01e828b046a08cc3d287b7092a12940428539086d00f606c80370f8e015406b85d50b9e26fc22b859508f6162c24c84368077036c06c80370e9a07dc0fd87bb0f6e1504042402380b2036401b87c700aa035c3c9825d01ba1c4c0328405009e00ec2ca803d00b617d405086f900450286032804f01b200dc3e382250472174406b879304ba036c3a68427053e03342fb85251d920a2c2d1820309fa15a40f4403d8076029c06b80d900aa019402780370f2602d4529403b81b2035c02a822500ca0f4420b80370f2603743898419052600f43ec80a100761ebc26a85ed0b9213dc17240a1806e0364112806501ae10143e382390ba201643c9825d01b61d3406e8713019a028201ec0d9006e089403280d7080a1f1c11c85d100b21e4c12e80db0e9a037438980cd007a028606187bb0a8202360f482030cae17ac02d404f844a035c06c80370f26037438987c700aa1064149856f044615d42ce80570b2a1f642e485c7007a11e43d48a0d15a20624027406581b200dc3e382250472174402c80d70f26097406d874d01ba1c4c02a80cd00ca15d42ca80570fb200f41f880c30e7e1eec2a081e880af15bc20c829301ae036402a8225006e1f1c2ba85950b8e172425b8427053e015c26887a90fc215b429c8e9080cb036401b87c70472174402c80d70f26097406d874d00aa109c14f80cd0b4e1bac37a86f70df23b340fb820303f61eec0f487b70a8216541f985bb0d3a149c1c5887f0ad1016606c80370f8e035c3c9825d01b61d3406e871300aa109c0668411081a0cec1a08337082e115c3ec84a1091e127411287a700ae169c37b8ecd03fe07dc101879f0f7607a422f85e280af015420c80d701b20a4c2b78575007f165426585c8806f015406e80d700ca1d4c046871d014202ac01f827d04421ddc0f48391006e089443386930de21bcc30585eb10ba021c04d800100ad00de02a80650ea6023405080ab007e1ddc0f4839101ae036412f859504b61ff412c880d043a037438e82370832033421580d308ae0d040a483cd09521294413801b07a6098436285250cfe1a7402c8303063200dc171882909aa0cc2130c0dd01ae1c741a0841905460a4c275848d08a212dc3f8823d8b92172c07e841f032105261a08019028e191c292805c81a7035c06e871d08320364149849d0932133424f8827006a17242e5801b083e2742055c0dd01ae0154032808d0e3a03642ea85d108ae20dc24e849f104e00d400d89b28143037406b805500ca023438e841901b20a4c0cf819b034e0f343fe84570922127c05084cd0b92172c051c4f70b2d028606e80d700aa0194046871d034e115c06c819f079a1284413801b093e219c112849b09221d4c14f8299014e009c34989e30dea058c30f8977086e201427a81e2807f035c02a8065011a08dc3a980cd01b20a64210803f080e102c1c3838b07220e3c418882f03d2208c29f88810b2a3b34428856f10ca144c2d7403f81ae0154032808d0ea6036401f81f7040607ec40681e9100a15042ca8085044a219c43286930dea1bac37c80a107de20c42a1832909d2115a050c0dd01ae0154032808d0e3a033434e83410b76115c2938328810b109c14c842114a2145442285ae807f037406b805500ca023438e82370ea6033432b8ecd0ca60a2c322867d096a1bdc73d860f110a02142d280a1007e196c04f885c807f0154032808d01ae1fc441180dd0e3a08dc21582a3080a028c273845708c213bc05582250b4e009c26584cd007e20a2055c0dd01ae0154032808d0e3a08dc3a980d9093e12741e688270032052443484530609028e202803701ae0154032808d01ba1c7420c80d908560a4c25b831d10520cc4171847d058220c41f785950b92172c27b8597043e209c00d83028143) (ReplayFast.packedGroup 6 0x37438684fd004e1d2410183910ba6033401e803f0f92010c141819f0f46128424f87c109a6140a021c0d9019a1d2406e870d01ae1e1c1f6803f0f9209a402c833b00ae12f43e0403f834e0d0402c403d81ae03643c38055006e110442184c30b2a09a401180dd0e1a1d2401385d3019a0f241e383c500e2140c3e087c50f9212a428d81a70f461ecc11d806f007900de02a8023008600dc04780d9078e1f041e287c501ba1c3401f87c9004e00e406e80d90e1a0d040d384270842016c29286c50f7a113c1bc82b50f7d010e06e80d90046015401b808f0e1a00fc3e48341034e0fb4013874904060e442e980cd00b100fe06e80d90046015401b808f0e1a0fb4013874904060e442e9841901ae03341498071007e1e7402184130d3a17bc37a80670f46067c02e87c1093a019428187a70ade15cc32d859504ca172426687aa80cf01c406c829f0532127c281865d1d961eca02ec0dd01b21c340cf801d00b9019603880d9094212743d385a70a05010e0118055006e023c06c803f0f3a037438680270e92080c2e980d706760cdc19f87c10f861efc25084610f46010c0cf859504d2019c02b403f80aa008c047807101ba036438683ed004e1d2410183910ba6106406b80cd0526019419d83370f821f0c24e8503010615bc2b9803e8107023c06c80dd0e1a03343a483ed00e2019419d87c1093a140c25087a70346015c2d380b70de2182c043407181b20f241e38503093a1f02032c1a300b3016420985ef00b5015e06e80d90e1a0334206833b0f82128424e87a70a063b3437b85a6806f009c02a80230e92080c21380dd01ae036421087190f0e00dc2ca807100ce0cec1a088111036128424e83cd014e090400c89e3079e0c341bc8814806f035c01b87ef01ba1c64013802300aa1064149805706760d0443688111036172c2e4848f093a028a02bc74901ae037438c81a301b21e1c1e582030722174c0668299084202bc37b86c708260ebc1f486931026140c2d7858b0076206c28e8042807711443de403781ae037438c805501b210ac151803710f2067c0cd83cd0ff21284408833b00e2019426684ee806f008c06b80d90f0e0f2c06e8719004e01543a482030722174c06680370b2a0fac01d880f00ae019c038833b06820cdc408881b1026128424e857d079a140c3fc82410b4e099c7a1407180aa008c06b80d90b2a019c1f587870796009c3a483910ba6033414c84210d3a1bd434985030b5e11ec10c4067853210842b785af10bd015e06b80dd0e320334226846100cd00ee19f803a806f008c06b80d90f0e0f2c06e8719004e01543a482030722174c066803700ae11340328067895a206a032c419052613b40b6405781ae03643c380dd0e32033421582a300ae206c277886d0075015e066804f868200ee0578412806f035c02a80230e92009c20c829308120eb41d483e907ce204c40b80370086206c02785cb0b922b942a2847b0076165a027c0d701b21e1c06e871904060e4425b848d015e1b1a021c42b0546132c277403781ae0f9c40b840908320a4c226803709d6206c27685cb0b92151428e4037889a035c1f48813075e03643c383cb0e92080c1c884190532108414986bd0d7e3b2474686930ac2140c29385af043e17b409485ca804f008c02a8427053e037406b80cd01b2036c01b808f0796024438c874f103a009c02185590ada1944407844d009e206c43c838f0baa1ef436288850d3a07dc1f585b90151010e013802300aa00dc04780d7012220741e580d908560a8c27e84411086130c17985950a060fac42f82450b521bac37c804304fe21e406a845f096e13ba021c4fd006e01540118091011e035c40e82f30a0609141e585a90de612d437586f901b2110442184c30b2a217c1f5802701ba1c64213829f008609f42dd85270ad6113422f804f09d6206a021c4fd006e01540118091011e035c40e82f30a0609141e585a90dee1bd406c84411086130c2ca85cf004e0334766804304c602a2021c5cf0882035c06d874f01ba1c64213829f019a0a8c14988851d9a203c13384630ff215ac07e84f103f2064423f85e2804f008c02a8037011e035c048881d01b61d3c1e580d90fde009c27e84411086130c17985950a06217c12285a90de2182c04488150a2e20040318a2a804f015401180370122036c06b808f01ba1c640d1881d084e0a7c06c85690ada013c02b805d0032006c1e688110952125c74885030a7214f429d84f7004e010c529405781ae037438c829f084e15b4027844d01b61d3c0d184210bf21494305866b0d8a0224275881510361174407838f11ee0b42027c341067e206c22e880e806f008c02a8427053e037406c804f00ce15b401b80570e921c34038806506820cfc3e4845d0f7d019606e80d90e1a1e740d1806500b501c606e80d90e1a1e740d181ff01ae1e1c14f84270ada11340668299016a02ec03887c90baa1ef426486c50d8e183c31b8083021a037c0e981e30f6501c606e80db05dd019606e80d90e1a1e740d1829f084e15b422680db0a4a1b1427582ef0f91015e14f84270046019c2b6844d00aa037406b80d901b6024c3be805705de1e5202bc0d701b6036402a802301261d1406e8709034607fc1a087bd0d8a1b1c292863700b6000c085403780aa008c027829f084e019c2b6844d006e))))) (q (q (q (ReplayFast.packedGroup 6 0x65a021c04303eb07d40fd8361033d07d65ee836117ad010e0b682190086080c0fa837b04362ffc0fb847308ee303c0618be684370dec1be8b9d03ee11cc23b8b9901862ea2105c47705d907d6101837b181a300c0fa86651776396c0b942038406082c10d8c0b18023b9423984771836030c5f6421b833e00145ce8439174204242aa83571dca1a1434184770d5638d43508b991e8a0acc283815b09c20bec2cd84b084172f745eb83570d061a8421c8bd9107a07545c0420397be00145d341e9864a0b220e9cb8708ee2e0a046c42f0cce075c0fa40898d760be2021c16d0432010c0cf8bd70087080c0218439011a074c0f4820b02120b1c16582b11c6a198407686ab08e611dc22d8bef0aa602220f4c37b1dca11dc0028b98811b2f545e8847703ae07d43328e5b087210c41ac83b1058e2f8404680890742178a0ebc37b1dc9010e21c8ebd025e061c10181d7008607ec10d81f5045e07a210dc37b06ae1a0c727820b0212032c0028b7a841700145d04043886202f44fa820b00862f841d8857f03e9082e1bd83570d0e1a0c3398e3505620b2c162822f06262eb44af8be083ef07dc2174043811a010c1058088843308245df421585b60b1a104c0051729080e1b08bdd03f700145d241f78cce07d652582b083d3199472d835907620ecc0028ca283af2f540e9c005173906fe1bb841b06e9069e78482ea834711cc23b8bee82af0ec42398e5e8087055c021419f800a2e7a0cdc325031f0b1416482f506960be20bdcb8906d2302a0b6c3251ea50566218810e82930c4c7a9413b85ea0be417d83a51ccd04a61b08363171d043e72f8335021b0e9417d82f681ab0da40ea8e510d5a0cd4301863105f6034e0368eb1019b02640a18032818708bc75e40bd829a05ec09e40bb88ea138a02bc44500ad02e623d869a816f112c28240af8bb6041201ec343007902ae2ee8104815305e408740a788fe04ea027c443009d028e23e884a814312043f5408b8412022a049c5e90c71023e2448158811b13dc741408989ee15c2042c18309bd020e1ea869280e3122c17b406784e6213a032c4450ead018e1d0855880bb08541d1405b8916050202cc44b0575015e0aa80f280ab0844045404f860e0e22021c489045100fe5f68183182900f620e8423068a0aec15c844706e500ee1e18415078100de1ed85ae804f06a40c740238832035c06c829300aa008c01b8091012600fc2ca80430076101420483e90f1a009c3cc82390b4e1bcc25a803d0b92172c23d80a2807b036406e80d70e1212dc265848d0f29009e06b80d900aa00fc2ca8023006e024c048804300760eb42048405004e036c3a2820301ba1c242e980cd007a11ec2c5821f086e1e2c25283cd006a00744ea83030bb21a044e8821d009d00f614c84210079010e14c84210ade21ec01ec2430b5d00ee06b80d900aa00fc2ca8027004600dc04880db01261d141c880dd0e12174c20c80cd0526010c13d825b0f02016c01d87990b4e1bd434e833b06820cdc3c587950f1a123c26681f50b9100ee01385d300aa008c01b80910126035c06d80d90e8a0e44021827b007e165412c878504b61e0402d80590c92087413f80dd0e12106406682a3052600f434c84b500ae1e2c02e83cd093e12943ca86c9007612dc11e877c80bb00740a34057807a035c06c849d092612a402b879480b7035c06c829908420f241e383c50f321e2c3c78493043e143c2d7405781b2037406b870905460a4c01d84e70efa12dc07e813f0321010e06b80d900aa00fc2ca8027004600dc04880db01261d141c880dd0e12174c20c829300861b1c02b83cd046a067c02c840d07920f1c3cc878b093a1e5427384b7043e172202cc6f701ae033406c84130b4e00f43cc405781b2037406b8709019a015c209833b06821e2c250879480af035c06c80568087009c02a8023006e024406b80db01b2024c3a2820301ba1c242e980cd009e0f34021805787920f1c3cc84a90f15010e02a80d901ae008c01b8093019a009c2e9809101ba1c2406d87450406013c1e6803f0b2a0e4420c829300861e6424a849f094a1e5436484b71dc21722027c235033e3b32021c02700aa008c01b809101ae036c06c80930e8a080c1c880dd0e12174c06682390b4e3b3437a81a7033e1a743ca83cd067612843c5403f804e015401180370122035c06d80d901261d14101839101ba1c242e980cd0b020fac12f803f0f320f2411c85a70dea1bdc34e8ecd06760d040cf878b0f2a12841e6403f806e097c01183eb0b02009c02a809101ae036c06c80930e8a080c06e87090ba6033401f83c70f1612742548795079a069c11a84c91d9a113c37f878901aa16ec25d85290f1a0b043c8403f80aa008c01b8091012600f412f83eb0b02009c06b80db01b21d141c885d3019a196437c85bb0a4e14a43c8842708320e0a01ec0d901ba035c384833b06821e2c24e8794806f008c06b80d900aa00dc2208843007a023c261859507d6037438c83cb004e1d241c885d3019a00fc1b583b707662c0a01fc02300aa00f404780d701b200dc2208843098616541f580dd0e320f2c013874904060e442e98811007e128424783cd04820064477806310020f3c21b8511102900fe06b80dd0e32033440d8879009d00f606b80d900aa00dc220884309861654011878707da) (q (ReplayFast.packedGroup 6 0x2ca2203cbed10763052063c2ab038a022409383eb086204ec0868359064a0c8c31786cd0c0e031c2208439006602b420184070816001420681d51ca63b9c152440d88820fac219843113ce2e345c080ab038205640bc846d172609a4117808f094a073c11283f88817181c5c78b2d0813026c034806f0f1d101e1f5837118222ca4202c1d51ca5100e5dc8b7d176a075410e806b00da1a0c03b876081130d8c220808887e7142c22888fe87df075410e43ed80020cbc5f2422582fe0892152c4fd00560bcc59782a516410fae21883d286e310c45108370811310c41b08129144e02221f4c02b16390f96767837b058e0b2416583130da10f8e10d8ed90cde0b2c78643d98d161b521eac001177d0f4e3f38088875b0c9c3f386c086b31a343348244849b0d8c126406786c6019c1d6410d8cce1a2c159810d06b1075e0028d5480cf0b2c0eb40518d6e063431c832f00ce0142137cbc9152e0f4a0c4c32f10921adc0c4805104de213a1e9c3270d8107de21881f684eb09d42fe41f783ee216a1b8c0891715071621881f7038a0dc2044c6ed064e02221e8c10303e232821e2c44307890f3e1b28358879b0bec71043cb888611146b643c98882366a1e2c4411a610f0e2208dfc8783315c1428b86875f11142208d7c875b0d8c18b43a98bf600c21d3c445088235a21d1c0051b490e862208dc4871f10e464e42e588720b921c5c44119c50e1e2208c8086f310e463e437786c205ca131c2631ca50dd65d882851a210dbe22284431a010dae6b28d57050a2f1a1a2c441088a36121a0c4410886379219fc40301910cee633833797120a1462c4329981636ac1428dca863b110466c4319820e050c08181c7027d0c361b183611859092e056824a860b1104621424b81361ed2056c0ad0496095409f4013801a29fc009412f86c604ba181cbcb050a356a179cb51163e0a145a742ef8882327a172c44119e50b462208dba859f317c1428b8e825f0d84635403388720c247a9815b1d7a04bc2be8032856b00046694091812201b2152c1f11dd2032a145c3a51cbd0a260408053001d0a1e040806a850b164c141c431040f06041038eb88503041c006427f8212032a13ec00f001a0b2c083861a84e707541b2827284f73b54065427380d618b4065426b8c02393c71a8e7301a5099e02f826684d308bc09f4267867a015602a8010844f056c75e812f044e0114018426583aa0da403582638dc60aca130c3690669097e0f88eb881a70754069425d80ee01aa12dc05f1c66012c116c277019104ee218813a84130ecc21240bd830602f40f5810482cb2e6c0028bd2806f302c0ea8b88806300b401883e31d4900ae0158165006d07d6187842c82cb07d4094820503a2078c0de825102ca08b20facbc7035e07d45e2820904b60dec163820503c606f4128816502060024016425b835e3b945e342598c5e093e3338e410dc20aba126c6670d16091678d82b0843f0ecc10f424385f20bd41fa83d90779090616d8012841f083c2b641a38346301423a8be4847b0814154423b843a03b20d3c3b3034d070621881c1040a04fc12781e2843f087c1ac40b9845602e2015c129005508e623886ac82bf09e42a640bd8862057c0c180bd020a050413582a8846f04740814129825205ea119c26b046508d61258ea4806712c4019824d07c908ce1368104845b00cc08182fb020e19b2112c2a903da080e08c810283f711dc06a416d8eba01cc401415f8306092205cc227017205e4154414d82ca057c15440b9844e04f40a682a8805700dc0fd802b181610c45c48203087202e41128bfe817328140cd8f5318120c7c238846d17ce02e4607402b805605b4600808d08de11dc60a852b17d905b621c8a0d086205b43958159182a11c42368bed183602bc0ad8ebd0b1a074a114cb9d08ee2e6205cc15b1d7a053c05c402b83f60aac0df802a83a705b418486e70961030e0c180ae805710cc21884390056030c11686690cca199c3188e5b0d5e10bc071835706b21434285810706f60e942cd85770202040c164857d03e223fc12384510b1e304a061c1d501860dec16382290469030e0ea8ee5018614ac0e9402b82da0c247a9872b074a00ac21780c303aa08cc41640c3971a11c42368b8301862e4a11ac35905961c52119c0e50d0508b615982b105f60b2c16382c506f60394341835681cb393c35080e301ca143408381430b3604042be84b084532e1c1d98b7c844b11bc23b8c090a562f9a110c2171d79087e341821d9c9e38d435080e305621154285421b87660baa104c46f08ee2f242958bc083f708245e28bc704362f0429581fb1791086e23b808c84132f1c0fac159086227c40cd8bc908e211b45e08bcf0872056c75e812f02f21ba405c403783ea00da0d7cbcb06c22f1a021c2231c3500de02181af006e082410d8c0918162ffc23782031711086e002821b011a11bc5ce41d783ae0b1a10dc005174500de021821b006e2e7a101c1d51ca210bc35686af0cce18c428582b10406032a01bcba30862056423884391ea60c7c01b8b988437010c00281ae8407115421c8c06806f1cac1848ebd02b604bc0a78521032e12c405c8297006d06be5ed8bd7035e2f540fdc46f011906be5eb81af02b107de1eb83dd05ed06be5ed847108da2f445f08ebd02b604bc11680b9035e) (ReplayFast.packedGroup 6 0x1e3c01c871080e71114008828306c610cc2188441196221641898073076604ec1bb847708e61a1c1238cb50ce608bc1738ebd05fe2cf2039c011088210cc141836310b20a3c12682ab037e10c4655807307d620ec5ca824700662cf4056809b0f1e010401c87ad041a1c42141c4451959098e23b8066848f0eac653407380e632aa11ac4771e4508961b18859062604ea0fac4a30b2d05362208ba481ab091c2c840c387d610c406b86c1015e0c8c7a34081946a066c65f407d86c60d62039ca33033632ba01fc003175500460028010806f0b1c031854e8023004401f8037010201cc222800108ee004401f8bc7018603541b480511b062a4403e83a70cce0bec17f82b116a60b2c02f8e2106921bbc0a640d5802200fc62840c3802200fc1a24081802200fc00084451af20fac5e34073888a355a01bc011007e0004222836a80230014061803f000201cc141803700220bfc069833b08ee093c62c805100fa321a008c037018600fc0088c5916b207541b4805f01020bec710802f02860264758862d00d900460398235018600fc0088b3716ba11dc21c837916dd004603980c3002211dc06a8073002211dc01b81f505f608920fac03f00e6004401b8051190e11dc1d3417b861607d2008c037046a030c01f8ac718ce017c00886ef0102040c17d8119029a388201bc283018613f401f800100e6037c01b8b8902f6098c1ed4283846a030c01f800100e630f45d98d131a4211dc1d78b4d05fe096414a4235818600fc000807301be0cdc0ea8369046a098c141828504ca2d62141c4fd07b508d65348bb30506344a061c00500e600fc00083c3059e0c14061823506ce0f0211ac43300be004411284a7061e00b47538235039d0f0e2208c0a8743001468940d383aa0da41314073800a0f0c01f800100e6034c1b481d507420f8c5ff8dbf1b421fdc0288b671bea11c41d743e386d2075427e80df07d62f9c3fb83da878700fc000807301a60da40ea84fd01be00141e143db80562c9a1e1c3c3055606fc03983a108620fac5eb81c10066092c59340d3807e034a1e1cbff15ca0a0c6d043a187422eca1e0c44116e50ebe008805f1cfa0204140c1430799098e17f826284cb017c04082fb0bc102061b481d504ca19b40408280874f093c03e4367828a0d9a1d0c3eb1a690e1e238837986d208ee0ea823a86eb11c46fa408b86d2319a008c05f0dde0dc407e8011001a0b64045437180be38cc024832d01910d9e17f824f1c6d031606b80c502fe02ba195c1751c310c86196832108590c0e1c0832d0591030e218846f08ee0c0c2208dab15f6030c7034329849e10ba069c00101a50c162208328859b0b341b382b0860711046e542cf888236aa069c4411bee0fac605407398f60fac5c4403f80e6111401f800101a60b3c1b0830306ee1a0c71a8005177e0ac442c82cb065e3b642378d58860730cc5d5824d10b201f41978d0685e70ffc02540d3859e0d84000803f08721104222807306060ddc341868b000a18047278e3505660bec17f80d300fa08740ea83e905e63172069cb5b01a6316a181c2cf06c2000401f8073000a30d45d6824d10b201f41978d1485e70cbc42c42cf800a0c0c0398441007e000417982cf17b90c0e01f844106c6001462f42f3800a345a167c85902da0cbc6d8416d876605b201fc03f088211140398001059e0d8418183770d0e1a0c3398e3505e50c0e5d58c3300a2093403e8d0685e70ecc07a885905660c4c17f82ed08de11dc179802b050a01446b342cf800200fc07a8441088a01cc15583031a120e9c1d9847710ae397a072c3db077500fe01f82cf08721104222807300022164189830507660ddc34386830ce60bb4173846f08ee0bec17f80e503aa0fa4142805118d10c1616783590c0e01cc00084390882100c1428051060a11dc1f282fb044a0bfc0338b34860b30dc044c0891a4500fe00082cf08821114039803f060a11dc1f282fb05fe019c195403f850a283401f43059a4a2fb41d980511b9e05b6237816c807f10c40938285015e2ee401f846f07c60bfc0158b2c859f0d8c1b080f5088201cc182800106e20b3c23b83e305f60bfc195437186c20d8c167812e86572ce45c78c6b044b38840a18ede83af01ac0d7c07706ad05e6237831b1c7105b603e868b1e4238e209dc3b301ef0bb4744882c811311bc033407f87020cac164407d88de10ba039c44500e501e60bc822480e700040448073075e2f141b08859065e35ec627824d1076358c14281d680e7000404482ab086604ec2208439037e06bc42c8359051e181c1b8832f06ea03dc03e81d5043a01ac341808106ae05b403c8073037a202a03ecc6518fe11c40028ee50672315c03f807d190607c440540f78c62181c6e08379052a07547588b6900da050c07b437587420f0c1c3847100cd0dc60d783590c0e21642208285044e0e8c00283c106ea10145ab41af86c20d8c1c3413b970e2ec4220836318020d640ea86071ca600ac5924089886610c41f5808913e211040cd81af179204ec1ac831f0646181c0fb828f16fe2eac126883b178200cc0568409163d031e1da8e5e8113031c1f58431011204ec0868359064a18bc3668607088210e4201840706e2102c0ea80cb1dce394c0158b2b10760424152440b970620ec5c6437187d60dc45f482950056))) (q (q (ReplayFast.packedGroup 6 0x48c0d2803b03f6090423c843709ea07340df813b038a000419781a300cd04ee6408c8506c204ea120c011034a08d40fdc1fb18760714197824083f700440918479086e13d423b82e506c6071413a832f03f50b9662382e51885053e0a78c42852b0ff42e1410f87661a3433c8edc81ef03dc008810f08d610dc27d8283852a332c2368cce821f03dc14180671846043c61342298b6602ea087c01108fa10dc6158471183a08a4087428381ee0a0a1d3ce5d10590a0e14183a6875f0784032428385c60a0c03343a7985605b460e40f780220aac23c8437024613d40e681a500760c340df80f71932331c673813b876a0e9a07bc2ab002211e421b84f5037e0c340d28123007607341d783c1027603da1e0c47708e6333a1d7cc23183a30c41d983a7844624d209dc313038903de09d80f719450e4623986ac871f000c5f3438b86d23b9a1c3c46f08ee37221bfc46b00cd0de623981ba86d711cc791436788da019a101c46d04050d6674b8e6286930ecc052434588fe1ea219dc33b1b9a11b46e4433b88ea11c47044337861636fc2398dcc861711d423b8df8816b02d404b42ed88fe0bb2036c47508e201b2182cdc708da370a177c001034509d61d8827510b109161b08244856f1a441bf41bb87620adc0dd42ed82aa197a167c2cf05963b62173c47305cb0ec435440f7876203da167c3610e2a0dda161c3b31b4d0a96630847318ad0a56238847519ed0a3e147847308da3382147cce708de33da141c283199611bc663428388e211dc670427586263c2a0cdc19b190909961b1833884c70014664424d8002339a125c3fd0b9104e62728138848f09e42fe4115822a04e2120c001176108f60d2843703320f4c27c81cd02b20504189816900022e345c980c1172108ee27c84f518da04bc19c422998560c3427884f3185e30c41da8227844625f210fc3270591087600881a484132f840008cc2840f000466042039ca21b4c39741ff97b6000465f40f98b7a03e20fdc0011779074e0c18485015d07161b18858834b0c942418073059210dc1218419084e06920cfc0031739067627c8c4483370664632415984860b220a7c361067105360018bc4824713ec73f405d82460b6c02e8240828f0edc175410d80062ffa085c4871cdd017602e846881f318a479e81130052040c07881a904e208f2061c32f0729001e1028006817b153c2a58275059102e65158073191902760018b9e811f164c10340878006067a041ccad000a355a040c00519bd01e66568001178d01ce241819a80db000460b406b855e0b2c1614039800a357a019ccb3000a3572008c011006630740198011143230a403980df086610c401c8c2707d6066c5bd8c2b00063084220830d021a056441d846d184630c4134822f1d02070404784a5039e01e41fc40398066004450c8c2907661104616830d10b20ddc0b683130d0e30ac339832f05da0b9c5bd847705fe000c6118b33017a3082019c073002200cc64d836305de0e3c0ea81fb049a041c08486cd19263b9c1e8403380e6004401982e506d2075401c81fb00fa093430386310bca1b34036806b1ca63ac4799850b013a07fc0ce8391010e18243068ec90c8618d40418147021611d407c82ac807310e46744033889a01cc0088433086202e41b18203010200cc03e824d10b2181c31886cd064a110401c81d503f63ac410e8e531e66041c0a186830b360404081874103a607c40e383f9169500e667a883b199900ce040814d01720d8c10182ab038a113403980df002210c4061824d10b21b34192831f029e110401981c1015a00e40ea83f303f500e65278b49007202aa040c14d01720d8c101800300e600442188081088233040ea807d070e181c65b8e5300662cfa101c0b906c601cc0088209043e080c22082270766216441683130d0604ec23b83ef1999089e0398011071607540fd824d020e1b34081883d03e2339210fc003029908260a680b906c601cc06f80110556000c1018441037e070410483b310b205b441683130d0e1a0c33982e705fe0fbc5278cf5017a2d22104c363089a01cc008843114820e2c05781d503f6060c37388ff049a1144366850a84070d8c65d8441043e33020a6c0b906c601cc06f80110862089c07a814d07d627a4220819b174a2e8c0ea807d049a0e1c30386310d9a394c41e82a4829b02e4008814d0882080c5ce822904122e92101c0b906c6089c0a680730022014411d821f00a21104008820284770e2c663838719c1053611380b906c601cc0088285029a2e7410fc1d5043d089e05c80730022089c1f58b97088204240fd8ba4844f089c05c8011047632dc65d844108ee0ecc2128cc0847702e40398011021207ec1c5844104c63332113c0b906c601cc008814d03aa07ec03e8859043a04243038683172e394c1bb83eb044e2d120a6c01104760fac0a6423b802211046718ba50312080e0b68cf483f701cc065863100f902e603980df002210c41558a45088206fc676836903aa02e466f83eb03362e7c6758003197a07ec1c38cc883f7110421880330382092c5a340b9802201cc2208ced148a034c5a3823b173e000c65e80b903f6332205cc4311d7a071c10180b8847700441238cc908ee08ea123c26500e508ee1b4823b00e700440398445183d01ce0088073088a324201cc09b041a) (ReplayFast.packedGroup 6 0x65a0f4c0011381065e0758a3b006629120c1c44103f103ae06e80db0341028627d8e810fd2053c296822f01d20a8c14980eb032e02840f482ce8143109c20c82c101420e0a075c1991d02053c11784fb0912060c2ef80eb03e212941fc40eb839e040c07581c0824b001455340e983320d5c06e80d70b060a7c15180db001a0494074814e86af13ec28e434986c61c8a19fc4430965009e06e80d90e62009c017432f82ce00d2186c30713590bbe08380ca85db048c16142eb80022802172c47702590b5617d8778859f106421081c98776008a0b3c16703920b0e20c829908420a4c11883bf0045072627d847b0755059e14c82a302ce07240e5427d88e23bda107c9f1000228ca100c9fd000228ea0e5c0dd01b200ba0e4c497094e072c21b415b88561084100402782c6009c17d830904f9009e155814308561084171831102c6056c24b84a70392009a0e5c419084213ec1dc81cd0045072621b8033158e2a4423b81cb1cf9009e210842b05560b8c18884a1092e056c0b1814305f60a4c16181c9004e136c189820f15022a1444989f08393037406b804b05f610ac21082ab05c60c440b1815b02860c4c3d081690392083c54242c381ba035c1518293032201240a1820f150a2a5c44789f0841f050c107427d82862a34107c0dd01b609f2031c39d00c60b5410786dc856308441c642a587ba0dca088c11103b21b7208fc44b023e0a9400a41ab83e2040c0d5810482fb045c0be810084a710fc45441ad84a616ba077c44b01dd04f60d6813c8297052c156c11f01dd0a960d980ee84eb0d942e68e5284df2ecc5ff83b7181d09a6134826f07660ed46ef426f9bce0edc6ea42699a6634ac1d88d2884af095c6868d050762340a12bce99076e0ed46bc4141891608ac0bf8140848f091c6d78d13076e3682123c247076a0ec468842478586346a120c47f0d4d08f6245813c847713e40f88550844b08946ca8d9b06ca3152112c2251e5a3162112c36906c636aa10ec049067e013210dc4f91d0d083625784ab04ae07ee1ef85ae838b0f5c1c983f50859069617f82ea833b1b2c744821a83370af415d83930c65022e1b0808a83170fc43e7418588ea157a0b0c44505d9056623a82ac829f122413440e580be1adc197804b1c660ffc116407f8b8201fc42280e50b2104ee16d8468825310e41ca821505b604741fd8469072e0e0a057c1810b2611fc057410b800a0f5207bc47d07a503160018bce817311c423340938b26024a056c36302ad02260f9818b020901f61d2872a80db36042368d7a808f16cc2c2403380da00440858199008e0224019848b098206940ac84f5039a0c4c09f8141028605a403e8631075a02b475880b90002306460d80c1182902e667c8cfb018233d2056c3ad015a00041378bcd01822f3a056ccb3196a03046574033802201b40cc8047011211fc21b84f5039a04fc0a180ad018a01f43188363000200cc07b8eb1180202e460d40f7979e02e45e24033802201b40cc8047011211fc21b84f5039a04fc0a180ad018a01f43188189011e019c0198eb1074605b42398e0e8067042c023806d00220664044847f086e13d40e68ebd015a023c0e2832d027e050c0628141041a0d8c019837d06ae1a0c71a82b105960b1c1c18399001d031603e8631018a3ac467d812919c5031665a8129195502b603e813f028618c41b180ad1d62343405c8d02815b34e405c8d4e81130044036847f02aa058421b4047802201b423f80f7047a011c008806d033200ec09d80f7021611fc21b81cd02823af405681cb011215e4062817f0b8a16540008b91172616cc5c64089808e04ec07b806d08fe004421b84f5033200045c3814f171d011e085801100da06640c4847f086e07340a081850b8a023c01d813b01ee3af405684f5024e02241b08859008e16540a78c83033616cc63f414f859e001415240899902323c0448c8a827701b4085847f002210dc0e6814102d213d40cc8c45188e310c1b0885901720c4c61d80c1034a310207bc06d021611fc0088437039a05040b484f5033230bc618830d10b203dc1898c2701820694615412988e60892085c01102a601b207bcc31061a02e2044c46f069101b60368089027604a40e280f7000200440a7810b064e2fbc1b38bea829f0044033846b1cde0c12094c13b0252022403680f700223194634810b08fa31bc21b846d076a13e40528c6c8277022403680f70022069463283ed038904a6044806d002230dc68f821d0216348c1b38d26811301b40088089025204ec112846b08de11cc21b84fb1ba104ee094808900da05b4634412981120b8c07b8011024604a40e28225065e0bba094c011024601b407b8c6f08f211cc11d8436811301b461b8363011200440918d27017311cc13a406d81ee00440fd819d017207141bf843709f6019c238847500da0c9c6ff40b9802204a4235847108ea10dc63f84fb017104a60a78011048210dc27c84f5039a13ec09d83d300022e44094833882770aac0df803b027509060a7843508fa11ec64283b5124e0014052837b18ae320c16481f10aa2091c082414f829e0004033846b08e234dc1e98bb6829f00446208c3b08e211f421b84f5029d067623b8f2308ee03dc0088241086e13d4033814f829e0672120c47700ce11dc23d81bb188d07ee07b80110556)) (q (ReplayFast.packedGroup 6 0x754758819b112218bc0998605012223e2068c0cb0c5e1a2c1b281af04e501fe0088c2500fe31c41f5823080ff004461c8c7300fe0dac63c407f8022034463b82e302c2318c117807f18ea11bc06a4161802211dc06acc391e4631ca03fc433086201fa068c01118e6309461c80d118ea01cc6388f2308ee318c06d822c81a300442938433086212dc068847108de11b46318c7118f208bc740807b048e0352068c0d1002230e46398c25086610c479180a518e20e941da82f718f209140fa40d1802231cc612837d0a4e10cc21881e5038e058463a820318f20fe412386a51ca21b3c72d80d0848f31d42388c63094a053a0b0c011038e079461c8c73184a0df4219843100e631c436586850d9e3c8c23b84730a6e318c63c85b102c2053a122c217002230e46398c25045e318c1228c7500e608d46384245800a11c47178ed118a908c60008b84841f10e4107422d800a31520d3c2fb034d083e0088de1002208b46f4820f1bae11bc7918d2c841f00441f5820f17e908b60088cd5045a01440028d96845b00045fa420f80023352100c3eb04020044654420180223c5203dc2c508620b2417c807b05e907de16482f3009507ce0018be281a73c3c16b803d01a60b120f6c473113907a6239869e808f11b4023419b86ca066a00cc4430031017621f805c83bf08e42f2827c83b71b9c08041d388ee369a0b7c14502dd072e15b8658836b06d427741c985be38741cf800e838b07cc0f680268363076c0ef80268353199c3458244833b0ed41ac874082b70614111815a83371194758404b809608b40264197832e30b466c836319d9065e0cb8c2906d2334a0cbc36506c230920cac0051b2504be0028b9a8117022c0978dca83230c7c169400b80163b9a050c473014101d6136807481a70fec0754035887a08541708389072a0e4c1ee83fb01a600d201ec03d05a5063e3958f5307ee0c241868443007a26741cd8ea1006906362aa8f5e82f705141724077858a0b1c1a1807682cf11cc6e94161894a16420aec28d052e06520a8c1b908c20d42088ce2104aa00ba077c4f903f1001e08081030dba03bc1388006815313b44aa407180e2054405481410222009a098c589026216c40b489908117022c6db836518c504be0978dba82b718fc30b8094827b06a40c84125800a30b2090c005194d02ee2d9822302e202ea08cc2230175045e08b80fd8232009a069c34305ba0aea050c3b11c71004e06980a110c6012a003c013000d03ae009819a81d3004c0e240dd802605ea06dc01303a50366009816081af004c0c740d380260c8205bc01303ed01ce00980728157004c0ae40a180260d4a03dc013069501de00980b680eb004c0d8407180260482037c0130d81012600980aa806b004c216402780260aa2011c3071339007e1938532803b018445b813c8037111c351401381d6004a00cc30708fa12aa009c01305961fa2009c197003a11f400c83090fce006c17d82a301b6004c0838001055e00144f3866913ea18c42de820f01963ad4506401d8856108400c8311004e006e00c801d13a60dcc00d8730803b10842158019002e0dcc188401b82b6059a00cc19700920d5c3f380490046065c06e80d901b60a7c4fe80e902ce00d403889d300de006400e801b003e1c0a00ec0dd01b2036c00c8747003a1c02038c04901ba036401a807113a501260cb8001009201d43f38a0480eb0124011848705ee0e9417a819700ea0a8c14987e7064a27e40ca8a0908e200144fa810503e2029450840758142008a024c023032e037406c804900ea271401a816701d20d9a03ac04900ea0bfc53240758046065c03a80e902ce0064037807180e20d5200cc0d901b600643a54075832e01241b3401981ba036c3ac80190e0901c606e80d701b201c43c580190e3501c606e80d701b2007c00e87088093008c20c842100e203a403a8049042e072203ac0dd01b2059c01a8197000a036c56189d5155616f4546814506aa01bc118404981ba0364011807101d2059c01a8197000a10ac1518049139a2a8c17f8299028a2a0423d844504a612bc17684ee8093037406c802300e203a40b3803501ae01240258169031a0c4c03a82ff033a384c1d989d680eb05a40cb80dd01ae036c03a8077159a11bc174866f1c6a0abc165801501fa0dfa03bc477053501c60cb80011402065c000800513ea008c0e589c10bbe16f44f88a0d01a6279a011c023024a01dc038819d004e065c06e80d700f5067606e80d9065e274203bc071058604940cb80dd01ae08042c18077000a296a03bc0710586049410080dd01ae160c16081e9083210841df819701b6001455d8aaf048e11cc0ce80770ed507a609280710586080406e80d70b0607a40cb42c1832e0bfc0f44201832e080417f82ea8403065c175841908420efc0cb80d701b6080414f89ed076e209c037876a84030b040cb40718fce008c0cb82cf083210841de8070824b008c55f819701ba035c1008583024908c6118870286ab037406b80d90fea1dfc00d87168533065c06b80db06a908c606c80db0e8e006c3ac4023824e0a6414982310046106421083bc83d30014555407b800a27342c181e880eb065c06b80db00ea01ec3a8437f901201bc3af4373832e1f9c1ab4367800227b21abc00113f90b3e00089f88583000450a429f8002) (ReplayFast.packedGroup 6 0x88c71340419c5e394430a8041012d0ae615c830508e237fa16ec22306550b5623e8e9085a705d4111868885a3000465d429f918a0a7a167c073198d0b0e024806f02d20c4c06042198432000c14642c18006354a15ec00517510aee0028cdc857311d418241d788da075a15bc47708e636f2157c47708de11cc6e842a988de11cc6c442a5876e05e2151c2ff06510a7e082810103ca041c0c6429b8896034a117c31312bd00f6008803c84230c1c1084177860e08ba0a3c473028d04c623a8130819f033c31040858af205dc042429988e611bc6d94227876e089a149cbcf000232d2148cbbf051b0004652428982123d42133cf2300a908fe11f8266850f18c42f2829083c715940f142858022107a0d3c3891df60d740d3427583aa09d2140c36306c23202035c2fb00d508fe02f823e84fb00cc097c003025d09ee1658f3483833bf40ab41338aaa04ca073c2d71e1e0b141bd831301cd01561288055048e070412e83791a65091618d80a0827325f407682171c9e04e20e0c03300a905960198d0080ab070402a824502c901560b28d211a0a13e40f8801101de34f408281690d123bc402a4245848a326a127c011145107060b2824704f63504682825d1a86326c0e08d21048b02bc0008bb2838334ac69d8473072218c464d86a50d9e1ad421781c1049e2d3417d80011766014469e85b3048a1394710427b8252059209dc11d0275082e23986770415039e77280e705f60d7415c4273847e003a0b2c25102c908c622181f882cb08c40b2418389ea060a138c2ff049d08c601982311a2509b617f833484bb11ec03b4259800a325212ac011033105960b28d0e80ef0044737405980ee0162123c24704a3110c0694247848e34a20e2c0111305057e0e2802702be0412101c101020605a40f280c11db6080a123c0331a6909160838101020605a40f284c483fb08dc0f2820306f60852075c2d7007b0b1c01e838101d504d609a86b31e6901560818437020e11ac0fe400f80aa003a11fc39f0736003a11ac4010b8508c60028c9a845f11f419f422d868e14ca108c443041b11f4106420f908214ca074c09b02b502d611181590c7a02d2051c023032203a40514207844611d41da88548403325c0008bae83eb000465640f9888a03e20f5c00317e5075e11c81c1828a18c42f28a368223017c088418d831a3c644b241bf857a0a9415d41a980062c9a0cfc005168d065647283d9154905ee0028b4282ef14d436c82c882db06a421741338a16141c11f85a681c30bfc23b80e1049e041c31f810102d205ea070c47705fe0964070402f805a00bc0a182d481ab0c6c0ba8e1280d317cc3028021051201a2023c3b50e8239b4023401188860042048c0911e1d032e03e838c81230dec1b281d51e0e024434181070c020a1c17840b9800a067a048c0cb1daa3c1a03fc20717b901f610886da80f70fec01e83308063001466240118022024403d80311e7e01f203dc03100fa004406a807b056a01fc05c8011032a335c64b8133064a334423b83b3045e0c7206ac31300f700c403e800100f5034623a84771bbd01ee05c801100f603540088cc480f70344008807a81a3034411a8011192d0346008819519a502e6018807d000202e40088cd2817302e40088195192d02e610780b9002211140b68201079502e60ca844d01a212dc0088c2508820c740df819702da07546688177020e040c0ed81eb037a07c447f8567017105de0ea80cb02ee18bc1d286050e56394c5a1407b80f633420cac031000201f2068c03100fa000c018807d00223cfa048c031000601f2018c09100a200c4068801106de0654222816d1add06562228d70812300c40488011088a354a05cc451120100c6048801100620f2406880110062024405c8d8b08ee343c6ca83b300fe07541178275062607d45aa40b9806200440488d9501a206246cc816d1a1d00c604880d1002210c414280510062065468e816d1b7100c6028807f01a2004423b8031192e34ac69780b903aa0d9411c8ee50c0e097205cc011078a00c60088031017213f41a040b9802201446f180d108ee01fc6f281d501722d7c02f822d062607da018c0d108ee01fc1d98441084a034423b8011086633640528def060607c40828e7d028605145b1825b008a0ea4018802d04a2073a0d7ccdd014a37ca0cacdb7011e3652048c1af002202440b2c005192d024610780d102ca042479180d10766004423b846f00fe05dc048818905a105de13d83ce82cb03440088165088a3c8c0b684771ae206246b0416580220dba068c3eb002233440ca83eb0022334406882851b6a00446ec8dd500fe08e441d86070d1605942208ddb06ca07540eb416580220f2a068c3eb002233440288194816f00146684091888237aa03ec01102ca0044048801117e62ebc03e8bf10766083c03f8b9b03aa03441b283cf020e04243418bd30d42040c77380b682cb11145e1407d80220fac5f9801107d6037c03e807f03aa02462208bf880fb01cc00883eb17ee01fc048807d17c502de0f88bfa80fb11c42208bf90172109403e8b228123059403f801107d62ebc5cd807b063e0c8c05b843102ee11045fc81c101a20c64048416580220fac0b2422f9e060f3a116ce6b0502222a0fac05f03ed06be0088161800a334a099ccc501ab036c66b409186ca)))) (q (q (ReplayFast.packedGroup 6 0x466b8cdd048a3342044c0550002337c67582a519e1006612e8089003213e40e281f1023606ac245809f820a064c0ae823302be078c0e74019809e00640008cdb198a027c0a28cd702ea33745a181490181027e0ef8cd68033000400c408984ba027c04484f9038a07c424581050206064c0838233039e07440718001040218ac6628cdd19ae38b416e409f84ba022404f800119ba335c66d8175018208541898f531685027e0448001198a006666d8cdd0586335a006c019045a0032049c2e308ee059a047cc09182a0ddc5fb4089837211f4221830700460064287820c8107041c13d405b876e02ca004c25d001101460088122802711dc2388dd8801b05dc0da801880130024006809300f2004c04f81811d72214c0e381070229004e00681810916050402d823d049208740e381b301fa03fa006c00904a201440098db701ee36fc6e48dcd0676151c138800d16b9004e0be82510012014403c80f700aa02240478013007608d405a80e105c2020a05ac00d018d023e004825100a201e407b805501120314006c17d00be1bbc0fb800d065a037416c82c701960cf2044cde71baa31cc134807b05c22d7a03cc01d1b0501d61db8147002b0bec06640098066014412880150302023c1d6885308d6041c12f80d700aa09a40d780091bb204e46ee401580a205f403c8013860602240f884f90b92040c2a685510426004c00a85fe802702240f881030426009c1cb82b1020a0c0c06484f900a200442b281b10a6216b40dc80750962148c1ee801280f300cc028825101ee015404b80791e4636d203cc03304a203dc028809700aa09a40d780d7016a043c17085e500f102d60198dd91bba02d466840d7803a35c206ac3cd1d39033e23e8982819b088c0c280cd0129020e5b8808316e902ce117813080f3088c03c80b3118e2d82063cb6703ae37d2062cdcd16ee03846fc409f85d637e42368df4812f0abc15c400d822e0032041c3b7044616cc1058229062612fc0b482c513460544080407b828a03a203ccb651be605140c2406d81360ed40ad40399bda11d46dc401d803a020c00e8039015e01e201fc0331785007612e84b7012e01b400e80c7003a12dc03d401d896e007403680970299007603684b7012e027c03684b7012e00fc25b801d00da025c06283b501ea000c72f82f30581007601c848b096e025c0c882d7031e00741398896813f11b4062406d896e025c03680cf013e00cc171805508de12dc5e1831b1dae0dec164884706621004654823b06fa35d2067c4b700da01ee171809700f500e625b825d007101ee16b8f0f00f60b1203bc48700ed01b604b803904a2033c03682570609033e149816505220ed4245804901ae05a418981c5019e00041618bcc819f307c6598ca90a5e2524416409780720eb4036805504ae025c7918304812f033c01c83ad00aa01b406a83ad04ae01546c08c4f1956025c6bf84251afa111c075409783ce0df404b835a819f00e41d6805500da033c08c81710012354c17b834505ce356a004c18110a63ae476c81ef001208720b8c0af1abd04666aa825f0231033e01c83ad00aa095c03680af1892355421280cf1ab504666278d6d1afe099465540398072361c6b28d0502320b7c6ab4119807235941288d6f046e01e46c38d050446314407b8d7904ae06941708b52818f0be40628003015a2f0a04fcd5f05ea07a45df4039813e086404f8237018e0b8c02a82570072312c6b58119015a358208ccc4b084a35a4067c447034d00e617180550232033c01c810f0bca010c0198d5282330b8c02a80d585ae3b62067ccb5021e32942f28042818f027c11b80c7189635ac6b18cff076a007c1d38d60818f033c06a8005018d035606a801f1aaa0b7c02a40cf8232033c65540c79abe0bd40638cfc8233007c65540d5803e3602067c327043e0b141bd82cb05e1027e04f82e3046e099a05ac2230fe5027e04f80b504a20bb205ac03304a232a45e18d771a0205d41da80b4813f00cc04f82511ad9027e19381f7019e027c00f82ec819f0c9c16281f10012040a04fc21f06f600cc00f82071aed025e1ec872e80fb0ec40b882230086046415080d50c7e16dc2da83150c2e1a2c04a80970e82027c1af8005019d0036006807d004d06e60ed81b90dd10c261db81a5834a18ec7314305989e0e9c6b642f980062dfa17bc2f5194a0ce46ae42f598920d8c6a942f386c62dfa178cca9195a0d2460f42bf8762146415f8e5e85db35840198d64840f35d41038d00841716cc1db822304150a7631f8184840f16cc1034237846e36242388d6a846f11d42368d66836f05c446640b3876216cc0598edb0415062e0c58096825304ec09440e788ee039a007c2d706da003c1a78061053a06dc79582f0842b05140ef41e9863607a209dc215046e150c09d42d185a22f5216dcdc508ea3802147c005051d044602f816300ca3884016830f1d4d037606e8110802b085416d8395002a08da175c47308de3822160c2c117850aa630c810e85470a8c5b9405783c2015a14cc3b70446398a0e9c47503a5047600283c1198d005608e8ec1138e0052036c2a900d90a5614c8da308da369a11ac295046a0b220b3c1671b890ba62d985d6827710e409d42e5876e1b92170c05f03ee1bbc189837102d20a82022c2ff1c990056022801485bf) (q (ReplayFast.packedGroup 6 0xb61d8805c8057004c7624015864e017c181804a801f0e2477d801f001d004e00a85df01b2005400984fb007d004e01580170056004c016811104f900b60888086802700ac01680310066004c0028cd1192e065c7804031805600b40208161010200145a3819704d900b600a8445024500ae0958014804f112c0cc4015804e015c00a4027802a111423f81550296031412980f303ba0f8401380af0456061c0534017800a024a00ac01709ea00fc00a4017802a005c01680310056022c23e8039006607cc1458428806300b400b833b1b96319c00a802b08fa36dc13082fb0dda0e3a016c0730029005e00a80730062005c0c780f5006600e471480031c5a00b40288bfc805b004402f832704b6013401684151d4e03ca00bc03100b6005c01980a4802f016c018801700660aea00bc03100b6005c0f0844901e600cc0bd8143000a01b464b405b809e005200bc015002e00c2028cbf700862eba00bc01700660aec039800519ae0b7c64b403f88fa0eaa018c077002a00140398ceb05be326a00bc44b03220b5c00f8efb037e07241cf811f00c1005600b8033002a098a00bc015053600c200ac29b002a02dc0198080802b005414d8017014a00cc0528c89075e2cdc17f81e1089203cc61e81430151005e00b8033002a0ebc00b8477000a2d1c6788c9b04460c2200bc0150536005c01f82bb0006001464b8b9b147a01f40728cd6807f078422480f302f609a40a182bb000a03a464b40178536058200ac0170066005200bc01700b6005200bc0150066014400a829b007e31e41d88477002e037c71481ed014238b470b83331872088c0558158807f00fc0028cd8807f00fc15d405180ca0144700806f002a02341408e5f00bb0ed41234051802a0194046828100a22db4222808f08e2025c05a800303461adc769805d06f60b2c6fd819501f604d2047caf115e6137435483351ca20c5c00283e7078e0c04357838503961a5402e8ec9026637ea046c01500ca016e14d8c711bb602cc02d4065802a11dc032808d024a0d841368157167502360568477011a0d8c1368b7880cb005414d806508ee3c8c61c406580ca2d8c6f884771a620aa414c406588ee016e1348424802b031c185805b18f6322471486131c5a30f472683b70029016e14d80c70102016c185805d085e1ab403286170cce39042f28e0b15fa381469f814712be05641db8223059a001417e818a80cb0da421786ad1ca20cd434585e50d5e0bec060844500ca058c00181d11c420e2c6078bb3181a010c077808e80b737546f3830b1c5234ac16f805b1bc5031e185829b018e37dc1518de4818f0a6c18580c71baa37e463d8369062e0b2c0868ed3048e0b7c6fa40c785360c2c06380c9166e322417f8e4d187903261b48317066a0b2c17f800316ee2c9c7698b4d05be2dc2063cb5f18e6379c7148613053234aa062c1d90c8103060b180031c42301a05ace0301de37fa02dc2231c5a19cc70b805a804f111401340ab82d602d40c24027804e02ac15640b59d36161a01cc03900660cea049c0931989013603983270f62013413b813c811b0da404640b3856e03446da40af89de0d3420e81ad048102a611183b70ef102960028c2481470a9c5f9409f84a204ba049c0331991022600182bc810b00146674077800a33c201bc255006d0106093804080df024c16d4019815e0062024cd570013002400c403f86ca055a01dc03b172a0064085403b80060064146402b80e6008c05182111de6083c006829703f50066128801900562f1c015801903e900ae00c803f000200cc654401980de02940158c0f00922ffc00c84f903e207140088105176605a4137803b08f2179c604809f03262f9c0dc823304f2088c1508ea912810066052806f181a0064604802b181e01245ff847300aa09bc03b8313010a0b2479c8be707fa088c0c180a918160a7c60340779c722ffa00cc06f014a01245ff802b181e11cc00c854704e22c9c5ff8c0f08e638a470b8055044e0ba41108be6805713ec052804900de2ffc00c825517ce03840158b2680df029403b806f000233bc23c81c480ef01bc0c1806f0092029412e800119be01dc02480a519e20cdc6648ced025233a414f822300a901de052864f0af233c4676810703ca11cc0c6812919d101be12e8049014a0222015c5df08f600ac21b404980e601dc0528049181a11f40e24049814a01dc604804917ce00445c48e71181e02c411c8203181618c417740499812122c024806f038a09740b48313181a030460740778002029403b8011019e33ba03bc001014a33ac0528001016601dc64d82d319e102ce00080a519d60294000825d0166029466440b3858633c2052c0330031014623a816c807300e4238846d1b7901061c3837480330064020825117e601445fe807306f22fc2020c01904ba09445f98041027609745f9804117ee2ff40fe8bfa80832ff45fb846d1c5238b40208bfb173602941da8bae80832ff40f88037020a2f8c0b48159175d006600c82510569006605a8379016a02cc00c807300020b3c64c847504460ed402040b58166006412e80b500e600041e08266816b01cc12640b381b6006204fc1f109f206ac08d809e806f07c408181050356071427c817f026e073c10281b10bfe092c01b40198032097412880b31bc6375413481788167) (ReplayFast.packedGroup 6 0xfc007805d000e00cc62a8d0f044a01b403383b506fa367c1428d9c8013000c0214007800e0014004400d890a00e400d4009802200fc0114007802e11340038009001e004410d8983006e122c03f801300a90026003801100523532003c0170042001c1b2800f009a01b4033863106fa002468c801304fe342a004c00904aa01c40168d50800f3114030800d03ce1aac61a800700110086007801100ca009472d828513060084623848b06f6070c123402586ca019c1bd8021801e004410d84f9050a260c01e80bd0916018c02a4017801e004400b8021006a352461f84f906ca06642608d4b02ae091a00bc017004300d46a3401786fa011c01a8c3e801f00fc00b8033001e009465c80211b3e00ac6ce8031004d00ae012800f002e00cc010824f1b3d008600b8033001e00946878c5500422d5404d8d8b00220ed4111807b033a354c11281e11396056a012c00f0022009401580eb1a3100ae00780251926005c008802986fa3bf403340258022003c00b8023809e01e402c4021802202fc00b8033001e343c6c58cb900420164008801b005e367c23d80311306017a010c4b90045005e014800f002e32f4010804900822d640a2802b1a26316404d80810049010600880bf0052003c0108c59009236540208dab044a09ac02d4041801e005c0148cbd0082014c30c80748083003c0148cbd1c82006c0728da90a8e0102029c00f002e00a465e80530bca01d600d80e5047236a2029c029001e005c65e8d13003612e402c80750083177c6d74021997a00845ac81110035008665e8d13004200ae17d801100360e246ca82ff00b211f43764029802e002400880410052044c0a181bd00a603fa00bc00f007e363a007c00f0056098a007c02b04b20014007802b002e004403c8cc6801f00ac0418077002e004404283b5000a308c5a08275001e3332042c25d0109020e009808300aa020c015800500de331a041c18f002d01de01580130241005e015801680c30df403b405f804e3672029c06102d238b402f402198b200846ca8053044a0acc33186690be2181c7188e530286074400880f280a7316404d844903c203cc0a180d90bbe00946c78daf0be60a72010cc590136112c77d80c51e5606840298021010317c4030407d9b52344c62c83ad008b013431880451b5e053c0a18eb10bbe0172022c0611c2e0164022807d04422d6203fcdab1a2e01fc037805880ff01fc0278d9a80ff00cc6d5401980320b92015c019005501f600c82e880f300640d3407780322592039c0190dc901be00c8f2280db0064212406b8032397a033c0191dc9019600c8e5080c30064714405f803204b202ecd171b5601740198d9a80bb006402e80590886069c6d5405d89160f4c03f40599b42015e02b82511b25015e00c806718ad013600c86ac808f0134783402780320ce2011c0010015006e00080050015001e02c8083000d003600c86a480172e0400d8bd517ae002c5e98363175a01340b9400b801a010c5eb8b81001603ac048844b0075002e00c801b00862e045eb8365006a2f645ea8bdf0016039c0ab81d517a22f84013803a8037013c02b8bd2801b13d4006805d17a9003622381f917b62f5c16a802308fa00341ae801b0b3616ac5d68bdf008e2f8202ecbd70bbe2f8422381c080b70064076405780662f5a028c019085d013600c8e5c808700640218c0b04ba06ec60d40439802013c5fc80331815010608980f08063177c112401984ba00c406c804d008211cc00a825d003200c406c8043009a11cc104404d8062036402180510032013416840518026010c02680b8803300c400c8155088a00a2026c03101b201cc020c043009a014402080031811010602880410086015c027803317ed015e001804c80a30134001805108da010c12e8ba880a30014026c04d08da010c018801903fd0136018804300320974104825d00860222025c24300d5010e01883ad00620624020c0310032097414782948073004442481cd086d00c612e8039006200140398282807300e408e8030807311d40188039002a025a01cc03108e211d401c800300e637b400f8c1680730aac0398038806300c401fc0f9001100c6018803f08ee01040e98da109f608c40198d92808301cc018403f84a200fc6c54031806236442378d8d007e013c6c5403f8066363a018c4711b5200c40198d98806311c423b804f1b45005604481891da601cc16b8031006602cc00a8dbc80630cdc6e6802b802a00cc0438015006600ac25c802b04ba004c02a808100ee00be02f83b7044600ba015c015006600ac3568031033d005604f8041007e094412e80e5000a309464b8cdd19ae28f41da80bb00fa336c00a8cd0807f00ac020803f02f600fc021825d00062cc400882bf009e2c92021c01f05ae3b4c01a825d00860514144816f1c9635141118e0c8087004c35685e500aa3c8c5b5804316d90106015804104ba09446f38de3036e34aa020c04101ca09440f540418082012c026814504a2028a026cb5f006a2dba025c2890351010676980c305ae2d7c1448de0805700ac020803300e6004c01d801f01ad0106009807300f100ae01580410066004c00e80d701ce35ea020c02b006600ac009803b1da6010416b8d6c8083004c133403f8d5a00c60a28286805f00bc04c809502b618540a1867501a9))) (q (q (ReplayFast.packedGroup 3 0x97400a400980660004008800901a63092004c033000a037c0008009192e013c02a4009800a003c2428013039a04fc0a184f5000e00e41da819b0011001e000803f197a00cc65c8c930022008a002c0170002003c00e803b031232ba000c005007e001c000804f1b2a001c00b8049001e0004245803f0022006c01c898300fa36b2000c00f01b200fc007800d004200fc00280070092316400780111b5200946d680451b2a0b5c1c48efb05f60d74000800b047e2d6404d806900a10096007801102a50086003803f0741001e002803f002e001c02b806f00a9001e0588006802f03640074013801e00447434007800a) (ReplayFast.packedGroup 2 0x37c02a400b84ba000400180330022339c668802d1dfa01aa001c00f0022054c0008007001233ac12e8c9b00062e7c6788cef0a8e199c2d9800f0022002c66f8e4d00320bec10b838919a60bfc75e8b468017000412e800f0916007c37683270096334a004c0070002003c24280390016002404e400b800e)) (q (ReplayFast.packedGroup 1 0x3c005848b1306001412e80030066325c6128cdb19ba335c2d983b500da336427a843b00b601cc66a8e4f042e042427285d88017000c005806f000a) (ReplayFast.packedGroup 0 0xb009e000400480070022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25427 : (runProg 6 (evenMask 217) (s25427,get4 s25427 0) p25427).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H4 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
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
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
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
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h57 h68 h73 h75 h89 h99 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u4 := (R u68 Z141 68)
  have u74 := (R u89 (R u73 (R u65 Z440 65) 73) 89)
  have u77 := (R u89 (R u73 (R u65 Z449 65) 73) 89)
  have u105 := (R u89 (R u73 (R u65 Z452 65) 73) 89)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s25427 := ⟨⟨⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z5236,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨(R u32 Z1431 32),Z6138,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2435 112),Z7149,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3412,Z7816,Z3412,Z3412⟩⟩,⟨⟨Z565,Z5413,Z565,Z565⟩,⟨(R u32 Z1632 32),Z6350,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u113 Z2718 113),(R Z7269 u74 74),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3679⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5635,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1937,(R Z6648 u105 105),Z1937,Z1937⟩,⟨Z2959,(R Z7401 u77 77),Z2959,Z2959⟩,Z4733⟩,⟨⟨Z1186,Z5836,Z1186,Z1186⟩,⟨(R u99 Z2232 99),(R Z7040 u74 74),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3121,Z7545,Z3121,Z3121⟩,Z5059⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5267,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨Z1482,(R Z6210 u74 74),Z1482,Z1482⟩,⟨(R u112 Z2480 112),(R (R Z7175 u74 74) u75 75),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3460⟩,⟨⟨Z679,Z5499,Z679,Z679⟩,⟨(R u96 Z1654 96),Z6400,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u118 Z2776 118),(R (R Z7305 u75 75) u77 77),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3764⟩,⟨⟨(R u68 Z1029 68),Z5706,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u99 Z2010 99),Z6888,(R u99 Z2010 99),(R u99 Z2010 99)⟩,⟨Z2995,(R (R Z7427 u77 77) u105 105),Z2995,Z2995⟩,Z4808⟩,⟨⟨(R u32 Z1216 32),Z5864,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2285 112),(R Z7062 u75 75),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3179 u54 54),(R Z7605 u105 105),(R Z3179 u54 54),(R Z3179 u54 54)⟩,Z5086⟩⟩,⟨⟨⟨(R u3 Z317 3),Z5322,(R u3 Z317 3),(R u3 Z317 3)⟩,⟨(R u32 Z1533 32),(R Z6262 u75 75),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u118 (R u113 Z2553 113) 118),(R (R Z7198 u74 74) u77 77),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z3525⟩,⟨⟨Z748,Z5540,Z748,Z748⟩,⟨(R u99 Z1796 99),Z6456,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2802,(R Z7329 u75 75),Z2802,Z2802⟩,Z3829⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5743,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R u48 Z2050 48),(R Z6920 u75 75),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3032,(R (R Z7472 u77 77) u105 105),Z3032,Z3032⟩,Z4900⟩,⟨⟨(R u89 (R u73 Z1286 73) 89),Z6030,(R u89 (R u73 Z1286 73) 89),(R u89 (R u73 Z1286 73) 89)⟩,⟨(R (R Z2346 u77 77) u105 105),Z7083,(R (R Z2346 u77 77) u105 105),(R (R Z2346 u77 77) u105 105)⟩,⟨Z3248,Z7661,Z3248,Z3248⟩,Z5139⟩⟩,⟨⟨⟨Z403,Z5368,Z403,Z403⟩,⟨(R u32 Z1578 32),(R Z6310 u77 77),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2673,(R Z7226 u74 74),Z2673,Z2673⟩,Z3633⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5574,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u68 Z1860 68),Z6564,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2840,(R Z7373 u75 75),Z2840,Z2840⟩,Z3866⟩,⟨⟨(R u118 Z1139 118),Z5785,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2144,Z6997,Z2144,Z2144⟩,⟨Z3077,Z7502,Z3077,Z3077⟩,Z5001⟩,⟨⟨(R u89 Z1342 89),Z6092,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u112 Z2388 112),Z7106,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3322,(R Z7748 u105 105),Z3322,Z3322⟩,Z5184⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z5249,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u96 Z1445 96),Z6154,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2458 48),(R Z7154 u105 105),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3433,(R Z7829 u105 105),Z3433,Z3433⟩⟩,⟨⟨(R Z591 u4 4),Z5417,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u32 Z1640 32),Z6362,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u113 Z2725 113),(R (R Z7277 u74 74) u105 105),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3703⟩,⟨⟨Z993,Z5648,Z993,Z993⟩,⟨(R u118 Z1960 118),Z6664,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7408 u77 77),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z4751⟩,⟨⟨Z1190,Z5844,Z1190,Z1190⟩,⟨(R u48 Z2254 48),(R (R Z7046 u74 74) u105 105),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3131 u57 57),Z7563,(R Z3131 u57 57),(R Z3131 u57 57)⟩,Z5063⟩⟩,⟨⟨⟨Z289,Z5287,Z289,Z289⟩,⟨Z1501,(R Z6224 u74 74),Z1501,Z1501⟩,⟨(R u112 Z2484 112),(R (R (R Z7181 u74 74) u75 75) u105 105),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3488⟩,⟨⟨Z695,Z5504,Z695,Z695⟩,⟨(R u96 Z1658 96),Z6412,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u118 Z2780 118),(R Z7310 u75 75),(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3771⟩,⟨⟨Z1044,Z5715,Z1044,Z1044⟩,⟨Z2019,Z6895,Z2019,Z2019⟩,⟨Z3005,(R Z7445 u77 77),Z3005,Z3005⟩,Z4833⟩,⟨⟨(R u96 Z1229 96),Z5868,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2308,(R Z7067 u75 75),Z2308,Z2308⟩,⟨(R Z3184 u54 54),(R Z7614 u105 105),(R Z3184 u54 54),(R Z3184 u54 54)⟩,Z5101⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5332,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1547 96),(R Z6270 u75 75),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u113 Z2557 113),(R Z7202 u74 74),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3534⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z5550,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R Z6468 u105 105),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩,⟨(R Z2813 u51 51),(R (R Z7336 u75 75) u105 105),(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3842⟩,⟨⟨(R Z1121 u54 54),Z5747,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u112 Z2065 112),(R Z6929 u75 75),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3044,(R Z7477 u77 77),Z3044,Z3044⟩,Z4910⟩,⟨⟨(R u89 Z1293 89),Z6046,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R u48 Z2351 48),Z7091,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3261,(R Z7669 u105 105),Z3261,Z3261⟩,Z5144⟩⟩,⟨⟨⟨(R (R Z481 u2 2) u9 9),Z5372,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1582 32),(R (R Z6322 u77 77) u105 105),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z2678 u115 115),(R Z7234 u74 74),(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3641⟩,⟨⟨Z922,Z5580,Z922,Z922⟩,⟨(R (R Z1894 u5 5) u33 33),Z6608,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2865,(R (R Z7377 u75 75) u105 105),Z2865,Z2865⟩,Z3872⟩,⟨⟨Z1148,Z5795,Z1148,Z1148⟩,⟨Z2156,Z7010,Z2156,Z2156⟩,⟨Z3101,Z7509,Z3101,Z3101⟩,Z5022⟩,⟨⟨(R Z1382 u25 25),(R Z6106 u75 75),(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨(R u48 Z2403 48),Z7112,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3333,Z7755,Z3333,Z3333⟩,Z5189⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z5259,(R u68 (R (R Z190 u66 66) u67 67) 68),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨(R u96 Z1456 96),Z6162,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2468 48),Z7160,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3439⟩,⟨⟨Z628,Z5436,Z628,Z628⟩,⟨(R u96 Z1645 96),(R Z6374 u105 105),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u118 Z2764 118),(R (R Z7293 u75 75) u77 77),(R u118 Z2764 118),(R u118 Z2764 118)⟩,Z3716⟩,⟨⟨Z1017,Z5658,Z1017,Z1017⟩,⟨Z1972,Z6696,Z1972,Z1972⟩,⟨Z2982,(R Z7415 u77 77),Z2982,Z2982⟩,Z4761⟩,⟨⟨Z1196,Z5849,Z1196,Z1196⟩,⟨(R u48 Z2261 48),(R Z7051 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3153,Z7574,Z3153,Z3153⟩,Z5067⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5298,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R Z1516 u77 77),(R (R Z6236 u75 75) u77 77),(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R u113 Z2507 113),(R (R Z7187 u74 74) u75 75),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3496⟩,⟨⟨(R Z721 u77 77),Z5514,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6424 u105 105),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u118 Z2784 118),(R Z7317 u75 75),(R u118 Z2784 118),(R u118 Z2784 118)⟩,Z3794⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5724,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z2027,Z6900,Z2027,Z2027⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7450 u77 77),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z4858⟩,⟨⟨(R u96 Z1238 96),Z5872,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2312,(R Z7074 u77 77),Z2312,Z2312⟩,⟨Z3211,Z7627,Z3211,Z3211⟩,Z5114⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5336,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1557 96),(R Z6288 u75 75),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2646,(R (R Z7208 u74 74) u105 105),Z2646,Z2646⟩,Z3613⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5563,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1844 u4 4),Z6482,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨Z2827,(R Z7354 u75 75),Z2827,Z2827⟩,Z3854⟩,⟨⟨Z1126,Z5751,Z1126,Z1126⟩,⟨(R u112 Z2073 112),Z6947,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3051 u115 115),(R Z7488 u77 77),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z4928⟩,⟨⟨Z1307,Z6054,Z1307,Z1307⟩,⟨(R u48 Z2362 48),Z7095,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7684,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z5158⟩⟩,⟨⟨⟨Z518,Z5399,Z518,Z518⟩,⟨(R u96 Z1603 96),(R Z6334 u77 77),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u49 Z2694 49),(R Z7249 u74 74),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3663⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5584,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1905,Z6625,Z1905,Z1905⟩,⟨(R u113 Z2921 113),(R (R Z7382 u75 75) u105 105),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3876⟩,⟨⟨Z1161,Z5810,Z1161,Z1161⟩,⟨(R (R Z2184 u74 74) u105 105),(R Z7018 u105 105),(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,⟨Z3107,Z7527,Z3107,Z3107⟩,Z5049⟩,⟨⟨(R u89 Z1401 89),Z6114,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u48 Z2410 48),Z7129,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3375,Z7767,Z3375,Z3375⟩,Z5203⟩⟩⟩,⟨⟨⟨⟨Z261,Z5263,Z261,Z261⟩,⟨Z1475,(R (R Z6170 u74 74) u75 75),Z1475,Z1475⟩,⟨(R u112 Z2476 112),Z7170,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3449⟩,⟨⟨Z671,Z5478,Z671,Z671⟩,⟨(R u96 Z1650 96),Z6388,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u118 Z2771 118),(R (R Z7299 u75 75) u77 77),(R u118 Z2771 118),(R u118 Z2771 118)⟩,Z3760⟩,⟨⟨(R u68 Z1023 68),Z5692,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨Z1992,Z6710,Z1992,Z1992⟩,⟨Z2989,(R Z7421 u77 77),Z2989,Z2989⟩,Z4773⟩,⟨⟨Z1200,Z5855,Z1200,Z1200⟩,⟨(R u112 Z2275 112),(R Z7056 u75 75),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3157,Z7593,Z3157,Z3157⟩,Z5071⟩⟩,⟨⟨⟨(R u3 Z305 3),Z5306,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨(R u32 Z1523 32),(R Z6248 u75 75),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u118 (R u113 Z2549 113) 118),(R (R Z7192 u74 74) u77 77),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,Z3517⟩,⟨⟨Z737,Z5534,Z737,Z737⟩,⟨(R (R Z1760 u66 66) u97 97),Z6444,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨Z2789,(R Z7322 u75 75),Z2789,Z2789⟩,Z3823⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5736,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R u48 Z2044 48),(R Z6914 u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3026,(R Z7465 u77 77),Z3026,Z3026⟩,Z4878⟩,⟨⟨(R u96 Z1245 96),Z5942,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2342 u105 105),(R Z7079 u77 77),(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨Z3228,Z7648,Z3228,Z3228⟩,Z5127⟩⟩,⟨⟨⟨Z377,Z5347,Z377,Z377⟩,⟨(R u32 Z1573 32),(R Z6296 u77 77),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7220 u74 74) u105 105),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3618⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5569,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u99 (R u68 Z1853 68) 99),Z6540,(R u99 (R u68 Z1853 68) 99),(R u99 (R u68 Z1853 68) 99)⟩,⟨(R Z2835 u115 115),(R Z7359 u75 75),(R Z2835 u115 115),(R Z2835 u115 115)⟩,Z3860⟩,⟨⟨(R u118 Z1130 118),Z5771,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6964 u105 105),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3056,Z7497,Z3056,Z3056⟩,Z4957⟩,⟨⟨(R u89 Z1335 89),(R Z6076 u105 105),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u112 Z2376 112),Z7101,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7744,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩,Z5167⟩⟩,⟨⟨⟨Z522,Z5409,Z522,Z522⟩,⟨(R u96 Z1607 96),(R Z6342 u77 77),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u118 (R u113 Z2708 113) 118),(R Z7256 u74 74),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,Z3670⟩,⟨⟨(R u3 Z942 3),Z5601,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z6640 u105 105),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u113 (R u89 Z2934 89) 113),(R Z7395 u75 75),(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩,Z3880⟩,⟨⟨Z1175,Z5830,Z1175,Z1175⟩,⟨(R Z2188 u74 74),Z7035,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3114,(R Z7539 u105 105),Z3114,Z3114⟩,Z5054⟩,⟨⟨(R u32 Z1424 32),Z6122,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2430 112),Z7134,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3394,(R Z7802 u105 105),Z3394,Z3394⟩,Z5224⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z5240,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u32 Z1432 32),Z6140,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2436 112),Z7150,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3417,Z7817,Z3417,Z3417⟩⟩,⟨⟨(R Z586 u4 4),Z5414,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u32 Z1633 32),Z6352,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u113 Z2719 113),(R Z7270 u74 74),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3697⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5643,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R Z1948 u54 54),(R Z6650 u105 105),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2962,(R Z7403 u77 77),Z2962,Z2962⟩,Z4736⟩,⟨⟨Z1187,Z5837,Z1187,Z1187⟩,⟨(R (R Z2238 u75 75) u105 105),(R Z7041 u74 74),(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,⟨Z3125,(R Z7548 u105 105),Z3125,Z3125⟩,Z5060⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5272,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1486,(R Z6212 u74 74),Z1486,Z1486⟩,⟨(R u112 Z2481 112),(R (R Z7176 u74 74) u75 75),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3462⟩,⟨⟨Z680,Z5500,Z680,Z680⟩,⟨(R u96 Z1655 96),Z6402,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u118 Z2777 118),(R (R Z7306 u75 75) u77 77),(R u118 Z2777 118),(R u118 Z2777 118)⟩,Z3765⟩,⟨⟨(R u68 Z1031 68),Z5707,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u99 Z2014 99),Z6891,(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨Z2997,(R Z7430 u77 77),Z2997,Z2997⟩,Z4812⟩,⟨⟨(R u32 Z1218 32),Z5865,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2287 112),(R Z7064 u75 75),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3180 u54 54),Z7608,(R Z3180 u54 54),(R Z3180 u54 54)⟩,Z5091⟩⟩,⟨⟨⟨Z320,Z5325,Z320,Z320⟩,⟨(R u32 Z1534 32),(R Z6264 u75 75),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u118 (R u113 Z2554 113) 118),(R (R Z7199 u74 74) u77 77),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,Z3528⟩,⟨⟨Z749,Z5541,Z749,Z749⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),Z6462,(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,⟨Z2807,(R Z7331 u75 75),Z2807,Z2807⟩,Z3830⟩,⟨⟨Z1095,Z5744,Z1095,Z1095⟩,⟨(R u112 Z2058 112),(R Z6922 u75 75),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3035,(R (R Z7473 u77 77) u105 105),Z3035,Z3035⟩,Z4903⟩,⟨⟨(R u89 Z1287 89),Z6032,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R (R Z2347 u77 77) u105 105),Z7085,(R (R Z2347 u77 77) u105 105),(R (R Z2347 u77 77) u105 105)⟩,⟨Z3258,Z7663,Z3258,Z3258⟩,Z5140⟩⟩,⟨⟨⟨Z471,Z5369,Z471,Z471⟩,⟨(R u32 Z1579 32),(R Z6312 u77 77),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2674,(R Z7228 u74 74),Z2674,Z2674⟩,Z3635⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5576,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1871,Z6568,Z1871,Z1871⟩,⟨Z2846,(R Z7374 u75 75),Z2846,Z2846⟩,Z3868⟩,⟨⟨(R u118 Z1140 118),Z5787,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2145,Z6998,Z2145,Z2145⟩,⟨Z3078,Z7504,Z3078,Z3078⟩,Z5007⟩,⟨⟨(R Z1359 u74 74),Z6098,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u112 Z2389 112),Z7108,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3324,(R Z7750 u105 105),Z3324,Z3324⟩,Z5185⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z5251,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u96 Z1446 96),Z6156,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2461 48),(R Z7155 u105 105),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3434,(R Z7831 u105 105),Z3434,Z3434⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z5423,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u32 Z1642 32),Z6364,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2726 113),(R Z7287 u74 74),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3704⟩,⟨⟨(R Z1014 u4 4),Z5649,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u118 Z1966 118),Z6668,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7409 u77 77),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z4754⟩,⟨⟨Z1191,Z5846,Z1191,Z1191⟩,⟨(R u48 Z2255 48),(R Z7047 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3132,Z7568,Z3132,Z3132⟩,Z5064⟩⟩,⟨⟨⟨Z293,Z5288,Z293,Z293⟩,⟨(R u89 Z1503 89),(R Z6230 u74 74),(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u112 Z2485 112),(R (R Z7184 u74 74) u75 75),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3491⟩,⟨⟨Z697,Z5505,Z697,Z697⟩,⟨Z1712,Z6418,Z1712,Z1712⟩,⟨(R u118 Z2781 118),(R Z7312 u75 75),(R u118 Z2781 118),(R u118 Z2781 118)⟩,Z3773⟩,⟨⟨Z1046,Z5716,Z1046,Z1046⟩,⟨(R u99 Z2020 99),Z6897,(R u99 Z2020 99),(R u99 Z2020 99)⟩,⟨Z3006,(R (R Z7446 u77 77) u105 105),Z3006,Z3006⟩,Z4850⟩,⟨⟨(R u96 Z1232 96),Z5869,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2309,(R Z7068 u77 77),Z2309,Z2309⟩,⟨(R u118 Z3189 118),(R Z7615 u105 105),(R u118 Z3189 118),(R u118 Z3189 118)⟩,Z5104⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5333,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1548 96),(R Z6272 u75 75),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u113 Z2558 113),(R Z7203 u74 74),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3564⟩,⟨⟨(R Z774 u77 77),Z5558,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1818,Z6472,Z1818,Z1818⟩,⟨Z2821,(R Z7339 u75 75),Z2821,Z2821⟩,Z3847⟩,⟨⟨Z1122,Z5748,Z1122,Z1122⟩,⟨(R u112 Z2067 112),(R Z6931 u75 75),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3046 u115 115),(R Z7478 u77 77),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z4912⟩,⟨⟨(R u89 (R u73 Z1296 73) 89),Z6048,(R u89 (R u73 Z1296 73) 89),(R u89 (R u73 Z1296 73) 89)⟩,⟨(R u48 Z2352 48),Z7092,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3262,(R Z7670 u105 105),Z3262,Z3262⟩,Z5145⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u9 9),Z5381,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1599 96),(R (R Z6324 u77 77) u105 105),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2681,(R Z7235 u74 74),Z2681,Z2681⟩,Z3654⟩,⟨⟨Z924,Z5581,Z924,Z924⟩,⟨(R (R Z1896 u5 5) u33 33),Z6616,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R Z2866 u54 54),(R (R Z7379 u75 75) u105 105),(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z3873⟩,⟨⟨Z1149,Z5797,Z1149,Z1149⟩,⟨Z2159,Z7012,Z2159,Z2159⟩,⟨Z3103,Z7511,Z3103,Z3103⟩,Z5024⟩,⟨⟨(R u89 Z1388 89),(R Z6108 u75 75),(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u48 Z2404 48),Z7114,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3335,Z7763,Z3335,Z3335⟩,Z5190⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z5260,(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨(R u96 Z1457 96),Z6164,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2471 48),Z7162,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3445⟩,⟨⟨Z634,Z5453,Z634,Z634⟩,⟨(R u96 Z1646 96),(R Z6376 u105 105),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u118 Z2768 118),(R (R Z7294 u75 75) u77 77),(R u118 Z2768 118),(R u118 Z2768 118)⟩,Z3756⟩,⟨⟨(R u68 Z1018 68),Z5661,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1977,Z6700,Z1977,Z1977⟩,⟨Z2984,(R (R Z7416 u77 77) u105 105),Z2984,Z2984⟩,Z4763⟩,⟨⟨Z1197,Z5850,Z1197,Z1197⟩,⟨(R u112 Z2269 112),(R Z7052 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3154,Z7589,Z3154,Z3154⟩,Z5068⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5303,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1520 32),(R Z6238 u75 75),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u113 Z2508 113),(R (R Z7188 u74 74) u77 77),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3510⟩,⟨⟨(R Z723 u74 74),Z5520,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6428,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u118 Z2785 118),(R Z7318 u75 75),(R u118 Z2785 118),(R u118 Z2785 118)⟩,Z3799⟩,⟨⟨Z1070,Z5727,Z1070,Z1070⟩,⟨(R u48 Z2032 48),(R (R Z6901 u74 74) u75 75),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7452 u77 77),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z4869⟩,⟨⟨(R u96 Z1241 96),Z5879,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2313,(R (R Z7075 u77 77) u105 105),Z2313,Z2313⟩,⟨Z3222,Z7629,Z3222,Z3222⟩,Z5116⟩⟩,⟨⟨⟨Z353,Z5337,Z353,Z353⟩,⟨(R u96 Z1558 96),(R Z6290 u75 75),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2647,(R Z7212 u74 74),Z2647,Z2647⟩,Z3615⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5564,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u99 Z1845 99),Z6484,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2828,(R (R Z7355 u75 75) u105 105),Z2828,Z2828⟩,Z3855⟩,⟨⟨Z1127,Z5752,Z1127,Z1127⟩,⟨(R u112 Z2074 112),(R Z6952 u105 105),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3052,Z7491,Z3052,Z3052⟩,Z4932⟩,⟨⟨Z1324,Z6062,Z1324,Z1324⟩,⟨(R u48 Z2363 48),Z7097,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7686,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z5160⟩⟩,⟨⟨⟨Z519,Z5400,Z519,Z519⟩,⟨(R u96 Z1604 96),(R Z6336 u77 77),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u49 Z2698 49),(R (R Z7250 u74 74) u105 105),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3665⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5585,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R Z1918 u97 97),Z6627,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2924 113),(R Z7385 u75 75),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3877⟩,⟨⟨Z1163,Z5813,Z1163,Z1163⟩,⟨(R (R Z2185 u74 74) u105 105),(R Z7019 u105 105),(R (R Z2185 u74 74) u105 105),(R (R Z2185 u74 74) u105 105)⟩,⟨Z3108,Z7528,Z3108,Z3108⟩,Z5050⟩,⟨⟨Z1404,Z6116,Z1404,Z1404⟩,⟨(R u48 Z2411 48),(R Z7130 u105 105),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3378,Z7768,Z3378,Z3378⟩,Z5211⟩⟩⟩,⟨⟨⟨⟨Z262,Z5264,Z262,Z262⟩,⟨Z1476,(R (R Z6174 u74 74) u77 77),Z1476,Z1476⟩,⟨(R u112 Z2477 112),Z7171,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3452⟩,⟨⟨Z676,Z5483,Z676,Z676⟩,⟨(R u96 Z1651 96),Z6392,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u118 Z2773 118),(R (R (R Z7300 u75 75) u77 77) u105 105),(R u118 Z2773 118),(R u118 Z2773 118)⟩,Z3761⟩,⟨⟨Z1024,Z5700,Z1024,Z1024⟩,⟨Z1993,Z6712,Z1993,Z1993⟩,⟨Z2991,(R Z7422 u77 77),Z2991,Z2991⟩,Z4775⟩,⟨⟨(R u32 Z1209 32),Z5856,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2279 112),(R Z7058 u75 75),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3158,Z7594,Z3158,Z3158⟩,Z5072⟩⟩,⟨⟨⟨Z308,Z5309,Z308,Z308⟩,⟨(R u32 Z1530 32),(R Z6254 u75 75),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u113 Z2550 113),(R (R Z7194 u74 74) u77 77),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3521⟩,⟨⟨Z738,Z5537,Z738,Z738⟩,⟨(R (R Z1761 u66 66) u97 97),Z6446,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨Z2795,(R Z7324 u75 75),Z2795,Z2795⟩,Z3824⟩,⟨⟨(R Z1090 u81 81),Z5738,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R u48 Z2045 48),(R Z6916 u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3028,(R (R Z7468 u77 77) u105 105),Z3028,Z3028⟩,Z4884⟩,⟨⟨(R u89 Z1281 89),Z5943,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R (R Z2343 u77 77) u105 105),(R Z7080 u77 77),(R (R Z2343 u77 77) u105 105),(R (R Z2343 u77 77) u105 105)⟩,⟨Z3234,Z7649,Z3234,Z3234⟩,Z5133⟩⟩,⟨⟨⟨(R Z378 u4 4),Z5350,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u32 Z1574 32),(R Z6298 u77 77),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7221 u74 74),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3619⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5570,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u99 (R u68 Z1854 68) 99),Z6548,(R u99 (R u68 Z1854 68) 99),(R u99 (R u68 Z1854 68) 99)⟩,⟨(R Z2836 u115 115),(R Z7360 u75 75),(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z3861⟩,⟨⟨(R u118 Z1131 118),Z5781,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6965,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3066,Z7498,Z3066,Z3066⟩,Z4968⟩,⟨⟨(R u89 Z1337 89),Z6080,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u112 Z2377 112),Z7103,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7745,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩,Z5173⟩⟩,⟨⟨⟨(R u3 Z529 3),Z5410,(R u3 Z529 3),(R u3 Z529 3)⟩,⟨(R u32 Z1627 32),(R Z6344 u77 77),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u118 (R u113 Z2712 113) 118),(R (R Z7265 u74 74) u105 105),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,Z3672⟩,⟨⟨(R u3 Z944 3),Z5603,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨Z1924,(R Z6642 u105 105),Z1924,Z1924⟩,⟨(R u113 (R u89 Z2937 89) 113),(R Z7396 u75 75),(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩,Z3881⟩,⟨⟨Z1178,Z5831,Z1178,Z1178⟩,⟨Z2189,(R (R Z7037 u74 74) u75 75),Z2189,Z2189⟩,⟨Z3115,Z7542,Z3115,Z3115⟩,Z5056⟩,⟨⟨(R u32 Z1425 32),Z6124,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2432 112),Z7135,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3395,Z7807,Z3395,Z3395⟩,Z5227⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z5242,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨(R u96 Z1440 96),(R Z6142 u105 105),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2456 48),Z7151,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3418,(R Z7820 u105 105),Z3418,Z3418⟩⟩,⟨⟨Z588,Z5415,Z588,Z588⟩,⟨(R u32 Z1636 32),Z6354,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u113 Z2720 113),(R Z7271 u74 74),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3699⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5644,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R Z1950 u54 54),(R Z6652 u105 105),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2965,(R (R Z7404 u77 77) u105 105),Z2965,Z2965⟩,Z4742⟩,⟨⟨Z1188,Z5840,Z1188,Z1188⟩,⟨(R u48 Z2247 48),(R Z7043 u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3126 u57 57),(R Z7549 u105 105),(R Z3126 u57 57),(R Z3126 u57 57)⟩,Z5061⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5278,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1490,(R Z6220 u74 74),Z1490,Z1490⟩,⟨(R u112 Z2482 112),(R (R Z7178 u74 74) u75 75),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3463⟩,⟨⟨Z692,Z5501,Z692,Z692⟩,⟨(R u96 Z1656 96),Z6404,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u118 Z2778 118),(R Z7307 u75 75),(R u118 Z2778 118),(R u118 Z2778 118)⟩,Z3767⟩,⟨⟨Z1037,Z5712,Z1037,Z1037⟩,⟨(R u99 Z2015 99),Z6893,(R u99 Z2015 99),(R u99 Z2015 99)⟩,⟨Z2998,(R Z7431 u77 77),Z2998,Z2998⟩,Z4815⟩,⟨⟨(R u32 Z1219 32),Z5866,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2295,(R Z7065 u75 75),Z2295,Z2295⟩,⟨Z3181,Z7609,Z3181,Z3181⟩,Z5097⟩⟩,⟨⟨⟨Z336,Z5328,Z336,Z336⟩,⟨(R u32 Z1535 32),(R (R Z6266 u75 75) u105 105),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u118 (R u113 Z2555 113) 118),(R (R Z7200 u74 74) u77 77),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3531⟩,⟨⟨(R (R Z771 u75 75) u77 77),Z5547,(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),Z6464,(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115)⟩,⟨(R Z2809 u51 51),(R Z7333 u75 75),(R Z2809 u51 51),(R Z2809 u51 51)⟩,Z3831⟩,⟨⟨Z1101,Z5745,Z1101,Z1101⟩,⟨(R u112 Z2061 112),(R Z6924 u75 75),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3037,(R Z7475 u77 77),Z3037,Z3037⟩,Z4904⟩,⟨⟨(R u89 (R u73 Z1290 73) 89),(R Z6042 u77 77),(R u89 (R u73 Z1290 73) 89),(R u89 (R u73 Z1290 73) 89)⟩,⟨(R u48 Z2349 48),Z7087,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3259,Z7664,Z3259,Z3259⟩,Z5141⟩⟩,⟨⟨⟨Z472,Z5370,Z472,Z472⟩,⟨(R u32 Z1580 32),(R Z6318 u77 77),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R Z2675 u115 115),(R Z7230 u74 74),(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3637⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5577,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1873,(R Z6602 u105 105),Z1873,Z1873⟩,⟨Z2847,(R Z7375 u75 75),Z2847,Z2847⟩,Z3869⟩,⟨⟨(R u118 Z1141 118),Z5788,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2146,Z6999,Z2146,Z2146⟩,⟨Z3080,(R Z7505 u105 105),Z3080,Z3080⟩,Z5010⟩,⟨⟨Z1360,Z6100,Z1360,Z1360⟩,⟨(R u112 Z2390 112),Z7110,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3328,(R Z7751 u105 105),Z3328,Z3328⟩,Z5186⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z5253,(R u68 (R (R Z188 u66 66) u67 67) 68),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨(R u96 Z1450 96),Z6158,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2462 48),(R Z7156 u105 105),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3436,Z7839,Z3436,Z3436⟩⟩,⟨⟨Z621,Z5427,Z621,Z621⟩,⟨(R u96 Z1643 96),Z6370,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u118 Z2762 118),(R Z7289 u74 74),(R u118 Z2762 118),(R u118 Z2762 118)⟩,Z3706⟩,⟨⟨(R Z1015 u4 4),Z5650,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u118 Z1969 118),Z6672,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7410 u77 77),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z4757⟩,⟨⟨Z1193,Z5847,Z1193,Z1193⟩,⟨(R u48 Z2259 48),(R Z7049 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3141,Z7570,Z3141,Z3141⟩,Z5065⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5291,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1507,(R Z6232 u74 74),Z1507,Z1507⟩,⟨(R u112 Z2487 112),(R (R Z7185 u74 74) u75 75),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3493⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z5506,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6420,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u118 Z2782 118),(R (R Z7313 u75 75) u105 105),(R u118 Z2782 118),(R u118 Z2782 118)⟩,Z3774⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5718,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R u99 Z2021 99),Z6898,(R u99 Z2021 99),(R u99 Z2021 99)⟩,⟨Z3009,(R Z7447 u77 77),Z3009,Z3009⟩,Z4854⟩,⟨⟨(R u96 Z1235 96),Z5870,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2310,(R Z7069 u77 77),Z2310,Z2310⟩,⟨(R u118 Z3202 118),(R Z7616 u105 105),(R u118 Z3202 118),(R u118 Z3202 118)⟩,Z5108⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5334,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1549 96),(R Z6280 u75 75),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2628,(R Z7205 u74 74),Z2628,Z2628⟩,Z3575⟩,⟨⟨Z777,Z5561,Z777,Z777⟩,⟨Z1832,Z6478,Z1832,Z1832⟩,⟨Z2822,(R Z7340 u75 75),Z2822,Z2822⟩,Z3848⟩,⟨⟨Z1124,Z5749,Z1124,Z1124⟩,⟨(R u112 Z2070 112),(R (R Z6939 u77 77) u105 105),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3047 u115 115),(R Z7486 u77 77),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z4916⟩,⟨⟨(R u89 (R u73 Z1299 73) 89),Z6050,(R u89 (R u73 Z1299 73) 89),(R u89 (R u73 Z1299 73) 89)⟩,⟨(R u48 Z2360 48),Z7093,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3264,(R Z7672 u105 105),Z3264,Z3264⟩,Z5146⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),Z5389,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1600 96),(R Z6326 u77 77),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u49 Z2692 49),(R Z7236 u74 74),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3656⟩,⟨⟨Z927,Z5582,Z927,Z927⟩,⟨(R (R Z1897 u5 5) u33 33),Z6620,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u118 Z2867 118),(R (R Z7380 u75 75) u105 105),(R u118 Z2867 118),(R u118 Z2867 118)⟩,Z3874⟩,⟨⟨Z1152,Z5799,Z1152,Z1152⟩,⟨Z2176,Z7015,Z2176,Z2176⟩,⟨Z3104,Z7523,Z3104,Z3104⟩,Z5047⟩,⟨⟨Z1395,(R Z6110 u77 77),Z1395,Z1395⟩,⟨(R u48 Z2405 48),Z7115,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3337,Z7765,Z3337,Z3337⟩,Z5192⟩⟩⟩,⟨⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z5261,(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,⟨(R u96 Z1458 96),Z6166,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2472 112),Z7167,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3446⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5459,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1647 96),Z6380,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u118 Z2769 118),(R (R Z7295 u75 75) u77 77),(R u118 Z2769 118),(R u118 Z2769 118)⟩,Z3758⟩,⟨⟨Z1019,Z5671,Z1019,Z1019⟩,⟨Z1980,Z6704,Z1980,Z1980⟩,⟨Z2985,(R Z7419 u77 77),Z2985,Z2985⟩,Z4767⟩,⟨⟨Z1198,Z5851,Z1198,Z1198⟩,⟨(R u112 Z2273 112),(R Z7054 u75 75),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3155,(R Z7590 u105 105),Z3155,Z3155⟩,Z5069⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5304,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1521 32),(R Z6242 u75 75),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u113 Z2515 113),(R (R Z7189 u74 74) u77 77),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3512⟩,⟨⟨Z735,Z5526,Z735,Z735⟩,⟨Z1749,Z6436,Z1749,Z1749⟩,⟨(R u118 Z2786 118),(R Z7319 u75 75),(R u118 Z2786 118),(R u118 Z2786 118)⟩,Z3820⟩,⟨⟨Z1077,Z5733,Z1077,Z1077⟩,⟨(R u48 Z2038 48),(R (R Z6902 u74 74) u77 77),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7461 u77 77) u105 105),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4873⟩,⟨⟨(R u96 Z1242 96),(R Z5895 u77 77),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2314,(R Z7076 u77 77),Z2314,Z2314⟩,⟨Z3225,Z7644,Z3225,Z3225⟩,Z5120⟩⟩,⟨⟨⟨Z357,Z5338,Z357,Z357⟩,⟨(R u96 Z1559 96),(R Z6292 u75 75),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2648,(R Z7217 u74 74),Z2648,Z2648⟩,Z3616⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5565,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u99 Z1847 99),Z6488,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2833,(R Z7356 u75 75),Z2833,Z2833⟩,Z3856⟩,⟨⟨(R u118 Z1128 118),Z5760,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6961,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3054,Z7493,Z3054,Z3054⟩,Z4947⟩,⟨⟨Z1327,Z6070,Z1327,Z1327⟩,⟨(R u48 Z2364 48),Z7099,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7741 u105 105),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z5162⟩⟩,⟨⟨⟨(R u3 Z520 3),Z5401,(R u3 Z520 3),(R u3 Z520 3)⟩,⟨(R u96 Z1605 96),(R Z6338 u77 77),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u49 Z2699 49),(R Z7253 u74 74),(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3666⟩,⟨⟨Z936,Z5586,Z936,Z936⟩,⟨(R (R Z1920 u69 69) u97 97),Z6628,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u113 (R u89 Z2928 89) 113),(R Z7392 u75 75),(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩,Z3878⟩,⟨⟨Z1164,Z5815,Z1164,Z1164⟩,⟨(R (R Z2186 u74 74) u105 105),(R Z7020 u105 105),(R (R Z2186 u74 74) u105 105),(R (R Z2186 u74 74) u105 105)⟩,⟨Z3109,Z7529,Z3109,Z3109⟩,Z5052⟩,⟨⟨(R Z1411 u75 75),Z6118,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u112 Z2428 112),Z7131,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3392,(R Z7799 u105 105),Z3392,Z3392⟩,Z5213⟩⟩⟩,⟨⟨⟨⟨Z263,Z5265,Z263,Z263⟩,⟨Z1480,(R Z6196 u74 74),Z1480,Z1480⟩,⟨(R u112 Z2478 112),(R (R (R Z7173 u74 74) u75 75) u77 77),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3455⟩,⟨⟨Z677,Z5484,Z677,Z677⟩,⟨(R u96 Z1652 96),Z6396,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u118 Z2774 118),(R (R Z7301 u75 75) u77 77),(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3762⟩,⟨⟨(R u68 Z1025 68),Z5701,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z1997,(R Z6884 u74 74),Z1997,Z1997⟩,⟨Z2993,(R Z7424 u77 77),Z2993,Z2993⟩,Z4779⟩,⟨⟨(R u32 Z1212 32),Z5859,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2280 112),(R Z7060 u75 75),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3164,Z7595,Z3164,Z3164⟩,Z5077⟩⟩,⟨⟨⟨Z309,Z5310,Z309,Z309⟩,⟨(R u32 Z1531 32),(R Z6255 u75 75),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u113 Z2551 113),(R (R (R Z7195 u74 74) u77 77) u105 105),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3522⟩,⟨⟨Z739,Z5538,Z739,Z739⟩,⟨(R (R Z1762 u66 66) u97 97),Z6448,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨Z2796,(R (R Z7325 u75 75) u105 105),Z2796,Z2796⟩,Z3827⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5741,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R u48 Z2047 48),(R Z6918 u75 75),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3029,(R (R Z7470 u77 77) u105 105),Z3029,Z3029⟩,Z4896⟩,⟨⟨(R u89 (R u73 Z1283 73) 89),Z5946,(R u89 (R u73 Z1283 73) 89),(R u89 (R u73 Z1283 73) 89)⟩,⟨(R (R Z2344 u77 77) u105 105),(R Z7081 u77 77),(R (R Z2344 u77 77) u105 105),(R (R Z2344 u77 77) u105 105)⟩,⟨Z3235,Z7651,Z3235,Z3235⟩,Z5137⟩⟩,⟨⟨⟨(R Z379 u4 4),Z5362,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u32 Z1575 32),(R Z6302 u77 77),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2671,(R Z7223 u74 74),Z2671,Z2671⟩,Z3620⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5571,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1856,Z6556,Z1856,Z1856⟩,⟨(R Z2838 u115 115),(R Z7361 u75 75),(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z3862⟩,⟨⟨(R u118 Z1134 118),Z5782,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2136,(R Z6975 u105 105),Z2136,Z2136⟩,⟨Z3067,Z7499,Z3067,Z3067⟩,Z4984⟩,⟨⟨(R u89 Z1338 89),Z6088,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u112 Z2385 112),Z7104,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7746,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩,Z5178⟩⟩,⟨⟨⟨(R u3 Z530 3),Z5411,(R u3 Z530 3),(R u3 Z530 3)⟩,⟨(R u32 Z1628 32),(R Z6346 u77 77),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u118 (R u113 Z2713 113) 118),(R Z7266 u74 74),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,Z3675⟩,⟨⟨Z967,Z5624,Z967,Z967⟩,⟨Z1929,(R Z6643 u105 105),Z1929,Z1929⟩,⟨Z2946,(R Z7398 u77 77),Z2946,Z2946⟩,Z3885⟩,⟨⟨Z1180,Z5832,Z1180,Z1180⟩,⟨Z2205,(R (R Z7038 u74 74) u77 77),Z2205,Z2205⟩,⟨Z3119,Z7543,Z3119,Z3119⟩,Z5057⟩,⟨⟨(R u32 Z1426 32),Z6130,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2433 112),Z7136,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3397,Z7812,Z3397,Z3397⟩,Z5230⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u68 Z185 68),Z5247,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u96 Z1444 96),Z6148,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2457 48),(R Z7152 u105 105),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3420,(R Z7827 u105 105),Z3420,Z3420⟩⟩,⟨⟨(R Z590 u4 4),Z5416,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u32 Z1638 32),Z6356,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u113 Z2724 113),(R (R Z7274 u74 74) u105 105),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3701⟩,⟨⟨Z989,Z5646,Z989,Z989⟩,⟨(R u118 Z1956 118),Z6660,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7407 u77 77),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z4746⟩,⟨⟨Z1189,Z5843,Z1189,Z1189⟩,⟨(R u48 Z2249 48),(R Z7045 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3130 u57 57),(R Z7551 u105 105),(R Z3130 u57 57),(R Z3130 u57 57)⟩,Z5062⟩⟩,⟨⟨⟨Z287,Z5280,Z287,Z287⟩,⟨(R u89 Z1497 89),(R Z6222 u74 74),(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u112 Z2483 112),(R (R Z7180 u74 74) u75 75),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3465⟩,⟨⟨Z694,Z5502,Z694,Z694⟩,⟨(R u96 Z1657 96),Z6410,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u118 Z2779 118),(R Z7308 u75 75),(R u118 Z2779 118),(R u118 Z2779 118)⟩,Z3769⟩,⟨⟨Z1042,Z5713,Z1042,Z1042⟩,⟨(R u99 Z2016 99),(R Z6894 u105 105),(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨Z2999,(R Z7433 u77 77),Z2999,Z2999⟩,Z4824⟩,⟨⟨(R u32 Z1221 32),Z5867,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2300,(R Z7066 u75 75),Z2300,Z2300⟩,⟨(R Z3182 u54 54),Z7611,(R Z3182 u54 54),(R Z3182 u54 54)⟩,Z5100⟩⟩,⟨⟨⟨Z346,Z5330,Z346,Z346⟩,⟨(R u96 Z1546 96),(R (R Z6268 u75 75) u105 105),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u113 Z2556 113),(R (R Z7201 u74 74) u77 77),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3533⟩,⟨⟨(R (R Z772 u75 75) u77 77),Z5548,(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R Z6466 u105 105),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩,⟨(R Z2810 u51 51),(R Z7335 u75 75),(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3832⟩,⟨⟨(R Z1119 u54 54),Z5746,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R u112 Z2064 112),(R (R Z6925 u75 75) u105 105),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3041,(R Z7476 u77 77),Z3041,Z3041⟩,Z4906⟩,⟨⟨(R u89 (R u73 Z1292 73) 89),(R Z6044 u77 77),(R u89 (R u73 Z1292 73) 89),(R u89 (R u73 Z1292 73) 89)⟩,⟨(R u48 Z2350 48),(R Z7088 u105 105),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3260,Z7666,Z3260,Z3260⟩,Z5143⟩⟩,⟨⟨⟨Z475,Z5371,Z475,Z475⟩,⟨(R u32 Z1581 32),(R Z6320 u77 77),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R Z2676 u115 115),(R (R Z7231 u74 74) u105 105),(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3639⟩,⟨⟨Z920,Z5579,Z920,Z920⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z6604 u105 105),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R Z2864 u54 54),(R Z7376 u75 75),(R Z2864 u54 54),(R Z2864 u54 54)⟩,Z3871⟩,⟨⟨Z1142,Z5791,Z1142,Z1142⟩,⟨Z2151,(R Z7009 u105 105),Z2151,Z2151⟩,⟨Z3100,Z7508,Z3100,Z3100⟩,Z5011⟩,⟨⟨Z1380,(R Z6102 u74 74),Z1380,Z1380⟩,⟨(R u48 Z2402 48),(R Z7111 u105 105),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3331,(R Z7753 u105 105),Z3331,Z3331⟩,Z5188⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z5258,(R u68 (R (R Z189 u66 66) u67 67) 68),(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨(R u96 Z1452 96),Z6160,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2466 48),(R Z7157 u105 105),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3437,Z7850,Z3437,Z3437⟩⟩,⟨⟨Z622,Z5430,Z622,Z622⟩,⟨(R u96 Z1644 96),Z6372,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u118 Z2763 118),(R Z7290 u74 74),(R u118 Z2763 118),(R u118 Z2763 118)⟩,Z3715⟩,⟨⟨Z1016,Z5652,Z1016,Z1016⟩,⟨(R u118 Z1970 118),Z6692,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2978,(R Z7413 u77 77),Z2978,Z2978⟩,Z4760⟩,⟨⟨Z1195,Z5848,Z1195,Z1195⟩,⟨(R u48 Z2260 48),(R Z7050 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3152,(R Z7571 u105 105),Z3152,Z3152⟩,Z5066⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5293,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u89 Z1510 89),(R (R Z6234 u75 75) u77 77),(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R Z7186 u74 74) u75 75),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3495⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z5508,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6422 u105 105),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u118 Z2783 118),(R Z7316 u75 75),(R u118 Z2783 118),(R u118 Z2783 118)⟩,Z3793⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5720,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R u99 Z2022 99),Z6899,(R u99 Z2022 99),(R u99 Z2022 99)⟩,⟨Z3018,(R Z7449 u77 77),Z3018,Z3018⟩,Z4857⟩,⟨⟨(R u96 Z1236 96),Z5871,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2311,(R Z7072 u77 77),Z2311,Z2311⟩,⟨Z3207,(R Z7617 u105 105),Z3207,Z3207⟩,Z5110⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5335,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1556 96),(R Z6282 u75 75),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2645,(R Z7207 u74 74),Z2645,Z2645⟩,Z3595⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5562,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1843 u4 4) u35 35),Z6480,(R (R Z1843 u4 4) u35 35),(R (R Z1843 u4 4) u35 35)⟩,⟨Z2823,(R Z7342 u75 75),Z2823,Z2823⟩,Z3852⟩,⟨⟨(R u118 Z1125 118),Z5750,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R u112 Z2071 112),Z6946,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3049 u115 115),(R Z7487 u77 77),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z4926⟩,⟨⟨(R u89 (R Z1302 u81 81) 89),Z6052,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R u48 Z2361 48),Z7094,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7682,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z5147⟩⟩,⟨⟨⟨(R u3 Z517 3),Z5398,(R u3 Z517 3),(R u3 Z517 3)⟩,⟨(R u96 Z1601 96),(R Z6328 u77 77),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u49 Z2693 49),(R Z7237 u74 74),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3661⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5583,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1899,Z6624,Z1899,Z1899⟩,⟨Z2891,(R (R Z7381 u75 75) u105 105),Z2891,Z2891⟩,Z3875⟩,⟨⟨Z1160,Z5801,Z1160,Z1160⟩,⟨(R Z2183 u105 105),(R Z7016 u105 105),(R Z2183 u105 105),(R Z2183 u105 105)⟩,⟨Z3105,(R Z7524 u105 105),Z3105,Z3105⟩,Z5048⟩,⟨⟨(R u89 Z1397 89),(R Z6112 u77 77),(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u48 Z2407 48),Z7117,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3339,Z7766,Z3339,Z3339⟩,Z5197⟩⟩⟩,⟨⟨⟨⟨Z247,Z5262,Z247,Z247⟩,⟨Z1466,Z6168,Z1466,Z1466⟩,⟨(R u112 Z2475 112),Z7169,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3447⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5463,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1649 96),Z6386,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u118 Z2770 118),(R (R Z7297 u75 75) u77 77),(R u118 Z2770 118),(R u118 Z2770 118)⟩,Z3759⟩,⟨⟨(R u68 Z1021 68),Z5679,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z1991,Z6708,Z1991,Z1991⟩,⟨Z2988,(R Z7420 u77 77),Z2988,Z2988⟩,Z4769⟩,⟨⟨Z1199,Z5852,Z1199,Z1199⟩,⟨(R u112 Z2274 112),(R Z7055 u75 75),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3156,Z7591,Z3156,Z3156⟩,Z5070⟩⟩,⟨⟨⟨Z300,Z5305,Z300,Z300⟩,⟨(R u32 Z1522 32),(R Z6244 u75 75),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R Z7190 u74 74) u77 77),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,Z3515⟩,⟨⟨Z736,Z5529,Z736,Z736⟩,⟨Z1750,Z6440,Z1750,Z1750⟩,⟨Z2787,(R Z7320 u75 75),Z2787,Z2787⟩,Z3821⟩,⟨⟨Z1083,Z5735,Z1083,Z1083⟩,⟨(R u48 Z2039 48),(R (R Z6910 u74 74) u105 105),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7464 u77 77),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4875⟩,⟨⟨(R u96 Z1244 96),Z5930,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2315,(R Z7078 u77 77),Z2315,Z2315⟩,⟨Z3226,(R Z7645 u105 105),Z3226,Z3226⟩,Z5122⟩⟩,⟨⟨⟨(R Z374 u4 4),Z5339,(R Z374 u4 4),(R Z374 u4 4)⟩,⟨(R u96 Z1560 96),(R Z6294 u77 77),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7219 u74 74),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3617⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5568,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u99 (R u68 Z1848 68) 99),Z6492,(R u99 (R u68 Z1848 68) 99),(R u99 (R u68 Z1848 68) 99)⟩,⟨(R Z2834 u115 115),(R Z7358 u75 75),(R Z2834 u115 115),(R Z2834 u115 115)⟩,Z3859⟩,⟨⟨Z1129,Z5770,Z1129,Z1129⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6963,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3055,(R Z7494 u105 105),Z3055,Z3055⟩,Z4950⟩,⟨⟨(R Z1330 u25 25),(R Z6074 u105 105),(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u112 Z2375 112),(R Z7100 u105 105),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7742,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩,Z5164⟩⟩,⟨⟨⟨(R u3 Z521 3),Z5402,(R u3 Z521 3),(R u3 Z521 3)⟩,⟨(R u96 Z1606 96),(R Z6340 u77 77),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u49 Z2700 49),(R Z7255 u74 74),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3668⟩,⟨⟨Z941,Z5597,Z941,Z941⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z6632 u105 105),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u113 Z2930 113),(R Z7394 u75 75),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3879⟩,⟨⟨Z1167,Z5816,Z1167,Z1167⟩,⟨(R (R Z2187 u74 74) u105 105),(R Z7021 u105 105),(R (R Z2187 u74 74) u105 105),(R (R Z2187 u74 74) u105 105)⟩,⟨Z3113,Z7530,Z3113,Z3113⟩,Z5053⟩,⟨⟨(R u32 Z1419 32),Z6120,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2429 112),Z7133,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3393,(R Z7800 u105 105),Z3393,Z3393⟩,Z5217⟩⟩⟩,⟨⟨⟨⟨Z267,Z5266,Z267,Z267⟩,⟨Z1481,(R (R Z6208 u74 74) u105 105),Z1481,Z1481⟩,⟨(R u112 Z2479 112),(R (R Z7174 u74 74) u75 75),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3456⟩,⟨⟨Z678,Z5487,Z678,Z678⟩,⟨(R u96 Z1653 96),Z6398,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u118 Z2775 118),(R (R Z7304 u75 75) u77 77),(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3763⟩,⟨⟨(R u68 Z1027 68),Z5704,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u99 Z2004 99),Z6887,(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨Z2994,(R Z7426 u77 77),Z2994,Z2994⟩,Z4806⟩,⟨⟨(R u32 Z1215 32),Z5863,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2281 112),(R (R Z7061 u75 75) u105 105),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3165,Z7596,Z3165,Z3165⟩,Z5083⟩⟩,⟨⟨⟨Z310,Z5312,Z310,Z310⟩,⟨(R u32 Z1532 32),(R Z6256 u75 75),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u113 Z2552 113),(R (R Z7196 u74 74) u77 77),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3524⟩,⟨⟨Z740,Z5539,Z740,Z740⟩,⟨(R (R Z1763 u66 66) u97 97),Z6454,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨Z2797,(R Z7328 u75 75),Z2797,Z2797⟩,Z3828⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5742,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R u48 Z2048 48),(R Z6919 u75 75),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3031,(R (R Z7471 u77 77) u105 105),Z3031,Z3031⟩,Z4897⟩,⟨⟨(R u89 Z1284 89),Z5951,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R Z2345 u77 77),Z7082,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3236,(R Z7660 u105 105),Z3236,Z3236⟩,Z5138⟩⟩,⟨⟨⟨(R u68 Z380 68),Z5363,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u32 Z1576 32),(R Z6304 u77 77),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2672,(R Z7224 u74 74),Z2672,Z2672⟩,Z3632⟩,⟨⟨Z883,Z5573,Z883,Z883⟩,⟨(R u68 Z1859 68),Z6560,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2839 u115 115),(R (R Z7370 u75 75) u105 105),(R Z2839 u115 115),(R Z2839 u115 115)⟩,Z3864⟩,⟨⟨(R u118 Z1137 118),Z5784,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2140,(R Z6994 u105 105),Z2140,Z2140⟩,⟨Z3075,Z7500,Z3075,Z3075⟩,Z4993⟩,⟨⟨(R u89 Z1340 89),Z6090,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u112 Z2386 112),Z7105,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3318,Z7747,Z3318,Z3318⟩,Z5183⟩⟩,⟨⟨⟨(R u3 Z532 3),Z5412,(R u3 Z532 3),(R u3 Z532 3)⟩,⟨(R u32 Z1629 32),(R Z6348 u77 77),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u118 (R u113 Z2714 113) 118),(R Z7268 u74 74),(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩,Z3677⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5634,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1931,(R Z6644 u105 105),Z1931,Z1931⟩,⟨Z2958,(R Z7399 u77 77),Z2958,Z2958⟩,Z3886⟩,⟨⟨Z1185,Z5833,Z1185,Z1185⟩,⟨(R Z2214 u35 35),(R Z7039 u74 74),(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z3120,Z7544,Z3120,Z3120⟩,Z5058⟩,⟨⟨(R u32 Z1430 32),Z6132,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2434 112),(R Z7145 u105 105),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3399,Z7814,Z3399,Z3399⟩,Z5233⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25427 ok25427)
