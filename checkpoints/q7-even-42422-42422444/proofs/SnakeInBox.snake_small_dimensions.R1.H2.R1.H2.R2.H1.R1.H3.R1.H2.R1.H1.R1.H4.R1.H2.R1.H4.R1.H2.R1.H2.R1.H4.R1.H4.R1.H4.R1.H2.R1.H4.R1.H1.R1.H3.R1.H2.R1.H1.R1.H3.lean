import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s38559 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3391821) (lf 1071939182068547606) (lf 1138821)) (node (lf 3691372583) (lf 1080976071694614604) (lf 3691372583) (lf 3691372583)) (node (lf 981897982089117834) (lf 9372080998813587701818) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1777873) (lf 7748308125674411048968) (lf 1777873) (lf 1777873))) (node (node (lf 112710479093899) (lf 734172510832263184) (lf 8781559990880253329434) (lf 112710479093899)) (node (lf 8855234388183685070992) (lf 6862900443329807499280) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 7583965201) (lf 882794047180668942) (lf 7583965201) (lf 7583965201)) (node (lf 16577880275) (lf 1098955282677137420) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161240211) (lf 1134996726765027356) (lf 909834881834975270) (lf 14161240211)) (node (lf 32439015923739) (lf 7379508360984463310872) (lf 32439015923739) (lf 32439015923739)) (node (lf 135804250415303) (lf 1157540563290570778) (lf 135804250415303) (lf 135804250415303)) (node (lf 138554707230906) (lf 1071934784022020110) (lf 138554707230906) (lf 138554707230906))) (node (node (lf 102815008776339) (lf 927848737299611694) (lf 9076743947946906239044) (lf 102815008776339)) (node (lf 1548465) (lf 6641611579735509680158) (lf 1548465) (lf 1548465)) (node (lf 8191345281055680184474) (lf 141303753916466) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3408153) (lf 134148203511828) (lf 3408153) (lf 3408153)))) (node (node (node (lf 581641) (lf 3391835) (lf 7305793441184017317910) (lf 581641)) (node (lf 1417261) (lf 1080980469741125716) (lf 1417261) (lf 1417261)) (node (lf 13758980237) (lf 9372081032898448162936) (lf 13758980237) (lf 13758980237)) (node (lf 16711753897) (lf 1071931485487136776) (lf 16711753897) (lf 16711753897))) (node (node (lf 7527046286980976582788) (lf 963877532305375248) (lf 111055640805412) (lf 7527046286980976582788)) (node (lf 12617973941) (lf 9372026932528314974224) (lf 12617973941) (lf 12617973941)) (node (lf 185823505596499) (lf 10804936724) (lf 185823505596499) (lf 185823505596499)) (node (lf 1135043461982863540) (lf 1071933684510408716) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 3691241495) (lf 927848736225869854) (lf 1108016358136594470) (lf 3691241495)) (node (lf 8389107741) (lf 6198817663272125448220) (lf 8389107741) (lf 8389107741)) (node (lf 9076798002144061472918) (lf 141300532297764) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14093889002893308969054) (lf 891790796242960398) (lf 14093889002893308969054) (lf 14093889002893308969054))) (node (node (lf 85837127663781805736280076) (lf 918833290969448500) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 5167980613) (lf 9150566932148176764958) (lf 5167980613) (lf 5167980613)) (node (lf 14832804045) (lf 1157540566243360838) (lf 14832804045) (lf 14832804045)) (node (lf 3490079) (lf 134148203560980) (lf 3490079) (lf 3490079)))) (node (node (node (lf 84122371432581) (lf 3457393) (lf 84664945770522) (lf 84122371432581)) (node (lf 61026049777679) (lf 1117012565295038554) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929432590) (lf 1157559253780561928) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826572574799) (lf 891787497708077064) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 113811198697611) (lf 819744752580083736) (lf 1098986069003108388) (lf 113811198697611)) (node (lf 135802505322647) (lf 6198817661073102192664) (lf 135802505322647) (lf 135802505322647)) (node (lf 102762974726248130400518164) (lf 88520752676886) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140204310192311) (lf 78067741655054) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 963870386419851410) (lf 900812295390167080) (lf 1107994367903711274) (lf 963870386419851410)) (node (lf 8523341883) (lf 7822203199355556839452) (lf 8523341883) (lf 8523341883)) (node (lf 14564384921) (lf 107756703236129) (lf 14564384921) (lf 14564384921)) (node (lf 1056893) (lf 9002920913168100835342) (lf 1056893) (lf 1056893))) (node (node (lf 86441664369572614550798358) (lf 963870386754863158) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 963883583378350274) (lf 7822239238048180518958) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 6375989279) (lf 1108019659557224564) (lf 6375989279) (lf 6375989279)) (node (lf 3227955) (lf 1107994367903711252) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13624254603) (lf 3375485) (lf 891797393312661530) (lf 13624254603)) (node (lf 3288703017) (lf 6641512492847125954576) (lf 3288703017) (lf 3288703017)) (node (lf 8781650092566125297862) (lf 1157540562351046668) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1657395039200722992) (lf 9002920909869565952008) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 79724190736521) (lf 756694358065217564) (lf 1108019656671526948) (lf 79724190736521)) (node (lf 8120639529) (lf 7379454317788934766616) (lf 8120639529) (lf 8120639529)) (node (lf 48934106488855) (lf 1157555956185153558) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712114393) (lf 693632410490978318) (lf 16712114393) (lf 16712114393))) (node (node (lf 32437673631771) (lf 918828892922937388) (lf 1098989367538040882) (lf 32437673631771)) (node (lf 17114325151) (lf 9372026939125384740892) (lf 17114325151) (lf 17114325151)) (node (lf 12765570287955625000986) (lf 134151224066090) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3358983) (lf 1107967979624251412) (lf 3358983) (lf 3358983))) (node (node (lf 1318945) (lf 1116994973108994106) (lf 1318945) (lf 1318945)) (node (lf 14027399365) (lf 9372026952319524274228) (lf 14027399365) (lf 14027399365)) (node (lf 778273) (lf 9076437670186895654920) (lf 778273) (lf 778273)) (node (lf 3506497) (lf 82465922514966) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204363) (lf 3457359) (lf 882787994900447254) (lf 1204363)) (node (lf 22542605918217) (lf 954876381639639118) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249052440094493458500) (lf 9298113888429124780108) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1712289) (lf 693629111821877256) (lf 1712289) (lf 1712289))) (node (node (lf 95118293082253) (lf 774708755769425936) (lf 2818883620) (lf 95118293082253)) (node (lf 168229171806259) (lf 7822131135164449013776) (lf 168229171806259) (lf 168229171806259)) (node (lf 14027448465) (lf 945844441963970574) (lf 14027448465) (lf 14027448465)) (node (lf 68727597867061) (lf 9076473701182937939980) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 46732801155093) (lf 878296495940796446) (lf 1107993268392067110) (lf 46732801155093)) (node (lf 12819325083) (lf 9371765728147973521432) (lf 12819325083) (lf 12819325083)) (node (lf 122609976631447) (lf 2550431777) (lf 122609976631447) (lf 122609976631447)) (node (lf 1711438235534524476) (lf 78068681326606) (lf 1711438235534524476) (lf 1711438235534524476))) (node (node (lf 120409073868947) (lf 963877534318641198) (lf 9076707920249398837318) (lf 120409073868947)) (node (lf 1515681) (lf 6715425577628246376478) (lf 1515681) (lf 1515681)) (node (lf 8389369947) (lf 909834887673495620) (lf 8389369947) (lf 8389369947)) (node (lf 3277083) (lf 107756703236116) (lf 3277083) (lf 3277083)))) (node (node (node (lf 319511) (lf 3375457) (lf 7453376400973216923670) (lf 319511)) (node (lf 11068316686594672508940) (lf 1144030864524427348) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 14832738501) (lf 725157614459142152) (lf 14832738501) (lf 14832738501)) (node (lf 16644636840) (lf 74770146443272) (lf 16644636840) (lf 16644636840))) (node (node (lf 43432789811215) (lf 1134996725959720976) (lf 135247849406500) (lf 43432789811215)) (node (lf 16376103093) (lf 6346382606463792283672) (lf 16376103093) (lf 16376103093)) (node (lf 133605092909203) (lf 108862456250388) (lf 133605092909203) (lf 133605092909203)) (node (lf 2023543) (lf 1107962482066276364) (lf 2023543) (lf 2023543))) (node (node (lf 87421443301523) (lf 963877533244899358) (lf 130849266090026) (lf 87421443301523)) (node (lf 16980091067) (lf 6862900449926877265948) (lf 16980091067) (lf 16980091067)) (node (lf 5973401673) (lf 130852689133604) (lf 5973401673) (lf 5973401673)) (node (lf 115457138711701987074490430) (lf 1107963581577969678) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 121508719730843) (lf 963869287243235380) (lf 121508719730843) (lf 121508719730843)) (node (lf 117111478853765) (lf 7379508369780556333096) (lf 117111478853765) (lf 117111478853765)) (node (lf 14832738461) (lf 945866977925742625) (lf 14832738461) (lf 14832738461)) (node (lf 3457321) (lf 111055640870932) (lf 3457321) (lf 3457321)))) (node (node (node (lf 110511187370117) (lf 3211639) (lf 909811792090529818) (lf 110511187370117)) (node (lf 131404458745999) (lf 1135039058432458864) (lf 131404458745999) (lf 131404458745999)) (node (lf 131405666967751) (lf 141296639574028) (lf 131405666967751) (lf 131405666967751)) (node (lf 1648379043718479918) (lf 1098953083654127624) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 927837190414786698) (lf 918823944382414872) (lf 1071965570347876388) (lf 927837190414786698)) (node (lf 135252279746710) (lf 6862900447727854010392) (lf 135252279746710) (lf 135252279746710)) (node (lf 134705007206611) (lf 141297310842902) (lf 134705007206611) (lf 134705007206611)) (node (lf 1144050661371592886) (lf 5682272792713718054926) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 84628054252200188107210772) (lf 954870334661230632) (lf 1099009158747635754) (lf 84628054252200188107210772)) (node (lf 4228243487) (lf 8043591149838238384156) (lf 4228243487) (lf 4228243487)) (node (lf 16711885001) (lf 108862456250406) (lf 16711885001) (lf 16711885001)) (node (lf 2105597) (lf 9003083042754686468110) (lf 2105597) (lf 2105597))) (node (node (lf 105014032031895) (lf 1116992774085738550) (lf 105014032031895) (lf 105014032031895)) (node (lf 1646665) (lf 8855274920576303972398) (lf 1646665) (lf 1646665)) (node (lf 17114587355) (lf 630578717172793352) (lf 17114587355) (lf 17114587355)) (node (lf 3424565) (lf 1098993765584617492) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1155085) (lf 3473789) (lf 891797393312727066) (lf 1155085)) (node (lf 7583703081) (lf 7600743184681767469072) (lf 7583703081) (lf 7583703081)) (node (lf 8781650092566125265038) (lf 725162012908371982) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194321) (lf 9003083039456151584776) (lf 16175194321) (lf 16175194321))) (node (node (lf 114908697059465) (lf 810737553593761820) (lf 111055640805414) (lf 114908697059465)) (node (lf 12416639129) (lf 7600833261072361553944) (lf 12416639129) (lf 12416639129)) (node (lf 65426781003799) (lf 1107967980363235350) (lf 65426781003799) (lf 65426781003799)) (node (lf 9445854497302812229816) (lf 7305604285601620901902) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1270064574955225115) (lf 963864889196724268) (lf 1108000964973576242) (lf 1270064574955225115)) (node (lf 516129) (lf 7379454321087469649950) (lf 516129) (lf 516129)) (node (lf 14832853203) (lf 108856349179937) (lf 14832853203) (lf 14832853203)) (node (lf 3260685) (lf 891797393312530452) (lf 3260685) (lf 3260685))) (node (node (lf 270353) (lf 927851485340483656) (lf 270353) (lf 270353)) (node (lf 14027399305) (lf 7896134305132256542774) (lf 14027399305) (lf 14027399305)) (node (lf 729121) (lf 74770146295816) (lf 729121) (lf 729121)) (node (lf 3211591) (lf 891795194289356822) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597587) (lf 3277139) (lf 1107967979624415254) (lf 1597587)) (node (lf 11879653513) (lf 981897981551394894) (lf 11879653513) (lf 11879653513)) (node (lf 114912724082885) (lf 9372026969911710318676) (lf 114912724082885) (lf 114912724082885)) (node (lf 1597603) (lf 9002704737087451774984) (lf 1597603) (lf 1597603))) (node (node (lf 112710479093893) (lf 819744752043212816) (lf 111055640772644) (lf 112710479093893)) (node (lf 33538661834789) (lf 6420223621556246741008) (lf 33538661834789) (lf 33538661834789)) (node (lf 16174948553) (lf 1098956383061966862) (lf 16174948553) (lf 16174948553)) (node (lf 8389566517) (lf 945832893064970252) (lf 8389566517) (lf 8389566517))) (node (node (lf 1243039680132481045) (lf 819744752982736926) (lf 1098987168514752550) (lf 1243039680132481045)) (node (lf 4094124077) (lf 7822257240352062128152) (lf 4094124077) (lf 4094124077)) (node (lf 135804653068487) (lf 10804871204) (lf 135804653068487) (lf 135804653068487)) (node (lf 2072821) (lf 1071934784022036494) (lf 2072821) (lf 2072821))) (node (node (lf 8043618172539944263818) (lf 1080971124630487086) (lf 9076870049835984470086) (lf 8043618172539944263818)) (node (lf 2105505) (lf 7822230222052832739358) (lf 2105505) (lf 2105505)) (node (lf 6241820701) (lf 1071964474259128388) (lf 6241820701) (lf 6241820701)) (node (lf 3391773) (lf 130849265991700) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1122313) (lf 3490145) (lf 9002920917566147346454) (lf 1122313)) (node (lf 1433647) (lf 1080981569252753494) (lf 1433647) (lf 1433647)) (node (lf 8117504253868195217548) (lf 88519813152776) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16174915757) (lf 945830694041731080) (lf 16174915757) (lf 16174915757))) (node (node (lf 43433863667727) (lf 734173610880778264) (lf 115454224252964) (lf 43433863667727)) (node (lf 34638307680295) (lf 7379400274593406222360) (lf 34638307680295) (lf 34638307680295)) (node (lf 8929206032956583854226) (lf 141301337702420) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 69826975031351) (lf 7305793435686459179020) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 118208171548823) (lf 1134996726899245086) (lf 945863679390810154) (lf 118208171548823)) (node (lf 12684992669) (lf 7822131141761518780444) (lf 12684992669) (lf 12684992669)) (node (lf 8120901717) (lf 134149076582436) (lf 8120901717) (lf 8120901717)) (node (lf 17114718431) (lf 9002893891570336563214) (lf 17114718431) (lf 17114718431))) (node (node (lf 990895282853224602) (lf 1116991674574110772) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 918844288368394372) (lf 9372080988917983051816) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 6376087639) (lf 1098989370558283850) (lf 6376087639) (lf 6376087639)) (node (lf 3244331) (lf 891820483057057812) (lf 3244331) (lf 3244331)))) (node (node (node (lf 110512261243017) (lf 3408249) (lf 84665214222362) (lf 110512261243017)) (node (lf 1071961176731410574) (lf 1144050655733727352) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 131405532717255) (lf 693631310643806220) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203773255855) (lf 8781532959386884407304) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 26939175854093) (lf 963877532842246168) (lf 1071967769371164708) (lf 26939175854093)) (node (lf 3825655861) (lf 7822131139562495524888) (lf 3825655861) (lf 3825655861)) (node (lf 9003002018649834406084) (lf 891795194289332246) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13872528070710259515448) (lf 675618012786769934) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 119307280507017) (lf 1116985077504344104) (lf 1098986069003108402) (lf 119307280507017)) (node (lf 12819325103) (lf 9371765730346996776988) (lf 12819325103) (lf 12819325103)) (node (lf 1794139) (lf 115459526115366) (lf 1794139) (lf 1794139)) (node (lf 3252619) (lf 82466190835732) (lf 3252619) (lf 3252619))) (node (node (lf 105014031999119) (lf 900822190994817082) (lf 105014031999119) (lf 105014031999119)) (node (lf 114912455614661) (lf 8855392014166615818286) (lf 114912455614661) (lf 114912455614661)) (node (lf 14967038111) (lf 5682236760618164142088) (lf 14967038111) (lf 14967038111)) (node (lf 3391803) (lf 1108019656671526932) (lf 3391803) (lf 3391803)))) (node (node (node (lf 42334217805837) (lf 3383707) (lf 7453367395972985421850) (lf 42334217805837)) (node (lf 11879702673) (lf 9297843639466133225488) (lf 11879702673) (lf 11879702673)) (node (lf 5436465225) (lf 78067741761550) (lf 5436465225) (lf 5436465225)) (node (lf 1974481) (lf 8781289767206029213708) (lf 1974481) (lf 1974481))) (node (node (lf 114910844559501) (lf 918823944650850332) (lf 107756703334438) (lf 114910844559501)) (node (lf 16711622837) (lf 9150359763266782461976) (lf 16711622837) (lf 16711622837)) (node (lf 65426780905495) (lf 88521021112346) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980533467) (lf 9076491716680959082510) (lf 16980533467) (lf 16980533467))) (node (node (lf 87421711769739) (lf 1135001675037114412) (lf 7453376426261984362564) (lf 87421711769739)) (node (lf 401441) (lf 6420241643651337650206) (lf 401441) (lf 401441)) (node (lf 14832853147) (lf 115459526115378) (lf 14832853147) (lf 14832853147)) (node (lf 3440913) (lf 2550431764) (lf 3440913) (lf 3440913))) (node (node (lf 1319057) (lf 1080973872671359048) (lf 1319057) (lf 1319057)) (node (lf 50033081294923) (lf 8855401025763917086774) (lf 50033081294923) (lf 50033081294923)) (node (lf 1827033) (lf 1098953083653881864) (lf 1827033) (lf 1827033)) (node (lf 3539273) (lf 1098960780235407382) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 13221601413) (lf 3424597) (lf 945838390623223830) (lf 13221601413)) (node (lf 1342104577880981547) (lf 1144027565989544014) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 13758980293) (lf 9372026973210245202010) (lf 13758980293) (lf 13758980293)) (node (lf 565285) (lf 882780298319003656) (lf 565285) (lf 565285))) (node (node (lf 7526974222789667537028) (lf 927831143100301328) (lf 135247849373732) (lf 7526974222789667537028)) (node (lf 64324987412501) (lf 7822230214356251344912) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728595) (lf 10804822036) (lf 1728595) (lf 1728595)) (node (lf 139104933028021) (lf 882782497342275596) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 30238650343447) (lf 900827138461597726) (lf 1098989367538040870) (lf 30238650343447)) (node (lf 4094074909) (lf 8043681219631762702360) (lf 4094074909) (lf 4094074909)) (node (lf 9076798002144061571270) (lf 107762944606244) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072765) (lf 891790796242894862) (lf 2072765) (lf 2072765))) (node (node (lf 15944730714125) (lf 1144009973803499566) (lf 9076870052035007725642) (lf 15944730714125)) (node (lf 1663171) (lf 7379535385880762466334) (lf 1663171) (lf 1663171)) (node (lf 14832853205) (lf 1157559257807093828) (lf 14832853205) (lf 14832853205)) (node (lf 3359007) (lf 107756703268884) (lf 3359007) (lf 3359007)))) (node (node (node (lf 22541666230281) (lf 3309935) (lf 9076743922658138800150) (lf 22541666230281)) (node (lf 34637770743847) (lf 1135024764781297750) (lf 34637770743847) (lf 34637770743847)) (node (lf 52232104534031) (lf 1157533965012746248) (lf 52232104534031) (lf 52232104534031)) (node (lf 16107798700) (lf 882780298319052808) (lf 16107798700) (lf 16107798700))) (node (node (lf 96217938927759) (lf 878296495538143256) (lf 891820483057057828) (lf 96217938927759)) (node (lf 65424633159703) (lf 8043483061248158040088) (lf 65424633159703) (lf 65424633159703)) (node (lf 46734814781461) (lf 141303619682324) (lf 46734814781461) (lf 46734814781461)) (node (lf 140204444672215) (lf 8781541968785162420236) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 819742003801809042) (lf 783718705078321192) (lf 909835981346619434) (lf 819742003801809042)) (node (lf 1564735) (lf 9297870667660967264284) (lf 1564735) (lf 1564735)) (node (lf 8120901657) (lf 17247322150) (lf 8120901657) (lf 8120901657)) (node (lf 140204310388927) (lf 9002902898769591320590) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 17044242358287) (lf 900819991971561526) (lf 17044242358287) (lf 17044242358287)) (node (lf 47834058006599) (lf 9298113870836938735660) (lf 47834058006599) (lf 47834058006599)) (node (lf 6376054863) (lf 1108000967859552338) (lf 6376054863) (lf 6376054863)) (node (lf 3391789) (lf 909835981346619412) (lf 3391789) (lf 3391789)))) (node (node (node (lf 900812294652502148) (lf 3506553) (lf 909811792090546202) (lf 900812294652502148)) (node (lf 3288719405) (lf 5829855753602429288464) (lf 3288719405) (lf 3288719405)) (node (lf 131406606491847) (lf 88520081686540) (lf 131406606491847) (lf 131406606491847)) (node (lf 1144046262788145326) (lf 7748524298456525225992) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 82209907356971112272592904) (lf 1134996726496591896) (lf 1098993765584617508) (lf 82209907356971112272592904)) (node (lf 3825639465) (lf 9150296712871999160344) (lf 3825639465) (lf 3825639465)) (node (lf 1098999269653364932) (lf 909809593067249686) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16712130805) (lf 7748308128972945932302) (lf 16712130805) (lf 16712130805))) (node (node (lf 972878685320454294) (lf 810742501865848876) (lf 1071965570347876402) (lf 972878685320454294)) (node (lf 12819292319) (lf 9298077833243826683932) (lf 12819292319) (lf 12819292319)) (node (lf 52232909905995) (lf 3355787297) (lf 52232909905995) (lf 52232909905995)) (node (lf 3449251) (lf 909809593067159572) (lf 3449251) (lf 3449251))) (node (node (lf 8191075032088930599054) (lf 963872585778118714) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 14027399367) (lf 7896026217641687826484) (lf 14027399367) (lf 14027399367)) (node (lf 9371950412022486253726) (lf 639585917232857096) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3375425) (lf 693636809342795798) (lf 3375425) (lf 3375425)))) (node (node (node (lf 86321394720907) (lf 3506559) (lf 7453376403172240179226) (lf 86321394720907)) (node (lf 16174686381) (lf 6198817656675055681552) (lf 16174686381) (lf 16174686381)) (node (lf 7583965261) (lf 141296773971982) (lf 7583965261) (lf 7583965261)) (node (lf 16577896691) (lf 76968230027276) (lf 16577896691) (lf 16577896691))) (node (node (lf 7674638256168252850312) (lf 963859940924637212) (lf 130849266090022) (lf 7674638256168252850312)) (node (lf 9150418326558640242840) (lf 7600842268271616311320) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 103367511432038939215052822) (lf 891797393312587802) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16309248187) (lf 882783596853886990) (lf 16309248187) (lf 16309248187))) (node (node (lf 120407060603027) (lf 837765199141748782) (lf 9076689904751377694788) (lf 120407060603027)) (node (lf 1564849) (lf 7600833264370896437278) (lf 1564849) (lf 1564849)) (node (lf 14698569931) (lf 134148203626529) (lf 14698569931) (lf 14698569931)) (node (lf 3277077) (lf 108856349065236) (lf 3277077) (lf 3277077))) (node (node (lf 1315079681447624741) (lf 927853684363739212) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 120410416455883) (lf 9372062982216054931510) (lf 120410416455883) (lf 120410416455883)) (node (lf 1810649) (lf 675614714251886600) (lf 1810649) (lf 1810649)) (node (lf 3260747) (lf 882787994900414486) (lf 3260747) (lf 3260747)))))) (node (node (node (node (node (lf 1204357) (lf 3457357) (lf 1098960780235423766) (lf 1204357)) (node (lf 1384489) (lf 1117004868713644108) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 9372026963314640552008) (lf 1679437) (lf 1679437)) (node (lf 2105561) (lf 8781325793804024987656) (lf 2105561) (lf 2105561))) (node (node (lf 112711552835723) (lf 734173610343907344) (lf 9002956948562189631514) (lf 112711552835723)) (node (lf 32439284441139) (lf 7379409277394614468624) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027448525) (lf 891790796242821134) (lf 14027448525) (lf 14027448525)) (node (lf 1990867) (lf 1107962482066096140) (lf 1990867) (lf 1990867))) (node (node (lf 115459056910483) (lf 1144003926019784732) (lf 945863679390810150) (lf 115459056910483)) (node (lf 11584834534455804051482) (lf 7896017195049270280216) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 119311441649815) (lf 1098966830100152346) (lf 119311441649815) (lf 119311441649815)) (node (lf 139654218858682) (lf 1098956382188896270) (lf 139654218858682) (lf 139654218858682))) (node (node (lf 102815008776331) (lf 954858789453594670) (lf 9003083072441500418116) (lf 102815008776331)) (node (lf 1548449) (lf 7379481342685233922078) (lf 1548449) (lf 1548449)) (node (lf 1810525) (lf 891820483057057825) (lf 1810525) (lf 1810525)) (node (lf 3424537) (lf 135247849357332) (lf 3424537) (lf 3424537)))) (node (node (node (lf 188431) (lf 3440987) (lf 7748515298953851863062) (lf 188431)) (node (lf 26941055131685) (lf 1080980471888609364) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027432133) (lf 725156514947497992) (lf 14027432133) (lf 14027432133)) (node (lf 16644964552) (lf 1098953083654012936) (lf 16644964552) (lf 16644964552))) (node (node (lf 1171471) (lf 981874338628845584) (lf 115454224187428) (lf 1171471)) (node (lf 134153036562613) (lf 9372080975723843518480) (lf 134153036562613) (lf 134153036562613)) (node (lf 120410953392339) (lf 107756703195156) (lf 120410953392339) (lf 120410953392339)) (node (lf 1117027414004367540) (lf 1098955282677284876) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 5838725143) (lf 954852741804097566) (lf 1108019656671526950) (lf 5838725143)) (node (lf 12685107381) (lf 6346391615862070296604) (lf 12685107381) (lf 12685107381)) (node (lf 9076798001593970114710) (lf 111061479538724) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14093889002893308969022) (lf 909805195020877838) (lf 14093889002893308969022) (lf 14093889002893308969022))) (node (node (lf 85837127663781805736230924) (lf 927840490224205876) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 5704851525) (lf 9372026940224896368670) (lf 5704851525) (lf 5704851525)) (node (lf 16980353237) (lf 1071965570347876385) (lf 16980353237) (lf 16980353237)) (node (lf 3522847) (lf 135247849406484) (lf 3522847) (lf 3522847)))) (node (node (node (lf 92918464454789) (lf 3482023) (lf 84665751076890) (lf 92918464454789)) (node (lf 91277957943850287122169870) (lf 1135026963804553306) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912858300615) (lf 639588115115261964) (lf 114912858300615) (lf 114912858300615)) (node (lf 69826572574767) (lf 909801896485994504) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 113811198828687) (lf 837759151089598488) (lf 1107993268392067108) (lf 113811198828687)) (node (lf 104465954168982) (lf 6346391613663047041048) (lf 104465954168982) (lf 104465954168982)) (node (lf 119311307530437) (lf 82472029437974) (lf 119311307530437) (lf 119311307530437)) (node (lf 1144050661371822294) (lf 78068681179150) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 1253401) (lf 918826693899681832) (lf 1107996566926999594) (lf 1253401)) (node (lf 4228309039) (lf 6862999529118679597084) (lf 4228309039) (lf 4228309039)) (node (lf 14564368585) (lf 107762944606246) (lf 14564368585) (lf 14564368585)) (node (lf 1056889) (lf 9076707889463073259534) (lf 1056889) (lf 1056889))) (node (node (lf 86441664369572614550798350) (lf 963877534855512118) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 113263121064130) (lf 9150404811357684154414) (lf 113263121064130) (lf 113263121064130)) (node (lf 8523603999) (lf 1157560360539963508) (lf 8523603999) (lf 8523603999)) (node (lf 3277107) (lf 1098989367538040852) (lf 3277107) (lf 3277107)))) (node (node (node (lf 10403045515) (lf 3391869) (lf 945840589646413850) (lf 10403045515)) (node (lf 3288702993) (lf 6862873421732043227152) (lf 3288702993) (lf 3288702993)) (node (lf 8191291231262545068174) (lf 1071933684510367756) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577380161132323012656) (lf 8781596009781667708936) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 97316511015053) (lf 774708756574732316) (lf 3355787302) (lf 97316511015053)) (node (lf 8120639513) (lf 6641602569237720039448) (lf 8120639513) (lf 8120639513)) (node (lf 65426915254295) (lf 1098966829831716886) (lf 65426915254295) (lf 65426915254295)) (node (lf 16712114361) (lf 693632410759413774) (lf 16712114361) (lf 16712114361))) (node (node (lf 50029859676187) (lf 927836092177694764) (lf 1107996566926999602) (lf 50029859676187)) (node (lf 9371806279240076607646) (lf 9372080982320913285148) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 12765570287955624935450) (lf 141303619682346) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3383707) (lf 84664811470868) (lf 3383707) (lf 3383707))) (node (node (lf 270367) (lf 1135009371618508858) (lf 270367) (lf 270367)) (node (lf 114912455598217) (lf 9372080995515052818484) (lf 114912455598217) (lf 114912455598217)) (node (lf 761937) (lf 675614712372822024) (lf 761937) (lf 761937)) (node (lf 3522881) (lf 82466190950422) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335435) (lf 3162451) (lf 891795194289405974) (lf 1335435)) (node (lf 89462576903014139050622984) (lf 963883580894396494) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 100344237589254090412032012) (lf 9372081008709192351820) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9445732885817342951584) (lf 693629111956094984) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 112710479126669) (lf 783715955024183312) (lf 3355754532) (lf 112710479126669)) (node (lf 1482805) (lf 7895918111459421437968) (lf 1482805) (lf 1482805)) (node (lf 14027432137) (lf 1071934784021995534) (lf 14027432137) (lf 14027432137)) (node (lf 8121131093) (lf 76968364376076) (lf 8121131093) (lf 8121131093))) (node (node (lf 46732801187861) (lf 783715955963707422) (lf 909835981346619430) (lf 46732801187861)) (node (lf 104466222637210) (lf 7379535382582227583000) (lf 104466222637210) (lf 104466222637210)) (node (lf 135804116164807) (lf 10804838436) (lf 135804116164807) (lf 135804116164807)) (node (lf 14020102025498824769596) (lf 882783596853903374) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 6862900449933387776138) (lf 981880387217866798) (lf 9002956972751445442630) (lf 6862900449933387776138)) (node (lf 2105529) (lf 6862999530218191224862) (lf 2105529) (lf 2105529)) (node (lf 6241869853) (lf 945863679390810145) (lf 6241869853) (lf 6241869853)) (node (lf 3293467) (lf 108856349081620) (lf 3293467) (lf 3293467)))) (node (node (node (lf 581655) (lf 3408225) (lf 7748524306153106620438) (lf 581655)) (node (lf 11879686285) (lf 1144030866671910996) (lf 11879686285) (lf 11879686285)) (node (lf 121509793800333) (lf 141296371138568) (lf 121509793800333) (lf 121509793800333)) (node (lf 136355549610152) (lf 882780298319020040) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 43433863553039) (lf 1144003925214478352) (lf 107756703334436) (lf 43433863553039)) (node (lf 134153036562613) (lf 6420169582758764707864) (lf 134153036562613) (lf 134153036562613)) (node (lf 8929206034056162730178) (lf 111055640731668) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 69827109511255) (lf 1071933684510507020) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 100615582834835) (lf 981874339568369694) (lf 134148203626538) (lf 100615582834835)) (node (lf 12685058221) (lf 7379409283991684235292) (lf 12685058221) (lf 12685058221)) (node (lf 8120901719) (lf 141303216980004) (lf 8120901719) (lf 8120901719)) (node (lf 17114783983) (lf 7305793436785970806798) (lf 17114783983) (lf 17114783983))) (node (node (lf 121508719730829) (lf 963877534721294388) (lf 121508719730829) (lf 121508719730829)) (node (lf 117111747289221) (lf 9371765736944066543656) (lf 117111747289221) (lf 117111747289221)) (node (lf 16980353181) (lf 1071967769371164705) (lf 16980353181) (lf 16980353181)) (node (lf 3506473) (lf 115454224252948) (lf 3506473) (lf 3506473)))) (node (node (node (lf 92919001391241) (lf 3252619) (lf 945840589646364698) (lf 92919001391241)) (node (lf 104465417232526) (lf 1144046257687216240) (lf 104465417232526) (lf 104465417232526)) (node (lf 114912858267791) (lf 675616912134291468) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203907735759) (lf 1107960283043086344) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 927837191354310794) (lf 927831143637172248) (lf 1098987168514752548) (lf 927837191354310794)) (node (lf 1107989974287310998) (lf 7379409281792660979736) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 134704470319301) (lf 88520752775190) (lf 134704470319301) (lf 134704470319301)) (node (lf 1144050111280234678) (lf 675618011847245838) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 84628054252200188107210760) (lf 963862690173468712) (lf 1108016358136594474) (lf 84628054252200188107210760)) (node (lf 8523341871) (lf 9371756723147742019612) (lf 8523341871) (lf 8523341871)) (node (lf 14564270233) (lf 141300532297766) (lf 14564270233) (lf 14564270233)) (node (lf 2105593) (lf 9076870019049658892302) (lf 2105593) (lf 2105593))) (node (node (lf 122606218076311) (lf 1135007172595253302) (lf 122606218076311) (lf 122606218076311)) (node (lf 40136939708425) (lf 9371783754641110941742) (lf 40136939708425) (lf 40136939708425)) (node (lf 14967070879) (lf 630578717978099720) (lf 14967070879) (lf 14967070879)) (node (lf 3359031) (lf 1108000964973576212) (lf 3359031) (lf 3359031)))) (node (node (node (lf 24740957921293) (lf 3506557) (lf 1098962979258777626) (lf 24740957921293)) (node (lf 7583703057) (lf 7822104113566684741648) (lf 7583703057) (lf 7583703057)) (node (lf 8781650092016033906830) (lf 1157507577135939598) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194289) (lf 639588115316588556) (lf 16175194289) (lf 16175194289))) (node (node (lf 114910844559503) (lf 819744752848519196) (lf 115454224187430) (lf 114910844559503)) (node (lf 16711622839) (lf 7822194189957278826520) (lf 16711622839) (lf 16711622839)) (node (lf 65427317907527) (lf 1157560354231730198) (lf 65427317907527) (lf 65427317907527)) (node (lf 17114833139) (lf 7453178238191565750286) (lf 17114833139) (lf 17114833139))) (node (node (lf 1270064576834273307) (lf 981879287706239020) (lf 1099009158747635762) (lf 1270064576834273307)) (node (lf 499745) (lf 7600815249972386922526) (lf 499745) (lf 499745)) (node (lf 121510733439131) (lf 108862456250418) (lf 121510733439131) (lf 121510733439131)) (node (lf 3293453) (lf 1071941381091704852) (lf 3293453) (lf 3293453))) (node (node (lf 1319071) (lf 954873083104755784) (lf 1319071) (lf 1319071)) (node (lf 14564270217) (lf 7896161326730020814902) (lf 14564270217) (lf 14564270217)) (node (lf 663585) (lf 882780298318872584) (lf 663585) (lf 663585)) (node (lf 3424585) (lf 909809593067274262) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 873787397950750852) (lf 3293523) (lf 882787994900512790) (lf 873787397950750852)) (node (lf 12416524425) (lf 1080977171206242382) (lf 12416524425) (lf 12416524425)) (node (lf 14027432139) (lf 9372081013107238862932) (lf 14027432139) (lf 14027432139)) (node (lf 16241934498) (lf 74769341120520) (lf 16241934498) (lf 16241934498))) (node (node (lf 112711552835717) (lf 837759150552727568) (lf 115454224154660) (lf 112711552835717)) (node (lf 33538661834773) (lf 6420241635954756255760) (lf 33538661834773) (lf 33538661834773)) (node (lf 14027399313) (lf 141297310679060) (lf 14027399313) (lf 14027399313)) (node (lf 68727329169461) (lf 1098955282677268492) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1243039680132513813) (lf 837759151492251678) (lf 1107994367903711270) (lf 1243039680132513813)) (node (lf 4094124061) (lf 7896044216647034552344) (lf 4094124061) (lf 4094124061)) (node (lf 122609976533143) (lf 3355738145) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980549853) (lf 1098956382188912654) (lf 16980549853) (lf 16980549853))) (node (node (lf 8043618171440365453450) (lf 1116988376039227438) (lf 9076897071433748742214) (lf 8043618171440365453450)) (node (lf 9445588753034933305504) (lf 7896017198347805163550) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8389369933) (lf 1157555959272161348) (lf 8389369933) (lf 8389369933)) (node (lf 3440925) (lf 134148203528212) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1677860873) (lf 3514795) (lf 9076707893861119770646) (lf 1677860873)) (node (lf 26941189349415) (lf 1080981571400237142) (lf 26941189349415) (lf 26941189349415)) (node (lf 1695823) (lf 141296371286024) (lf 1695823) (lf 1695823)) (node (lf 16980222125) (lf 1098953083654029320) (lf 16980222125) (lf 16980222125))) (node (node (lf 87420906365067) (lf 878288798956634136) (lf 130849266090020) (lf 87420906365067)) (node (lf 30239992635415) (lf 7526974227183351070744) (lf 30239992635415) (lf 30239992635415)) (node (lf 8929206034056095482002) (lf 134148203487252) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1684415537923154006) (lf 9002893890470824935436) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 118209782161559) (lf 1135014319085289502) (lf 1071964470836232234) (lf 118209782161559)) (node (lf 16980091053) (lf 7895918118056491204636) (lf 16980091053) (lf 16980091053)) (node (lf 5973385241) (lf 135247849357345) (lf 5973385241) (lf 5973385241)) (node (lf 17114718399) (lf 7453376396575170412558) (lf 17114718399) (lf 17114718399))) (node (node (lf 8117414157133615939724) (lf 1135006073083625524) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 954873085387358340) (lf 6862999537914772619308) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 6376087631) (lf 1098993765584617505) (lf 6376087631) (lf 6376087631)) (node (lf 3260715) (lf 945863679390810132) (lf 3260715) (lf 3260715)))) (node (node (node (lf 756688309946753156) (lf 3424633) (lf 84665751093274) (lf 756688309946753156)) (node (lf 1071961176731410574) (lf 1144052854756982908) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 113813078204559) (lf 88520081571852) (lf 113813078204559) (lf 113813078204559)) (node (lf 139654084813006) (lf 9002893888271801679880) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 26939175854089) (lf 981874339165716504) (lf 1098989367538040868) (lf 26939175854089)) (node (lf 3825655849) (lf 7895918115857467949080) (lf 3825655849) (lf 3825655849)) (node (lf 990910679573217476) (lf 891801246972297238) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 113643749955258445950812216) (lf 7231799294908138962958) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 119309428007063) (lf 1134999476013858856) (lf 1107993268392067122) (lf 119309428007063)) (node (lf 12819325087) (lf 9150422815860589019164) (lf 12819325087) (lf 12819325087)) (node (lf 51133398278219) (lf 130849265991713) (lf 51133398278219) (lf 51133398278219)) (node (lf 3285391) (lf 82466727706644) (lf 3285391) (lf 3285391))) (node (node (lf 122606218043535) (lf 918836589504331834) (lf 122606218043535) (lf 122606218043535)) (node (lf 119310502125765) (lf 9371900848231422787630) (lf 119310502125765) (lf 119310502125765)) (node (lf 17114587343) (lf 639585916293333000) (lf 17114587343) (lf 17114587343)) (node (lf 3506491) (lf 693636808403271702) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1206988891270283277) (lf 3408255) (lf 7748515301152875118618) (lf 1206988891270283277)) (node (lf 16174686383) (lf 5829873768000938803216) (lf 16174686383) (lf 16174686383)) (node (lf 7583965263) (lf 88520215789582) (lf 7583965263) (lf 7583965263)) (node (lf 1974449) (lf 9002650696090946486284) (lf 1974449) (lf 1974449))) (node (node (lf 114910844559497) (lf 927831143905607708) (lf 108856349179942) (lf 114910844559497)) (node (lf 12416524441) (lf 6862972505321892069400) (lf 12416524441) (lf 12416524441)) (node (lf 103366625961301253300994070) (lf 88521021210650) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16980336827) (lf 78067876003854) (lf 16980336827) (lf 16980336827))) (node (node (lf 102815008792731) (lf 1144008874291871788) (lf 7748524331441874059332) (lf 102815008792731)) (node (lf 96718788214909369626001440) (lf 6862963501421172195358) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070931) (lf 141301337702450) (lf 14967070931) (lf 14967070931)) (node (lf 3457297) (lf 2818867220) (lf 3457297) (lf 3457297))) (node (node (lf 29140078370853) (lf 1117002669690388552) (lf 29140078370853) (lf 29140078370853)) (node (lf 181424653697099) (lf 9371909859828724056118) (lf 181424653697099) (lf 181424653697099)) (node (lf 1827025) (lf 1107960283042840584) (lf 1827025) (lf 1827025)) (node (lf 3162443) (lf 1107967979624366102) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 122889) (lf 3359063) (lf 1071939182068645910) (lf 122889)) (node (lf 163830319906859) (lf 963886879429279828) (lf 163830319906859) (lf 163830319906859)) (node (lf 112713566560397) (lf 9372081016405773746266) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712081609) (lf 891787497707962376) (lf 16712081609) (lf 16712081609))) (node (node (lf 7527046280383705464964) (lf 954852740864573456) (lf 3355787300) (lf 7527046280383705464964)) (node (lf 31339638464533) (lf 7822320286348798918672) (lf 31339638464533) (lf 31339638464533)) (node (lf 50033618231379) (lf 17247272980) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905641074869) (lf 891789696731234316) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 47830836387863) (lf 918823944785068062) (lf 1098993765584617510) (lf 47830836387863)) (node (lf 8389107765) (lf 9298122867041077215256) (lf 8389107765) (lf 8389107765)) (node (lf 8191327264458147414166) (lf 141300398063652) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980353213) (lf 1071934784022069262) (lf 16980353213) (lf 16980353213))) (node (node (lf 85835946946058649289785356) (lf 819754099167117364) (lf 9076897073632771997770) (lf 85835946946058649289785356)) (node (lf 1728707) (lf 7527109338470707314718) (lf 1728707) (lf 1728707)) (node (lf 14832853197) (lf 1157560357318737988) (lf 14832853197) (lf 14832853197)) (node (lf 3408159) (lf 108856349114388) (lf 3408159) (lf 3408159)))) (node (node (node (lf 40133852274697) (lf 3375473) (lf 9003083047152732979222) (lf 40133852274697)) (node (lf 25841409253391) (lf 1144031964036055126) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028197556239) (lf 945844441561317384) (lf 61028197556239) (lf 61028197556239)) (node (lf 16913105068) (lf 945830694041763848) (lf 16913105068) (lf 16913105068))) (node (node (lf 113810124972175) (lf 783715955561054232) (lf 909834881834975268) (lf 113810124972175)) (node (lf 93694038668630720082395158) (lf 8855139800492854706200) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327135158293) (lf 725164212468531222) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204444672183) (lf 9076689873965052117004) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 963857191877664914) (lf 810740302842593320) (lf 945864778902454314) (lf 963857191877664914)) (node (lf 4228341815) (lf 9371657643955939688476) (lf 4228341815) (lf 4228341815)) (node (lf 14564384981) (lf 3355754529) (lf 14564384981) (lf 14564384981)) (node (lf 9445881518900173848766) (lf 9076689875064563744782) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 52228882915351) (lf 918834390481076278) (lf 52228882915351) (lf 52228882915351)) (node (lf 5839069255) (lf 9372026947921477763116) (lf 5839069255) (lf 5839069255)) (node (lf 8523604055) (lf 1157560358258262098) (lf 8523604055) (lf 8523604055)) (node (lf 3359023) (lf 945864778902454292) (lf 3359023) (lf 3359023)))) (node (node (node (lf 900812294652559497) (lf 3539321) (lf 1098962979258679322) (lf 900812294652559497)) (node (lf 3288719401) (lf 6198790635077291409424) (lf 3288719401) (lf 3288719401)) (node (lf 122609439662223) (lf 882782497342234636) (lf 122609439662223) (lf 122609439662223)) (node (lf 139654017433774) (lf 8781541966586139164680) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 82209907429036952849072140) (lf 1144003925751349272) (lf 1108000964973576228) (lf 82209907429036952849072140)) (node (lf 3825639449) (lf 9297870665461944008728) (lf 3825639449) (lf 3825639449)) (node (lf 1098999269854716100) (lf 909815645481811990) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 136905775554777) (lf 8781325797102559870990) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 7969822190145161576584) (lf 819749701120606252) (lf 1098987168514752562) (lf 7969822190145161576584)) (node (lf 17114325175) (lf 8043735265026314502172) (lf 17114325175) (lf 17114325175)) (node (lf 52232909840411) (lf 10804936746) (lf 52232909840411) (lf 52232909840411)) (node (lf 3482023) (lf 945838390622994452) (lf 3482023) (lf 3482023))) (node (node (lf 8191210140627843104918) (lf 963877535123947578) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 114912455614601) (lf 8043618184630142189620) (lf 114912455614601) (lf 114912455614601)) (node (lf 778333) (lf 7305550239107557474312) (lf 778333) (lf 778333)) (node (lf 3408193) (lf 7231817313704694988822) (lf 3408193) (lf 3408193)))) (node (node (node (lf 95117487743115) (lf 3539327) (lf 7748524308352129875994) (lf 95117487743115)) (node (lf 11879653521) (lf 6346391609265000529936) (lf 11879653521) (lf 11879653521)) (node (lf 5436448785) (lf 88520215904270) (lf 5436448785) (lf 5436448785)) (node (lf 2007283) (lf 76968364245004) (lf 2007283) (lf 2007283))) (node (node (lf 7674638256168252833928) (lf 981874339434151964) (lf 134148203626534) (lf 7674638256168252833928)) (node (lf 1531963) (lf 7822203197156533583896) (lf 1531963) (lf 1531963)) (node (lf 119311441748167) (lf 891801247240732698) (lf 119311441748167) (lf 119311441748167)) (node (lf 139654890143962) (lf 891790796242845710) (lf 139654890143962) (lf 139654890143962))) (node (node (lf 102814874558603) (lf 900815593925050414) (lf 7748542345840383574084) (lf 102814874558603)) (node (lf 1564833) (lf 7822194193255813709854) (lf 1564833) (lf 1564833)) (node (lf 120410684874907) (lf 134151224066098) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293461) (lf 111055640756244) (lf 3293461) (lf 3293461))) (node (node (lf 30239724216359) (lf 954875282128011340) (lf 30239724216359) (lf 30239724216359)) (node (lf 8043708269824413548682) (lf 9372080996614564446262) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1810641) (lf 7231799291609604079624) (lf 1810641) (lf 1810641)) (node (lf 3293515) (lf 891795194289373206) (lf 3293515) (lf 3293515)))))) (node (node (node (node (node (lf 1335429) (lf 3359055) (lf 1107967979624382486) (lf 1335429)) (node (lf 26940786663461) (lf 1135019267223158860) (lf 26940786663461) (lf 26940786663461)) (node (lf 42336231399437) (lf 9372081006510169096264) (lf 42336231399437) (lf 42336231399437)) (node (lf 1777825) (lf 9002686722688942260232) (lf 1777825) (lf 1777825))) (node (node (lf 95117487743109) (lf 878288798419763216) (lf 9076743924857162055706) (lf 95117487743109)) (node (lf 168228903354419) (lf 7526983229984559317008) (lf 168228903354419) (lf 168228903354419)) (node (lf 14027448521) (lf 1157533965415399438) (lf 14027448521) (lf 14027448521)) (node (lf 2007157) (lf 675616912469835788) (lf 2007157) (lf 2007157))) (node (node (lf 29139004497941) (lf 756694358199435294) (lf 1071964470836232230) (lf 29139004497941)) (node (lf 11584834534455803985946) (lf 8043591147639215128600) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 135804250415255) (lf 1157559254988521498) (lf 135804250415255) (lf 135804250415255)) (node (lf 2072701) (lf 1107963581577854990) (lf 2072701) (lf 2072701))) (node (node (lf 120407194820747) (lf 954870335063883822) (lf 9076870048736472842308) (lf 120407194820747)) (node (lf 2105533) (lf 7527055295275178770462) (lf 2105533) (lf 2105533)) (node (lf 6241869909) (lf 891820489163980868) (lf 6241869909) (lf 6241869909)) (node (lf 3490073) (lf 2818883604) (lf 3490073) (lf 3490073)))) (node (node (node (lf 319503) (lf 3490139) (lf 9002893895968383074326) (lf 319503)) (node (lf 33538124898341) (lf 1117009266760155220) (lf 33538124898341) (lf 33538124898341)) (node (lf 114912724033677) (lf 630578723279699976) (lf 114912724033677) (lf 114912724033677)) (node (lf 16644964520) (lf 1107960283042971656) (lf 16644964520) (lf 16644964520))) (node (node (lf 2080514063) (lf 1080953530431176720) (lf 130849266024484) (lf 2080514063)) (node (lf 134153036562613) (lf 5829873772398985314328) (lf 134153036562613) (lf 134153036562613)) (node (lf 118211795902611) (lf 107762944606228) (lf 118211795902611) (lf 118211795902611)) (node (lf 1135041812513849524) (lf 1107962482066243596) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 47832447049751) (lf 954870333990141982) (lf 107756703334442) (lf 47832447049751)) (node (lf 12685107373) (lf 6420178592157042720796) (lf 12685107373) (lf 12685107373)) (node (lf 1777753) (lf 115454224138273) (lf 1777753) (lf 1777753)) (node (lf 14093889002893308837950) (lf 1071934784022134798) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 103914386186381) (lf 954862087988478004) (lf 103914386186381) (lf 103914386186381)) (node (lf 1459212463857270853) (lf 9372080983420424912926) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14832803997) (lf 1098987171535028294) (lf 14832803997) (lf 14832803997)) (node (lf 3178789) (lf 107756703334420) (lf 3178789) (lf 3178789)))) (node (node (node (lf 110510650499205) (lf 3506545) (lf 882790193923653658) (lf 110510650499205)) (node (lf 91277957943850287122137102) (lf 1144034163059310682) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131405666967755) (lf 88520081440780) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129856700463) (lf 945830694041829384) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 783713206245908618) (lf 878304192119652376) (lf 909835981346619428) (lf 783713206245908618)) (node (lf 135252682408119) (lf 6420178589958019465240) (lf 135252682408119) (lf 135252682408119)) (node (lf 134704738771155) (lf 141297310810134) (lf 134704738771155) (lf 134704738771155)) (node (lf 1144050661371822262) (lf 1071934784021889038) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 13745439023113) (lf 927833893154439208) (lf 1098993765584617514) (lf 13745439023113)) (node (lf 4228309023) (lf 7379508363183486566428) (lf 4228309023) (lf 4228309023)) (node (lf 16711885013) (lf 141300398063654) (lf 16711885013) (lf 16711885013)) (node (lf 1056881) (lf 8781596013080202592270) (lf 1056881) (lf 1056881))) (node (node (lf 86441664369572614550765582) (lf 981884785264377910) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 117661167575234) (lf 9297978763947629002798) (lf 117661167575234) (lf 117661167575234)) (node (lf 14967070935) (lf 630578715964833800) (lf 14967070935) (lf 14967070935)) (node (lf 3309875) (lf 1107996566926999572) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13624270987) (lf 3416479) (lf 1107970178647670810) (lf 13624270987)) (node (lf 7583703085) (lf 7379382255796850196496) (lf 7583703085) (lf 7583703085)) (node (lf 8781587041621250719886) (lf 1098966829160628236) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1657395039200477232) (lf 9002956938666584981512) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 114908697059469) (lf 783715955829489692) (lf 107756703268902) (lf 114908697059469)) (node (lf 12416639157) (lf 7379472332187444281368) (lf 12416639157) (lf 12416639157)) (node (lf 65426781003847) (lf 1157559254720086038) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905641107641) (lf 693632411296284686) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 50031738724379) (lf 954857689941966892) (lf 1071972167417741362) (lf 50031738724379)) (node (lf 516157) (lf 6420223629252828135454) (lf 516157) (lf 516157)) (node (lf 12765561280206010400794) (lf 107762944606258) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3178765) (lf 84665214124052) (lf 3178765) (lf 3178765))) (node (node (lf 270365) (lf 1144016570873266234) (lf 270365) (lf 270365)) (node (lf 14564270277) (lf 8043618185729653817398) (lf 14564270277) (lf 14564270277)) (node (lf 761889) (lf 74769206771720) (lf 761889) (lf 761889)) (node (lf 3547567) (lf 82466727821334) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597579) (lf 3195219) (lf 945838390623158294) (lf 1597579)) (node (lf 10920724719606218145800) (lf 963883583041880142) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 12249052440094493458444) (lf 9372026966613175435342) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1990851) (lf 7305604282303086018568) (lf 1990851) (lf 1990851))) (node (node (lf 112711552868493) (lf 878297594512916496) (lf 107756703236132) (lf 112711552868493)) (node (lf 31339638579237) (lf 8043492064049366286352) (lf 31339638579237) (lf 31339638579237)) (node (lf 16174948557) (lf 1071934785297694734) (lf 16174948557) (lf 16174948557)) (node (lf 8121131061) (lf 76969169682444) (lf 8121131061) (lf 8121131061))) (node (node (lf 1243022086335823893) (lf 878297595452440606) (lf 945864778902454310) (lf 1243022086335823893)) (node (lf 1548349) (lf 7527109335172172431384) (lf 1548349) (lf 1548349)) (node (lf 118211661586583) (lf 17247289380) (lf 118211661586583) (lf 118211661586583)) (node (lf 1711438235534327868) (lf 891790796242862094) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 8043492070650799079562) (lf 981891932828155950) (lf 9076743949046417866822) (lf 8043492070650799079562)) (node (lf 1450145) (lf 7379508364282998194206) (lf 1450145) (lf 1450145)) (node (lf 6241820749) (lf 945863684692525124) (lf 6241820749) (lf 6241820749)) (node (lf 3326235) (lf 111055640772628) (lf 3326235) (lf 3326235)))) (node (node (node (lf 581671) (lf 3440993) (lf 9002902903167637831702) (lf 581671)) (node (lf 12684992653) (lf 981902377450422358) (lf 12684992653) (lf 12684992653)) (node (lf 13758931085) (lf 725162012505718792) (lf 13758931085) (lf 13758931085)) (node (lf 16980517069) (lf 891787497707978760) (lf 16980517069) (lf 16980517069))) (node (node (lf 3154370575) (lf 734172511369134104) (lf 108856349179940) (lf 3154370575)) (node (lf 1499191) (lf 6641530511643681980440) (lf 1499191) (lf 1499191)) (node (lf 8043744303020015894674) (lf 115454224113684) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 69827109511223) (lf 1098955282677383180) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 118207768879251) (lf 1080953531370700830) (lf 135247849472042) (lf 118207768879251)) (node (lf 12685058205) (lf 7526983236581629083676) (lf 12685058205) (lf 12685058205)) (node (lf 5973401625) (lf 134148203511841) (lf 5973401625) (lf 5973401625)) (node (lf 17114783967) (lf 7748515294555805351950) (lf 17114783967) (lf 17114783967))) (node (node (lf 846764701413228684) (lf 981883685752750132) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 954875284611965122) (lf 9372026945722454507560) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 9298154428528259072156) (lf 1157555959674814538) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3522857) (lf 130849266090004) (lf 3522857) (lf 3522857)))) (node (node (node (lf 110511187435657) (lf 3342711) (lf 1098962979258662938) (lf 110511187435657)) (node (lf 130854635831471) (lf 1144046259834699888) (lf 130854635831471) (lf 130854635831471)) (node (lf 131405666967695) (lf 725162012774154252) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203907735727) (lf 7305793433487435923464) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1187857) (lf 954852741401444376) (lf 1107994367903711268) (lf 1187857)) (node (lf 135252682399894) (lf 7526983234382605828120) (lf 135252682399894) (lf 135252682399894)) (node (lf 134704738771141) (lf 882787994900373526) (lf 134704738771141) (lf 134704738771141)) (node (lf 2039929) (lf 675618011981463566) (lf 2039929) (lf 2039929))) (node (node (lf 84628054252200188107194376) (lf 981877088682983464) (lf 891820483057057842) (lf 84628054252200188107194376)) (node (lf 8523341855) (lf 6863008536317934354460) (lf 8523341855) (lf 8523341855)) (node (lf 16711884953) (lf 111055640772641) (lf 16711884953) (lf 16711884953)) (node (lf 2105585) (lf 82465788182548) (lf 2105585) (lf 2105585))) (node (node (lf 105014032031887) (lf 1144014371850010678) (lf 105014032031887) (lf 105014032031887)) (node (lf 12101460473106039095304) (lf 7822347324439237607470) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 14967038159) (lf 9076428662987640897544) (lf 14967038159) (lf 14967038159)) (node (lf 3522871) (lf 1099009158747635732) (lf 3522871) (lf 3522871)))) (node (node (node (lf 42333143965709) (lf 3539325) (lf 1107970178647736346) (lf 42333143965709)) (node (lf 11879702701) (lf 7895891089861657165840) (lf 11879702701) (lf 11879702701)) (node (lf 1712209) (lf 725164211931660302) (lf 1712209) (lf 1712209)) (node (lf 16175194321) (lf 639588116256112652) (lf 16175194321) (lf 16175194321))) (node (node (lf 97316510998665) (lf 837759151358033948) (lf 134148203560998) (lf 97316510998665)) (node (lf 12416622761) (lf 7895981166252251250712) (lf 12416622761) (lf 12416622761)) (node (lf 52232641372183) (lf 84664811528218) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114833115) (lf 8781343811501069385742) (lf 17114833115) (lf 17114833115))) (node (node (lf 1270064576834289691) (lf 1080958479508570156) (lf 1108016358136594482) (lf 1270064576834289691)) (node (lf 466993) (lf 7895963155152276619294) (lf 466993) (lf 466993)) (node (lf 14832853195) (lf 111055640870945) (lf 14832853195) (lf 14832853195)) (node (lf 3375377) (lf 1098962979258581012) (lf 3375377) (lf 3375377))) (node (node (lf 1319069) (lf 963880282359513160) (lf 1319069) (lf 1319069)) (node (lf 7969930299079227113608) (lf 8855392018564662329398) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 106390194915959185433296928) (lf 891787497707831304) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3457353) (lf 945838390623109142) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 9463472261) (lf 3342675) (lf 891795194289471510) (lf 9463472261)) (node (lf 101166882300040) (lf 1117005968225271886) (lf 101166882300040) (lf 101166882300040)) (node (lf 114912724082829) (lf 9372026971011221946454) (lf 114912724082829) (lf 114912724082829)) (node (lf 958533) (lf 74769609555976) (lf 958533) (lf 958533))) (node (node (lf 112711552966797) (lf 900809545336029200) (lf 130849265991716) (lf 112711552966797)) (node (lf 29140480991253) (lf 7822203192758487072784) (lf 29140480991253) (lf 29140480991253)) (node (lf 16174948497) (lf 141297579147284) (lf 16174948497) (lf 16174948497)) (node (lf 7852433461) (lf 1107962482066227212) (lf 7852433461) (lf 7852433461))) (node (node (lf 1237015) (lf 878304192522305566) (lf 945866977925742630) (lf 1237015)) (node (lf 8389107771) (lf 7822320290746845429784) (lf 8389107771) (lf 8389107771)) (node (lf 135804653068439) (lf 10804936740) (lf 135804653068439) (lf 135804653068439)) (node (lf 16980549821) (lf 78068681359374) (lf 16980549821) (lf 16980549821))) (node (node (lf 8043618172539877081226) (lf 1135002774548742190) (lf 9076743951245441122378) (lf 8043618172539877081226)) (node (lf 1614019) (lf 8043591150937750011934) (lf 1614019) (lf 1614019)) (node (lf 6241755165) (lf 1098986069003108385) (lf 6241755165) (lf 6241755165)) (node (lf 3473693) (lf 135247849373716) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2751602697) (lf 3539297) (lf 8781596017478249103382) (lf 2751602697)) (node (lf 26941189349391) (lf 1117010366271782998) (lf 26941189349391) (lf 26941189349391)) (node (lf 61028197556295) (lf 88519813251080) (lf 61028197556295) (lf 61028197556295)) (node (lf 16913400012) (lf 1107960283042988040) (lf 16913400012) (lf 16913400012))) (node (node (lf 96216999387275) (lf 756694357796782104) (lf 134148203626532) (lf 96216999387275)) (node (lf 65424633258023) (lf 7600761203478323494936) (lf 65424633258023) (lf 65424633258023)) (node (lf 1744981) (lf 134151224066068) (lf 1744981) (lf 1744981)) (node (lf 1684415537923153974) (lf 7453376395475658784780) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 100615985488019) (lf 1144003926154002462) (lf 1098986069003108394) (lf 100615985488019)) (node (lf 16980091037) (lf 8855148809891132719132) (lf 16980091037) (lf 16980091037)) (node (lf 8120901705) (lf 2818883617) (lf 8120901705) (lf 8120901705)) (node (lf 17114587327) (lf 7748524301755060109326) (lf 17114587327) (lf 17114587327))) (node (node (lf 990895282853224588) (lf 1144013272338382900) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 954875284410613892) (lf 7822230229749414133804) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 8523604059) (lf 1098993768604794962) (lf 8523604059) (lf 8523604059)) (node (lf 3309867) (lf 1071964470836232212) (lf 3309867) (lf 3309867)))) (node (node (node (lf 900803498022609028) (lf 3449251) (lf 882790193923670042) (lf 900803498022609028)) (node (lf 130854635823246) (lf 1144052856904466556) (lf 130854635823246) (lf 130854635823246)) (node (lf 122609439694991) (lf 141296639705100) (lf 122609439694991) (lf 122609439694991)) (node (lf 139654084812974) (lf 9076680864566774104072) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 44531361882121) (lf 1080953530968047640) (lf 1107996566926999588) (lf 44531361882121)) (node (lf 3825655833) (lf 8043492068447412797464) (lf 3825655833) (lf 3825655833)) (node (lf 1098999269854716114) (lf 891795198249058326) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 13872528070710259286072) (lf 7305586271203111387150) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 119309428007049) (lf 1144006675268616232) (lf 909835981346619442) (lf 119309428007049)) (node (lf 17114325179) (lf 7822338307344378200092) (lf 17114325179) (lf 17114325179)) (node (lf 51133398278171) (lf 134151224066086) (lf 51133398278171) (lf 51133398278171)) (node (lf 3350935) (lf 882787994900283412) (lf 3350935) (lf 3350935))) (node (node (lf 122608365592727) (lf 927843788759089210) (lf 122608365592727) (lf 122608365592727)) (node (lf 13490512069) (lf 9372026949020989390894) (lf 13490512069) (lf 13490512069)) (node (lf 14966972575) (lf 639585916427550728) (lf 14966972575) (lf 14966972575)) (node (lf 3522875) (lf 693636808537489430) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1207006484530069517) (lf 3441023) (lf 9002893898167406329882) (lf 1207006484530069517)) (node (lf 11879686313) (lf 6641530507245635469328) (lf 11879686313) (lf 11879686313)) (node (lf 5436465169) (lf 78073982910478) (lf 5436465169) (lf 5436465169)) (node (lf 16174948529) (lf 9076437672385918910476) (lf 16174948529) (lf 16174948529))) (node (node (lf 7674566190327676371080) (lf 927848736091652124) (lf 111055640870950) (lf 7674566190327676371080)) (node (lf 16711622825) (lf 7379481339386699038744) (lf 16711622825) (lf 16711622825)) (node (lf 103367511432038939215151126) (lf 882790193923629082) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114751195) (lf 78068144439310) (lf 17114751195) (lf 17114751195))) (node (node (lf 120407194837147) (lf 810743601377476654) (lf 8781541999571487998020) (lf 120407194837147)) (node (lf 1564861) (lf 7379472335485979164702) (lf 1564861) (lf 1564861)) (node (lf 14967070923) (lf 130849266090017) (lf 14967070923) (lf 14967070923)) (node (lf 3490065) (lf 3355738132) (lf 3490065) (lf 3490065))) (node (node (lf 3557105701) (lf 1135017068199903304) (lf 3557105701) (lf 3557105701)) (node (lf 181425459003467) (lf 9372026953419035902006) (lf 181425459003467) (lf 181425459003467)) (node (lf 2105567) (lf 675614713312362504) (lf 2105567) (lf 2105567)) (node (lf 3195211) (lf 82466190966806) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 188425) (lf 3424599) (lf 1098960780235522070) (lf 188425)) (node (lf 163831125213227) (lf 963886881576763476) (lf 163831125213227) (lf 163831125213227)) (node (lf 14832738507) (lf 9372063014101892137072) (lf 14832738507) (lf 14832738507)) (node (lf 16712081577) (lf 909801896485879816) (lf 16712081577) (lf 16712081577))) (node (node (lf 7527046286980976582794) (lf 954870333050617872) (lf 107756703268900) (lf 7527046286980976582794)) (node (lf 64324987297813) (lf 7896107262643771342864) (lf 64324987297813) (lf 64324987297813)) (node (lf 185823237144659) (lf 10804838420) (lf 185823237144659) (lf 185823237144659)) (node (lf 139104664330421) (lf 909804095509151756) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 3691192343) (lf 918841536971112478) (lf 1108000964973576230) (lf 3691192343)) (node (lf 4094009373) (lf 9372026936926361485336) (lf 4094009373) (lf 4094009373)) (node (lf 9076798002144061571222) (lf 108856349065249) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980549853) (lf 1098956382188945422) (lf 16980549853) (lf 16980549853))) (node (node (lf 85837127537679366701088780) (lf 837768497676632116) (lf 9076870056433054236754) (lf 85837127537679366701088780)) (node (lf 1613893) (lf 7822257243650597011486) (lf 1613893) (lf 1613893)) (node (lf 16980353243) (lf 909835981346619425) (lf 16980353243) (lf 16980353243)) (node (lf 3440927) (lf 111055640805396) (lf 3440927) (lf 3440927)))) (node (node (node (lf 40134926016521) (lf 3408241) (lf 9076870023447705403414) (lf 40134926016521)) (node (lf 61026049810471) (lf 1144031966183538774) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028197523471) (lf 1157540562082611208) (lf 61028197523471) (lf 61028197523471)) (node (lf 138554572898476) (lf 1107960283043020808) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 113811198713999) (lf 878297595049787416) (lf 945863679390810148) (lf 113811198713999)) (node (lf 93696104730989123407757334) (lf 9297861658262689251352) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327135043605) (lf 82465788272662) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775308983) (lf 9076707888363561631756) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 963870386017198226) (lf 819747502097350696) (lf 1071965570347876394) (lf 963870386017198226)) (node (lf 4228341807) (lf 7379454319987958022172) (lf 4228341807) (lf 4228341807)) (node (lf 14564384969) (lf 10804936742) (lf 14564384969) (lf 14564384969)) (node (lf 2105473) (lf 7748542316153569624078) (lf 2105473) (lf 2105473))) (node (node (lf 86440483642843358226989070) (lf 927841589735833654) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 5839118407) (lf 9372080991117006307372) (lf 5839118407) (lf 5839118407)) (node (lf 6376054815) (lf 1099009161767583854) (lf 6376054815) (lf 6376054815)) (node (lf 3457327) (lf 1071965570347876372) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9597722763) (lf 3187075) (lf 1107970178647638042) (lf 9597722763)) (node (lf 3288719377) (lf 6346364587667236257808) (lf 3288719377) (lf 3288719377)) (node (lf 131405532684431) (lf 882794047046451212) (lf 131405532684431) (lf 131405532684431)) (node (lf 1974385) (lf 9002902895471056437256) (lf 1974385) (lf 1974385))) (node (node (lf 82209907429036952849072136) (lf 734173611149213724) (lf 1099009158747635748) (lf 82209907429036952849072136)) (node (lf 8120639541) (lf 6420223625954293252120) (lf 8120639541) (lf 8120639541)) (node (lf 1761367) (lf 945844442500841494) (lf 1761367) (lf 1761367)) (node (lf 16712130777) (lf 9076473702282449567758) (lf 16712130777) (lf 16712130777))) (node (node (lf 972878685320454280) (lf 837764099630121004) (lf 1107994367903711282) (lf 972878685320454280)) (node (lf 12819226783) (lf 9298113862040845713436) (lf 12819226783) (lf 12819226783)) (node (lf 50033349713947) (lf 141300398063658) (lf 50033349713947) (lf 50033349713947)) (node (lf 3514795) (lf 1071939182068416532) (lf 3514795) (lf 3514795))) (node (node (lf 8191210140627843104910) (lf 981886984287633466) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 14564270279) (lf 9297996781644673400884) (lf 14564270279) (lf 14564270279)) (node (lf 778329) (lf 8781289765007005958152) (lf 778329) (lf 778329)) (node (lf 3440961) (lf 8781343815899115896854) (lf 3440961) (lf 3440961)))) (node (node (node (lf 112709673787531) (lf 734170311808974864) (lf 9002902905366661087258) (lf 112709673787531)) (node (lf 16174686377) (lf 6420178585559972954128) (lf 16174686377) (lf 16174686377)) (node (lf 7583965257) (lf 78073983025166) (lf 7583965257) (lf 7583965257)) (node (lf 16443662547) (lf 76968632680460) (lf 16443662547) (lf 16443662547))) (node (node (lf 10403111059) (lf 1080953531236483100) (lf 135247849472038) (lf 10403111059)) (node (lf 33539064487979) (lf 6715425574329711493144) (lf 33539064487979) (lf 33539064487979)) (node (lf 135804250415315) (lf 891797397272313882) (lf 135804250415315) (lf 135804250415315)) (node (lf 139654890143930) (lf 909805195020763150) (lf 139654890143930) (lf 139654890143930))) (node (node (lf 120407060603019) (lf 918829992434565166) (lf 9002920942854914785348) (lf 120407060603019)) (node (lf 2105535) (lf 7895981169550786134046) (lf 2105535) (lf 2105535)) (node (lf 14698569883) (lf 141303619682354) (lf 14698569883) (lf 14698569883)) (node (lf 3211543) (lf 115454224138260) (lf 3211543) (lf 3211543))) (node (node (lf 3154452519) (lf 963882481382768716) (lf 3154452519) (lf 3154452519)) (node (lf 927853687049044106) (lf 9150566947541339553850) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2105565) (lf 7305586267904576503816) (lf 2105565) (lf 2105565)) (node (lf 3342667) (lf 909809593067290646) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 1597573) (lf 3440975) (lf 82466727870486) (lf 1597573)) (node (lf 31338833174565) (lf 1144026466477916236) (lf 31338833174565) (lf 31338833174565)) (node (lf 51132458688525) (lf 8043735291414593568844) (lf 51132458688525) (lf 51132458688525)) (node (lf 2105553) (lf 9076473698983914684424) (lf 2105553) (lf 2105553))) (node (node (lf 112709673787525) (lf 756694357259911184) (lf 9076870025646728658970) (lf 112709673787525)) (node (lf 168229171789875) (lf 7600770206279531741200) (lf 168229171789875) (lf 168229171789875)) (node (lf 16174948559) (lf 909805195020738574) (lf 16174948559) (lf 16174948559)) (node (lf 68727597867093) (lf 7305586270103599759372) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 46731190542357) (lf 774708756708950046) (lf 1098986069003108390) (lf 46731190542357)) (node (lf 12685107355) (lf 7896026202248525037592) (lf 12685107355) (lf 12685107355)) (node (lf 122609976631495) (lf 1157560354500165658) (lf 122609976631495) (lf 122609976631495)) (node (lf 1711438235534524508) (lf 78068144455694) (lf 1711438235534524508) (lf 1711438235534524508))) (node (node (lf 120409073901723) (lf 963865988708352046) (lf 9002920943954426413126) (lf 120409073901723)) (node (lf 1515697) (lf 7822203200455068467230) (lf 1515697) (lf 1515697)) (node (lf 6241869901) (lf 1157533969039278148) (lf 6241869901) (lf 6241869901)) (node (lf 3522841) (lf 3355754516) (lf 3522841) (lf 3522841)))) (node (node (node (lf 581647) (lf 3318163) (lf 9076680872263355498518) (lf 581647)) (node (lf 24741897609229) (lf 1135023665269669972) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027432077) (lf 1157502079175065608) (lf 14027432077) (lf 14027432077)) (node (lf 16107765928) (lf 74769609572360) (lf 16107765928) (lf 16107765928))) (node (node (lf 25840603766799) (lf 1116982327450206224) (lf 134148203560996) (lf 25840603766799)) (node (lf 16376070325) (lf 6198808653873847435288) (lf 16376070325) (lf 16376070325)) (node (lf 133604958691475) (lf 108856349040660) (lf 133604958691475) (lf 133604958691475)) (node (lf 1135043461982617780) (lf 76969169731596) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 10256777044239291973655) (lf 963859941058854942) (lf 108856349179946) (lf 10256777044239291973655)) (node (lf 12685107357) (lf 6641539521041959993372) (lf 12685107357) (lf 12685107357)) (node (lf 5973401685) (lf 130849265975329) (lf 5973401685) (lf 5973401685)) (node (lf 14093889002892771967038) (lf 1098956382189010958) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 121506572230797) (lf 954870335466537012) (lf 121506572230797) (lf 121506572230797)) (node (lf 117111747322053) (lf 7379481348182792060968) (lf 117111747322053) (lf 117111747322053)) (node (lf 16980353229) (lf 1157559257941311558) (lf 16980353229) (lf 16980353229)) (node (lf 3424553) (lf 108856349179924) (lf 3424553) (lf 3424553)))) (node (node (node (lf 92919001325701) (lf 3539313) (lf 891797393312612378) (lf 92919001325701)) (node (lf 131403519221903) (lf 1117024659922944112) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912858300559) (lf 76974471151628) (lf 114912858300559) (lf 114912858300559)) (node (lf 69826438094895) (lf 1071931485487251464) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 927828394321764490) (lf 900809545872900120) (lf 945864778902454308) (lf 927828394321764490)) (node (lf 1107989974287310998) (lf 6641539518842936737816) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 121510330785989) (lf 88520752709654) (lf 121510330785989) (lf 121510330785989)) (node (lf 1117028513516011702) (lf 1098956382188765198) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 84628054144109948558278664) (lf 954855490918711336) (lf 1108000964973576234) (lf 84628054144109948558278664)) (node (lf 8523341879) (lf 7822230220953321111580) (lf 8523341879) (lf 8523341879)) (node (lf 14564368537) (lf 108856349081633) (lf 14564368537) (lf 14564368537)) (node (lf 2105599) (lf 9002956941965119864846) (lf 2105599) (lf 2105599))) (node (node (lf 87421577519247) (lf 1080963977066709046) (lf 87421577519247) (lf 87421577519247)) (node (lf 117661570228418) (lf 7600896323561772761134) (lf 117661570228418) (lf 117661570228418)) (node (lf 14967070927) (lf 630578717038575624) (lf 14967070927) (lf 14967070927)) (node (lf 3326259) (lf 1071972167417741332) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13624369291) (lf 3441021) (lf 882790193923768346) (lf 13624369291)) (node (lf 3288670225) (lf 7526956208386795044880) (lf 3288670225) (lf 3288670225)) (node (lf 8781650092566125297806) (lf 141296773791758) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1974511) (lf 9076743914961557405704) (lf 1974511) (lf 1974511))) (node (node (lf 97316511015049) (lf 878297595318222876) (lf 108856349114406) (lf 97316511015049)) (node (lf 12416639145) (lf 7527046284777389129752) (lf 12416639145) (lf 12416639145)) (node (lf 47834326425623) (lf 1107967979624341526) (lf 47834326425623) (lf 47834326425623)) (node (lf 16711884985) (lf 7231817309306648477710) (lf 16711884985) (lf 16711884985))) (node (node (lf 50031738740763) (lf 954870334929666092) (lf 1098993765584617522) (lf 50031738740763)) (node (lf 516145) (lf 6862945487022662680606) (lf 516145) (lf 516145)) (node (lf 121510733439179) (lf 141300398063666) (lf 121510733439179) (lf 121510733439179)) (node (lf 3195149) (lf 84665750994964) (lf 3195149) (lf 3195149))) (node (node (lf 270361) (lf 918844286085726280) (lf 270361) (lf 270361)) (node (lf 13490495625) (lf 9371846809433940754486) (lf 13490495625) (lf 13490495625)) (node (lf 729169) (lf 74769340989448) (lf 729169) (lf 729169)) (node (lf 3293509) (lf 882787994900398102) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335443) (lf 3227987) (lf 1098960780235456534) (lf 1335443)) (node (lf 10920724719606218129416) (lf 981897979403911246) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 12249052440094493409292) (lf 9372081009808703979598) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1990819) (lf 7453178234893030866952) (lf 1990819) (lf 1990819))) (node (node (lf 95118293049477) (lf 810737552788455440) (lf 108856349081636) (lf 95118293049477)) (node (lf 31339638579221) (lf 9297870661063897497616) (lf 31339638579221) (lf 31339638579221)) (node (lf 14027432081) (lf 1098966829294845966) (lf 14027432081) (lf 14027432081)) (node (lf 66528305913909) (lf 891789696731217932) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1243039678521868309) (lf 810737553727979550) (lf 1071965570347876390) (lf 1243039678521868309)) (node (lf 4094124085) (lf 7600896311467144855576) (lf 4094124085) (lf 4094124085)) (node (lf 135804116164759) (lf 2818867233) (lf 135804116164759) (lf 135804116164759)) (node (lf 14020102025498824769596) (lf 909805195020779534) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 8043618172539944263826) (lf 1080959579020197934) (lf 9003083073541012045894) (lf 8043618172539944263826)) (node (lf 2105521) (lf 7600869293167915466782) (lf 2105521) (lf 2105521)) (node (lf 8389369941) (lf 1157540566109143108) (lf 8389369941) (lf 8389369941)) (node (lf 3375389) (lf 115454224154644) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9666409167489918418952) (lf 3473761) (lf 9076689879462610255894) (lf 9666409167489918418952)) (node (lf 103365905588364) (lf 981902379597906006) (lf 103365905588364) (lf 103365905588364)) (node (lf 14832738445) (lf 88519813136392) (lf 14832738445) (lf 14832738445)) (node (lf 16980517037) (lf 909801896485896200) (lf 16980517037) (lf 16980517037))) (node (node (lf 5301985295) (lf 878287699444989976) (lf 111055640870948) (lf 5301985295)) (node (lf 31339772796967) (lf 6862891440528599253016) (lf 31339772796967) (lf 31339772796967)) (node (lf 8929188018558074372242) (lf 115459526115348) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 66528440148023) (lf 1107962482066341900) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 100615985504407) (lf 1116982328389730334) (lf 891820483057057834) (lf 100615985504407)) (node (lf 16980091061) (lf 7600770212876601507868) (lf 16980091061) (lf 16980091061)) (node (lf 5973385289) (lf 134151224066084) (lf 5973385289) (lf 5973385289)) (node (lf 17114783935) (lf 8781532962685419290638) (lf 17114783935) (lf 17114783935))) (node (node (lf 990879889489084556) (lf 1080962877555081268) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 7822338331541218279556) (lf 9372062974519473537064) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1826911) (lf 1098989367538040865) (lf 1826911) (lf 1826911)) (node (lf 3162411) (lf 134148203626516) (lf 3162411) (lf 3162411)))) (node (node (node (lf 110512261177481) (lf 3375481) (lf 1107970178647621658) (lf 110512261177481)) (node (lf 130853696299150) (lf 1135043456478969976) (lf 130853696299150) (lf 130853696299150)) (node (lf 122609439695047) (lf 1157507577001721868) (lf 122609439695047) (lf 122609439695047)) (node (lf 132507191861423) (lf 7748515291257270468616) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 9346855575561) (lf 963859940656201752) (lf 945866977925742628) (lf 9346855575561)) (node (lf 1515577) (lf 7600770210677578252312) (lf 1515577) (lf 1515577)) (node (lf 134705007206597) (lf 882794047717539862) (lf 134705007206597) (lf 134705007206597)) (node (lf 13872528070710259515480) (lf 675618012249899022) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 101715094462601) (lf 1080956280485314600) (lf 909834881834975282) (lf 101715094462601)) (node (lf 12819325111) (lf 7896026204447548293148) (lf 12819325111) (lf 12819325111)) (node (lf 9150562459341049888920) (lf 111061479538726) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3219847) (lf 82465922400276) (lf 3219847) (lf 3219847))) (node (node (lf 122606218076303) (lf 1144021519950659638) (lf 122606218076303) (lf 122606218076303)) (node (lf 12101460473106039078920) (lf 8043735274921919152174) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 17114587351) (lf 5534662808028219293704) (lf 17114587351) (lf 17114587351)) (node (lf 3359035) (lf 1108016358136594452) (lf 3359035) (lf 3359035)))) (node (node (node (lf 42334217707533) (lf 3359103) (lf 7305793443383040573466) (lf 42334217707533)) (node (lf 11879702697) (lf 8043465042451602014224) (lf 11879702697) (lf 11879702697)) (node (lf 5436465229) (lf 693632416597884942) (lf 5436465229) (lf 5436465229)) (node (lf 16175194289) (lf 7305550241306580729868) (lf 16175194289) (lf 16175194289))) (node (node (lf 114908697043081) (lf 900809546141335580) (lf 135247849406502) (lf 114908697043081)) (node (lf 12416622745) (lf 8043555118842196099096) (lf 12416622745) (lf 12416622745)) (node (lf 65427317907479) (lf 88521021095962) (lf 65427317907479) (lf 65427317907479)) (node (lf 17114833083) (lf 9002704740385986658318) (lf 17114833083) (lf 17114833083))) (node (node (lf 87421711769747) (lf 1116987276527599660) (lf 1108019656671526962) (lf 87421711769747)) (node (lf 466977) (lf 9297915704756752678942) (lf 466977) (lf 466977)) (node (lf 121510733373595) (lf 111061479538738) (lf 121510733373595) (lf 121510733373595)) (node (lf 3408145) (lf 1107970178647539732) (lf 3408145) (lf 3408145))) (node (node (lf 1319065) (lf 981894680869027912) (lf 1319065) (lf 1319065)) (node (lf 1663051) (lf 9371900852629469298742) (lf 1663051) (lf 1663051)) (node (lf 1827037) (lf 1071931485487005704) (lf 1827037) (lf 1827037)) (node (lf 3490121) (lf 1071939182068531222) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 13221568645) (lf 3391829) (lf 909809593067388950) (lf 13221568645)) (node (lf 32438747504683) (lf 1135020366734786638) (lf 32438747504683) (lf 32438747504683)) (node (lf 121509793849541) (lf 9372081014206750490710) (lf 121509793849541) (lf 121509793849541)) (node (lf 958501) (lf 74770146426888) (lf 958501) (lf 958501))) (node (node (lf 6346382602072256233604) (lf 918823943845543952) (lf 134148203528228) (lf 6346382602072256233604)) (node (lf 64324987412517) (lf 7379508356586416799760) (lf 64324987412517) (lf 64324987412517)) (node (lf 8855378520966094717072) (lf 2416189460) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 139104933028053) (lf 76969169698828) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 2080579607) (lf 900809546275553310) (lf 1071967769371164710) (lf 2080579607)) (node (lf 4094074925) (lf 7896107267041817853976) (lf 4094074925) (lf 4094074925)) (node (lf 135804116066455) (lf 107756703219745) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072797) (lf 882783596853936142) (lf 2072797) (lf 2072797))) (node (node (lf 1286173) (lf 1135014320159031342) (lf 9003083075740035301450) (lf 1286173)) (node (lf 1630403) (lf 6863008537417445982238) (lf 1630403) (lf 1630403)) (node (lf 8389369885) (lf 1098986072023400516) (lf 8389369885) (lf 8389369885)) (node (lf 3490077) (lf 3355787284) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2751668233) (lf 3285391) (lf 9002956946363166375958) (lf 2751668233)) (node (lf 26941189316623) (lf 1117010368419266646) (lf 26941189316623) (lf 26941189316623)) (node (lf 43435743043599) (lf 882794046778015752) (lf 43435743043599) (lf 43435743043599)) (node (lf 16913399980) (lf 74770146476040) (lf 16913399980) (lf 16913399980))) (node (node (lf 113809185431691) (lf 774708756306296856) (lf 135247849472036) (lf 113809185431691)) (node (lf 65424633258007) (lf 7895909108658213191704) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327135158341) (lf 134149076582420) (lf 64327135158341) (lf 64327135158341)) (node (lf 1684412239320891446) (lf 7748524300655548481548) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 118209782210711) (lf 774711505823563816) (lf 1107993268392067114) (lf 118209782210711)) (node (lf 9298010295745849426076) (lf 9150296715071022415900) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 5973286937) (lf 10804871206) (lf 5973286937) (lf 5973286937)) (node (lf 140204310388959) (lf 8781541969884674048014) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1302559) (lf 837769597188259894) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 9297969755648862617644) (lf 1630279) (lf 1630279)) (node (lf 6376087583) (lf 1157559258746617938) (lf 6376087583) (lf 6376087583)) (node (lf 3326251) (lf 1098986069003108372) (lf 3326251) (lf 3326251)))) (node (node (node (lf 900812294115631236) (lf 3473785) (lf 891797393312628762) (lf 900812294115631236)) (node (lf 1450033) (lf 5756068777307456864272) (lf 1450033) (lf 1450033)) (node (lf 131405532717199) (lf 88520081588236) (lf 131405532717199) (lf 131405532717199)) (node (lf 131957436039342) (lf 7453376393276635529224) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 82208726765350394861289480) (lf 1116982327987077144) (lf 1071972167417741348) (lf 82208726765350394861289480)) (node (lf 8120639543) (lf 8855148807692109463576) (lf 8120639543) (lf 8120639543)) (node (lf 1098997070630109380) (lf 1157533965952270358) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 13872528070710125068344) (lf 7453160223793056235534) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 828750302635278472) (lf 783720904101576748) (lf 945864778902454322) (lf 828750302635278472)) (node (lf 12819292335) (lf 8043699236229295472668) (lf 12819292335) (lf 12819292335)) (node (lf 51133398212635) (lf 141303619682342) (lf 51133398212635) (lf 51133398212635)) (node (lf 3416479) (lf 891795194289242132) (lf 3416479) (lf 3416479))) (node (node (lf 7010483411371519295630) (lf 954865386523361338) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 110514274869385) (lf 9372062977818008420398) (lf 110514274869385) (lf 110514274869385)) (node (lf 17114587295) (lf 639585916695986184) (lf 17114587295) (lf 17114587295)) (node (lf 3350935) (lf 693636808805924886) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1207006484530167821) (lf 3473791) (lf 9076680874462378754074) (lf 1207006484530167821)) (node (lf 11879686289) (lf 7379400270195359711248) (lf 11879686289) (lf 11879686289)) (node (lf 5436448841) (lf 141296773939214) (lf 5436448841) (lf 5436448841)) (node (lf 16174948529) (lf 675616911396077580) (lf 16174948529) (lf 16174948529))) (node (node (lf 7674638256168252850316) (lf 954852741669879836) (lf 115454224252966) (lf 7674638256168252850316)) (node (lf 16711622809) (lf 7527055291976643887128) (lf 16711622809) (lf 16711622809)) (node (lf 103367511405016791359471638) (lf 882794047985975322) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17114554555) (lf 78068681310222) (lf 17114554555) (lf 17114554555))) (node (node (lf 102814874558611) (lf 819750800632234030) (lf 9002902928456405270596) (lf 102814874558611)) (node (lf 1564857) (lf 7527046288075924013086) (lf 1564857) (lf 1564857)) (node (lf 14967070875) (lf 130850541649970) (lf 14967070875) (lf 14967070875)) (node (lf 3178773) (lf 107756703219732) (lf 3178773) (lf 3178773))) (node (node (lf 3557138469) (lf 1144024267454660680) (lf 3557138469) (lf 3557138469)) (node (lf 181425459019851) (lf 9298276005921082507318) (lf 181425459019851) (lf 181425459019851)) (node (lf 1826977) (lf 675614713446580232) (lf 1826977) (lf 1826977)) (node (lf 3244363) (lf 82466727837718) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 319497) (lf 3359067) (lf 1107967979624480790) (lf 319497)) (node (lf 163831125229611) (lf 981901277938794580) (lf 163831125229611) (lf 163831125229611)) (node (lf 121509793849485) (lf 9372081028500401651824) (lf 121509793849485) (lf 121509793849485)) (node (lf 16174882985) (lf 945830694041714696) (lf 16174882985) (lf 16174882985))) (node (node (lf 7527046286980775231620) (lf 963859940119330832) (lf 108856349114404) (lf 7527046286980775231620)) (node (lf 93091568025198314593222676) (lf 8043681215233716191248) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 185823505580115) (lf 2818842644) (lf 185823505580115) (lf 185823505580115)) (node (lf 1135043461982863572) (lf 945832893064986636) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 47832447000599) (lf 927831144039825438) (lf 1099009158747635750) (lf 47832447000599)) (node (lf 8389107757) (lf 9372080980121890029592) (lf 8389107757) (lf 8389107757)) (node (lf 9076770979996205891734) (lf 108862456250404) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2089087) (lf 1107963581577904142) (lf 2089087) (lf 2089087))) (node (node (lf 85837127663781805736280084) (lf 900818892459933748) (lf 9076897078030818508882) (lf 85837127663781805736280084)) (node (lf 46734412161093) (lf 9150422816960100646942) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832853149) (lf 945864784204152902) (lf 14832853149) (lf 14832853149)) (node (lf 3473695) (lf 115454224187412) (lf 3473695) (lf 3473695)))) (node (node (node (lf 40134926082057) (lf 3441009) (lf 9076897045045469675542) (lf 40134926082057)) (node (lf 61026049810447) (lf 1080983768276009050) (lf 61026049810447) (lf 61026049810447)) (node (lf 100949364644900102929465358) (lf 1098966828892192776) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1957999) (lf 882780298319118344) (lf 1957999) (lf 1957999))) (node (node (lf 96217938911371) (lf 810737553325326360) (lf 1071964470836232228) (lf 96217938911371)) (node (lf 135802102669463) (lf 9371648634557661675544) (lf 135802102669463) (lf 135802102669463)) (node (lf 102762974726248130400632852) (lf 88520752660502) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 135805995245751) (lf 9076897039547911536652) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 963870386419859607) (lf 837761900606865448) (lf 1098987168514752554) (lf 963870386419859607)) (node (lf 4228341791) (lf 6641602571436743295004) (lf 4228341791) (lf 4228341791)) (node (lf 16711885015) (lf 8657453094) (lf 16711885015) (lf 16711885015)) (node (lf 1056895) (lf 8781559984283183562766) (lf 1056895) (lf 1056895))) (node (node (lf 86441664234464075638292494) (lf 954863187500105782) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1468220762757857351) (lf 7822230230848925761582) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 8523604047) (lf 1157559260625666158) (lf 8523604047) (lf 8523604047)) (node (lf 3162419) (lf 1098987168514752532) (lf 3162419) (lf 3162419)))) (node (node (node (lf 10403029131) (lf 3219847) (lf 84665751126042) (lf 10403029131)) (node (lf 7583703087) (lf 6420151563962208682000) (lf 7583703087) (lf 7583703087)) (node (lf 131406606491791) (lf 891789696731193356) (lf 131406606491791) (lf 131406606491791)) (node (lf 1657395039200723024) (lf 9076689871766028861448) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 82209907429036952849055752) (lf 878288799225069596) (lf 1108016358136594468) (lf 82209907429036952849055752)) (node (lf 3825541145) (lf 6862945483724127797272) (lf 3825541145) (lf 3825541145)) (node (lf 65426915254343) (lf 1071945232067444758) (lf 65426915254343) (lf 65426915254343)) (node (lf 16712130745) (lf 693632410356760590) (lf 16712130745) (lf 16712130745))) (node (node (lf 1269787) (lf 900814494413422636) (lf 1071967769371164722) (lf 1269787)) (node (lf 17114325167) (lf 9150566931048665137180) (lf 17114325167) (lf 17114325167)) (node (lf 12765570287955625001034) (lf 141301337702442) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3547567) (lf 1098960780235292692) (lf 3547567) (lf 3547567))) (node (node (lf 8191210140627843072142) (lf 1080966176089964602) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13490512009) (lf 9298113875234985246772) (lf 13490512009) (lf 13490512009)) (node (lf 778321) (lf 9002650693891923230728) (lf 778321) (lf 778321)) (node (lf 3473729) (lf 9076491721079005593622) (lf 3473729) (lf 3473729)))) (node (node (node (lf 95118293049483) (lf 878285499884830736) (lf 9076689881661633511450) (lf 95118293049483)) (node (lf 16174686353) (lf 6641539514444890226704) (lf 16174686353) (lf 16174686353)) (node (lf 5436416017) (lf 882783596853862414) (lf 5436416017) (lf 5436416017)) (node (lf 2023667) (lf 76969169551372) (lf 2023667) (lf 2023667))) (node (node (lf 14161207443) (lf 1116982328255512604) (lf 891820483057057830) (lf 14161207443)) (node (lf 34638576115755) (lf 6862999526919656341528) (lf 34638576115755) (lf 34638576115755)) (node (lf 119311441748119) (lf 909811792090505242) (lf 119311441748119) (lf 119311441748119)) (node (lf 139654889947322) (lf 945833992576598030) (lf 139654889947322) (lf 139654889947322))) (node (node (lf 120409073885339) (lf 927837191689322542) (lf 9002956971651933814852) (lf 120409073885339)) (node (lf 1548473) (lf 8043555122140730982430) (lf 1548473) (lf 1548473)) (node (lf 14698504347) (lf 135247849472033) (lf 14698504347) (lf 14698504347)) (node (lf 3375385) (lf 130849265975316) (lf 3375385) (lf 3375385))) (node (node (lf 3691323431) (lf 981896879892283468) (lf 3691323431) (lf 3691323431)) (node (lf 981896882577490058) (lf 9372026955618059157562) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1810593) (lf 7453160220494521352200) (lf 1810593) (lf 1810593)) (node (lf 3375437) (lf 945838390623125526) (lf 3375437) (lf 3375437)))))))
set_option maxRecDepth 524288 in
private def p38559 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d343a48c1f0e9630741c583850d0a4a3e34482a517c14a363018391071600540ae528b8bfa0e441c2928901fa06c2931c5fd07220e14931528987220e2c3018158a50f47bc0d0528590b24a0e4198784a503097c3324d5d9aba364c11e8d44a4ff31041e58d98a4fb0194009527b8266056a934c32103452c263448b089aaf35f46ab838b06fa33941619268a4f349d441447738f062154416475b8eb61dca93bc83b24eb21c43cc485f829a1e440d1484990be2122939c49d24e34724142526f8e961d2430786a0a4db1d2c3a4874718421abc60b526b87ce0ec2934c2b306d9499e3a582030e9a1892932c74b0e92180c2fe86a10d4e19f4269526380be06c2930c73d24bf214436b525d8c0e0e441c7804f01f5496e3a6874b0c49496615a836c8f231e444328780a4af1d6c42052558e9a1d2c31280510c45494e3a587470d89494608080128fdb215c42187ec969704240838b4a9b1f1fac42a883e8f5b1d7c3d64bf98e961d241c5838517eb0a843534bef874e136a5f3c619041d2eae36b868509b5273e135848101bd0db63a3874b17f21d343a486030bfa18d44e7836d0a6214d45f78be7074e134a5a8c26b09021992584c31b0e1d0db64e7874d0e9218d431b87470bfa0e441c28d8f06da2d4404a81b486db1d1c3a58bf90e9a2fd43a48bfb0e7a180c1c8838b0b2e0c84387924f10c60db417082e30eae2eac584883d02ba1994028847d17cd363e3a3874b17f21d245fd86030bfa1a143438d8ea49f0c842cb86d70e1e49364288d8790ca218a690cd871a4200b46864d878c3235140168d868fcf209c3f349cf8e8e27344e7924b8d06184a924c67d0c25491e3af8786a48b09a43325243870a0e2c15252418bfa0e441c281b4a46f1a0c91b523f80c6065291ec74d0e9218d291dc1c7031948e610f91a5101d48de3a487470df615f43a952358202018c00952338e8e174c305523186a6060c0ee522f84ea0852916c7430a5616c42f6522ba3e21f72914c397078d48462459210a44f0df42fa81dc82ef05ec0bb8012a44b017c04d5223865a205e0f681b0898317b440b84c0a43f17b490f8724a44317b48e6921f90de20a290ec39b0a3547ce1b991f30fb9486e0f68327069e0e4a90cc3570585480e9018580a42f0e1c1bb824aa42b02ac0548ac4a42719ec3095211874e0fb20c8c54309a9063e0c88009031d47fe1ca84850b8e48248ff860b07f2150c1da520f856e0ae474b520d8bea17dc1c9520b8cfe0b1a904c5990b360ed264dcc9b19320e4a903c3f908c52be656780a715f148163ed8372a3ff12148ff860aa4071a0c25743b3872a0eca68dcd1b06e548061ca83b4a3ff0f4c23151fd872e004a8fdc2b31f2947e602f8096a3ef19fc36151f58ebe20d25d7c73f0e862eba8f9c6d523e31d6442951ef8bda1e44432882aa3bb47740cd47b990ca1ee28f6c1ed0b5202540d948179056219440b48318eba20c42f651eb8be2118a8f4c373239a346e3ec886f90e221ba68cc3f90b011df642f877c98ab346c68c839295b32b6c3448ad898a731546298392a3cf09d4195822ea3cb07bc0ad860307251f2642a87c8a3c719fc30951e186560a8a8efc32b04ea0e4a0abc1ef02ad075e0f581d6a3bb1e5c1b9875d0fc134e669b8d390725476e1a7830aa3b320dc3d951b387e646cc10e415b83de056a8ebc1eb06a6075a8e9c3950c251fd61fa87e98fee203a3a7c7e90e9e1fd41f947cf90e21f3a8e8c6d90d8d473e39586ca87830e5c1e047298e7e16fc39451cd8e7e1ca28e3c8650f2147163a291c38cc646d61b9884110861f7a40dc8711035370e41d880590e220126dfd1b307e931e611e824118f132163038391071e023407b47b780ba470a3aac7550f6d212e1fb91b3043d1d4e3a9874d0e8e194c1be87490e8e0e14425830b0dfd212e3a9884b08ae1144642484b86fa1d243a385fd0bea0e142c0868323991fde42587f68ea71d243a38753236a1bfa6d0c2b50511363e26a8bee8ea7363c3a991c50cf635f430a8d669b1f17f42fa91c70b022fde3a68749239d21761cc801908360ed23d8c74d0e92106c31a47518f621d44407849e8eef21743bb4bf38d121a1c5f8c2872392127a409c8271025204641b88108ea7471c8e2867b0cfe1d4c6db8bf1005a36825f8c74d0e9618546c78be987aa188a3a9c37d07160b142fe85f50b020e642a8874d0e9247443a98d051b7e18d41fc8be917ee472c1808d6297d3370c3a687470c0617d428c8da709ca2fc45f9864117d12fde26e83c68ea717f42fa858123a20df41c582c50aa22fdc3a987b30c2a474c3a687490c6a18dc20c82211aba475611e821aa3a71d343a491cf1b252fde3a587490f8620441428bf7093d474615a8dc30e9a1d2430a8d9b239f106431a51c58e921d1c8e251cd86161bf28e5c4a10512472640988270f89471e3a487470d0647168da86fca38700640094bf78d1e1a4c5fb51c18332044a642c025005a32128dfc7bf0f4b21743d251bd852e0a1a3b2c85d0ec946ee41b87c2a373017406451b78ff60fda8dac38506fa0c2a8d9c7b50ff7209c3fd51b18e961d1c28586c2a35f017407080c8a35b1d343a5862280ef066403b51ab802a46a602e8012a34f217c3f451a590961ec266bc029005a335a670cce1047a33228d1c23d043d468623e82690cc5) (ReplayFast.packedGroup 6 0x4b406985fd08621d1c3a5874d183a0e3c1be83850716034408a836d23ca2c741718539072203ec5508749183e0c842cb81e50e7a180c2fa8685198a1c3c43187571056214436986a90a3a305427484ef18c230f406a85ec86db1d243a3874d183e1d2c60e873d175a2c7429c82e306da1a14927436d8e921d1c3a68c1f0b2e0c84018836d182212fc5d68b1d0e96307429c82e3025204149218be08253079409444bf81a204543a687470c0617d41c8838b06fa057c0ed8ba302c6293460c436d81a6034408a87490e8e1d3460f83210b2e1d2c60e873d0c0617f42fa839107160df4343853106da057c0ed8ba302c630642c084990e16219c3ac8819097e041c3ed436d8e8e1d2c3a68c1d0e92307c06881150642165c301839107161f6c0ddc53103ca0b8c0838129829a1e440cf40d382521d343a380d30afe3062069c74d0e8e034c2d88c1501a2045430185f50b6630341be83910b6e2e8c0ef84530a3612643a48c1f0b2e04a40af83ef0bbe028c05d8aa101862f5412e81bb0ec6207c2b241bb81a204543a487470e9a307c190859703ca0e3c1c5838506fa1db43c780dd033e00c40a291e51639034e094815f07de1d243a3874d183e0c842cb874b183a1cf41c583850ac6207c3b1886101a504a606881150e9a1d243a385f507220e2c1be81db174604a45d68b1d02320db490586fa8253034408a87470e9a180c1c8838b0fb61d1c3a681bb025230440838c9483771d1c3a6837d0bea034408a839103b62e8c0dd8bab18222eb458e81070c552eb6068811525112eae3a3874d01a204541c886030716293609487db82b22c72094c7470e9a0df42fa80d1022a0e440ed8ba314962934301811b023230541b684a30252147235fc3210b2e1c2c92686d28c571d243a3874d183e0c842cb81e5025a1d2c60e873d0c0e0e441c786870a621c2c43187570f0220ac2f6923d07f2303423a84711542300c07d925d009a00c45d68b1d05c205322eec4a309a50d9e3a687490c7904a635f861281a303443ab88630e921d1c3a68c1f0642165c3a58c1d0e7a0e2c1c280d396121c3c5f08685054903463a3874d03ca04b43a58c1d0e7a181c30185fd07220e3c3c0885101a22c7429c82e302960524018810701f63044550803b18062eac1d3923c81a3180c1c8838b02b204b43a3874b0e9a181c1c8838f01a22a8407d804b009a18aa068c7470e961d3460e80d3182a03445f083670bba0b840948bac8bbb1d1c3a680d117c2034c60a87470e9a1cf4428874b183a14ac1c5838505561a1436b412987220e2c301815d00621d1c3a5874d183a14ac415876f0e92307c2cb81e51496293439e8051008e300c23f85ed245a03742de8c1901462e8c0949227030a004a069c7470e9a1f6c3a48c1f064207943a58c1d0e7a04c40998ba306da0b5c1a283730e8e1d340688be10e96180c1c8838b02ba034c1b38aa1009618aa1b3c12d0e9a1d1c1338263175a479c5dd40d38e9a1d1c02680511542099c5d640d18fb61e6c3c087490e8e1d3460f832103ca04b43a58c1d0e7a181c1c8838f05ba332458e8cd70bba14ac29a8c1518064a24098813317460db41a28373038a028c07b8aa101a61d343a3860307160d9c13380d1175a07140288ba30262056a069c7470e9a1d2c60e8cd70a6a300c2958c150bba1e046648b1d05ba1f6c3cd8749183e0c840f2812d0e7a313c098813317460db41a28373038a099c0698bad00a2309a66bc7470e9a1d2c60e82dd0e92307c344926099930b740f28539020a05223d4c8430f51217e0f3885e998b1d2c3a484cb0cfa1a7a635c0fd17ff017c009478390aa1e0a5a5d27f1b4d1d4e3ee83728d9317f41c8838502de06c2096c7470e9a1b246628a4d14961d4c009812d163a2d2c342874b183a0b8c29c873d17fe1d5c92f4bff8e921d1c3a68c1f070a1b246628a4d14961d4c00980fd0bfa0e440d88b610642165c0968b1d16961a1439e88630e151d4e3a687490e8e0e441c7837d00ba017c3a9824b244e2f545d180a7154201f403d863c96971d243a3874d183e1d2c60e86030bfa0e441c5838501fe03f415284d503622f846088b4b0d1232e2364ccc50e8e1d340968b1d149629341c5838517fe31ac3a9801319920a943a6874b0e921d1c30185f507160df436482c30d3e0db408f8c15094a494c28e4cc98e9a1d2c3a4874717c233243a487470e9a307c3a58c1d0d12355a664c6a10d931d343a386030bea0e2c1be86790cfa0b2c28e86c8998b1d343a5838f0716005410a86248ea7017402f875318ed31ae5ff87470e9a04b458e85f507220e2c1be80a303be2e8c08c82c306d92ffe5ff8cc50e9a1d1c6648cd718d636045ea8ce108ba19626c0ccc51992335c63587470e9a0e3c1be824d1a0f11743294cd78e9a1d1c1c7837d014608ec1258bd497ff335c6624bf3a4560dca3e6c1e7029a037c3c188550ee11b2660a811f06d904b69448bff022a1d343a38749183e1d2c60e873d02524a2c096812b01fe03f45d18b61182a0db4364852b0d5e0b5c1a28d071b7636040b1816117e61b4c3a9885b057a1d7c3e64bffa51a01a43a68747149629341c8838506fa004c02e805f24c6489c5b08ba325222ffc3a487470e9a307c190859703ca1cf40d0875d8f2e1d74435870a8f9721c43e54bff82c20c2c5ff52918e8e)) (q (ReplayFast.packedGroup 6 0x68a1c8c7410b1e1a4c3874367852e0a747d342ab8bda1dcc0a441b180c20fea068c54102b1013e25284a7009e017405187490e8e294c52a80d1072217f41c282ab006203840098aa3075207a4135848101ba2d8c3b681b102ee1b240bc887102be30045d28c1b0f320cfc2db81c285570d9c1c583850e8e1d2430182ab0bfa136c609874b1842178c3a3874907220e2c301815d163e0d9c15585fd09b6304c2538a5314aa0e146208cb9020e05145b18ce518d606c2253c2ab002a214a252c7490e8e49045b183a985560d9c3a487470c0617f41c5838509b6304c1d4810b0ee10ea63a4874706ce180c15585fd09b6304c3a58c2107160e142f18cb88557013c05187490e8e03443a6874b0e7a0e4430386030bfa0e3c1c5838510820aac252805d00c606cc5b181e5094e03ec551826b09022d4442288330eea03741d5806d18160ea40ae8b1f0076041c60292111825129e1f386228753013c15584a500ba31241b38cb90e921d1c2fe8063070a0e440d98b6310821d2c61086070c060e3c1c580fb02ba30ac5518b1f007200ec036806b176230146058bbd2422479c3c242ab86ce1d243a3874b18420e4430386030bfa0e3c1c58385002e00640da80fb055605745b18aa317c62c7c0828cb918561a3c01d8c1307523012252c7490e8e294c52a8013094e0d9c3a487470e9630841c8860307160e148d68cb907ce057458f84a51031129e3a487470722180c2fe838b070a46b41f3815d163e1294609810716c6273c0da44a586ce180c2fe84d5094e129407f8a4d0c552a8611784310c79013e02791ad07be0f54429c3670e921d1c1c886030bfa0e2c1c282ab02ba214c26d8be3163e32e40848c1290830f548d648199826178e347877081231a048d8404f86ce1d243a383910c0e180c2fe838f07160e1402780f9154602440ae81b5163e2d8c40c8c491856033c6334091809e1d243a38a5314aa0e442fa837d01222e940ef81dd0bc631aa3d8c41b00c20262048c7490e8e02445b18607071e0e4402780f91546180c2fa838b02ba2c7c550884118ce02a460787b108c52c763f287f095431d1c3a483910716180c0ae8b1f06ce181c2fe83ed09b63014609803b020e30aa2f1c3670e921d1c303860300320fb44298b4b180902463a4874714a6295455092630026024404785e317792a863a4874715423014303838f0722013c07c8aa300060d9c3a4874714a629541c886030bfa17d41c5838502ba06c458f8c6b020205e401d84d50a36306c61e8c130936305a550c04f0c06181c1f68019139e1d1c3a4839114a629542fe85f507160e141be815d03622c7c63581df19262e9408c82c317f5273e1b387490e8e294c52a83910c0617f41c5838502ba06c458f805f002604040c882a5182604245f1486382022ffa420c3670e921d1c1c5838516c62066082877185562f8a027c7490e8e1d2c61091ad103246b443183e7009e1d1c3a487711082210c42b874b18421cf49338bb100a22c7c29c88530dad1dc6068873d0cc9178e3a4874d044218f2170c1070b22217a027c03106ce1d243a3874b184203441c886070c0617f41c785e70bc6120423c8aa3181603dc027804d011a022c0348bb1163e2ef45b182e1063a217c083877090c703443a4874704d209ac5d8804f1545214e1b387490e8e1d2c61086030bfa0e2c1c282ab09b61e165f1868f18251dc626d8c128ab32114205c8330ee90eae135848101b50d9e34287490e8e1d2c610874d0e7a46b41d58367163e0b8c29c86d710a6215441f840b24ba1892205c0d10e921d1c39e8b5115450d9e92a836687570d9c3a487470756495458f43ab80d20d9c01886850e921d1c3a58c2101a21cf40f382e30a721b5c42988550ee20eac4e78aa287571d2c1b391ad0e9a013c312436787160e141b382a124c90d9e3a487470e9630841c8838b0c06057458f853905c61a1439e86d710b220cc3c281e710c604540a591ad10a62154416885110ca200430385fd071e0e141ce8cc515420eac1d38c0b081606d407d8b631546332401c8be31762479c1b3440b81a211e43a4874714a6295439e83910bfa17d41c2806918d606c45b185950bda102c1f78581183615642ad8d0087571d243a38a55235a2a8439e868507220e2c301815d163e1d2c6108863022a1d8c2fe838518260ed40838b63036206d404080fd07552a861d48bf890c746b443183d524ca0e2c1c282a090c746b43a4874707220e2c301815d163e181c1f68cc510c529363a587470d85218e30185f50a361d2c3a3862b0cf21b0a315c7490e8e0e2c1be862a90330b841718bb100a22c7a315c2c70c551f6e10a925a8c5718ac5fd475d8b2e1d7493447a38a1a04ea1d5c74b0e920e2c1c287a300260eac5fa47a387160e14150926e8f2f0e5c00b83d7076118ae3a4874724da18ac60b476383ce0b8c29c8149250a1b5a3afc59706421c3c0cf875990d61d5e41987968e1719e4309462b823e33aa2b2c3970c2512fe30c8c5286db0db4069c74901a50db63a487470bfa17d42c086830df904b63af87a281ab46d433240d38e8e1bfa068c74d0e8e17f41c88385025a03440da8b6081a348f43a3874b0e9a30741c2838b0e92307c069928f0e8e1d2c3a68c1d071e0df41c2838b01a204541b691e5163a0b8c29c8749183e1cf492740d38c0e) (q (ReplayFast.packedGroup 6 0x1cea958c27101ee2eec07c52af86ba0772956c05105e60572955c6830afa040425852a986ae4a9e17482c4a54b032c063827101f54a8e0158ff89c9f007c72752a1847a34aa94fc0211c614a7600f8e40a5370074716529980563c32695c3011a554a5e2e984609c1b007c70652959b0e4812949c02d22b14a461a9830aa51f15f408091dca51b0ae4768528b86460c2a431c39b10c548d61cd9234a51315f438152818882370c331527f8cf61a743805279804238aa937c01f1ca549b628c813aa4d712dc7c9526985de499e2a38158a4c704e42a08518a4c3007c726525fa3e21b5a68dcd1b0e4d495632b925384fe0322927c2c50271493620192009b7f36fc3fe524580563f82921c6cd0d3d49061808bfa9c17382c1808e289b030f9c6c040a1802a03da04ec0a10002027291ec683096212bc27d91e6a4631c0437e835b154548b600a8058a4570bac374522788920f641e15219843a1f0e3e18286a42b00b486342cd93820b261668377059148461808da0a417154420183f4a4130ad46fc5207820a05328fac6270c460bd437451ed84261ba28efd1df0961479e2b485730c15479600c83b0a3bf000c90051dd8d0612ca8ecc0e3012d46d63f4849ea36306340f681a70c1546b63f483f6a343007c70c4dbf8eaa086a6ddc2e30fc5369e1e883c29b270f541e14d81802e0eca6abc435077d34ae15a8bfa9a1b1e841b94ceb886606dc0654ce5a3e221d2670c7a10fa5335e0128efa998b007c70d4809901220aa64ac3d50789324e0108e1298cf00641d983b10a7616843054c618a7e1ba2627c0e100ad0ed62ae83b49893071c0624c2b860e30aa620c67b0e061c043998715072530f624780f898570c241c94c278b56308619a81b4983f1cc43294c1d90a2306e6c3870e885710ac9004c19819e01d260bc3f7182b13742199228982715741e183c5086613741fb87e910851fd62ae87f510852d8625d829924e52d2e118821a961319ec389870095f3017c00c8395002521c603180fd002521961f983c908060ec21ebc3d700a921562ae830107ee0a243e387fc90871574250483783ca477241ac47f16c11afe3a086be8ebb07943ae48338e82493a417c2e724310b8629982e0837716440dd475f83ca1d7a416d21515f10b7e29982de8ec71d0c3b1462b8b1a18aa3bac7410ee9209e3a18b08904b1d1494047e585da477a36bc7430dad1b563a186d48da31d0c36846cf8e861b3a0d0c1e50341067e0f2819e833707940cd419d83ca06720d1c1e503451c9639f87248e4f1cfc39347218e7e1c82391c73f0e45035e0f480d681b307a406c46d38e861b4a384c7410e11037e0f480de81b707a406d46618e8a198232fc7450cbd19963a28664829b079c0a6414783ce051a0a4c1e70291052e0f3814a8e1f1d0438747078e821c1a386c7410e191f563f287d48fdf20cc41247d790661fba3d0c8330f411f1e3eb87c68f1b1f5c3c6478b904e1e2a3bdc8270ef51dae413876a9013210c40448039086200a3dec8430f79207642a881c8fd721543f5482190ca2082400c86510011f4643287d0805f21c4017481f90e2207a3c4c8370f111de641b87788bdb20d42f6482b905e17b2414c82d0bd91f8641585ec8fbf20a42f643738fc20dca3b0c7df06e500be3b0802e8f6f0e543db41bf83c606fa0e0c1e30381070e0f181c2837b078c0de40dd83d203720e2c1e303892c7e23e8b1e8f3317443cc485383da214a047c08f1695273e2e389ce95471d1c551483983e220e23c2c1f10f091ec600c87b081a307bc06841b1873206c21c8c31b07210eae0f483aa894f162c2534b518e8a2d42608c3952411303e0f59230981b0bb491740fb83e203ea07ac1f101e903e60f880f887630e541d840f783e203da0d7c1ed035d06b60f681ac836707b40d943fd87320ff20efc1eb03bd076e0f581da875f0e541d744af873612ba256c39b095912ae1cd84aa98171d148d043ad872a0eb21e2c39707890f0e1cb83c289630e6c25844b3873612ca200c399080105760f7815c82b307bc0ac43fb87320fea1ffc39907fd1cee3a3873a8dd31d2c37441d983d607620eec1eb03b929360f88a4c8ee70e543b9477183de1dc2602c33123d91f7610683730fba1e9e42a87a698070a243e1821c8fc70dcc2f691f50fc51f663ec837298030dcc3f287e297f70a2410f87c3a3b21f0a5fcc1c7018d2fd602e80e101350f1e1cb83c697c703f40e3923e878f11741e343b5872a0fd424f8403096a0ed25f0c0e101892e8e0318ba288d70fdc3f484a088cb090411f90e684ab11ac2f98464849f093c1bc82548f7721c43dd4bd5872a484a5dec0ff058d2eee00a8c6a97631a1c5e94bad9a1a18646a24bab9a5618646c94ba581fa071c0a04ba3838e032a5b1c2210c6d2c766df821c85bf079408382df02991e1e58e878696c300ec131806b0f992d2e19881b4963f1d14922483984ee03da324c64907e61fec41c4aa38b921cea52ac5cf0a31293624a827f01f1273e241920690a700540d748198916166c30546638e8a198a3ccc1ef0262077a3c2c49301ed06d60f681b48eeb0c843864773802e49aa3b8c13305d2034239ec53d0b9a121430546c98c36187402b462b873e11dc20745e38bda49e40e244a783ca0c4c0b2819e894b07a4036859503450ea60f2831d00d6) (ReplayFast.packedGroup 6 0xe340828ba907120e0c1504c238866031a2eec6050bfe177225fca9718ba0e241c1838d06f612fa54bc38903e207b41c681ef002e00646118a9714ee2ac401c8b3d842a2cf254bc0170032308c6228203152d311600b8019188a0e241c1838d18a604141508ba9842a2ea2629c01918a52a5e00c92ff152e314e622837b071a0e241c18c5303de0a8462c829516012a5e622838903e20e0c082803905422a5a97fcc4507120e0c0f78ae1020a0a845d452d589124b525d8c5990b8a2ec297ec063038e2f8c07e818b25f7167c0da52f987be0f0a97bc05900a614f42498392a5eb09ac2408662a5e70e5c1cc864b090e1182291c35d0bae193439d451f8a4617c428f52f187360e5c1cc85cd08c6180428c52ef87360e5c976c53d0a314bae1cb8399090a118a508c2e30da524862eb81de91eb2484508816311e9475e8eb835303ba14242e584b2a5d3150c29d83c4a5cf0d6c2e792e58d821cea971c06508a60ff2970c45707f94b7e273849ca5bb124c313515f8a7a1472791cf2322be10ec21e9154a2bf457c21b9158a5b70d842eb81dca5b3122407d52d78d124072791cf251e4210d479152d584e202f407b52d384e618da968c35f25654b3e1e19229256f171495b52af8ba24aba966c5a903694b2e2d281b48f1b1e343fe52c98b420e4a963c48308cd4b16025815ca5870c9c04b52b38ba64aca960c4b50d454afe2bc91dca5731b0455152b78a7a206295ac32702fe205a943c359026e49962e881dea4bb17542eb865aa4b709d419282a8a4b3359491ec6191a2948de2e881d8a45714ec90fc5cd0725486e39586c2a3ff15e41ff51e786a6172c0c381daa3cb017407080150e8e02648dbc331102d46c632980bd0ca936fe35e922a9b6f03fc2878681095d36b6082852d0291366e19d82d1240936662cb80711afb06843ac870c9ae704bc0ac4d6785ba1a243694d6388320ff26afc54d05ee05726aec27f01f5352e29e854b027935162a681589a7300540da4d2182b205743b984d709b603fc28786810b3212ca683c517245134161f286289a0310b48f24cb98cce188c34c86369963199c642835f0ca53216333865698f3166c2d084b098ef027c04c827701f1319e2178c418cce18e261cd019096e404a027c04f188130ce0278c669857013c8d84bf7809e48f25fac04f23cd2fb60278c2a9033013c40c473d809e1cf25ebc04f23fd1f9602787e48c17013c90d4393809e182a154c04f07250a9e154837f054d2f4e47b8a1f02ca275a5e8c01502a22d421dfc4e5077d2f3e409849e979b4af43314bcb88a610025e4c5c3069a487a5e3c34d0e4d2f1615684dd16c12f0e4378726978304042be818c9763128c2c04bad8152029c1be4bab8c1e1bec0c386fc96a3038402a4b4183420eac550c75b0f2921061188bfa8fb7198c2ac80dc8e9b205c04c474b80c62fe23a4c51705891d1e00a8bf4810f021c07d460780c2106c1fe460383ca0c7403892868bfb07042fac12d0bd912a600b83b0809f1d343a5804f1082188c1f38c331871013e0278d20871f1f1c8de438b8cf61a821becdbf07e5013e027874d0e8e0e3c1be824d1a0e092a0c4c4532575013e95c838f07161f6c3a38749009e1bf437d85fd0bea180c2c0818709522a8402f8bab257e0e5c95b874d0c0e00540c486350c6e02340628467179225fc54ac9990c82263a301c4a9246e2eb20c4c18917fd0e1602280fa86db361c3f040d396a215641d54091a36e1ed2027c04f01a64adc2548d5c809f034c95f874b0e8e180c2fe836d009e2f5c1c280910cf212a45a0438581a64afc1c2836d01a64afc4208a94968336642688bb0952b35141c5837d058a49646b3436d81a62eac3a6874b0e92180c2fe838b06fa19ec341867f058a12a46a28d671b3613446cc82b506da2f0c3438bc48953210495f43859082366a1b6cbed0c862f02069cbf7073a1d343a486370c6a4afc3a386030bfa0e141be836d07de108463b868309a2034c1fc84530dfe3214185815f036a12a45e98bd116822f3c54a858b256a16d43f78562895312a46db84b9197112a625b84bd1961034e3418c7706da2fdc5d5838506fa034c18586f900ce1002069c5fd073a180c2688bcd01a615fc5e584a9178d2f2e5e584b71abe35cc1808d00979b1d343a38bd317a219045e64bcb9ac635f41808d0489531d343a384a9179531de3a4874d0c6a0db42108bab257e496c5e4806508a6032492e83c297930e3c1c5838506fa31e463b8d3886db19fc1b644a98c822f221b6d2bf073a1d243a686350c0e17f421886370126020c1cb860f00260e141be84a901fa0c2c1b644a9a56e4afc3a4874d0c6a181c2fe84310c6e023404980830952180c2fa851d1a960f12254c3970c1e004c30385f506fa218c25480ff03b648a4062846697ef1d243a6839d0c6e4afc3a5925b0c460f7c606926497574adc9608dad17ee2eaa960d2b70e921d3431a92c1085a2eaa960c3ef0e9a1d2431a92bf0c0e17f442084309a970e3c1c5925b07be0852619c02d004230ca61ccd4b003e30e263bc23f047a31da95fc74b0e9a189431192bf07ce348295fc38f0716085295ed25710ed2a863a687490c0e17f41c7838515414aee030842107f94ae63a68749071e0e1431b8635084208ba95bc74d0e8e195295ac26b0902211433252b38ca2)))) (q (q (ReplayFast.packedGroup 6 0x25c61e809ea6ef07b40f88096a6eb14ec26d537386460a8a9b8d1c909394dbe21380ef01354db61f48056a6d70ca4185441f869e0aa220ac415083d4da68db809aa6cf0c9c40b536589f64ba4257521f88024c1490f53638bde17c426d53618bf6180426d4bd98e561bea5c4c35d0cb52bf65ec8b8902362bf29aec59310613bae7758eed086a3ba2581d35d172604645814ed19da23b3c1808ec8a6bf0ba40ac535d824a047c5635359895e4d64259535b84e203e2761cec31d8e0a5479353598b32136a9abc3dd07894d56116822b05513b0e14b829d1d854d4e39586c4a6a315741fa52cf88a2100496783fca69f0f7428183c4a69b16642d083fea68b0184222841507f94c9e2bc91ff2456100298ac3df0789136628b83c489af13642fc84d6883f107c1c952f3a56e100295cc273049536ee0f38dbaa55b079c99340d583d203528f9c1e723e534862a38d209793078c5e446038b2a180a615c05f18552e5e19d8b96857b0b4c15e4d9b861e366a027c18f009d20d629b88348ebb0c843ae4c8f8906323a5f2c26b17c92e5612f8b949937106464d4dad85b636b26ccc31f1b312d4600a8b508ebf1d043af4b438a722d0a01ac597006933de1f28cf6942314e45084d7385d235ca90dc35b2571473e33f91ce9b8319fc90d47758b2e1dd26dfc35926290f2e03283ca9b7b174c979492186c224826d8c53f1b7d357624a8d5c9a8b0bdc6a24d918a964ab2047c5a5011d362617981589ac3122407b4d238cce1892647c485076131561bc838705852ff62c6840c97cb120406d855926892f6e136824a97a7097c3314b97861e0b443b04b958c8a198a5afc26f16a70d5c1254b4d870e0e0415042bd869614b408f86b103f6052c15e87cb0efd2d2620883b1090a0ff25a1c2e30da92c9e3c1814a91eb1864207418fa606063a06ac26b090203523d4c5890e0d1a2e3b087a9041d063e593868b1af637040c7838906f60b146aa82b511ea0c046b04b278712181434586e907060a940c781eb03da2d0c5a4816502ce2c9c3468b36969307ac0f68b4d0d1a2e540b08b48969b07ac0f68b5e9687063c5a18bfd0d1a2f6a5a1c1eb03da2d4c3468b8b02c62d0a47ac18f03d607b45f28b9702c62d3234ac301056a26da345c38907060e341bd868b11ea185c30a8d230d2a315247ac68b1a5e36c430c8d970d2b23d4005930e8d174c1c395867f031e18142fb838903e207ac0f683830c1217fc1c6837b07de36241cb86130016003c12682a30e92031423392290d72142c26a8bd30d16338c0118c8e8d171a2c34a89b09b130fbc983872b031e07b430492971b22185c30a8d291b12347a6c8c60907de4c1c3959297031e07b46de8d2f1b4a18646c4c43511ea283c4ea816511e523d6983872b0cfe063c0f581ed0c12474c3098d9107320e5c6c492971b0a10d447a52b380c20ffa677c7010dfe19fc959418f83d607b40c7930319de340a9a5c6670c264d1c37586348fab1f544365349805633ea677c61719dd4d1e3338654a68b09ac33153438eb206826ddc5391b754d06030842107fd4cfe1cc8612a67b07ac0f880c495432a8406f40a5814a31b299dc6d90c454ce616d82e0a66f08ec1be5335887608fc1be51f385c614e48f9533384620312998cd870e194cbe5e68726978f170c5e3532d983a1b5a995c6850dad2e864148b9f903a13d25a9c1eb03da2e7c0b18b5296bf2d7c0b08ba0a6531d6c3b0532782320b5468681c4a64b0f54609474f886a0ecc90083c908061d3c6ab53238b362c22990c59f102d4c7698e8f810972430298fc59f236d4c7625b84bb1eed2cae0f281e903c629cc0268b2aa637171428d407383ca07a40394c218b463082699cd7f052e34ca98cc175262f167c0d95315826e17440ed522d81ee48b407c531384ee03ea988c4cd099e0e4a987c41907fd4c361e2848524514c2e19582a0a6130ccc136822ea60f19fc381530587fe120c20053038cf61c443805301802e0eba91dc003000248ea215c01908554bfe34f82f10d4948ae241868318f21a0c8ee922b096133de26183b2994b12e424f4c9b9ac6314e2e383fe988b0cfc1828ce1038530be1ea86269753000c04c4b3d849a03123a4c38903d60dec0f781390e9204ea58cc72b0ca52b8627491ca953f139c1598b60953b139c15991ca9537080c31443cb83e207ac22980c680670f2c0194a978c32348a53bc6191a21299614a82868f4707ac0f780ff0f45177636c86a0897f067c0e092750f1d00ce0f881eb03da07bc0008003152e00cc53b8a65150612fc0838a9b153a17740c68a9f02c62b8467b4a9d83e207ac54181ef14ca04ec54e811b162f32fc30c8cce962b1e0c3a94b018b860d340e144bf952e32941c18389071a0dec25f4033952e0e241c1838d06f600cc65284bf8c32326a01ac3210e1d00ce25f8a97006600040018015167a07bc0f58acb03da2ac401a818d1632058c570c61919dd00d60f781eb159607b45588ba91602042c58a85dd162e30bc5708123006a30b2617c389071a0852580c389070607bc5804b3d986e2cf45d4801d199d2ea60f781ed15620e240f583830276177458a810b16030a845804b3d83de07ac56581ed1562063458c816319ed00ce25f8015152e2cf40198c36967b12fc00a8619071207b41c68c2f00722cf461780390712) (ReplayFast.packedGroup 6 0x12c2a33d0e30c1e003c17282f105de04f44e286c72809519600284292401518e17682f10c5151864cf89a3077226a2964c3b3076214ec964441b88360ec2899d133048243929eac4b727a944a611d82412251517614591a2a55b0d14956541380ce504a06ac74501a92f2639f8bc8a8b70e649254ceba77a33aa9b7c01526dd1d763a0875c972b11cc5ca43d7802e0f5a9e7c067279d4e76033939c989f0054627543985de0a8a8d4c3972351509e1cc91e2a83b0c9418553e98e221bea979c45124514a6e015929b0c324bcca0e8619003a00a4a3052f38c32518a94dc02b28720e6430a861927d24a6c9799212a53700a494d52f382be045400592f3284e516c0148d0b1de64b3c0dc824f28ba4252a1ec3990e154fa608a93e9287950e630c946325f2114c0149438a8c700a484753e9804600740148e3327d23c4aa30d3cb1c25517e17282c2a8b7002c68892cf049e4294844945b1de9517611f890aa8b706e4120890aa5e7002c97954598b9a1b2a93ec39924f9355e03292f2874310d46ab83a107e5515e388863aa8ab199c311545387d62f42a18c6172059468e33d91a286270c4c30c861528a600b4a185453a842432aa28c02d21111bd620086f50ca550a633d9428a89f458c95d8eaea89b1f3c182410f83ca079c087537189ca4dc46d0544ba08e03f47f454499daa03f477450579ff603f482b54478a761b1aa22c2030c4d510e016908a8bbb19e42ee544183a6031aa1fc6790db21a7aa1ed02d00524442570c2b715c150260168f868627126418954078e2218d2a00c6190c2a41329e6c40523694efe00f8e16a727100c31d50a38aba0fda189c313074a1864014908a86270c4c1d286190c2a42bc9e690a32473009477b50a3a84243ea189c3a50626185460986192116007c1ef94211c910c4e30c83129fa7007c7214c158cce189a1d2cc1500520e947e990a2a3471c44a034fd38c3230541d291a324723f4c95090d6a4730e94a0490daa3473054008800f0c2a468c15a86130cce48e41808d2b180608c411093470dd618da91cc3a51fa5468e1d294092842467a60ac3a50c2a508488d47e7880646d21d2d1a328625024014861924724efc30a8c15074a1f149089392874b0e943f34c15856a30549e5801f1c294efe00780110c26185433d93bea47342a4a00923921aa4f340128f04a4730c042ae8c15194a080491c51a38c32468aa1dc2e705894f9e1b0873aa72700440079213214d468ea18940900523dcc9c98f830602484415a87c1182a46947bd91a327cd50e60118ef2a86f185484b54078d4a1a849a69406a86b185487054338c3242223f3d42121a50e9625c80090fce204c1d254318c321854a109096a85f3f8407e9040a85b088431c542b8df61c041aa830aa8531c443525427a46e07642279228a84b009478f43a5994a12742a884dd07fe0f1420183c90749383e00f8e0ea8470bec9814c158aba0c0442a8c1523955086008800f2425507e2c0818e98530074618802518514fce33c93f2a83b00a4848541b8c2a434aa0cc6151e051efe3df8284a82f1efc0884e658c2e3992a0ac619219d4d4630c9092a147186485151b58aba46d49a854138886113c1c9841d0ade0ffaa08c81b09f1503e11e884aa81b1694269540b8c2a400aa04c011001e478aa03c54509a550167fa82b721dd4f8e15b93e2a8070acc15b911ca7e71b649f693f2a803413c07e8ff2a7ff46941109394a7fb006c6fb53fb9fea03f482853f98cf24fca9fbd1cd038a4fd6096887aa7e71b6435153e787de4f9a9f8c6d90d854fbe35193ed8d421c4c26953eb88ba4be29f4c45325f14f9e0048c991ef64b3c7bf53e586aa1cea9f1cfdf056641729f0c6cd0d414f7e19881aca7bb0a6486553bfa77e3fc29edd0eb01fe3fd29ecc29905094f5e19381ac8fdb1b543f683cca6f7109c9bd53d5897a3e7a9e9c1450221116e22d844b07254e862bf93408f1b0fd43c6816c982f4e841444b4b84422d2a421c55d102a1ff460b88428fd315741fb87e919494f46088811d05094f3e2bf83fea79b0024979537981c2026220ad3790aea15b420a47dd85b21f729e5c3df18254f2618091a2a6f310049bc83fea5e70f2c97953c787ba14041e252f3a5c6114c1e192f324514f162c08702a787407407f9166a7830d4c0ed4fd3a782040407f8fd2a783412c07e8fec9fcf42f407f8fe6a77f03f482653bd820203f48114fdb9e9e03fc7c74ceba0e603fc7ed47bb846233aa122c7bb048904360f281e702194eee5a193b9a50a052a9dbc3bd10854ed62ea81daa7671cac38153b18b5206ba9d2d3a50e191efe3bb87bea75f014c3c28058a74712e49d147ef8fde21aa923d24710d94eb614a8e80a5bf12ec96f53ab841a4ea63d68846a74f0a5c14a8fa0a74b218440f8562a74712dc7d053a182da1e2c3e2539f8a86151c5a8539d8afe100294fc02d253d4e6e17282a0a733009c0168f0aa3934724250539781c2025a9cac30104394e4e7a680fd1ec54e3e2a891ca86274e3c82142e186260b829c8c5051b814e3e07e8fe49b13362402b538d8bde17ec230538ba706014a9c4c27105514e1e1108746a70b0d740ed538382ae05642a58056a70314ec269537f8bde17e428d537d812e026c2d48816a6f710bc1c9441580c210541c9844307f94de62278414987b)) (q (ReplayFast.packedGroup 6 0x328c53540a186b2075c0ee81350be60284009525fa4be219aa37c35928db04bc161546986b20b0a359c4950d6550fe0f481e30b52167c5428a8d28670e7c24d8d8aa4a304ac0094d9587364942656c77105d206bc2fc859f02b204ac2564ca39946362c65684bd1b65328ea198ca309763652a19c4b7097232caa11c32d0541505e09a8012a76b0d64a1d4c9f86620aa413a8c9ea4ff108c1d84d5982e6343e19391da993f09dc029410d821a356464f82951a1d1efe198807f035904366ac82ad193e1efc0864ad983ce078c56c8ac6a4f70cb4965527183ce07940f481e3154a0104539526b85d249ea921c3490385107e172841e8f870c043e19394a1d712ec14c941727b12c0e38893030dfa17242cc858083ef0c043da87c5272a07dc1434afd96062bf202dc0f304220fa402d50e3a1c6440c88384bb1f11438e871926b1f1d438e25e84b92235147628f851d0a7a0f0a828c0c5276a03226d3c30f1b4d3fd63578ff29f0b169440b4f078b5206ca6d3c2d90fb11b962ea80bb03b11ace13f80f689970d5c13982a8874751ec37286010be61acca3680050996323c1d18da70a3251b4372800507c251fc1d843a3a906438c359946d099643ac7c283a30aa212d424f88150f8e0a14156880b0eee04440a1860f001e04f48e88ff48dcb1acc25a948307461544a368d3721c6183c00786db0dca17242e5943321ca132c7c290eb093e202c40a87770f8e04441428143055a04ec3658ff48dcb1acca368d371e0e422236dc5990a7617141c946b3874634dc84480050db61acc2e2905121120014372908907c251ca877d4890d3d2996a3483b28d671b6c1d18d372112001453286b321ce4c34828c393182251ca359d0e3001e183c25790eb29060e8c2a8946d20a243bc27284a1101a205442487c7050e1acc14250518db250fc37686c28d67003c30784af21d60e8ca3690ef09ca414438f86b30dda490a828d48313520beca36860f14761ab451a86990df92996871800f0c1e12bc8759483074615442e385cb2452439c82890ef1fea13945328140a0a30e8c2e4860f27e251b2532c4a1055a49c2382c485090e188a372c3b328e51b6ea36860f001e1b6c34f86a3065e0a8417282ef0e0a43ac37286c7027a3fd2372c60f28da1b6c351869f065e1b9415047058c1e51b436d86a30d3e0cbc150800f095e1b9629e94628db751b4307800f0a7e1b6c37284af1fea43aa1d1cf8528da508c1d1877b0f8a422453290e287474224871829528de12d4089946d28de4224871829520a249fc0cb83a31a6e183c007800500161c1434e83230df60d54185818d0bae186487283b107c24c42382c70528da519e30787110d4149fe93f899ca0a3065ca33800f00160bec0b29050a8cf51b4a37908921c63e1414a89ad0d3a0e8c25a8d370c1e001493f86fb05f60c8c5f882a121d60bbca3382ed0992131446985cf25ee25341c98e27007e27bc2488634a8df1c14a36860f0e221a7a382c3a321120014382920128e51c161d1946d21c6422434d870528ea2682382d46d0d361a5c3828f8500160e8c1ff90e928da34dc87190890c1e0a544d683f11346121437d85d31e0f4c44a394705a11200141d183b128e50e8ea368d370c1e003c0029471096643aca3b870528de43bc7fa949321d2521ca458f070726122c986947d293a439c34b84e50766286c4f683a321c9527669b94710c1e003c25990eb28de3fd4a43947721de524c874948b1e0e0e4ca4dc48d0916188aa45d4710c1e003c25990eb28de3fd40a0813b05d20b141ad948a9e0f17540e992291e0e439c21b84e51415521ea43946ca92751c4307800f096643aca378ff528da524ca43c6e1001e521c09e8d4b293305440a994978c525256311827d0429524e0058401260a51c4307800f096643aca378ff528ee34dca4083930baa52460a0948f82760ba4a46c2c529170d3c3815487a8da183ca43869f0d460b94a44c32f0541521ea369089099a51ca372c6e50a9a04f409d948586b20b12a37d46d0c1e51c4a3793f0a8ff123499d546fa8de51faa41d0e328ea4222a3fc70528ee183ca38946d1a6e51fc4f1872d28fa0e4c36d86a10d8e4e6e191939aa8fb28e42458483261a27d4a3e8a16a8ff183ca3f5481a60a48cc200547f85f61c02a3ec3b921cd517e35086c7280b0cb49cd47058e0a183c38087050c1e1bec1aa94050e0a183c37d835528ee51c4a36945f28fa0b1417282eb0d4151f61aa946d0c1e003c0a0813d0bae51f4350832305de0a82a3ecd370a9a0bdc1c9848b091a189c92d8636a8bf1c1430786fb28e251b48e8946d0c1e0afc35d94790d415016307800f28e212cc875946d1fea5014350945f0d8d501636c946c9feb3fd487190ef0592501427489c0a0a3064c828547ba8664392a3bd0890b425194a39547188064224307800f28e216a42d08c790b4e51dc874841728e551de307946d0d3e1a9417890eb09ba51dca3cc323054151de007800b03261fd48285471a1c64224a389475852a3e12a38d0e328e251d487584dd28da003c002800b286643941d98f85096a127440588150eee1f1c0898287032e0bec0c9905102ca49fc4d65475a8da4224307800f0962132ca39c61921c951c669b848b0a7a0e4c2e7860f0df651be388946da112185c876546b8b9e1c0aa34d201256e) (q (ReplayFast.packedGroup 6 0x1fc08681e3036a4b342fc85fb0b4a0564980812b0ece1024005800d02f6018c958877d02d20e7c14f409583c60c9c04a893112662dbc0bec17903e6325c6898299260634b204ac3270bca0dc41b7836b03c60ab404a8b6703e6325c68982990e1e219c3d3820b03fa2fea04ac32706ea057c2f2836b06d2085c38688610f9e0c0c04a81f3192e0a6469682c50cf61a8435d86fc812b078c5b48b6516da4b541e08b6b00930ee462f82271a39011e040877105d201fc08681e903c62a2c0248a7d012a0e040d48331066a0cb453d80470a8e05640be8017251e134a0bec1e303d20d5c442888310e2092a023c1e303d229fc54788851106057c2f2836b15121a4c0238179151a0ebc3f7870e82f305f40bc8012808f078c0f48a7f151e2a243498017008e1d9c53c81f3192e34b425c8d250cfa1a921d7c5e50bc2030624d8560812b0d5c0f081b5259a132c15485ab04da18f2024c0810ee20ba403f810d03d2078c1d781b50bf2056409580c1150601240288094818306d42d292cd07924c0406043af86620c9c53d8217150103060f181e9151606d497d85a5151212b4a1f409583c607a43b88a8b110a220c174815f0bca0dac2f0817727062a0409582170f7e29ec0be8331151a06d42d285ab15122a3c24d8561103e2184386408180fe0ba43b88081012a005408681e903c60304441888518d605dc9c18a81105e085c53e40c180fe0ba43b88081012a069408681e103c6038402680ed0116182c15483570182245410b890c8183078c086877d02d2017c00a82e901820a7c2a3815902562eeca3f8217121503060f184b5073e0ebc63f87c9121631ac06047c984763502060cccd004631fa04ac05f002a07a40f18a7b120e24245be804d01162eec431801316ea2ddc0bc926716fe2dec1d79432810301fc02f80150ee20ba40f481e3012a02245428883110a2a2c5dd81590a96151c54183af1b2a2a241cf8ccd1b16139c1e28d8280ff07a40f1807f010203043e48919002a03840628a7b046209b41988db29233020406087c905d207a40f181ad035e0cc42fc8a7b120e24240ac804124a11f2606081e703d2078c52c8ac301124f7a060c07f044203041968817035a16a43a340c1810201fc0f381e903c6030400a80e114b203143df82e9025620bc9c140c1818206ba3dfc1e903c6220c4428012818316a42d285f901820ba4040810d03d2078c3b88cad02b204ac2048883110a2a245458013002e0124a1f8a828813078c020804d075e1d9c204855f073e246c48e80128abf249449180128813245c48c80128183020403f810d03ce07a40f18a59158e039c9eb8ac9042e2b141ab92d5018206bc2d285a915a22b340f181e7066a2b6c1c8886110d2207c40181af0806078c0f38acf0bd617942f0859f07f62b541f88cab0abe12e420440c183c6079c56781e914b20784783931703660aa456683fb15aa16942d582eb07e21a9c56c8dae810301fc08681e703d2078c02e80810182296405a8ac5042e4f5c56440c1810201fc02e8001021a078c17480c101ce02d4026860b276205a40d785a5075e0a7c3b3839f0efb2e6410b8b828ecf316c1138d16853f2e7410b8b8682d32e1410b8b9a818301fc02e81e903c603049d88a848183078c0f4807f0102043402e81ad064e2a0410b8a7d01822a1c0328771035e2a2c2d2859f151232b4546849b07e236a2093c8670f920a7a040c07f00ba07a40f1808127be29ea040c7bf00fe02dc073805d03ce078c56182e9009a182c9d881e316e62dd45bc81e7158601fc032805d000204341568b7702d20c04040812702662df41e083b91ad102060f1808116f105a66288cff080a0ec467a41279896336420283b119990206015808100e60f0c62f408183ce07940f187670ed21df43c4812702d213741f883c11b3901fea4380810096010403f82e9021a078c676807901da182c6878c7106ea205c2fc8159025651fc10b9489920e2424009547f922624540094c7185d2182c0f081e305520cb4a3f8217122624545b38c71171551fe17481e3120e2424009812b0585343e0408ced01da01e4a43804100fe078c6d98375065a343c1258b709a1f02046769487008201e40768d0f1b670ba40f081e3102e0aa42fc835702b2243448592509a1f521c040804b008233b4076807903c60dd4125890d16ca242c5c08c71802607cc0958c71004632f25dec4ad09561a045de4ced835a06bc1c085fb01ed020603f948705d204340f481e314f602043b881ad035e2a2c1ba8381064e0cd419685a50b3e2a045478a7f151232b454682170d26126c53e8db3009e0942040c1e903c633b454280810b52005403f8a7b021a4df49b3837507022a0410b824b14f933b60f481e319da343c540547d864e0c2a676c07f290e04340f181e914f6085c53e8b5f14f20ba4a3e832d19da29faa3ec40303c2132ca3e881680ff521c17481e903c60cc4a3f8883110a06b400a807f102e17e49288158a90f079c0f481e314b2521ca3fc331011251fc2fd81b2a90f07a40f181e714b204345618d0f1592085c5628357290709c41254ced83e633b41808d12a8ff022441c4f0781163c1aa3ec5ab0c7951ee2f781ae8143038407680a0a8ef005402280430d66189aa0bc35902ea172c2cf81db10a6505aa3ac05305ce327aa38c6a7095a) (ReplayFast.packedGroup 6 0x1cc0ef892103ae17cc2e585d515722ad403c807b1552023455981b107e2336403e92291b3901f60f381e5115a139c4318da880f7079c02381e503c62a94017835900e6075c086892103be17cc2ea807900be07a452b80ed00f6092c555407b8086079c0f288ad03c62a944578217155e0604009407983ca079c55a8abf03d2295c35980f710722aec1388aa90c82196463182271a4d01ce023802f03ca079c0f18aa5250e2adc0218359115a07a452b88af026a004c0398aa904ee01ec07b8d610f0a17cc2478ab507822ac40ee8ab30772019c0c28d9d07e22ae2039c1e703ca011c45688af03c62a9409a810d005e010c00981e914ae01cc249807901ee0e041388aab042e2abc0c191da80f307940f381e9008e295c45688af03c62a9409a810d005e010c0098359055a2eec03e806103ba2acc2e585d515722ad41f88c8719fe01e49208d6c80f308ec6a6407383ce079402388ad115e078c5528135021a00bc9438ab70086004c0f48a571562016413d8b5f1556085c5578c0f0be6172c2ea80f715722ad41e0807d00c20ee455983f11b39010e0f281e703d251dc52b402f83ca079c02388ad03d2295c0f18aa5115e043401880a301c202e405d80b315562ad403c8115026a04dc0098ab7008601145538ab107820ee462f8ca71a3a089c554807302f61da4199832b0ef22af4556810f03fa00bc430839080f307940f3804703c62a941ac82c303ca079c023807915520bac17282e7155a2a9c0f98c971a260a646968711071501e60f281e703d2011c52b80e100f20dfc204407983ca079c02381e328d22a92023c04706b201e403f813502de0a7a03fd40500f2011c1ac867d02d201fc0d681c7058501fe0b4867d011e05dc0238359021a079c0f48327058604dc0e3807f10fe21f41d780bf282e004c00b88530b4a12b43f7407f811e05dc03c8047021a079c05c80bb0166082c0028007002e010c42980450b4a16a41e0807f282e0fec04a407f83ce01fc3be8af282d3023c0bb8079021a079c0f4817107020c9c19a8b5302d20eba0b8c047250e19f4047817700f20d6408681e703c24c643b381ad055205c43e480171a724b342d285ab095a1fbc13f863c8fdf079c0f48a6b2606328a3e4c17902fa09c43dfc26f00a519f6047817700f2011c08681e703d20e1c1bf82eb05ce4c6433e9287275e005c69c85fb0b4a16ac07b94708cfb06b43b381c70cf91d9e0b981ac8cfb4c6433e80b9017602cc0f38767041705e40bec17d0416004a3b3c1e7002e34e402292cd0b4a16ac1fd86a70f7e1d9c3be8b0b161a0e7c58847bf95de2b8c5748af115ca2b9c57583f10d1e0e7c8be477d83ce1d9c10b8af715ea0e7c57d467d83ce07a45308a5b14ba07cc684802919790ebe52f8a5d042e298a047c17700f2011c1ac81e10662102464f81e1008e0d6403c81770662102498c81e703d20aa413b8a6f0bca0dac0478d39035a29ac2d5815f14e20b0c386813710c229b440f83ae88130e1c1174177808e0d640bb429fa8f6076a03cc04706b201e40bbc2e928d9028609785f126bd01e600a804706b2079c0f4807901c2017443f805310fa004c09a816f03b6175441791ae80f3011c1ac81e102ee0224076808b00f20aa419a863a80f30434023817701da356403c8089002a0d640f380a102de05e414f8013049605f214fd21704150286076801506b204340f381d7026a2d4c0bc817d0142082e45b8217117505f645c8217117905e646188c5002505de00a804706b204340f381e103d251d40298a5d16be297c10b8d5914c502560f38aef15d22bb45738ae507e20ee46ce407f83ce085c5858adf15fe2c4c58781f30cf9011e0f3804703c607a452c809501122b0c07680e100fe005445988b1021a05dc564821716a62b1204ac1e303ce011c45988b100fe043410581a9158602540bc8327065a2b245638217158a0a7c0be8ac0853f2d7c438882e82f3043403f804703c6079c10581a91586025445988b102ee043403f804703c6079c10581a9158602540f48a59116622c40f08ac9042e2b1404082e505ce2b1c56081f3053e2b2c3c28179246a48fc6928313036a4b343b385a524010a7e1e4805883530cc4117409583c6079c0f48a5900862b040228acb002e000c00081e100621d9c14f81a9064e0cb45648195158e085c0f98ac5192e025496a8ad7159e12542048ad10db62b4c1e0867d87723472204c1e903c6079c52c839f09722b34692857b00910a7e0f381e303d229640228acb1a724b3414f420b83d2078c0f3804714b204341c0827704e22b0c56282171592082c00b80451a721d9c9668acb053f1694566839f15a1082e03f81e303ce011c45988b102ed02561b8836f163e4ea4107408186ae4e22024c48f0861011e0408c27008e0104040807f0092025417481e30a8e16940ac81b502560e04198948900c605a607b86b3091e18f204ac0950092011c0268041010201fc1d9877105d2078c10581b506ea0cc4483890916f605e45de81691946123c21880672345082e3b882e90bf216a42cf81a902b204ac256816902f709dc117416983c62df45ba8b7716fe50cc5bd409585d2508a024c2e92846011c026804b008202043b882e900fe04340f1803102d20c9c04a8b8d17262e2c10b8b8125aa2e3c1e0804882d3011c026808105d2))))) (q (q (q (ReplayFast.packedGroup 6 0xda61c1837b0af2063c18583cf06d118f603183688bd708ec69542a581fe0a921e7c38306f6019c18542a5871207ac1bd81ef054a04ea052c0a501fe07ac0f783cf0a1e04ea256c41907610f3e05280ff071207ac1bd81ef249d0a9609c850f05890296052863d095a0a9400780fd284e0782152c3cf054a02940168c9c879f0f3c052802d1aa912b605283b709590f3e05283b7079e03f432c83cf014a17ac31ec02d1aa117ae0f581ef01fa04e409d84dd055a19e431e84098016003430943cf814a0edc1e7865903de07ac1e7813b09ba04e415680a507060dec185818f0aa2102401691cb19e20c0469b43cf814a0edc1e784ad8c0a17dc1c481eb06f607bc28c82c5027d0f3e00783ce814b0294a1081eb03de04e43a48ca9014a12b41c481eb070607bc32c867902761af41508d1f052a4b042f546598c0a17dc0f581ef24d918f60f581ed0316063417d938e8bd707ac0f7813902760ab42f4c4dd24e502960528cb50c2e3262052c0a501fa12b42f487491b4917a607e82a583d607bc09c8bc5027502961c18389054a17fc30284d5095a07c40f585e919f6340c14c84bb15322e440f083cb014917a625685e905320a5469745e987060e2415285ff0c0a13540f881ed03de17a425c84bb1b2e36941eb8c3f0bd62ab453a803b07aa2d122f5c5f703e207ac0f685ff03de041c0cc8ac718ca058c3d88581160917a60f581ed168e2e440b1816117e112b62568d9e8bcb18546da44ad8e920e946c68d5103de07c41eb801f187510260f581ef0276145c6a8802d1b3d0fee0f881ef002e0f9c02a43cfa84e05da1e6c227052a25621e0c003000217dc0f581ed0bfe063c0c585808777018c0c6438b89ce13c46dc437d9a9200ac660437181fa06320bbc0ff02ed0dbe03180c483c317dc1c185ff06f607821b4c1eb03da2f020bbc5f7070617fc1bd80fd03c1024e1c1838d045e024c14f817685970f9c680429f83e207b40048ba882ef0e341c1822f012607c40f681770132003402f800b02e3184c2fb85ff0d0616040b840918122086a0bbc005000e0e341c1822f000205dc3094251842a189a049c181071a0e0c117842d0126094461b8d4303e207bc02a83df005a3612128c181071a0e0c117842d003e350a0f0c30b283d06c60138d6a835b006c63d41858cfe2f620c1c18d06150606041838d070608ba041c08308422a5a0bbc1710d0617dc0f581ed0bfe160437c818a82e318142fb81eb070618241bd818f18560c2a041c5ff0c120e741f78431010618c4110840306f605c40bb8bdb0cae10cc30c8d0b1a224cdc63941778bfe18241ce83ef0862020c0f881eb018e100c30485ff073a0fbc2188083044210cc99e823106fa29da0b8c1f103d60e341bd824d018a088430c8d111a524cd4639416f82b205a62a08547095d04d613d80fa82573c3c78884351e19043e29d85a3072504361bb80bf86ea0a8205bc359027a076205ac5bf0e7e09ac32091e8816704f40ed407f8762134a039c483008f10c42d3863680870fc42c387e11042158a017c02f05d251bc021802f008e07940f481e314e649c446f88dd00e602d403f801281430ee41e6407f82560d5c17482c280e7079402381e3005e07a4539804b1642010c07088dd1656237c938810d0bd617a41b8836f0bc200c459280b3100e01cc35480a100fe2cbc05b801302560b22050c8dd11be028c17483cd0fe21eb4106823d08822cbc05b801302560b2c1ba834f02f62ca410b8b22811f0ee422040738166219c0f181e5008e00c4086802f008649c459581e914e603a40258b2100e62cd446e88df05d217ac2f485e506de0dac0478b2f016e004c0959267166202841e7839f165a351459b862d16721a1c38740a182561f5c42c80a0811f02cc403804703ca078c592802f03d229cc0258b2100862cac051810d0bd617a41b8836f0bc200c404787f10f5a083411e807f088102ce0f181e5008e00c4017804324e22cac2f585e90fd602cc0478b2e816707940f188dd11be07a453980b7002604ac05986a9059102ce8f881e503c617a41b780a18daa351459b408f879a01fe17483b9166604cc068407383ca078c59285eb0bd20dc41b78073041a083c11e8663108a1f5c30c83ce80e723743d587a70fae20fc1e68b9518160edc597863f0c862cec1ad85d3252e509c39d4043805e011c08685eb06e207940f481e30062010c0398a731656012c3598b21166a01fc5978d6125aa09dc5928b23011e02563d3883f0cc9023e1b8836f041a083c11d8227188501fe0f481e303ca29cc2f585e900fe2cec1ad808f172a302c592863f04e20942047c35b05d221143eb83cd07722ccc09986c1059501fe2f585e906e20dbc3208663108a211c3eb87ad17ce0f3a03dc5eb06e20da42f08641265d01e695e8726808700bc03c804306b204bc2ea81de8087079402381e3005e07a4539804b164203b45958043006201ec5a981fd164901f6030801280f707940f18b210bd617a41b8836f041a1eac3eb83bb079901e603c804383ca078c023802f00861dc4599407989ba48a4017804703ca078c0398b2b165e0ee4641810d008e078c0f2807911ba237c156802319a22eec67c92411ad101e611d8d4680e700bc021c359025e02840ef402f808e04340f381e503d2078c5528a5706b200bc9438ab70086) (ReplayFast.packedGroup 6 0xc84387886b0eae06840af8165061605e23bcc767142e1da605d864b08cd1d9e2d9876588de010a3a4d0a70c2a427239ec5a30b4218ea37cc35325151b6e7af8f9305663eba33ed34108cd196613580dc82af0bbc0ab463da4524c342e381e0822f04ec0a08547022d18260e3813a8c0b16ac19a88168bff17dc70b8e23053237922fbc5f71c920a746f445f7852e0a546f845e58cfe4eca2bdc5cd0762120c20a456d8e3a1a92265c39b249512ae1d882a9884a0aa20bec17d02f21d8c4f0417d895605f410b876312dd12ae45d8763132500ce01984ae88b712142488b18883f4d142b681e0806700cc53240818066020220ac0332591043e019810e882300cc26543ed806652021ebc033243d0f2e01986da878300cc20f43bb80664dea1c9c03328250e36019845a871700cc20a438980664c9a1c1c033259d0df6019935486f700cc988437180664bda1b7c033256d0da6019922a858f00cc92d42a9806630ca152c03317ed0a7e0198bf4851300cc5f64253806620620f8c0330e7907be0198bd683db00cc91941eb80661f920f0c033072506c601982a8835b10441d8418f8c62189a0c0c065193505de03181cf254905c600a8bfe823b071c5d2813b022f0ba40ae4033806607c40f781ad07ae0a92052c01724f9024e34184aa80eb22440fd888a806700cc0b8863d00e900ce08b80330bee01d40b883bb0c0a024c28d815f053e06c41c481ed0bfe0dec0f78313014a0df465784d3023a0b1c1c58db9056e2d3c583810717d5047603a8171053e0c4c1dd83990e16179208bc09300ea05c41dd817706e206c40f581ed00ea05c4033818b05f606342a883bb053e18142ff84d3023a00ac6544093830201d41e5809303d607b40b88067031a0fe497c8116830301d40b883bb053e0e94052417182e20a9403a809307060dec18583c307f2063a0b8c075054a0f2c1ef811680eb01d40d64117985206c203ac093053e06042ff8609086219f437c80750012017c0b8409384a60dbc12981e104a606c40f881ed03de024c04e828918ba045c1f6836900da01c452e436983e207b40f783ed155201bc52b428984a607c40f6809d071a3172129c1b100460a249e781b104a631b41e5934884a70a240d8825300ca0da494d8c8884a706c414491ff078232241e5825287834a6c0d8438d871a0f021f6c1ed03de2acc0f881ef15ce01ac533438d83e207ac0f6838d165a01ac542438d83e207ac0f6807100de29ca144c28903e207b4049809d036200a462b8d37080a0e341138d0a879f019497043c183e207ac0f68b77164601b453d438d836207ac0f78ae7022e2dda1becd9f077633ea144c1b10052353a08ec1b103d607bc65284b9102a1f1c144811d02422b421b8c1b10052354214fc1b10052350a0f0c3cb03c2350a129c02b1b3d02960528d64836300cc1e0840304a6002414f8c4d0362333c202831319b647fc66e41b1806607c40f78cc103620f5c0f0425384a600cc1b88ce30782100c049945684a700cc665837119c6094c32c8c4d078207c40f6838306f60f3c65d8bd5061615ec449806d11d9094e019837119c619ec129800b267d094e0198659189a0f04667840303e207ac1c6837b07da094c63484571679094e019837d01460f0420180330cb2313466783ed073207c40f6838d06f6114466f87490c263304129824111ca01b4445474980660dc433d8ce28cb300cc0f881ed0f622c5a31ec00f079d0eee08083ba878300cc1e0863c87f7089c10d43c18066196466d83cb07f501d600a83c100e91966019837119c60fbc04986590cfa484c37cc00b000a4dda33ec00d000e4dda32cc67d0cb200cc63483ef0126331c0f881eb071a0dec660824b04762a4c5d68b708cfb19640198ccb198e07c40f5867d031e15441fa8b1d0ffa0c043aa8cbb0436018c999467d83e207ac1c1837b05f60c2c8d98063184519660198c4d198e089c65f463d98d20094660457b80660c0466343fb83c233021f6c033080a0ff466d43cf83d607b4033857f03190eee0f581ed07750f060c09376877715ec033818c86fb009c66943718066185c65f41b18066007c0d8436f806632040118cce854b0784019837c83c300a4019802d19a506b60d6801f0066007466041b1805230b20d6c033185a00a4618417787da35aa052c3131ae101d60f881ed002a0262019c07502ee00cc0c7838306f6029418581eb03da0eea052c0a518f606b4052801b186906b61fd80a524b1020e5d38a9100762b7203ac033031e07ac0f6838306f60c2c1e783708067029401980750c7a020c63d4075806615fc052867d1aca35bc0498d5b0aa2345403a80190782316417d86f3044e4e4c58e4075814a345430281f103da17fc8fc8c59044e01d420192010c761c4426a40758aa202940f881eb07ea1fcc3fe87650eaa01d410d823106de15441fa87fd0eaa086c3f9876503e207ac0f78c7b18322eb461a80ab16ee0f5c4e78b78810702943d181b0806702940f881ed054a078432c806900c21ec46b28083002a30d40198d6b079606b2019c6050c120edc019408383e207b49bb8083013119f6052923c8cb3029462c82a51ab619641138d148cb3029468a80a518b207841cc8383071a08bc0528cf3071207b41c18ca10542066459f88e3053a484c6bd43ed805a34f2019c3ed0065)) (q (ReplayFast.packedGroup 6 0x1eac10a89f5009618744548a4f0d4214d42528295053a042c51385a1140a02640368eac894b0b7445483190b06156c36b8851238e12941d48a050c6225c22adc8a9000a002c14b868f144e1684502809900da39fa0a6c29b0e2e04d4103827d11b20b6c082855b042a00c430e8a4f0a72053494188590c2e1b5a2adc29b026a1c5c46c810505b61c74103860f05ce0bd44e58a4f0d4214e430b8faf1f260acc15a8cc9250a1b4a09ac741040e09f414d83190e2e1c742c1860f0c3a187c350873d13e6179c3ba886710d221ac3c188030eae04d450185a1144a18c4085896f044e068a09ac757063207942fd858308ee20c409a840d034218ac2ad8a250b32290209ac06900da229c09a80310096235c16d92068bcf0a6c10385830bce14bc29b8a2511ae16841798a03042a012c453877500da21a440188f48e7b0c642c180050016209c344856b10d614d429c85310eae231c4f582f30b4208544f3804b0132225403684a5052a3ab214dc2070e3a160c474829b0e2e240430e861f11fe23bc29a856a8da304240a6456b85ba209c344925e8537081c2fc85ef0c1e1c5c11cc6350c6e166c1dd82750ad608ba103c717040d086623c8664840f1c7414d82190b42166444286d1136623a449d832103ca0814103873d0e3a26cc3a085830c1e1bec386835510d221b492b8c01047225d4126863f0c9a19844d7473d8e3a23a41bc838105770c2c0af82ba8da3221410c85990b420a6c2c1873d040a081c31d85ef0b06183c007800500160c943be806901321bec13b835503620c2c31a815f031a22bc14a8297052222cc0d0875d0f1e1e4c5028a43100a47c441c93e70d521b7c3688a4e907318fc326864b132a20e450b48b38c6a17bc2c189010e1a219c8f888b2907308ec41c48b38cce4f9c35486df0da223fa457c6350b0622bc480874106361c346c38667049a239411e82391aea4812457c63503ca0c640d08757238e21ac3ba8667049a265411e82391aee481239ec60f12a6238418d873d0c760c9437d870d06aa21ac185875702be068239ec069044e1cf449b4885843221fe2cc88638c1e1c0241cc5b30bef11bc1f8843e8433185c10c42dfa3b60c2c4df835103f6260a10cc29b0e3a086416f893b11c2042c4a342df8e3a081410382df0bee20664d9810b144d17de0f2871d0b061d04190870f10d221b492b8c01067208e440385f7049a1d44969480792ea042c4c1475184da09322fbc63f0cce19844d7810b14410b7e1048207040a1c74007860f0d4a23a448088f703e60c6c14a85f70e820e444718d7910da36046009151067208e425c88e522ce09b41268c790cce18d210cc71d000a183c352829b0bf217bc0058cb31f5e32dc3a88205040e08246f8821911d2240447b81f305220e44471886d18020ce411c82ff11ca23b45ed826d064a08bc1dd937884331c7430786a5041237c41038205196e3ebc6598583043226cc51381f3052225c4403819f0f261d5c3c1837305be0ce4158823905fe23644e5899513c60ba4136832506fa08ba403c15f0602278c192830b23b60d444e581fb1329086665b8cb30ebe1d741908301044e1c3c4368c01047208643d991bb005a00a46d08fbf1ebe3f443e5c3df09b11d464a988e1100e1d740af830100d2089c49f8937064a0c2c1bc822e85371c7414d893b12a623843a8894702161a4c41c47518e3a0a6c49d8953063623842fd85ef0b06002c9a685a10b32250c4a686170e1e21ac3ab8751052a43ec87a837b099243c487b84050aba06823a8c29b0c2e201c3a88f868537185c14d42bb8e3a26844d983210b060c1c6cc877512b221ac3be875700d2068214dc8190bf617bc14d82bb0b4216643e5829521f60dec429c61921e11f2e38e85830c1e26cc47483210e1e21ac3ab81a100d2089c4ac877d0ad70c9438042bb8e3a183c00786a520b643ec14a89a5057631e421490e285771c7430786a5000a48042d6856b21c50a6e40c871d0bf217bc307815f05360a5418088e9133a066415d86a5134a3a8c1dd842b0b5a15a487142bb8c1e16842cc86fb06aa0c2c192863a85371c742c1860f000a002c69f90fb1a761a9435084c9269a16842cc90f721ea18ec31a855d04f223ec52189ad0632066414d81050e1e3a5c469886110da02646a28d5f05ee1f2c08a80e106fa0ce460082bb04b627145a9898a9073183c3528f928ea3185c00584b5269a168431d82211f263e342648f8f272a15743a848198c2e2062417c2971339206638e85fb0bde183c7c986a506f61fbe30c8f888ef31864883473d864a1df238ec60f0e7a1c74153869f05e21fbc3bc480792a61d7c47047f38cd6195a3f8c75900691fbea3c93228ef31c743bc863a8fcb1a1c99647d7814e23923e4c9e313c21a1c4eb471d8e3a0a9a3d8c8f7073e23c23d5c05104291ea64b2807113f51e8e035806d12c11de6153871d06561cf4307869f05e20a8239ec5a10b461de4034873d06561df631a8279045d1de62cc85a50b461684005934d000a0a9c31d86350d0a1a6c985832b04f20ddc16782ef045e02643bc88fb120222b447f853924be1ea23bcc6850bf617bc2c1860f001e002c0f2877d0f4628145218a4f0e8614e4584830b02be06343bc86fa8f471a142c183210e1e21ac3ab81a102be0c2c584477d801e001400588d311b2) (q (ReplayFast.packedGroup 6 0x1a2c0a0865b11730ba4459c35b058922be30c90a8910b14ec27f92ab03b521fe30c913690cf00b48a048638786450401683a2907309bc12547958a7e51523b7c6ed0c691d762a1853d095d15ce2b9829f04a619a431a86ed0ca51c7609a83c507861734224c44903c11c5e164901105662712389c42d24011a2e007813b255205022d3d0050b4e00b481745e7805a40122d6c617207d16ae307800f095e171425845078c1e003c28392290b8e12ca2d3cff30c320f5481345838c32409a2b7c1b72022407c7f9860f001e172c0e784b31fbe40e42ae830102da1e2c0fb44c9807600e44cf8621127510ae241809a85bf042c08488ac8577183c15382ef21dd0a4e7b880291e990a3e2a582f3292908e6007813d144a286c46689bf023e3fd2116ca15077227ca05bc0b703b904d609a85a10b4608e4116863a847304d42d1887e845b002c09a934d0b4a168c2d08599057617ec2f785830c1e003c00283250c6a1df437d806901320d54185815f031a08b43b4823911e6240447883f10b660c6c9d24239845a04d42d185a10576160c18c81a10f2a1d5c401886b0eea281450b83f108de1032116c1350b4a168c2cc82bb0b06290c47d831b1af904d638b81350e3a183c352822d0b56519423d422d845a0884147871d001e169c30786a5026a10ac47b90970bf6002c31d859b18f210bc20e8a1f21b23a4c869855d00d6413444d8029031a09fc07b81c71fe108b614782bb0e3a169c30786a5026a10ac7c088f7020a233451390b50526425c264858312ca1c3ca32863110d643042d689fb0eae08b47498199080a41342b790d2845b23dc034822d047206844a3815f06020b7c4eb428f826a183c38e86a50856289c5b18965216a3e0415d828f052634c469690970992160c387863510da166c217886305f605346018257056230022b6c615215510ae15d81350b561c7430786a50ada10ac23d85e68b57183c0078569096115b638e80050b4e16ac30786a5057604d42b6859b182211ec51388f713f61ea43a0831b0d120794036877d0c6a289444d8375064a18746ae89d7128e00c433382d90ea2260c19e825b0d1515b638e85a70c1e1a9415d85ad0ada179e3488a268adb04d42b645a78c1e1c7435282bb026a00142d492010b4e42ac86082991eed169e307800f0b3e12c400285a924021c7435281350b4e11ec4fd84050bce16ac74945e78b3e183c0d581a7285516ae15d81351cf20a6474645a78016167c2d483ff0c1e1c7435282bb026a42bc86982991ef51326307871d0d4a0aec09a909b214e0a647b942bb857604d438e860f001e00142d3859d0b46480425889a50e2611ea15dc1350e3a183c007800505761a944d284c90b52167c90084b108f5132638e82bb134a183c3528135000a132415d871d001e269430786a5026a12c42d6856d885211ea264cc110ad211ee98e90bd21b212f47be42bb8b32218c38e85a511d216842cc82ba85371d640cf413588f616642d285a30b42002c9a684b5026a0a6c38e85fb0bde183c00786350c7609e42b68295052e4e9c7ce86a106f613247cc8f9f0b561df403485e70aba3d940c986e30511179e47d875d148516ae007800b064a08b40c98e7d279a3d922b6c47b026a0a6c2fd85ef1f2e0a74895837b0c32449223dc135053611ec9d3912b053a3e5a23dc71d0c1e15b214dc71d08f6183c2d5856d053516ae23d85fb0bf2183c00785ab053e12c22d5c71d08f62694a3284a5a7aa44c425d8f9888f71c742d085a30b4a1664474886305770aec31d429b8c1e003c14d914518f2129425885a508f512962fd85f9053d11ee38e88e90c1e168c2cc847b0c750a6e38e860f053616842d185a50b3218ec474847b85761c0214dc71d134a5194103d3a3226904d638e85830c1e003c002800b026a065c2d285a90b3e16ac352920109620ffc31a863b04f208840d480690112069c10389a5135a0a6c23d84a509723f0c2ae8f6c894b45f42ae907488f7459c3e19082853704d42d4871d0b06065c2d2859f0b56183c352863b044218d413c81a900d202240d382071342223c23d80052402003c25889a521c626cc34389b10c3a24ec102820901be1dbc400862b0c36267a103c00b07fe183c00784b1000a4804103829d052e3eac7d28fa91ece157425b8a1e840f002c1ff860f001e12c414d84a5040e459c14a8fc8840f157410344a59eda0a54835429b9f860a548b042079486287c4ff88a306361c3c23d88691006103c25c8faf1eda4e5418087b50f1605aa09ac13505361c5c10385a10b3218ec25282bb8c1e0c9437d83550575129638b887f040f0a6c38b871d026a26cc103860f0d4a51944d284a504ea179c117855b06ea20e431a89a10c3a187c33389b1133e0934343839f12ea441c11e91829073166c431473d8a660b8c34388328bcf1c744d289b30bf217bc03483bb0c6a08e430e85e6894b1c7409a89a505361c5c4d982070c6e2564252861d044e179e45f89b1020e1a1c3ae455b84ea0532252c71d026a081c6c8899f0bf20bcc0ae804b111e11fc01889a505361c5c4d983210b0618dc4ac861d044e088c4d880df0d0e306c3b7414d864a08ba09ac717040e04d40a6423985e60014005809f013209d40258214829b17e42f7860f047104d614d8717040e1c743078005001609f409a814d05e6) (ReplayFast.packedGroup 6 0x124432986df07c205e4104856d056a50d4861456d8ada42d20bcc179050607d4845417982f200e455b41798016003c0028ab502f12ade4498ab58dde18d2559c03705ea2ac63368626955f22ec01c888a954f3bcc30b8f12806f0bdc17a8407070e0ddc12682eb15522a9c0058aaf0926122c1ec80c907fa2ac401b887c956300e44658aad11752abe0058627078612542468a7b01920ff446588bb10fa2ab6055812a95532304537803909262242553c93303f600fc01c897b0926222a549c9c701a62242548c66d0cad29ae5358e2894ff071c09c4a6b9c660a5c709443f8dc617fa203c6e3026a001417a82f105d60bdc1c38377127629fc36f8a931522251453585f3080e10fc1b8824d0e7624e44aa86471c422a9c7234a6b85ea2a444a286df0dc62a4c53f82f7116a079c178893b05d624f409a800f00160b3c0f085af155a186c4a7874508e62abc09e894b14d614b4546814b0d621dfc3c1895524ea20a42e485d7080225344828aa90aae0d140e04aaf929e251445a893d001e173c2e889550ca604e448286410232406c80082b515192ab600280590bfd2a4654982f105ea24ec37182eb05ee2aac5484a9394fe0bc417a893b0dc6001417582f70a7e152402c8a92955712142438626955340c47f58297202d2a9e14b8e68954b221c0028053128a22d449e800f001604e448280c7023202a46e74a93916a003c09e8a6b151737d46fc82971c0929fe36f82f505ee22d45498a8b128a17cc37382f112760bac49e86e3070e0ddc21f824d0e7624e44aa8647154a189c4a0849514fd2a9649c89450016124c24583d9110e03241fe80ab1e463c4415a8f4a887f101c2f988b503ce24f4007837f06ee18fc913866d0cae14844a791f5242e04e43a28493038e221c185826b25ea24fc92b8b96880f25142f9846d116a079c49e800f06ee04f44a58a6b0b7214b454686b112aa1cec31f866d0cae253c8fa92170e8a124c24580a3110e250c13592f510762114402840b106210fc20380da95271b9c17882f512760bdc45a82eb127a1b8c09a860f001e078454886df152648a409e894b14d62a3435889550b9212cc4f38a99856a2a5e80a84e520312a4e37386e30dbe0bd417b82eb05e224ec5488945026a07842d788b5127a003c1c383770ba2173c09c890512aa04641a28a931282186c4a786530c8240f480d82b520012a4e482803100160f2401d8627110e293405180cb038a09343d0863f10f22f1a548c13503c2183c0f69459116a24f409a800f03c207b42ea85cd12aa04e4532894b151f1ac4546d01f1fe60a5c81f4a8b89121214544c88700762502543c2b7056638d2542c9e909262262541c03d118d27764e289ad05062772540ca81056a29f47124a819c260a546f34a7f8076221a53ec295056a37ca53dc039007e225253cc5cf0df529de299853713d50b8649d899f11d2269401f82e094eb05847ec4a73927207cc4ab4a7185660ad47b04a6f927a00fc4dc4a6d8ba21462535c93d023e252a533c963077225a2532ca65138204644934a658236047c4884a638412378a530c8ef11f20ee44794a5d8212041447b4a5b9f623eec7ab929b1ed1295e05e921693cf3fec80284e51ffd24ce45a81fb11750b8645f82e1133924964ad808911d524764ab808911c924362e881390a3d0bfe17f85c3121922ce17388b2923304d42a089158cda0782486c301121307049fa872491f71d1413487d891eb16f42e18a3a91bf1a3c16e86d28adf00b42b785c70be604d42f881ed0baa1734014800f11be05042d383c5205d237e307800f291e0b2245ec14110ff04ec431c34f254d2106273919c8adf183c00781d510fe48a443188bd0b96175c0e981cf09660b242b782b3138226f44e2884120fe15748c6484185660f442738435210a467418088410cb515be0ea88bd03a621fc2b748bd90fe48a40ea800b01961a2c2f3887f00160754065868b059208c4063827110c6028c2d783d1056624445fd833f0602070c3d088790e4a27341af87310499218e43f922910c521fe0ea800b0b8a17442e780c7019609c443f8351049a22be333865290ff183c38145e78bce40ba431c02d22b91d76016918c83ab183c0ea85c50b9e1d74127865304e6092c1a887028ebb07542e7802d07a2196c4318f3b1e523d2c1e18513047a1d72431c1d50b9e196c01683d1047625fc21d919122da0f0c289875d8b4e0b2438bc2b312ed075601683d124523cec11d81d512fe10ec8c887310cb507561e8802d24523cec11d915d0be2093c90b81d5059240bc15989c10e2e172c488811b02b2230238bd15d07a2183c5fd82fb0e621c0a1edc5831fe5075612788bd0bae075495c865287a30e8c1e888af226e325443343d187b6218c85481350a7a1c5c0f092ed07a221fa38bd12d07b6451c1d185c50eba157401691410a261c5a3aec3a3284a003c00585d10b8a41940ca85cf0b5e218c09a81f1225a0e8c05180c7019609c41a8824d0c7e00b48a08513059240441598911139a2c041a693f523990f6e43183a307b6219a286c60f001e1d721edc1350c1e003c28383db26ca07821edd30d07b614340ab48638746219c43183a3004a00a478f9011026a0f14281838c82af38f4854912d1f460a541d182c920220acc0a2899b02ae2302462cb4d021a093245ec00f0276)))) (q (q (ReplayFast.packedGroup 6 0x11e639f864308f24882565c3f90c752b260f2859706da1dd2260c52f073e1302563c3351e0d2b161f283b28daf0b7436b4ac38dba0782560c6e103c12afe26d83a70ee52af619f81c295771aac3924aab8d2e1ba2554c0a704ba0372547ca8f15522d542c28b569553161c2c68b5a951f16442ca858b180d2a2e08c82d50295237e29888de9507078c23a80a915052a1e24d85b117412a0e2e085e28d4f0a2c36684b50d1e1a9c1cf810b1f6d29ee17b854d02b529be1a981de94d704bc52bc5d703b524ce91d8870921b122c0f04847802a01743a38331013120fe2a682f70dd11f6e35887248f5b11e4331408f8b72023a373c1e70a7220c2368c6b918c119662408658880f16c408d81be85d70b6c36842bd86460d440d841ef9ac64c3c0f784ac841b10d4a07403785ea0bc417582f7001e183c3718407006e08342f985f10b8e17542e985cd150e12cc15e87ad118229bc30d86e68f5b183c36587ad14ca22c409288ce8f5b1eb43ed8039117e236c54788ce8fb722ac44f8a8f111d1eb60188135070e295c07c838d0f5a08240fd8ff313321ac44c347ad93ce3f847fb90030f4f0a5c4d446e78062183c3658135070e23044e689c1138e299401c889114ae03e48d88977071a190c4f382091fdd0af610685f10dc60bac01b85d30c1e1734365800f0b8e12cc17b8a870baa101c09a800505ea0bc4373805300b20f9c52b861b09a2195415e88c1138a27344e08977138e26fc5328643093640d215ec60f0d960af40fd84c912ea26644c38a65151d1b9e37387a714d62bf46fb46e79182266c5328a8a841f152424281e0841b00dc09a82f50dce2aac0f0417994f62a0c43e4095856e47ea03ad11f052e43e201bc179006e1b8c09a800505ea0bc417582f70dce1b7c0f08a87041a01d430d80590f4e17fc4cd4075841a0bdc1758037026a1b9c0f08a8700ea1b7c0bc84070dc60bd41788095041e1e9e3ed92091c0d083e1c3803700ea0bdc17582f105ea1b8c20381790dce1b7c106809501f204d40f082cf06fe23044de89c70f4e02e455d4095a3ea04d40f08a87059e0dfc1c3837707be307c12684c90c821e9c0fd898f04d211cc3d68095041d1eb60fd897514e607cc117891d257603840828a711e451e9e4cd89c712ee09a45ca8845108e1d5c3d6820f03e6256c117808d00d224944dd8319020a16540d1420d82f2101c371800505ea0bc417582f7059e0e1c1bb890d133626f453580590c36271c1348473041a1e9c41f8663172a18fc1268976921b01d401b81350dce078436f8179080e1b8c007800505ea0bac17b838706ee24cc02c83e707be186c554890d09b616aa55cc97f1426190c50c4ab78016100450789dd1e452aa609a81e1156e04d40f08aa90c1e003c32b8ab90b924d6415e420b801e0014005820a857b04d415e4ab98016032c09a860f001e001420084b309a2438c50489830abe02c40954aa9826a183c00785d10bae172c32984b3049a0af626890e3119a28a44c182bd14352a1e00781390ba204f2499c00f01f238a45438df703a604e203ac037026a1b9c0f086df02f2101c371800500160bd417882eb05ee014c03a8e2914d6266c5548a87242e51046fb4075806e04d437381e10c1e002c1bf837700ea2ae406347db950e0ae47254075880e0bac90b807505d6101c90b864105ee0bd4002805302f21b8c17887db133625dc0558ddf1ba60a5c6ec47db8bfe2aa2320c9bd03f625fa264c933118105e601b8407026a0bd417582f70dce07843ed81791182232c43e803d118e186c46a8641242e24cc264464180160e1c1bb80c9018e09342eb86528993485c32b8aaf0c8a02ac7884179806e04d437381e10fb6132420386e3001e0bac17b803914f6224444c86df0c36229455e85cf0ba205e432988ab0272220c90b864102322abc0fd9000957b00e4448860f001e002c914813d113e047c54686b1115617242eb84b3018e279c90b81fb155d144628892288fb70e1c01b803101f21f6c307837f06ee2aec55cc5d715712aee32e800b070e0ddc0658ab7983e093255ac30f0636278a3edc387006e00c407c800b05ee0dfc1bb87db11aa2ad455d8ab701952aee3078ab9839e172c18587028fb71b7c1c38037006203e426484070dc60bd417582f7007e1f6c30d8a6f1572047c08c89ed0ba2245a55cc3c30c1e003c0058ab9019625ec2e881d30b9607ec4f684b313cd2ae61c38377156f199c1264ab580160e1c1bb85d701962ace326824c8fb7183c00789c702f248a409e8a31023e2a343588a4b0b9212cc4f38209056a3f92264c031006e101c09a82f105d60bdc1c388bf099200fc447899f01f215240f087db0c3626ba3edc5af134622fc4cd800f070e0ddc32e826908e605e409e89a9023e1f6c4ba865703f6191480047db8146093405c863f121e198c1a2843fa4ee07120bcc00b070e0ddc2e785d10ca609340654037880e0bc417b8179006e22fc264803f111e124c4cf417985ea1f6c0bc84950c4d05e617b82f105ea05e421f87db05d6266c203838706ee2aa4558824c8fb70bdc17882f502f210fc175899b08da101c2498491111e26bc13387db1553223c4d1800b12ea03240fd80ab1ba91f6e1c38377242e0934051863f0fb505e600280530926016201bc4070dc60bd417582f7155200dc55984930916) (q (ReplayFast.packedGroup 6 0x15dca0e861b0c6d049e09a860f0df647dc00786cb006e1bf41a782c3027615346298b2f022a1aa451d893514a628642de81e30e8231a4185941d07020c34191832712e626d4481859718ca27dc24587ab053e255416c81f3024e28a41d393f109a1319629483b908e23192634c741026a2cbc50c857702fe094c0f0890313ee11b42cb852907723196a0887de98c7246c503890991ea0d344844ab995722a5654a86470c8a292a62fca0b123e28642948bc898a319b46284c5d911602a44bf4c5b819a12242498a85122e27dc577897a98b30fa46af4c5787fa1602629d1f7006e183c37e86cb069e312c31d4b9392aa28a44b98b93136914be29785291435314609a8af71632092c2e38c4d889a0782625c32506fa1df2621c7450e86291a61fc00b08d2314c12a4c3b86be0d4437e4c378b960d4c0c381dc986b173c9f24a639e9e298c7a64c338c8a02ac7624c3183f619147884c2f8e02172437e444187721102616c34f058930a62dc8d870fc106de0db84dd14ca04944604c239206239457788f2983f17e430084309837170c9fb4bf78b3616042f9843085e350a45fb867b0e221a7c178930a8fc307a429487e0983309cc9294a698cce1cea52fc59b0b8a078252cc4e905722702416c82d14d229640588a5e841b3d747a88f4f1eae08347ac4c0f8c324082604d11d03aa4652603cfed0c32408a5ffc59b0b8e34625fcc5b908e21d045644bf7a8ae1c4431b848d0cf61a7ca1482f117ee166c5fc81e10b9251e437e4bf98e2219ec370869e97ef0bc45c0930306aa0c8c33981b097eb1cac7ee4b43968614e4942814897db00548d444ad883212b42a1920097232e4414c82971cf11a0634084b297d73f841ca86191ff12fa602e80e120a12f9e1378357049915ee1ea857a97bf031c9c280c897bb0d749324bb7a1b20a6485843919eae0e447b044bd897a3d7c81284b9206d12f65db8f5b097a408a5eccff11fca0a647a64bb990ea207427c4bb7897612dc7aa413f827e04f407e81dc976b206c3bf4bb397662edc1888bdc97670c7c18d831517652d765ae8bb9062e2f7a5aec31f06362ed23f0c47f0fc12d661dc80a91e750e462728f5a85d70bac923839082530c640944b1b8ebe0c640858b1b02530b6c094475f8d26042c3af4b5596ba2d542c7859116b12d565ae8b550b2e30225aec58d0b2616545ae4ad183c6079c6518ad097af0c1c37e4bcb872e0e6405d8462978b02e49574bc383d220c25e0c6970b4613425dec295053a40725d6cb350bfd2ea639f92208d330cbc34c4ba7936a268c4878aef12e92e7653981f3120e25cc4b18aef86922bba552c105020e2692544c14315122a92299ca711ea5130616489f713d6267c4dc88c713da042408f86b11ec10bae29982ea88ef11dc2c684c08c571cfc68d43af8b1a14bc41588030c55020e11e82411d9d00f6041803f007a0eba252ce511bde12f47344207894a081c8a24b9b9f563ebc25b8fa497333df47e482971f552e4e0f9847a97233a4c9d68eac810f1cfc1a08bc31b4d011602280868d330bc434c82a2971f0d3439247f18fe206825c6c3fd0aea083a154c36f0b8a0aa23cac53d0f292e2e2f986010a352e1e2e78b80970b12340f04b83804a375a5c0c67b27d12dfe0c0806506f6111c6b14b7d80ca0e22550c26315412dee04c931f01352de630c8e3896ef121424980c696eb111c1fe457b878a15ec1e14b7387aa0f7c71c4b71a69e078220dc01908352dbe0168d3496db24cc5f183270369112622c844896d716840f04b698b5207825b3c4531b252c862448b2096cb139424e4b639632196c1398b5296b71854711409d813a18ec912860496af293407c8b4f891e18e25a3c05d23b12d1630091ea967f06dc26e8140967701945e54b39852a459c25c9150966f0c3c1418d9b0fa20c0a59ad0e3041211ea599c261062e0dca572c54b0a8e18042fc83b308612a8e16a811f02910e2e1a882c680c32a8c2348ae50a0201841c543c186460f023c8c105063236b43c8819e96631bb48fb4b2f8b8e120c0f041278d260e440858126965b15243744b2b8b9a10523cbc017262a36043cb92f90a7616842e68c8f03c12ca62a294468fcf12d43f34b2586ea0e041254b23832a063419392cc964302f49ad4b1fa6824aec2e38421003212b464792010a8630440f04b1d85ca0b141ba82a2962f10641e74b13806e0afc3634b1187d20152587c18d14de064a586c381070e0a8a585c0e9018d2c1e914930d03d92c162bc84b094af0d8452b46ff8c0a205c2cf86fe957716ec55d47db8b761f6a57fd27503812bf609781de95f709f417381b095430ea40358aa095ef1cac32a4af588fe2aa2047c471011d0aae0f38591020e0aaa36bc68f0dad2bce05d892095e32c7c01e93aa95df170c058864727ed2bb61798214887f2e540588349087d2bae2399280888311cc3228b951b8611022dac5b5068e1ab4574c72519ca1b520d0c59706420682573c1070b220672221c3d51b2632549a785cd08860dec0f0841707592b962e3846695c729c404a8f4e95bf0a5414c904c95bb131c34191de95b718d4984863895b3185c8ad4ad7803e395a204cbe9185e0bd46308c94870710241c14ad5869e0b1a3e6c47f0a6e00ec16d81050f992b4e97a85590cb12b3e00885d50b9a04ea566c00d17f1) (ReplayFast.packedGroup 6 0x25541a48afb04f6070452580c511561e6c3cf8255014e1204410875b07de036c2b180690b0a30845144203810e47dc093807b088223d40f180370d5204d4307800f000a002c38185c7041e0f1436e81e1165e11b424384890762031412a83ef257e2f04101863904ea08bc917806900620ebc5c7887310ee20043ad92570a0e2ff44c18aa91135141e500882512f90ebe52589f7140e28a43a283ae88f3242423c89d702c223da23cc479179213e6293852f13d911e62c8858d11e1080e47a81e3127e25544a589391282251c4a78943067e14a42c68478810f01ec8fb80370c1e1b2c09a8087022a0b0c1a787030b8e080c2438ac2840701ec8fb81350c1e1b2c01b8087022a0b0c1a787030b8e083ca22408780f6002c1de91f7024e110404380c50146080c34c80370c1e1b2c354813509f2141c98385c7041e189a283c8f503c60d3c18581b102be09dc48481bf136a266452589730f420b641a48745166513e6244827f0dba06c40f0834f0b8e4c1a220c66715ed0ef647a807b024e47dc30786cb0d5204d41db83c50a92083c28385c70e060d3c185815f121228ec4cc834903821e7440e84f90a4e0e9e514869709a9021e8fb812700f6021c1018135001609541d383ff171a189a1d3c8f503c601ec8fb81270d32183c36586a907f21c0c1a7830b02be24244da899914960b641a4874503821e84599863312e5021e243861b078a18b461f407ba3ee049c34c80370c1e1b2c3548135001e002c914807b0e0617642008329069e0c2c161815f022a04ec2a681e1074e196c0658087174e078c47a89091432266479183490162070493a87a1077a255416c84410c5e25cc5ce8c751665110616c8a19133202c41a4865b157227441488f00877b196c1a781b104ae2b5457d897315720c5c6468aef1e01021e00580cb0cb60d3c161811503621004914892b124e24d448f890f0b62242c0438f230696191c4828ad515f609ec483892d11060c5c0f480ab016a0a3478043a78016020420880c71632093a043c91f126a11b412b800b0cb6032c485834b0c8e1c9443b875b24ae021c44180ab01ba3c040fac2091e21021e13f8c5b181624b203dd22923ee049c34c860f0d961aa4007800500161bcc03d833906f20d5c32d80cb03ea51fc4938935123e243c48585bb0e4a191c43b9257074e241412d80871b462dbc645823b1aa50e9e30e8b95125907d632d803711ea07d410a80310c42187455c83a7171e21d443b88790fd6495c3d083bd12fe27a4509847d17a50ef61de898712f614a423880a0877b0ef45ca89de874f23d451d8a19133227dc52580b1088107d647a81e30cb61a641d389e5143226d44aa899904b602c40fa8da724ea2af40af816116c7181448141f583ea31d21d3c1e30e7e2e3c43c886f0f420e9c55f80b10c8e0ef47808f111e4a267449f8291040a2bbe14687d8957f25d449c8bb904d209844c7862f12ad0ef60588647157a3c6c1808f24874f27544d1894512fe096c6d3407b824e1bcc8fb8699006e183c36586a9058604541d3807b03c623d41de8abf0e7e0d345c7887910de1e840e280a316c6093c6118ba7066a06c412b8bb915de27546d38944977325e46d38938957f1aa400589e5143226d44818955067e0c3c19a82d913a218bc20889731332032c5ce80b1042e3bd24e8ca1903c62c6452588fb24ea071405180b1049e26621dec07b024e47dc01b860f0d96002c4e889e51432240c19a81b115f609d41378b19157225cc4cc80cb01620ef24e8c8f50c1e1b2c01b82c3022a1aa41a68b8f10ee21e492b87a1038a028c5af8c23066a06c457d825704f62ae433088a50152284a03dd1f7024e1a6401b860f0d961aa40078005001651fc493893511ba247c48783410b760cd439281b110de01ec4828afb04ea09bc13d8b19120e032c55c890b110602ac1dec2171e3501ee12b873f0682369c0f4807b110609fc49643a7801e183c36591f7006e0b0c09d8115024e1bcc354800500160e9c1de8c530b762afc4e886a9069a2e3c0b0887913aa1e8457781c512f2028c5b1824e957f1aa408a8c530b760e9c007813b23ee183c3658005001624244e8d47f06821c9443b875b123e002c6af8d91006201344828883018e11d41338b63049e0374055890a877b1aa409386f30c1e1b2c8fb8037058604541d3800f0276153409a8a3b126a28641de852714521a5c55f8d5e877b1bcc4f28161067e183c36591f7006e0b0c08a8a3b0b7a07043ce881d0d520ef427c43a7874e28ec49a89e5143227dc2de833f02c20ee429481c10bbf13e440e879c874f177c62983a713a22ee448b4c53924e27645dcc16112110e9e0078005001614a41d3947f123e0d041dc8bb90e490e9e2948909171e058443a89d5103a0ee427c4127a3ee00dc30786cb0d5204d400786fd0df60d3c1618115027615346298b2f024e31a41d385df18d6317c4fa8a391262285c29483b917722e3a635c8dd11f2177c53088ef171e14a45dc4c6982fe51f22efc5db0bbd317e09381350c1e1bec8fb800f0d9600dc37e834f058604ec2a68c53165e1aa42cb83a718d2177e2ef85bb0b7e317c4f64c69a3ee183c37e86fb0d960d3c0078037058604ec2a68c53026a2cbc1d3859706420794093873f022a1aa43d58b8f266221ca3d5c927123e319448b43a784a6))) (q (ReplayFast.packedGroup 6 0x25e43d080ad0389081603d820485ff009c0e2420587a2450c1d182051e3e355c4334205804a0e8a093c08711ea01ec307800f024e0c9437e8341028227344e089b7069a2e3c439887910f621bc3e887a105fe06dc934899b061e113c10281b90609113e4db82ff036e49a44cd830f069a1cfc0f183011602028c93382cf05e6485c6008235157d0bfe17f90108683183c19287030aa21bf409384b5010e01ec00782c9022a1a2c09d82e90a8e0b14555841106720d041a5886706020ef64f28979047a08ec60d434ba132185c3889122868323d40f18909038228ec4cc89e514a21e6c3ce92750e8614ac3e891f1103a13d424f88150f8e0a1418782dd0fb20c143698233052e4262192c07b001e22f4093808700f605fc093807b0592021c4e081b724d2266c0149099052a3e52102c00f07a23c7c8a192bf1aae451c273914082ff23d416489cd171e21e43d0834d200a404448481c502be028c11d820512ed049e04381e300f6003c156834502820d0451d8125200a0abc1a5817f02be0c944b983bd151a049c4da43bda0223fcc1118ce90d0a1c44529831f252a1c22192d011200a002c192941d06ee0de41a8822f133207ec11d89551dba2f8410a417f947623d47ef81c10f361e746c391f1077a1a140bf8697089e29420bfc60f0df6294c0bf803512050ef62d68ff28697183c37e89e505060d2c4da434191ea183c5c7887523e20ef480290111fe60d0415782ff0dfa276430b903f0d2e2784227c52b0da50ef608c81250566233c84c9269088a26a21a0c8f5171e21e43d08345200a40447f98909038a057c051823b024e08142228974840b0d44592830a824f0c8c18583770541021e03d8927126a021c4918127059224441a386b10fb621d43c183bd068208144588a650a5a0b54551814b200a3fcc1048295120a243c1769478840b01ec49a80871246049c1de8341124e0b2448883470fb621ec358873f24d2243c22782c912220b4467390051fe60a4460090110466088c102890b120e2414179838a889f249c16489110d620acc84c8445852a2b8a1a0c2fb124e0b2448883470fb621e4358873f0b76003c6bf901f14ca22c42a3844122ba139c2708341251e4afc8ee829f20da458c2a886f308da1e349ae8930888343f409a930d245207842b7844f22c50ef6493893500f6049c1648911068e1f6c43d86b1010e248c39f860f001e001400586fd28fe0ef453288b124d2243c18782d1050635fc87e912d216e300412b8223040a241c482862f15da012c496826b1105104609a863c877b003c005800528fe0b24488901f0506243c1a5c69d054d049e0438923126a1cfc49385bb00f6183c00780050016045434581410276242c15682e90a8e0d2c61686fd0e0651fc5558551125e1aac2958abb10ea21ec8f8881d09ea049c87e912d047a085c8b68907075f18bc32a4127893e20543e3828505ba0c3c3698d33052e300484c82332151021e49a892700f6183c00784b5095e049c04387031256126c1a0887f05910d06493800f028224443589169223a0acc81c4127926a249c03d860f001e1bf44988127006e30b40a089110d620d04342869326e6243a1a0c4b50c1e0d04a3c86a4824f24c425a89270c1e003c34f892f0d0e1aac093834110c605021a0d16f22460b2481f82b31221049e007813b11620b24532903e810f003c30784b5095e249c293893500f6001400586f328fe0d04043892f0d562aec43a91f10f06237c4878127027622c41648a6514220b8c81c84bb0291049e25a82ba810f24d4007892700f6049c35880871221049e34c890f001e002c00286f328fe183c25a84af124e01ec093814112220a0c80f916914ca139c458915d074f4c5453d4127801e01ec043c2c902760206388883e80f7183c007800500161aa436591f7006e049c03d8081124e24d42dd873f010e248c29383a70de651fc1a0872510f21b742e38135165e078448d846d091216345e18882874f149c49a85bb0c1e1c0c4958329069e0c2c2c2849b0586057c2b08115173e208a043c07b024e47dc09a800f0d2e1514043868109a9021e2a28697026a00142e38b2f041e07841d89360810301ec09391f7006e183c36586a9026a1844007808706ae0b0c08a813b0a9a02041d783a70b8e2cbc0f08203077a28a4901815f12110ef6007813b006e1a5c69043a78d52183c36591f7006e049c03d8087001e0d5c161813b0a9a02041d78115026a1c0c34083290616057c48483a681030d5c1618115026a183c23681e10b8e1c0c194830b010210440af89091496120445543af8c1e1b2c8fb8037010e0d5c161811503c6049c35483af0e060ca4185841102be242451d8a451496149c2c28745150d0ebe007860f096a12bc8fb86cb006e021c1ab82c30276153408a88f503c601ec09386a9026a1bcc2e38b2f03c2121c101858102be24246318a3b13ca292c2c68527067e1d142fe4203888a111c127408791ea01ec8fb81270d3200dc30786cb0d5204d400780050016021c1ba8381061a0cd419482c30e06045409d85c70a9a083c0f08b2f078a11b42448c51018a095495f807f08f227944da890314520cfc0b08591021612fa043c8f500f6049c8fb80370c1e1b2c354800f0016110404382030de60d3c18582c30362057c0c6811504ae0ef44848a451332) (q (ReplayFast.packedGroup 6 0x1c0c19c8375074e0204007813b08f2045447a84e108820a8422c830f0a0e057c990452f8c5e1892283c1c119c20c12220c4e1001e002c0c5844102c2240c35588fe89c3279435589e0888341842729062874f01ec0b7800f059204ec174860f185a1bf438883a6882351343ec43a780f605bc164800f088105be056812106060e8c15a808700f604d4307800f02820ef41a08037082215143748aab0d361bf437d899b051e12fc1d3928f02de4d9c0db88c111d604147a844bf89ca13a480544118c1e003c25789bf074e1394274849b20160a3c4e243a7a01a13c40db83a722750c0e0568121010e01ec18182c9077a0d0425f84e10d62104438882c9077a0d0427086b10a0e0a2c2088685006e04d430786fb0d4a272c2a28159256a06dc46088eb006a491c6d645078d620ef41a0803728f2266a270c2c9077a0d0401b860f001e273415a82b7088a26d49b986990d361bec257828f13cd11162228fe0897f048403d830305920ef41a080ad0c1e1bf434c84bf139a279414189b4897f048403d830305920ef41a0860f0e060a3c37e8699010e003c35884110d2e12bc6a2844f859226fc4cd81b7118204241c84411806e0b24307800f000a20fc3748b2d036e15141d984af097a26fa181c07b0c1e003c0a0813b05d230b437e871106050f4e4f28999042e25ca181c07b001e050409d82e9058a0de419c8c2d0d1604540568121010e23d40f1883f163a1164181821508221cfc35589e11326254418083d28823078c4f2899914a22554180874307a7096c57f8da68607048403d800f027620fc0a08b1d08b20ba43078c2d0e0611e40568303041e13941e8c3d1052a0a5c7df43d1a7ba3de2181c00f02760544208420f97322edc14a8b98815b048403d800f015a083c2728303028204ec1748c2d07a20f4c58e844f2162459c7d5829d08b326d435589b0889f003c03d8121015a083c181814107a6110609d82e90c1e30b4381816908230a7c307800f027605a4257800526b2045c1f1927e87a701ec09080ad041e0c0c007813b02820ba4616860f0e221bf21e8c60f01021bf2181c4f102fd083e0568121010e01ec307820f05920c0c1e283bd068200dc14793e916590ef635586af13990d0652886b113910c0e1649015059a06dc4e686ab1a8a2722107c0ad024201ec307800f0d16050409d82e9185a1bf43818479041e266435580811325083e8799127026a08f411d91591e42196c22f844d03c2054494e40ad8242021c03d860f001e02b4107868b028204ec4c382e9185a1bf438189d908f2449c8798217047a25a41d79158841f28ec09a860f0592270435682cd146a0f14914828f006e152430d820f0df62aac1c68a31262a116434c8a1b049e056c4d48987119e190c08c81091eb90b3680a82b921e50a3e1e28549082105fe0168ff6824f183c007800502fe04ea056ca3b0242021c03d860f001e00140568127027605a40bfc5470a9605442a682bb14360ecc14789a90d462eb44a54127800a0b244e086ad146a15142a68549119e0ecc08c8123a02618647f240ad824201ec09180ad0d160b244e08027251a3c22056c1231476048404388f500f6261c056834d1e2a3c2411e8bc710f21e840e2811505720b32056c087015a261a091c07b026a183c007800b0246032c062848903c200b401585c729223fda091c08714760d3439f812111ea078c03d860f0d160b244e086ad146a00dc37486850e220bc45c086fd147230ec34d8c69135223e41688319006a2184436886f18021c9c12b863f04990486043807b001e048c0938141203e04840bf4205892a194a0bfc12300f6003c0938141203e021c4e081b702fe41b4947916909ce45741e2854b088105fe03d80870246049c0078141203e05fc4e689c1036e183c0af81bf11d6058c4e286f308f2272c8ae859709ce13845e4916908da05a414f41bf826a4d9a0bfc9c1036e183c37e8703136e11e48ae84e722d24a3c83681610c0a23aa093c07b024644b487e80870c1e003c16481150d1604ec1748c2d058a1bf419c812702be0ef40b0868b022a44b487e88f516c62e3c43c87a1038a08ec30288e4824f003c164813b05d20b141ba8339185a045447a8909038227943cd82a10fa226d418783028247021c03d800f037e049c45e82c91382048c0bf4127810e01ec093800f055a05040908204864b15bc81941bf80f6003c0938087037e0ab40a0832513b2049410243258506081408c8125119e26a46a282ba840b00142d38ff30766160a0dfc60f0dfa01ec1a081bf21aa1c4430b919a837f01ec093860f0e0608141a083d10aa2021c47a8135064a0f4c2b781bf0f8a0a14145844f1f064f6487086a3005a43341e2820f245111e61e2854b0821113e47a860f0e0615440df87c5050a0a5414b82f11fa106fe40984a1093e00a4012802d0a4e177c0df43d380f6049c84c861705e2448a1e8c00f0c1e12bc8ca800f0c1e12bc86d83d10c3246021e8d11d0ade001490083b304a60f4c3ae43418c1e1c0c2bf8205010e01ec192905d068200a411d89091fbe1a2c4cc43418c1e1c0c2bf807b001e049c257908520ba08142a8808711ea002c7788d5720fe0d0455e87a110f22e3c4e682c90d16032c4cc8457047a421a1a0c9e5153a2422192c8f5060226dc4f282c9069a2e3c08a868b10f2) (ReplayFast.packedGroup 6 0x2fa079c03108da28d43a1892703c60bec19f830105fa085c4b4930b13520b7409081b104ae03cc3b0889f0eb62aa2090c9a9146a183c007800b06660cc451c86a103161a2456f8f6c815b02b41264087814608fc12789868103249c03d860f0242021c39782c313821b1c0b78080846b03a40624233a2523c5210ec23d1e4902b607980050016093c1378b7700ad0206090807b010e1cbc16189c10e56249c04089d9067e02b48038fe51fee406c11e8987049a1d44137827104e625a44a5889f1462089416980d4815b021c090807b0e5e0b0c4e0808113b2249c14189a9015a0584a1188f8815b021c090807b0e5e0b0c04089d913820a0c4d4800f001602b41198fd6815b02044ec860f010e048403d872f05861b1c4e0828313521a64380828f0e56003c00580ad2846062c5fa823d118a261a056c5511faa3fec800928f0afe3ffc7fe84a1086a46b2043c12101022764007800b059227040568a35043a021c14189a902fe0c0411a8233a846062a0bfc3a3056a4042043c081015a28d4043821d051e05fc80a421d859208720b7c11902dd021e16489c113b2249c007800b145a0654043830304d102b616489c1024202044ec892700f6003c0058233015a1bb45168195010e0c0e0b393e2815b1b3416489c113b2183c51c830313521a84141868901590c0e51c89270592270408c88cf0d9a2764307800f001649a4a118a1b0d3e062c47c868702c24f8c8354233824202044ec892700f6003c00582690dda0c0c1199423031629d447c423394721b34307823313510c0e16489c113b2249c007800b050626a4a11818b11f2058411a4269859227044ec8927001e002c5168195010e059c11acfd5056a3f7a090c9270102276419f81e300f60ddc1c382cf006e28d409088cf046a26a4176894b04d20c0c188831512d214bc51c426984b609a44c38ab314610c0e29c87431802216c99582a6846b04844678037146a1d0c1c38377124e02044ec833f00f60c3c11a82c905ce1aa4395894b049a261c12d91f2846b0a2c09088cf006e28d404089d900f6183c4e08a650d8e0a0c04386ed147208ce35092d6824300dc51a808113b201ec30782e905de270436389a90506021c3768a390d421a2480e80ada1f60ae48b7408793b2249c007800b145a06540b3906d1fb20ae4829408180f61bbc51c8081024202b453288cf046600dc17780868467020403d86ef147204840568a65119e1a149b989a90d26499c50d41218242249c03d83550dee28b40b185b70dde28e42c48233146a00dc16189c1068a51e44d4831b05a202fa119c1210102249c03d83550dee28b40b185b70dde28e42c48233138229941a282d7119e0c0c05f830d06360a844d440bf8e82078c387886110da49d460081c304ae028c11a80be86071d040f182ef05e626a44a5831b0e1e218443692751802070c12d82610146261c5ed896884671bbc51c874106aa078c1648c5505860b9c354872b0782093416782e9129626a44c388cf06360d2412d8bf314210486040807b06aa1bdc51686ef147216240908233146a0bfc4e08c5505860f0416782e91352233c18d853926590bfe1d1860f055a0acc15c86c7225908ce01b82c3043b29940b7cd45119d04861d18081124e01ec1aa86f7145a058c3778a39026a183c05689c114ca0acc15c88cf20be44b418386c70e5a00dc2a68a7b036207841f482110cee189a056c2c918aa1aec1e08087946a1a244d44081924e01ec1aa86f7145a058c3778a39001e183c25982fb0016020480690071fc63f5c0c680ad0d0a021a056c60f201e02b44e082c90d76517a056d00f200e0e8c30782ad056a47448084081924e01ec1aa86f7145a058c3778a39015a02044e086850241058e0af816306160c9c47c4121868a16dc2c481c10f36361c383408180f6249c05689c101023f9430b901c815b1bdc51686ef147216241aa81e30c1e0b2462a82c30d761cac1e0824d059e28d44d486a1130e1a2418d834902de400a040c345055a1bdc51686ef147216241aa81e3010202b41578121054e26a4546831b0e561a440b7c7410e1e40ec436823d1802261c12b824c824316dc51c858905f61a1409089a906460c2c0af81c1050e1e6c3e08d87234a1c3c18f821c82431a1451c874103c6183c145831b0d421c3c01b886110da49d460081c504ae08cc05180bf83622c944c340ad8c1e401436380370db23f8480193730f4d02061a2800f0c1e1bdc25986ef14720bec15a8fe11ffe02048018087852e46f44d487c526e6204c01b849d0d0e28d2040c00f0c1e1bdc2598fff145a16dc3778a390b120bec09a868501020a2c18d86a50d421c3c2a28861160e49d417f8ffa81030a1c3e28813093a12d4178407b8c1e003c03d8121015a020451d80870592270415a82b70d5a28d401b80bf13521a6437e86fb05f64dcc2a8869b095e3ffc8e48286817f0b244e082b7056a1112043c0bf010e020451d834d015a23d403d860f001e045434581410276261c1748c2d0dfa27641808217038225a43d0862f10f228c43218726817f021c0408a3b069a048405688f500f6183c00783a3056a2704164811502760ba461682c50e0627641ba80bf13520c3c283815f02c24c8447c40bf85d202fc16240818242021c03d860f001e0c0c0b782c902760ba461682c50dfa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a3c8ee84af0aa21bb437b816b024e13c427784e302fe0e441669069122226dc0b088ea87230adc4e58741159223aa0bfd32106fe499a0b5c6a908da05fc1c883a31ff63f546618ff71fc2137c27581f706021e2c4f18ac902d50e4615a8fe50722108c30c9012872319c431a42378906121c31a417f8592002c48889b702fe26f4968848912ee224406280a71da105fe488833f02fe3b44058839082ff24442de800b01462ddc0e289b90f3a14a41dc881d09e504ae35482c902364c34040807b001608e4134891102fe04ac27284bf046e26f41d380c70196123c24a80e515b50e9e76a823b072302a44bb889106be520a11bc2c900164b442448977018a08ec76a412b84720b24005900d205604ac4dc83b9137a4b442448977018a08ec76c412b9222002c5bb8493090a04ac76c417f9222046c9868081000a002c52c84f1218e18648b9842307622ddc24984851e6a04ae44880a91379046e040807b0c1e003c002811b028205fc09583c5046e15340b485470d8e0ecc11c82fd060a2964278834da18e0c9630c9172860b183c0078169047209a4002854707661534182802d20550c164df860f09ca126c81089c5096e1bb434f902c85fb183c2a686c7001e05a41e28239000a151c1d98029203e3fcc81c902707220aec25c8295134908e64f382fd2226139c88e423782560f14007811b0282020403d81350c1e002c0f081ed0e5a172439a873109660fb411a80cb046e279c11c82fd89d213c488642398472302211bc00b026a01ec0f681e10e6a1cc411a80cb0b920fb4007860f09661cb409583c5023605040408237064a15bc60484e7231108de007860f00f604d40f085c9096607b409583c5023605040408269122208dc4de4269856a0ae454b4237801604d403d81ed03c21cd43988235019617241f6800f0c1e12cc09583c5023605040408f23056a26e44bb8237077202c452c8f34825705fc007811b0282020403d81350016152c0b78b0703c207b439685c90e6a1cc41f68235019609a448889bd12ee02c4095823705fa29642788f3485fb15bc7a142698466049448f8f2305660adca01823989ce444a119c9e71532169a0bfc07b026a05fc1e283dd160d05fe03d811b036e0204093800f028209a417e8269046608e4311807b023606dc0408127001e05041a6817f13ce0c147fd434d846608e4311807b023606dc0408127001e050480f9015152e0c1611692bf0c964a5a0bfc2b502fe40bc11692d10c96264c11e903c85fb1abc2f342698466020408d8127001e050403d860f1182272413491dd095e1bb414f89cb098a0a9c4cd8bd90d122ef43b142698236230411989c905c6020429689110b7a08e44dc86290c4609f403d81b7024e003c0a089e7046e17c42a78269137a4b4432589770e7611a41a48377014608540e28031164e1e72134c3b91fd2185c81684cd181d08de09a81e103da08da11cc23300f6046c0db8081024e003c0a08135000a05bc13486ed0dee17240f085250a862b1411c88c1139226fc4e589b705c60c542c787e48473183c34f89e7051e08e417e8c39096e0ad4813428fa03a0ad481f42698102046c093807b036e003c0a0816f13ce08cc09a800500160a3c1f68543158a09a417e82390936290435783da8473289411c86af0b0509a613489c4851f279c09a800b0b4e2a5c15a8911138a0a3c0f692d10ba64a5c32584630a860fac31280c5089e0bb4181c27b04290bf681c82b520310a3e4f38135000a08dc0f08543158a09a64df849b180d08de4de891100161cd4398823512ee032c05880831db508d60058234846701ec08d81b70102049c00781410e3e04d4307800b0d9a087458381e103da16bc2e487350e6212cc1f689e7064a2a5c15a89110d6a26f44e2884d11821f1c11989b90c36271c21f8977046b09341278271018d08ce0f184710a520ee466a902b201640a401292110aa617d4203421d8c1e003c00285490a8a2b1437083c5095e0e4415384bd134a2ef45ec41b7826a183c3968ac30d8d05be00791dd0a1a0a7a093c1b714ca22c208dc08100f604d4007835b024e0e1c01b82e705ca0ba409d82c90e5a1cac0f0824d02361434314411b8c1e3414314854307d61a8c08d84bd134a251c5ec8bbd14c5046e0b7821d08f6438c103823d094a0824482811b11690876491811b119905be485811b1175049e03d835b026a003c16182c502761cb435d81e1017f152ca4c408180f604d4307800f0102050409d835b05d20b1439680bf03c205a409340bf80f6003c040814106b604ec17482c50d7602fc0de816f042906f631484910c4905be1c08afb04ea058ea4d8638817f01ec007808102820d6c09d82e9058a1cac0568987017e03cc090c12102c608747844163847608fc87c412184660e8a079c00b046902fe03d800f010205041ad813b05d20b1439580ad130e1aec51a8115124e183c05f812113b2058c0af816111f2181451c942328be03ca0b1c3a30692058c4d482a1065a0a9c186832f11f21a141828a390faa00d20b1c3490e86078c16e830f060a1f4c3e787a10fb208dc0de4121946a183c377939b14721a84079c9a90d124e9c85340bf924e01ec007808102820d6c09d82e9058a1cac056898706921aec51a80f313b21bbc37b939b147228b44d4858906361a242db816305ba) (ReplayFast.packedGroup 6 0x1aec02880dd01e6020c050816b84de0932050c483001604b412a876f2609020e11a812d0106247c4bf8a130e8a097c0508899014e03367678ecd047a3b6a050c9bd12fe0d0c0f180cd04f62a1410a81b10a5200c4025830d11962a2c16a8b14810708d4096846d0106056c249827b042a06c4018804b061a05ac058897712f622ec29480a10f0e2a2a0b5c911121624b4458834304be19140f382d52389056e0ad890b0156220a041c00b1daa3b3476d83b9086a020c76b897b024b122c1fe40f382364c34021811700f61cbc39586bb00a2037400280f3024a4db20adc0b10152222a092c043022e046c986807b0e561aec028872f01ba4b72079ca7b25ba002c3138b77090a122c12783fd024a056c0b580f300722abc44c8645114903ce6fb8dfd01e637fa0b5c4c9105a3b320add0011fde08247014125849e2414443894f128a24e432280a91db503760058487091a1254248823507fa02b453d861d01ba05e46fb8dfd1bfe380c079c4350c81037654488b4815b125400286c880a301ec08b86bb0e561cbc021811b261a02040938a7b006202b4079815b00a2012c30e81251216245c441892d0a52037448f8645077202ac79b40dd8e8a09740f4846d001e0014005848304aa246c98286ed0dee24c4a3f8593062a1c34434886b0eb6495c41880dd0f5a13b4232412588da002c0f185bd024a25dc4e389b911221d1429480a715ea1db43ad8805105605ac4de848304aa26ec98285930dda272a0b5c645011d056e079803108da0014166815b02d604944bb89c70382015c4dc84890a5226f40508d8f172907062498485112226f405381978c8a2b4a0b5c00b1222242c0fd8627092612142458883123e0ff4556415b800a12542488056822f010c08d807b0c1e045c0b581c1008604ac08d930d0c0202041648127037a0bcc0ad803100a2012c0cb812513722244311848716b226f20cbc197122224bc48b82d70c4611b4243891f06d70ee43f6416b8086046c2f9807b001605aa166c93d024a24120b5cb77025a0d7c0b5864d0c450706021812b02364c342f38043023601ec30781178e5e045a0bfd011200a08ec76e416b8c1e1cec1268c550d8d04b600580c50912032a08bc6c705860b9c0de40438256046c986860108da020403d81350c1e003c08a814102760d6c17482c50e561aec08b84b300861c0409694790e821a840b5892b148226b40f185bd0a56359c42c88310b1e135450f416b8c0211b42c4816b038214ac293817e8383078c2c485b10e8204d44148a8723e205fc6b384d5134905fe09a84d5144905ae497890f0a560c6c6b386891839010e1ad86ef0e0a526c005800f032a4c142368005046a032c0b58495092218bc04d80431256283c4f788a313fe25ac1dc80a900de39ba021c00b01960704021892f1236245c48f88830e86161c0f48c648087065c021874313c208b40b38cfc82d70704005800f032a4c14236817f092605ac2958a41125e27844c98a151406291c0b383f10c8a42020b5cc430016003c0ca816b0016032c021891b123e24b4441890b07e2094e32280ab1e7d05fe621800b019607040078195032e05ac021891b122e247c496890b0b0e0fc43228dab18c9010e0f1804313aa27e40b3833f0b0e17f2021c1e302fe25e44be81670085065e295852913e505fe0f183490162178c77585570aaa3cf20b5c92b141e28fc21f898a825b1804236860f0e02290c52794790b621d0c29586a1025a120c246823502fd04b649881e3026a28142c38a8709aa289a08bc07b001e05041ad813b05d20b1435d872b022a04ac08d85f3010204d400586ed0dee045c0b58253025a065c0c58581046e0ff2129c2cd0c0217cc23682530906123424782350382310c0bf836b1246220c2c781e90f550dae0f183a706d628841c88a12874f27ac4bd89e9112a163c1a48a8286d7078c1b5898312fe0e462c78c6486d7078c1a4843f141222642c780a70bc505fe4988a17149210fc4ca412d859a003c0a0813b05d211b40968931144e24045278a0503c616f42c694230e8620a44d991f111bd04b6166800f028204ec174817f025a16f449788dd284615ac487412d801e050409d82e9022a17cc2368135001604b40af85810e0a0ff21b2c4850c4504b6307869f025a478431d412d82fe04b40f1836b125e248c4878d670d0e3072166c52b0a4e28920e0c5bd0b72247a096c74102fe17b44148831025a47c443581c1125e359c48741c183820d9419f87c90e1d05fe2c7859313f505ae30085f3026a183c007800b02d616040c5945f09a905ae3008135000a002c5a484d2822f01ec37b86ed001e05041ad813b05d20b1435d872b022a04ac08d808109324a3c95f8db702d605fc08b88dd1202078c2de88ff0e8611b427a881b0fbe164ca4d88f0822f003c09a860f000a002ca2f8117035e4d84077842516f505fe09a8005001614ac29488ff13e6124c2458b7b035d05ae08a930d08da003c0b5817f0b7a058419f81c10f361e746c3881d09ea14ac2948a4f13e600d408b868507c64d820bfc1e508da24bc49887430a56165c5d085b9123e120c243848904aa246c4968883014601b4069416b83ca244c4f089e30b7a1d0c2958597174104ae03d800f0d5204ac0a088b9027504ae354811b261a11b4040807b0c1e003c164812b0932)) (q (ReplayFast.packedGroup 6 0x1b1c34c8037015a1cac300800504a605943a88333019206c4242827500ae05720b2c40f0c72120c4798899142627544de8a0f13460794131874502ca05fa207c96d12b6238c4ae888912b225ac3a2826b067607940b28b3684a7010c1b085f3001e002c09586ed0dde03040c980b325b6183c01a86c7006e1cac300800508660324126826f26da0572037c06f00d6103a037c88100de23c2060c00b02561bb4982800f0c1e12cc01a86c70d321bbc01b80ad0e56010c1b0930d066a06c412b843f049e4b6c12a815f156e11043a280c104ee109414d8f230c66111422781e903821d9c1f88253130e149c4c1444f91220a0c44944459352223c4d089a50a4e0a060f48766818302b409586ef0c1e00d43638699006e010c1b083350362095c00586ed260a4c34395843f04aa4b6c0af800f0966093c55b828104f61094310844108da030214dc89903d20a6a220c2551426271c4ef89af05063c8a060c7450cca20ec92b881f018211044d240c18b0a13e422281e90bc2030444f4445853616cc41544419136275c4df81e9172d0a0601b8361066a06c496e8280887f183c01a86c7006e010c1b0812b066a06c409a80eb036a0014213837d0139109630080051782323c1f08423092d04ae01a872b00860d84095836d25b6109409a843f01ca06ba21fc135000a002c21f809b035d10fe09a800b090603241268381102d1096021836d026a46da1b6c60f02ea0db2207c897080f1e8c0388888874f09d4313412b815a04ac2458634825708dc0954197911200ec45b412b815a04ac09fc48f0c6904ae0218361006a1cac056813f0016032496d815f0086002c1b080350e5602b409f80c925b64a3c30786c7006e18042368135025600c420381b1061a1b6415384d5074e065a205c0df04d609744c74197910223cc47e88e50156065a1d3c00b01920e9c52488a9142e265440c8c32874f1d043ba859710d221ac6c392570eae067c40388251462229450983a713e1101e002821100ad0e9e2dc87e0827f1d4431b412b8c1e00d4363803700860d8430085f300160324490815d027d02b601a872b00860d8430085f30c1e002c2438495010203244908677059a04ac363813f015a0572095c00b092a121c1b0872b010203242f986bb15fa04aa166c60f162504ae24a800509220154047c21503790206139824c806b010c2f993e70cda010c1b085f327ce00d401b83870102028c2034081806a00dc0408a47011e0dfc1c385f300864f9c31f812b12de08bc0348be4825700d401b8081148e023c02185f327ce18fc095949b140504ae0378be48103010c1b085f327ce0284300800f074e100c207844d092e02042b991dc810300d4047812b108a102c1d3840f014610fc2f9804327ce03cc226840303d200dc62180810c7e18042368425088201a41d58a13059a16e408b444188062b6a21fc37f070e28c41d5806900de08bc4b44425826a14ac29884d51435103e02183610be64f9c01a8037070e101e12583650cad0e9e0958845011e07a401a803718860204300846d026a183c00783a713fa14ac31a86ed096627fc2d888310b0a13544fd43a7806e526a1b6c1730e0104ae04780430be64f9c31f812b25ea28c2095c08f008617cc9f380350a5604ac31f92f5006e526c500412b811e00d401b8c43008617cc9f3808106fe0e1c31f812b08064bd4166c76f147d04ae20181e908da183c00785510b62161c259882b100650b42c3860108da04d497a896d045e01a4207840d073a0fc42688a13144212141cf89f0811f00d402183610be64f9c050837f070e18fc300846d113e22940478889045e0eec31a88970dda228c2d885870256211432f412b806e229c621846d0dce21f417981bc811f229431f846d0442099431c86630906122c41d86571132225440292170146023a050c495025502062f9804327ce19a40404083823e08ca040c0350102003c30786ed096600dc30086250c460bb41f093ee810300d401b860f0d420bb40de40358be6010c9f3863f06c2003c162866d02560e44342808125b602cc051844d01ba06c40418715074e11b42458627042a00c401a8c050c6d00d605082cd114a22044548899112a1d140f28597006a16e4294836c859b2b4c47e8a49142627c42cb80350e8230a2040c5f300864f9c1b0866d02560b34241848b2936195c313826f0496071c04042cd8be6010c9f3839106c219b416683ed03621c5431a43ed84da09d4548848515610e9e62c8496838326ec50089d303822682166c5f300860b349f343918cda180437491f50c4a020c242826f0cad0b3633686388257122409580b90cad01ee475807b13950a6e4de8a1313aa268c0e0c74502ff0cec59b412b8912520c32b4127a4ae4bd208dc2b12651045e2fb8587101103ce226800b0192125432b40dd889a002c12380eb01910286518889f14724bd447c883d1b0e00d2041c66d0c4a188c1f482148103001431382151a8a015203dc0350b2e0a6a028c8ed11d223ac530828322b9010e03d808102364c340958043022e00dc02882c9010635140934083a05e020c0968edd02fe242c0508487092a3172050cff3000a028464785828143195c4bf843d2079020e2f9835f25a21cec04185a71561020e005826f042a2c2c1254051822e00dc021811b261a020403d872f0e56) (q (ReplayFast.packedGroup 6 0x259410b898289c726c445f89b3134a1cf447441bb806a010c09a850703761c4417880cf0a86175c0f041bb854e06ea213cd230e7506ee28384e3251e057c01b838706ee00d4021813505f2109c0f085430a52101c2938959134a06ec1038173133a085c4ba824d049637040e382c88a4f155c9d0803509c6141c09a8043006e0be421381e10a52101c00285430a4a4a3c0af800b0ac20d940ba836d0ade026c31c87690a4e233451289fb1412287c0f384de8a4f1494651852d12a2252c4a689430a4e25122b7c62d0c4900e646689470072226a2b0c557006a138c2838135008600dc17c842703c214a420380050a861494947800b012e15840e380b9059247dc39582530a662d7423c4561870e0fac5ab4557806a138c2838135008600dc17c842703c214a42038543251e057c1bf83870c1e06d40dd84650aae10c431d82530d860b240e3878500de2e4473f4557a51e150c2328b9902be15fc2ab894b128e126c4a645578a8611942968a1b119a259447b8a1f03e6162c14981150f2106ee4d888bf127625644d288e9166a0c740dd45298a0e00d409a8043006e138c17c842703c2150c1bf8387000a08bc38983870a0e00d409a8043006e138c17c842703c2150c292928f059e0ddc29482c90d5247dc395824d094a14cc512852f06da289c47b86890d7d15567e6916b0aa70a5486e4533840e438c29688b512a224e4084868f047a3f32296cb3507d617fa252c543127625d44d28b35040e438c11e83eb094914a601b84e30c4a010c0e3811506fe0e1c11780690a0e00d409a803709c60be421381e10a8614940af8005001618bc318836d16aa31dc018852b0a52286c4d48b1b11f114ae45f88cd115a1d7c46c4529806e0b3c0a587811b0e471c29488e915ce2692294c79111fe209c48045278b721d0c3b24507806e18a4271d28f006e010c09a800505ce0bb427180cf06ca0d0438884f30322135c1d884f98c5a188a279c00f027a183c36382df09e6235c45f88cd11821a3c23286da89e713bc4e4899b137e1a3c0848fd089df047c8028533151a2a9447442df801e04f451a89c1143626a434782df0db5138e00782e7027a183c01b86c705da4a3c1bb8035008604d42eb873b124207841e384e30a860bc414784ed146a270450d89a90d1e042436d44ed810627244cd89bf0d1e04247df8f5f09e23f42275c45727390a3e007813d0c1e1b1c46788d7117e233446082390d1e1abc8c9919f09ce0a3a271c0430bae0ddc307803705ce1b1ca2a873a89c327244e289bb0e861d9c4de44df8e861d9a25fc5430c4512de30785cb0bae1c0a250c9b111d226cc5d989a50b221f9223cc037059e23dc5138a250b2e1a24996446585be297446644278c1e175c0e586c30591109601b8628880f00dc682415d97b205748458a59216105765ec820f02ba29647b8417d9352266c134823882bb2edc5ec829914b2425a09fc657078a183c36383411572103a092cea500523a22067c37f06ee183c37e86fb030e0c2a01ac6710069016e30786fd06a6016a01ac125006e00d4249848f019e189c13d821501de18e438c822e819f04fc01a40ab86ca181202dc60f00161bf437d8187186e4a440648381049900d60218035024a05f401b930d0c0211b4307800b02ba120c2458427084a119431b86990e221c6437486a90d96189c1ac82c3025e05ac0d8805b1572032412b80ab019e22ac45284071131033e0678a6108f201ac75540cf9cb63ae40678f3688f35184530806b172102ae055888888cb183c31986fd0df60d4c0c3941c88b3183c16382750dfa0ccc0d844258916120c01a85f3008604d40058365084a03240ee8375102d1096021803502fa05ac31340ab957225cc4b4896d12c6257c4ab85bb04d6299c0558aea82bb00d409280370c02183c21286cb280e1ba2037c06f02ba2582212c125006e010c0028359058604bc31c8425090a0154222d22f0c4d10960218035024a05f41ac86390ea200dc16286a90be611b4002800b07fa2ae406481dd251e0d9431a87110e321a6421281b12402095c21fc43f1e7e009488b443f800a002c04c843f088a11942028459217e3ed48c1829d111d11965038a01080f16fc2034459880a01b485f8fb523060a74474444591e6226403689f8887f39c40128ea086cb183c0ba81730e0505f632a8653089a0d74242824b04de189a092c035024a0d943294125806a010c30786c302fa0ef41a0812b024a0d9421f8ab8824b001486f843f024a120c24283b10c32461221fc16b0c49049600580c902490ef61ac92a6824b4c340058f4b22964644890823b130e25fc1dc843712f604948cc4341877a0d0451a440fa2da437c8c88fcf052a51820bec12b0c1e00d43618043001e001431293b5027a2c442f98623090a194c0b5817d03be0ddc1bc8214877b0ef451d86ad138105ae1ae816a880f2f34390428185c62d0a0bec00b06ca0322060c951110e22d44a1894d0a720a02056c00f000a002c0be4035806a030435d80ad293606f431183e905ce48bc31c4253801e002c37686ef032505964718959020a22da0aec06f080e238a095c4930c45030601a804306c218042f9860f001e002c363803702561bb437780c103264b6c059816501d205720b2c04306c217cc007800b02561bb437780c1032602cc96d860f006a) (ReplayFast.packedGroup 6 0x5d401e8035026a054c0f083c500b2071c16184e70a9e1a6411444e786c2183c2a28b29097f1cec237c64b0c4508a60218361010e0b0c01a813502a607842a781b500d211bc325822888df010c1b08087058602ec05181b104ae00d409a815303c206dc39d863f1526047c06982ab043b079c43e411f9462235408f821c85571d1433080d324ae223c5cb889280b3054c04380350086003c23489210bca521409e403d806a054c0438043007a07340e382c308de01640d882ab045306dc39d405988de00d409a815303c208a4021803d039a021c9ce8381096e094c25f80050a9215141d9854d00160df460f86350c3a016407d8ab3019112fe01a813502a607841148545008612dc2378253060e0cdc17882a6896f0cd41b6446f8452010c01e81cd273a0d945d58719000a00d409a815303c215242a283b3010e06c42138b47183e19cc31c4427801609dc13680c88453010c11484270e222eaa213c4270452183c021803d039a021c0e382c30d8e00d409a815303c21cec15581b10e2a1a8434f85431971109e114860f008600f40e68087038e0b0c3638153084e1cec15581b106660cac3504427808600f40e6808708b211cc31242298c1e010c01e81cd010e071c16186c724524a3c01a813502a6078429282290682109c23784730ca61d4455c9191108240f2239c60f0c5e09e414486fc88df0d0451a89c11476282c16b83470b7e2ba2213c229008600f40e680870016109c2378c190c7111be01e8005008608a41b28087039a109c5a38b0d038e0b0c1a0860f273a00d409a815303c22b94279854308de479c27c86fa88df183c27c86fc884f183c14481b10e321bf2203c9c9137a2734475895b13761d0c2df846f0c0508a6153822884d309a41e7ce8905663aba16fc60f0d8e28d44e4899313c225bc11c821704d20bfc8084229879e054c01a813503c208a42a58622845300f40218153039a183c04381c705861b1c39d822906da48a49478035026a078425f828f8c1e1b1c2a782df051d0f3e0218087007a07340a9860f038e0b0c363873b0a46321216fc4ed05bd0aae005824724a908a612983350362091c3f9403d806a04d40a981e1008600f44908229025e0ef2114c043007a24841b0939d02be00d409a815303c21494043800f027a0b14354872b0d76093c15582a70d0a0a849cd930b061a1c6419682f128ae0dec60f8069079e1b3c4288d870f721c244b8899513c6096410b8228879f293c3f888fe8483090411f83a2855700f4043804306c2003c490813d058a1aeca33803d010e010c1b0800f124204f4162872b049e1aec3548115273a48a49478035026a054c0f08525079e150c20382ab041e28244c18a211e4619142aa829705323dfa107c24f041e2854465897f0d1e04242aa8fa1047e3b1a107cf23041e0f44212855509760a5c7bf4425887a10d47618efc8557310c4d489b1117e26944d189af05c6079c2dc8473055623a40ba89ad0b0a2a1a203c3eb0c3e150c1278a4d07ca109a1e7c00f008600f4490813d010e0d8416286bb0c464a3c0078043007a248409e808706c20b1435d8035026a054c0f0854f09ae00141e7827d042a0b2c07b8054879f003c021803d124204f40438361058a1aec314403d806a04d40a981e1007a079636e91f68377119455288be807b06ec0218365251e00d409a815303c2021c3079485077a077c537833906ea0de41ae86fd03ca00f41e7869d05450f3e01a813502a607842a18545251e001409f94670c5a0ec426b403d826a07841de860f054200f42a486a309e500f6002865b245204d40f0800b0766153c20784c1157218bc30e8ac10c5a48b402c8507013e01bc0ab8dcd047a00f20f2c5250a96151c17e89ed143623e451d8a0b130e07942c884710b7e191c5d443bd801e0b3609e8d4b0a9a52620ddc04306ca4a3c01a813502a60784043860f0d5206ec0c386fd290a04d40f081d50d5248a4007813d0682077c34c854506f20d740be865b08ca0b3455c8f911eba29647e342cd826a07842a28465000a15241d9800f027a002c317861d158218b49168b990a0e027c0378a591ced0756354854d077a0d020ddc6a9001e002c0c98b0f185a04f42a6834082a7021c021860f001617c42ea85cb0bae12dc20086fb06a60ca41858173241a073c0e582c30d96054c1a0816f8e221ba20a9c1530ca6093c55c82cc82a70014005827f0c5e025c0a9862d00dd054e75281d51d79021e01a8043026a183c002800b06ee0e1c01b816f05d20bbc3638153251e06ec2a581e10baa175c0e781cb24524e7406783650682092c2d38c0924ba0b3455c862f0c5a519c1e78c3d16ae01bc75d8e751d52139c04343cf800a002c026809700de3abc75d8ebf1d062a7c75242cda24207548cc41bb82de0bcc212415382de0dfc1bb8035008604d494884b703c2054c0ed416f806e06ec0218377001e0dfc94884b701660b9c31480370376010c1bb800f06fe4a4425b80b305ca519c17381dd006a04d40f083870c1e05bc2a18817059a033c38184070b020f3c5ff862d0ca609342528ab90aaa1194294c6171efd0f3e002854300160ff41e780bb0186014c213c4a50a6600e42ff42cd83760dfc0218377001e4a4425b80b3006e076c16682e7084d149e4d288cd11ee119418c87a910bd141e1d190e313ae)))) (q (q (ReplayFast.packedGroup 6 0xb6c1b0860f026a078405f800f02ae1b1c53592db0d52045429280050a8618a4a4a803100aa2f44108814b017606bc0d892830e32216436a81e482fb010c0928361007a183c0438153006a04d40f08051017e003c0ab86c714d61aa408a852502fa06dc2a181d5136222fc4cf82e327760aae018803f007624ec181888e83ab00d409a815303c2150c0218361007a183c0438051017e003c0ab86c714d64b6c35481150a4a0a841538b4d061a0cb419786850c52001410a803100aa02ec0f286cf03aa214446c82699b0e1c220f2ca35142a27cc47f8bf9149d075636782e3277106de08f89a482fb010c0928361007a183c0438153006a04d40f08051017e003c0ab86c714d61aa408a84b5023e26c42a788bf02fa04d41f58281042a2a941c0881711d105f6043800f0086054c01a813503c200f402880bf024a055c08f83610c1e1b1c535854f0d46341431280810949055e1b0854d0d7602ca092c043010e054c01a813503c201440f280bf801e52141664051808600d409a815303c200f49e0860f14ae1bf40ed837506f20d643818059001e014495f8551017e1b945ff81570d96205c002800b013208bc037812482af295c30786cb026a001400581d5068215242a28699102e2dec117806f04d102fe52b860f03b60d64365835d03b204d40f0800b17be0ff4563862d157202fc0ab817d210d055e1a0869902ad05f68909191207a452c8ce83011539055e30786cb03aa0d040be854508ca04fe7c880291eb902fe8b6901b22ca296487c405180b2010c01e8a570c1e054c0ed83590d964f04381835d06ea1bf401a813503c214940438611001e0014005858108c2480c28684c5098615141518817068204fc20780510c5e18b404f80bf02ba055c85b861922a5055e0ab834a82bb26f44bb86471399055e5718199079d02fe7ef906d27c6101a02cc60f008600f452b815327821c0c0ec8035026a0784308800f25d2355c901403d808600f41b28361010e016419881b104ea0db43178035026a054c0f080bf0a92189a05fc043007a0d941b0808700b20cc40d882750a5e0db201ec059006a04d40a981e1010e010c307800f017e055c2a4854326161a8c0ae803d1b82521409e84f312420d0201ec15d006a04d40a981e102ae00f41ee846882bb00d409a815303c2055c2a1860f0a92021c02c80bf26161a8c02181cd038e0b0c0ae81b709e60f1c39d8340845311cc32a4157878a02fc02c803d006a054c0438043001e055c0e481c7027a2f6c2348463058a4f3c3188af682af021c01a83c50086183c15581cd0586055c02c8087017e001401e8043078a0aac05d8055245e07340a9862708e6192c39d40bf806a04d40a981e10a960f142a6928f017e08a202cc035026a054c0f08059057602fe2a680be8577003c0a9804300b2071c01a803d057611a40e4813503c2021c09e82c50dba370215dc059006a04d40a98b7080b300d409a815303c24d5c02c411f8c1e0aea02cc059006a04d40a981e1010e183c08f854b0a92150c0db82bba1de0a9a119c7150d3d06de043804305560734161928f006a04d40a981e10c1e1a8c147411f810e010c02c82ab039a0b0c01a860f023e055e0db86ca823f08cc005800500b200f402182ab0176025c0e6928f006a04d40a981e10a4a021c007948502ae15141d982df03260c1c14482a104ae09a403782ff183e0bf427582f10e761304339811f08fa19944229283057613bc47c896900d6227a15dc2d502fa11945cc8ae3029229647c34269800a0154005809704d20aec17e817d08ca2b8c73f42df800a00d409a815303c200f40218059055602ec0ab85450766021ca42823300aa002c04b928f0afe10c4037826905760b7c90782fd91d6256c4dc89bf112211fc083859100762a8216fce87005a3a12155c03d02a600d4007800b08c615fc587415780860aac5d58087290a0d041198059251e0014005809700aa055c38c82a105760bfc16f8ff3203e0f347b042df85be0bf217fc8ad116e01ac43e42fd805238d216fc14500563f0215dc2691d1237340a28e828557054c021803d06c212fa119c059251e00d409a815303c21534114c10b02bb021c30791f70e5e0b0c363410b806a04d40a981e10a8e183c2a682bb0d4600141d9808700865214085823905fa057418281d48217183c3518a35138223e450d89a90216020e34786da80b300f49478035026a054c0f080870086183c002836502e612dc1b081b104ae01642a6854b0a8e0a841e283b30d46020c16181df15e61b1c05180c30e7618fc275864b0c722b9403485070452057417e89c1143628c465182aa82bb05f40ae82b914b22e6414e8b39137d08a63078035026a054c0f0854d00860d8404382c30d8e00142a5854707660f1425e8a1b060a0bf2041c1c708c64e840da405980860d940b98175007a00d409a815303c2020c490934f00b1020e01a813502a6078411485430a92010c1b28361010e12dc0d8825702e605d401e928f02be183c0e380bb01860b0c363873b078e192c16f8c43043a020c11988ce81070b8c17f808312d227644c383110676085c20842ff9382256c4db8977138e271444889bf06220cf42d88585090236ea119c60f0d8e230410582ff046509a646788c104d208e210ec1e9043908a6021836506c2021c25b836d02e6) (ReplayFast.packedGroup 6 0x16c059811b000a0154a4a82ed04fa0dfc1178125010e235c45388ff011e26c413187cc810f010c028800500aa057c02d80b30236525416782ed04fa0dfc1178125032208743a185350296070443e82ff117e098c0bf88c3030e234c2da88db04a6021c34488d8838300ec440888f020a06ec0db83a31cf6089c7b841bb9cfe3dd41138f96836f0acc15a82808323230444888eb1336041441a414b82fa05a429a8743043a052c43e88ad08fe037a0bec3a31c26089c6e441699c2e38dc1138dca82970acc15a93ba824b001402a895b12de257c0b28959116e065c6f28de71bd20a5c15987628237001402a821d12a224f44a088b5110e23843a182e3007611fc06f8125126d037e18e826300d6037c6e4811b1b950496317863112a6250c2c983210eea01b49a140b380a22a6a047c8a711fe01b40358a030c6225ba02dc0510c4500e601c810e80a300d42e88135001e002c29e81e10922122c092805100b6052c04781930c72156c0de408f80b6014401a85d1026a14f40f08491024a002c0f8848b0c1e023c948870325b62b6c064408f8ba204d429e81e107020dfc059808e8297014408bc135035e12dc0da405b806a04d42e8853d03c2122c248876f00b5042e251819080b700d42e881350a7a078424584910c7204d401a81f10ba214f40f084910ca6016c0288125066608bc13a81bc80a300d400581350ba214f40f0848b0922001404c86350156001400580350ba204d429e81e10916026c11584910c6a02641988069024a310c08580510262087423681f100860d8437786ed03620be40a581dd014603240b5863f02d205f45f28a4711aa284c08b8a0082fb0874453887d1132225c08bc5390b66045a0b4c8a317ca28fa0a5c3610262087400583fd0ba2057c0e38bdb0cae1cec28b8ab70882054c0e0829b07e2052a0a9c25f04d6222a0a5c1c10536161c2d9840d0ac6207c3ff412580a2002c09a803503e2174429e81e109160ff42488005024a026c09bc037006a174409a860f280e0df463086d106a6072428793c4824b00dc0858035001604d40f885d10a7a078424583fd092211b431a94070c722b6c38c8c610da208bc32b80c915721aa41f0837904ae07741b2843e821700d409a85d10a7a07842458491280e0a9a028c0350ba204d429e81e1091601440f8837903be109c2488638818311940dd88e8817f1ae439d40b38a7a0fa40f04051806a174409a853d03c201441ec8520810f23643f888ac80b300d42e8860f03b22484537928880a300d42e881350a7a07840f8860f0016116c02880c903b2248453787030afa0f645c5405186ba0932021c0350ba204d40058137250e0d6462a82c9008607c429e81e108b6124c12680c8808700d409b82c906b20b0c17386bd0c5100f64a28baf018100e6002927f26c100d609a8043006a021c0a981e100b2153401c83590dba0b1201cc051007200f40a98043026a183c00780b7027a295c9e0810b08ae4f1202cc043010e00e46e0948500a200f401a813502a607840078125054e02fc2a585431a9602cc52b93c100b20dd437f828e824b010c04380391b825214028803d006a04d40a981e10c1e003c092814b0e2a4a4415086a30a8e02dc09e845714ae4f120a5c60f001e1a7c350854705420dd405940bf8086021c01c8dc1290a00f401a813502a6078405f8125877a042e52b8b8903b502fe0288039007a054c02181350c1e02fc08586fd0e024b6c22b85808217010c04380391b82521401e8035026a054c0f0800f06a64f04a4c80b2817f00f40218605017e0d4c9b540bf878a010c04380391b8252140288035026a054c0f080bf0a9e526408540bf80a200f401a813502a60784021860f001e00142a384d7027a0ec452b8bff0e05014601c803d006a04d40a981e1010e010c307800f000a002c2578169098a15146e09485027a02cc52b93c106ea0d7432a83410dfa1bfc32d862f0c5a027c372806f1d2a185c75f4039806a04d40a981e10a4a021c021860f001e014408a80bf0d5200e424c92bf23ba12bc0b4850d098a151497482a70d862cc423086f7024a052c51a89b1045a055e1e8817d22b5052e153814b147226a44ec8d67062a1a24134885082970b8c1538157036e267c155946102962ed427b41b78d1227d450b83b907a205f61b390ac82af284442788511036361c27b84f528c2176c2dc8ab50e1e285a092c2a7119e235c45f88c711b2232c34483b907a2456a01cc043024a0d8401e860f010e054c01a813503c2014405f800f02ae1b1c53592db0d5214940be8039119e235c16e81b7292e231c002803100aa02ec465847106d506de46b828b014604d43078543119a1a8c46f868f10ae15543ad81b717ce187c45d88d50c8a232c05d887d0cb20eac0188069245e06bc17f41b78a862334145860f0d460aec45a403980860d8401e860f010e054c01a813503c2014405f800f02ae1b1c53581b70a9e0fac0438035026a054c0f0803d00a2045402180bf0d524b6c007815706c2183c3638a6b036e153c0f2828b0d46002c2ff82cd08ca042440b81af0c0a0c9c01c808b0e0202ec62b42cd85b614940a4928310b21b54145860f0d4628944a882bb9a0a14b20f2c2db0a4a04d41f58215245e0e0413d881708ca05241408781238e075651288ff114e25bc2c883a8836f)) (q (ReplayFast.packedGroup 6 0x14fc31180390156038400280350ba2023c2a08135006202ec29e8601082a14fc29d852509ba183c007800b05e20a9c08b80c1019e01243168631160a100437e84e30aa20bec5cc80dd1722039c07588cd11ee289c512868910660b548e540eb88f6089c10340e7916e25c4175896481bb06ec5cd8964819f02ac00280350ba2023c2a0813506e2084c30780cf0dfa18ec1a98c4a819f002c01c80bb07fa00d4047853b0156039c05c865b0c020bc42a080050ba204d41b88213054e038408b80c10c1e14fc02186c50a7a1054317871903620744067815d15c63e9473f8fa9037610144b040cf8a523f32055c039006a023c29e80050a7e002c3118d5d0c52525406780ab019318bc316809e811f00e401a85d1026a0784249849501d603a40474059817e188a028c00f001606c414484b7032500e606e80350ba204d401c854103c204c4028800b0c4606f4243866d078605ac28d80c900b1037601a80390262351205ac88f01a626ba03fcbab006a17443078a5727821bf201cc051006a174409a860f007201fc1968169006e14fc05a869903c21be437e8361017e4b6c06e81b082d30144002805500fe0416a31949680ff00e402880350ba204d4082836500fe045c9558165274205a40f087950ba24f9c1b086010c521414280816b03be4a5c8dc416586c2174429f80bf0d721c74536407f807204141b2807f00a200d42e8810f02ca05a401b86d082d319c43114165806a00e42e8807f021e0cd402881350d2e06d4002800b02ca526c04d41658c5e188a082c0390c0a01fe01c8051000a015401a85d1026a183c1b6807f0a76078408286a1006e06fc37e836125b602fc06e8215156104161b68104816714ec0594105806a14ec09a860f000a06bc9b384db0e020aa41d8407f800a015401a81350c1e1a9440b936707020dfc37e8215020900e60288005001600e404c80970c620e9c03f4149806e111202dc60f0d3e0a9a01cc03900b60a9a059c4a3176206b4268405b8072014400280550166016c34c862880b700d42e8805b00721be4028800500aa02cc307800b0dfa1c041b092db0c4e03cc34f83cb1762121c24683fc81e704d429f80bf03c21934079407f800a052201cc07f00720014028814980aa023e3118087806e094203fc00500b6014401a85d1026a183c00580870a760784243848d07fa0ec403f8bb109b6023c350871525221c0c52b92db0a1e148c064408f806a002c2e881350a760784246848707fa2ec4307800f0d2e1c0437d835323ae02fc32680c8810f0bc4043808f0442010c02882fd05aa001406081bb00720154307814906ee0d4c1b082150dfa18b40378b9105c1052602d80350ba204d400581dd0292078424380c90cd202020a4c05b006a17440ed8115011e0884043804300a20bf429f80c105aa29dc0a48781238e08840ea800503760ecc0db87ef1ee100e602d8051006a174409a800b06f2077401c827d04e6032424381e1029714fc314403980b60e0494880350ba20de40ed8387011e08840288035023618dc31c8039000a00d409a860f0766037c29f86d118c20784381850f08262fda06fc00500aa525a047c05101be023c13a82790c4d049609a81e1090608dc31194070249037e0288043006a17444ad811b054e037a08dc035026a1c4417894570c6e14ec5c240df92be065c002805502ca256408d8de71bd23794a3386d914f9023e028800500aa00d42e8860f011e08bc0a6837506fe1c6410a86fd0e02037c082c6d10c51037e01a946705e202fc55883ca810f016c028800500aa087402180350ba22304463887d115a021c45b808f117e0b4418c80df045e05341bf87191186085446c833b116a1d043ba82672529037e12b827504da09e445a84c915e22352047c32b169a08ba043c8c710fa11fc456800500aa08740358087016622d40bc82d3011d02ce1768b4d0429021e43e88ad00d6098c11088c708fe001402a821d117e02cc0bc88b5010e08541bb837f006e077494888d70146230c3a180db0eb62e5a043c38104de4a4410588c305063a9a02dc051000a0154021805b006e02d404388c110fa22b445f82d10632037c03580b302f222d430e821504de235445d834301a9037e002805100b602d402a80de810f0014028805b016a00d402a8043010e037e06f8bab020a1b64092c037000a015408d862f0889046e002805512be25640cb85fe820b00d429f803702dd037e01a85d1026a14fc0f0803700a20d8405f8253156219b49178636816b00d429f80370ba20a9c34c82a10d362eac1ba92ab0d7202fc38e8518810f174409a853f03c211b401b800500aa0874043899f133623a444782ab05aa01ac047cc2501bd021e01b815f000a0154043808f11de01ac44a408f8ba204d429f81e1044201bc241848d062e0b6c236821d032214dc047803b00d605a40be8a8111e623f415882b50d7202d4481408f862e057c44088a5113204143a281bb089e061c451858b0b6647bc0cf4087862e0b6c0028055011e0644059803f0076221c4408215020a095c04340b382d2371c14a8dc4811f0c5c16d89b911de22540828263010f311c0dd8e7b056220da02dc15f00a2001402a804300b602cc08d949504fa0dfc176822f024a021c4f988c7137223bc44a899f00d604140dd81b71cf5021e021805102be) (q (ReplayFast.packedGroup 6 0x49c43b4051a1ba185485f40438072003c00586ef0dda065201cc035026a00142e88039011e010c35980a1091e01440b5863480a300e40028135006a174404780430142123c35986388087023c0288c37007200d42e88135000a002c05581e1091e010c04f817503ba4b6c1ba86fe8087002c03f8039006a174409a80ab03c2123c1fe8493092a023c0219237026e188a021c03900fe00d42e881350156078424983c301e20144021860f0afa146c28c81c9015a1bb419986c5006e06c2056c0350156174401c813503c2124c028857d092a2eac0b28622815701a403f8051011e010c01a85d1026a183c002800b0c02149429d853f0a8214f41d980ab02be15f40ba80b9022a0724056809f18ee00c41b881eb018202ec1298b550192051c46488d7115a22fc46686a7118d03263c09283238e21640ce88e911fe1b5c47b40bb84261162056c60f006a010c047807f0a7e0144055857d017201a401c808d015902e62e8851d12421b12056c051015605d401a85410a76001429e83b305e20a9c060857d02be14fc292808f007204540568a4d0c5a00c429581470f02361c8e380b8815b00e404780ab0392520c01a85050a7a01fc0288175078615042e886570c6e4f9c05640ab806a14f429f807f011e014461b85d1026a183c005923725b613fc37e858109f20ff203fc08f00a230dc01c80350ba204d43078005001612240f080a100fe48dc5e281dd25b613fc28183750dfa205c5ff8469075e027a03fc005026a00d42e88039011e122405081e100a2002c2bf817508ce2d142818af300fe2f74064865480a302ec0028135006a174401c808f00a2122405081e101560d940458af32566140c5a240bb800a04d401a85d10072023c028848901420784055800f00162c3c281934108c502860f08541017501460558039006a174409a805117560d8406781e1092612540508058819f00e404780ab00a22eac1b09483006a003c00585d106da2c3c098860f0e0204d400285050e76195c526827f06e2084c14440b980b614ac060860f0d3e039c05c8b5d033623da05cc47b040e2b9c11288e9120223fc347870880a3023c05c803906c200d43cc80ab0ba204d400280cf149a09fc1b8821300a1033e05c808f124200e41b09483006a174409a865727ce02fc282812b03c102e605580350ba204d430787030172078401c84950926033c14480f5806e188a067c495092609ec31340b98072023c307870306a6520c01a87990ba204d40028601017202ee07b80f504f60dc205cc0ab06ca001404780350c1e1c0c1a987990a7617443008a6f0a06141429f85250016057c02181350cb602b463b809f01f60dc431781eb157203047d68fcf056a3e42056c65b006a14ec31682f115720a9c0608ec5004e3ef2055c08f006a174430781dd25b60d4c381408f807200d42e880bb0172023c05580cf015a0424045862d04a6195c52b850527cd042601a8043007202ec05c808f0156033c2a0853d16a202b437786ed0ba20d8444283c3000a180420a853f0a76149409a860f0016188c31481050c5e5254351809f06fe141c40b879502be071c07d81290212233410582068213183c351800b0802079c084816913f5042625e8b9b028a04247238e431c8210d44d141699412287c26f8a2482530acc25e89a50506275a056c035011e14fc2a0853d019e2d44a4b8035011e14ec307853f0d3e0a9c09485410a7a17440558361110a001430084150a4a00e405c813506fe0b3c0b48115038e205c18580c109422ad423c847b040e2e6c14b80ac82d300d4047853d0a7e150429d860f0d3e0a9c02185d101560d8444280050c0210542928a5702be0db4060807b80f6138a094c035011e14ec307853f0d3e00e406780e30a8214f42e880ab06c222140028601082a1494021808900b6030409481b10f2a138c9f3850514ae057c03dc07b06360c64480407b88f211ec8718b9b097a0a5c159807a825300d404785410a7e033c29e8b51022f0dfca4b40cf806a174404780ab06c2221429e85410a7e14ec2928601007202ec02181350c1e002c067869f022e4c4c0bd827703520534018832b0e020304311879509c618c49f383fd16aa14142c0815f0a5604a4475890111fe1a2436d4117806a023c29d860f0a7e033c34f85d1015614f40028601082a00e405d8135001605a41538117066e1bdc20080490c7505a601a808f0ba200140558361019e150401c81350c6e09fc6ae81b104260dc2075cf73040e4e9c4d240e781ce2562067c0350ba2023c0558361110a00e429e80050c0210542a0853f0a76033c075816b02d20cd41978715018203720b5c33302f503ae0678039006a023c29e80ab06c214fc075832f02d306c413d862881f723040f384e081d700e405d800b01561bb420086ef006a17440478361110a14f40028601082a150429f853b0172010c30786a3022e2774060825314ae0454282873b0cae18bc28380eb056a2724460899b137e1a3c3b140cf807200d4047853d0ba200143008415026a02ec00580ab0dda100402486ef06c222142a0853f0a76149405c80430c1e0e1c1bf82cf01f605ec018837105da1a8c08b85070182094c54780dd14ae149c4ee81150a0a081c10581470f02471c06782b501d73dbc7e2855d1f95033e47584a7136d02ae01a808f0a7a) (ReplayFast.packedGroup 6 0xfc01a80ef026a18bc06480ab8f2a0782048c005076202ac0488f771f4a0a5c7db40ab918e23bc99c89ea81231ec40d1878f0f2649d48f880911246260c50489d7016217040b08abc81230e7c0664081849e193c03a403f807e02ac917809106ee00dca2a80808157010c01d803f164201d40728035026a189c314862f0a7e03240f0407580ea093a01fc03b0156010c01d8089011a01a401c8035026a002c09680cb0b9a078429d853f0a8200fc31480050a8214ec29f8525076248bc6068795012203043178b5509c602d406a89f30ad627d205ac0b51f1103565aa87b10632068c23c8793073e47c4066c6d7140502d67da823d1f3100fe002808d0762088448e897d12f6260c4c988bb073e041c7c48deb1f4a00fc49c922f036e0b9c4bb40ab949a02aa048c0f5245d01b611e8f168077010c01c8035026a183c0078005001601b430085f10a7614fc2a0853d082a015401d8231018a02443148623020a48bc31786310d460ddc1bf82e70132205c09c80b927424aac39d8467278e023c06680b51e5e18547a440b582424a6411e82b3040e26fa01dc03500da14f4002854100aa14fc29d80910c5248bc606862306ee18bc0408995111625ec4c188bb12ea00ec1754091806a1e5403640758c1e2f6c61d87330c5e194a036c043044200e401a81350c1e002c036862f00ea03c405a823117b60d7c65883510e2210cc0f885cd0e061c742a8841f01aa049401681270122185c89f41278c2e461a092c3a3012203ee30b911881ab035401683a30122424206ad0c50122427a05ac035026a195c32a8af703e207b48fa8483280d01d601c800b00ea035405a823104820314079cef5047a3bca05ac0d5006a01b4317813501e607c431186270e2236c401b86d1245e00c42e681e1090611b434c8433008601a430781290716093c101870301460e342a880b5152603ec01683a32122049484540fba18a42b4092909e81ab01d401a806d0c5e04d407981f10c46189c3888db1006e1b44021837d067200149178031001617340f08483013211b434c84ab00d2088401c80fb0c2e049c094838b049e028c05a8a93051a0a0c148844f01aa277a094c98f111625f40a982190ab2102a093c00b0462090406281099e3a08f478940fb826a183c08480fb0e05042609a80350b9a078421980390aa21bcc1b18231049e080c1c68853005a4554048912680eb00d4036862f026a03cc0f886230c4e1c446d880370da20014021800b0b9a0784241809906fa1a6421980690072183c08480a3025a0e3422380b5152608c41c587030aa2049c03a9293052e0a0c8a4884b232d049e86890a521660496141884a821300e409a824f06c603ee184936681e700e400580c7049e023c036862f01e62ae47928f01008601a43888f49052e0a9c05a40f380da18bc01a81350b9e07840798633092d03ce0058135006a01b437683d70b9e07843778039018e093c047862f008601a41f4848b01f60ddc97280f281f700d49178625280e1b42079c3d907d20f2401b81bd181a1104069888f150a113c79140f1818e117c62640bb978e1c8c49786ad122101b609a80c903c219c4064806d008502e630786fb18d21bf2036c3bb0c69010e01c81350c1e002c02186310c66032405d80b900da078411b80c70cae30ec5ed40b980da02e2053c0350a7a029a067c4150861032601a860f0b8a29e205dc06d008618cc053818f008618cc31880350c1e156c13a8c2f0dfa08bc1ba80588173010c31981350c1e09dc247814d185e0782055c1490c45029e01a81350c1e122c1b78a7903c101b6021863100da00d2021c039006a04d4307800f000a002c021862f04f21df40a681a906ea0cac61787010dfa062c05580a7092a1acc0f083cb019603cc2a0920105e2192c060921b0e764f1c09c84fd09c6296c1499409052e00b47c940ad9ed63ed494d8f5c815719343a840a78c1e1bf43808c2f007200d409a800b018a029c1fe82370c96078423485010e75029e01c800b001e062c01a81350b0229a409a84fd0ce20782021c039006a183c0078005001618d456d833302d608bc0628379008617342e285cf0cae1c0c55c830b031a30849008051011f056c48f8899014e25fa021c035026a010c0f0806d8a7e14f43114043a80e18d4199822f161a09d412b837900722b6c005816b018a088401a813508da1804021941d0366023c055806d015a02e405d88831116229444781e3067e09043a280c8817700e40ad81e901760cfc05388e512ea263c18c82d901a902ee01c8035026a24b4487891f0e8a07c4092817f24d6244205cc0bb03d202e4496890b121e1d14120833d01930b6418791c28177220c0b08880817305843eb40ad9226224c053897880db18d4199813503660de4a0e816b15b602b405c8e6b1dee3bd418088ed112601b44e940b9961a09d41c38135017208240de862707da3c4436881f1157102e66ec8dd71bbe0c0441740ad9dc237441048ede8157241444389391286253c49d893f11c2029c18781610b2a01b45a0408f800a4db203fcf490c2e3c02028cf2f0c323c02021d4070c6a0ccc1178b0d04ea0e1c01c8adb02d600d409a80430452189c0f88ab900fe0fa409a81f1001603141f081bd00a236c4047815b1346190403a408f83ea377203fcab9120a221c4aa894f178e))))) (q (q (q (ReplayFast.packedGroup 6 0x2060798f0080ff04247a4407592ae242c4bf897712ea24e44c781e3068a1704168831711f649d40e140599dee04845398974809b00fc9ce800b0072032c01d8035026a023c03a804d02420394485897f07860d1404685cf00861444048808100fe4dcc144808904fe0b4454a805880ff002c01c80cb024200d409a808f011a173c4cc804312160d144bf8387059e00dc3c28059132601a421d86ad289d013601c8075009a0a0c03f404d807201d4047803f0016032c01d804d121625fc4bc8345010e02440408059059e0b449b98088812300ec4ab825704c209941448939131e084c5264087807225fc4bc808f273a00d409a843d0876021c064808d0786049c86240878072023c00580cb0dde2ae452692f9054e0f44044408192ae0c5c03fc2a70111016601c890b0b82078c01a81350c5626642e78c350dde1bdc35c808d132a262c4c9897b0e82162423885350fc5013601c8075011e00fc9ce803b006a04d4120834300b2013448f890704b201fc48281fb05a60e8c6a99117212a10dc21c8225221e18ac1e189350b9e023203fc03b0072241c047803504f60a24167803705e60bb449788b101121d0c0f38539062e1f643a9886f23e202ec49a8c350dde1aa46b38930809b090401c8075011e00fc00580cb007602c44b1804d00fe0a2401b8625042604ac07c407f8482023c13d8b0d128a02240fd81f32129013601c800f149a09fc1448037042618a44a2804d03f604e44658119200101660408912807f002c01c80cb006a04d401f804300b201fc0478075092a2934359808d03c24aec1e1853b0a7e03943148213023e0224141891312f2020605889d480ff016401f8043001600e4065803b006a04d4007807f1dee04847728f1512ae242c4bc8167044e262c73692bb01ca2ec42c083c309220a9203fc03f001600e4065803b026a01fc043808112ae242c4bf89770b820a0c4ba80911dc6058491188e481230d140f1831106023b8476f8c6f03860abc1118d0c81030204180823d1dc1021e4bc8aa7047a020678e86171de9016601f800b0072032c01d80590102021c056809100fe0254053896312fe26f410b82830746268c0fd82ed128902b60058039019600ec79281211dca0254485816713161bb431b4091807e0164040800b0072032c01d8091012a029c4b1897f123e26f410b82831dc6268c0b082a3065a23ca053cc43014e24b4523896d138e263c0f185c1068a0b5c1888259042e0dcc1d187a105660712053c64512ee0a0c1538974812b277c4bc864513a9024601d8eed1e363c047a48301052e267431b87190545021e3078ab90d8a3bb47928f1b1e221a547a54081801600e40658035006e1b4455c807e80b300fc0218039006a04d4047808d00b2020401b86d106c6189c13d81b0810304d401a803f008600e4047808d0c45016609a8035007e010c01c808f011a183c1ba8081065e016437e408186fe0e0409a8035007e010c01c808f011a183c00780050c4614fc368808703c21bf455c87030c4e02cc19a804b02720202046c53d09260782021c0350c1e1714a35403f807200ec01f86390016032c00281bf013e1acc047806f1ce6185c735403f807e00d402185cf019218b455c4043807e010c0058039019600d409a860f001e02340f0853b0a7e150429e813907860394048815d0d8a029c185837726e6205c04a40a786460c9c04ac0c115c5024601a853d0786001429d83b30a8214fc1aa8c350dde0c2c27e8323064e030452d84e3084a083c504408d891a2ae41aa80bf2935010e01c80350c1e003c005838907fa10042ba86f700b62ae42468a5e807f002c01c80350c1e003c01f8043071210042ba86f700b6104c52f405b8a7e150436281390a39010e01f8043001600e40658035026a003c002807f011e123c04880c903c2033c29d8541011614fc02d808c8123002c06583c301ca01fc04a832906160ddc9b980910111025601390c881230a5c013918e811325d44d180b1121d00fe0058039019600ec0028639037e027c359803e810303440444043807600e4040838106520c9c0538042810300d401c803b06160ddc1bc93730a7a002c06584dd026a003c40b80430806122c1b78bef03c20f5c2d58081011e03e4026808d82720226060813e81033bb479f87f51e89010e00580cb000a027c3c2803f811e01bc738403b807200d409a860f001e00140058043007609dc0468089007e07c429e849303c217142e780c90e06063431783330616501c329837706a247840658ab901f2013404092010121020609a877309b501d648889bd016225da01fc043007600fc07080ef000a02341d88089006a04d404086270c46012c29f81e10b9a173c06480750ca62ae434c871109b602460608fb50c323dfa040c043007600fc07080ef000a02341d88089044200d409a860f0c5e03240f0853b0a7e150402d86a3018218a41098081019a0df42718091187e119c27d85030a024f3c1498b9905923b0c05680d504822b8c5cd8982812300d4021803b007e03bc09a80c903c2150429d853f0112016c27180c10a4a0384018808d00d2088401c860f001e002c1e183fd01220bec56a83550d8a04e437d8551041a035404a80e59e4604844bf40d5939224944df88c10e7a272a048c05b0182183c3518b55156a0242066c0430076) (ReplayFast.packedGroup 6 0x268c3238974800b093401d8039006a04d40078005001601bc0658b5701ee48b41b8808b06de01c60c1804280df04d403d403d809a00fc17380351b6215bc01c804d070e0ddc126800b018a00fc17382e9000a014c030837f006a4b9c6d881350c5207c429e808f03c21714021830b02be00f4037807f155d01be6e9806b8c2e377a030c04d007e0b9c01a8db10379013601a803f25ce36c401d8135009a0de462a82c50a2a14140f0867502c5013603081350c1e00fc0d8834f0dfa1c0c02183570672016401a8db1007600e40028771009a1bfc0da815f0afe15f40378639013a1254046810f0c520854070846725f20394035820f07a2260c5048923084a01c40588ec480e30a642a9406b92ea022403a404d9b6204d400780050016062c035804d00df0dbc27c406b821602cc1e5404d800a002c04f800f03161dc46d881350182480402681e10a7a18a410a803100aa0284051806b0592140427e8507005a296a035c525001e0014005811509fe037407583d30416051c3bf927500d6242c043947e80d7170c0e2404d800a002c04f804d00dd018601f80351b6200e409a860f001e002c1ba82c3058a145409985050a1e07840358329066a1c0c0c5858100e20182035c03f06ea0b1401a82c30a2a04d428281e10a1e04cc6d8860f0df61bf4183858100d601c6247848b01bd01ae01f82c5006a0b0c28a81350a0a07840998db1001601861fe81f10912037a02cc0350c1e2c341728b1d07820a8c360832f0df900fe01d8035000a002c01f85cd00b201c404d809f091201ac23393cf07fe00d42e68135102e18141ba8061017101ae01a803f0b9a04d4002803b00160164038809b091207842a0853f03e22d4408b8071026a00d401f81f10b9a001401d800b00b2026c24481e10a822d4429f8091020a00fc002803b00160164038809b0102003c01c80350b9a04d424481e10a8204e429f853b013e07c41d884dd102e4f3c955806b15a21cec04a85ff015a0bec053847b01060a7459c4083800a0ec4871847b17362e640418a71052e24444dc91cb196e16dc23b40a792ca260c49189bf119a2894514831704b20d1405340ad803e141a053c6ad0e8647ca04ac00f0272243c4cd89a5117e046425e409180e204d401a803f03e21734002803b0016016404d848903c215045a8853f06ee525a040c0bd049d01c601a803b007e0164040807125aa001409a81f107621734153806f26ea03042a0809103c101be037809480e3020409a8035007e07c402c85cd007600e4007809103c214ec29f854102720a9c0608095000a0ec405380b5015a1ea4041839f00e2257a041c2a7134226ec0418a02815b1ec447740a792ae2394038897c812b3a0430b8e788103016401d80808123121c31c4081984e18ea03dc1f10c5101ae2e681e10a02118202cc035007e04d40f88039001e001400584831656016403581af08620fe4591406b80b200d401f85cd026a120c0f085410a7e07c4002808b00aa525c01c800b06ee0e1c59e806a80b3003c01c8035007e173409a848303c2150409c853f0a7614940f88005165600ec00582a7018201640af818b2556063437983f908ce033c5a3807b0511016601a8135007e07c42e6848303c2003c01c85410272052c29d8005054e030429f8b2b0076183c005805908620e2414980dd01d60204018805501424b546ab851f14b61b1404886ef01ce089c5c884e2812300b42834081890604d401a81f1000a2cac21883f90b9a078429f860f292a188c1bb837f0c5a0c2c3804059806a173409a848303c214fc29d81f10076183c00780050016025c02c837706fe0c2c311862d08421c0423082a517fd01ae01a85cd08424b1a02cc483292a038431192c70cfa18b4565403f807600e401a81350c1e003c005803f049e08d4063837506ee0d441af8c3b0546010c381808d009a07841e5853f00b615f440b84f9026a07842a080c1001e04e4307853f0d8a02341e1805915c624444de899b139a26e44df89c91376078c2e0873f0d1e11da02cd4091f4d013624a8b4e807f00ec01c800b019600fc0af804d00b202444ab890b12fe25dc44581e3068a170423a826303861e7c93a875b01b601ac4728095010225d418b82d10fb2324463e829718e902564bb890b001e04e445d80950232089c7674091809a00e400580cb00fd021e10b890680eb26744d1890f00ea2562040c32d28710166026803f273a002c01c80cb006a04d400780590316010c04683c301ca021c03fc07f0101021e09a808d12ee25e41418975065a518c151406d80da3cba03ac5c10622085c6224059801600e4065803f009a057c007830700b20b3c01b808700ea50e409c8095012201fe30b807e8123002c01c80cb001e04e404a803b12ae242c4bf89770122264c45d85c10e86046495682251d9d02567798ef701021c5c765408780b200dc0058039019601340438f0301021a344c9408780b200dc026803f001600e4065803b010e255c485897f12ee02444c98a73062e17043a182f3255a22ea043c121052e01fa03ac00b0072032c01d89751346243c4cd8959136202040f183450b8209643a192430f3e49d43de87d9063e08944d982430dde191c4da4059809a00fc0af800b0072032c01d9373051209ec13f805900ea01fc0408297135e268c4cd8c311275)) (q (ReplayFast.packedGroup 6 0xb40da812b1aae42b20dec0bf219906ee05f8e24836f185486541b5825648e200cc0251ba5001600c8607191e00120d1c61722fd04ae016812a82f300a40128ed2825704ac6ab839902f2007c012806b821201aa0bcc12b1aae0e643cb8025021205de30c86171e6104fe00f8b82825705e40958399021204fc9a084210de218d43338617232644fc8ad92a1231d04ae0bc81b50732042409f812b0346019433384570de904ae1cc812b02ee106430c912f1e5645e42f5914c82ef199c56d817681a3005c06841b58732042430b8179232644fc950915a8367089c14a87c2835f0a2c8d18156835b186420c917283530094795412ba2b2464479b85eb2279024e09585210125068e30b918e8343185c8bb419f8c2e3d1a0cec0291c01066e0158cea81cf03fc0734197802e004a0a9c61920dd02b622480e481030204820861902a64152040c0ad0102052e33f814a823f0a5414240ad810202b433f8145005a41ba056c0810c32047a002c005015903d600280f483230014924418f800a2fb20c1c00516d905fe002893282e300140b840a5800a02920bec00524f905ee002945a82f30014a134177800a4d2a0b7c005235505ae0028bba82d3001457c4167800a21c20b2c00517a9058e002870a82c300148fe415d800a1eda009c0050025047e05580050cfe1592040c11f010241040a9c3950c2e042482d414d805a41ea08fc081023e0e54084814d02a5056e60a91ed28a9054e30b802d20f905363cb8617003e384208fc11f0101052e00291d2823f413c1ca81052096410c15a8109209a047c82384e516c23d8a08fc797003e382208ec11f0789020608e814b0102410430c905481030534055861920de419c040861720e9020624c867b05e2020425a82fb26e10536002814d099641ca0a6c619000a132c825414b8112052c0449400829741d430b90448293202c3bb93d2828f10a41d64137800a0e543854135828e416409b8797026904de09b9070828f383c82c4145800a159209fc0050c2504ee01f82a127f104de30c9048823f047c1e14135805a41e2099c005287901f6002807c825b362402a412b89062daa094c4a32701049630c91508243073c063411f89f60e3208ed0770c32413a08dc0211c5102de05b813a822f03440f7411583960782087c48503d902b605687b68217159c56e4093853e024a03bc0771f7504260029212820f019c1c983fc820b001426540f980ca2dd207bc42307c612a207ac87100c62e8c0638271070903ce6c9934f071903ae3418429098e15a48ef40e78d06078414f8509096503961e192290a26243206fc451115e199c06f83830dd618d4209841d07860f740f040df80e24bca06ec6df0426348a06dc3d500990356070884681a3019420c84ad261e48046088b7f09a9033e3ba875903410336374883f0a7e04f2065d049219e4a6c7f540c9825e0312060c66b0ca902fe00291e280fb005403e40bd8ba204c40ed40bb872e487205cc2ed057902d629e851a80fb0e6403e40b3804200b470940ad8012217420d8607269a150c22a81e0815700b482340a780523fa2050c02d213102560169092812349740ec408d812200a4046409181223b3400f8dce8123009401193fc811f15045a8408d804600746ea406d811a01b4785408da26608ec11f9104811712d41788206811300141cb9212810f19bc312407980f24bd2041c26d04e24df2040cb0305e101fe07e811c80f717cc0bb404589160112037c5d51795016633c93f080a303f4304404d88ba0f0a021c67b27dd00fe36c86790d3e0cbc9fc403d8d8e173c362403b800615ea01cc6cb0d8a4dfc5c585d10a7e078201bc35d06ae04e201ac2a10d45002e2e685cf0cb500160028035001617145c3400f8e2230ea005c0050076046a002c00b007a001401c8035001e010c026866700e1003e02c8034801700fc01e8005007200d409a800f0016173c399872b116600dc028838706fe0bcc03f813903c201ec29d8817255601ba028c035000a1cac2e78795026a0e440f04037806e318201fc03d000a00e401a860f001e020c028803f0b9e1cac37b8081116614ec29f853d027212c4037c46f0a3900fe01e803500720014041803f0f2a013609a800b03c2021c026806e810f113410280f080a3020c01e8005007200d409a800b0a820bcc04092c501e200fc48c8655009b0d4441c403f806a173401f804d00a1020601e8005007200d409a85cf0e661cac04081e0810700d4041804300b31e540024043808604d402c81e0810700d402181350072001401e87330e5602ac040c07f070e0e4203fc601287604d4007800b07220bcc09c807b0e3a148203dc1f10a7a02340f080c70922092c32b403d800a00d409a803d03e201ec2e788ae80f704d401a803d0a7a078400581f10922001422d803916ee195c90b839080e317342e7865280df1954030c4870cb50166002803b0cd2194c241863880a300e401a800f00161714038404d86a2196a01fc0c90652010a01ecc15000b00d409a803f1b6201341738061000a03240f0853d0c510016030804d070e0ddc126803f05d20b9c1bf803525ce01646d8803b007204d4005803d000a18a40f8808d01960ff45ab877325f24d8c2d58b9300a202241078983124602c4504405181ca01440378ec307a201d60168ef280df) (q (ReplayFast.packedGroup 6 0x1f0a03fc06301d501de7dd83a51f6501ae016806b00fe00ec0028077010203f40088109005250c203fc06b000a01dc040810100fe022c19283a500524ef2045c06b000a01dc04080fd062600a430b9421204901de082806b00ee01fc04580930076004430b81092315024e04583250022185c1d2810922fd022e045803b003e185c0bd94211cb9022e189801f034244bc5b98c1280ff01ac03f80292842185c9e1407f805a01fc035808b00762b62045c31302a501de0358093007601fc002807680ff5084035c10500d501de016812680d701ac03b808b00fe00b400f806301d6396409b819c80ff03d4045802d003e01ac03b861700c603ac03f813702ca047203fc3951bda397414a82f1005202fc25a84cd1bfa397c03f82b50bd104de0b483d5072a018c0e380f30ae22c8c0bf85a5075904760148e0481eb022c035807700c603ac30b8395003e042472440d1838e03d2045c0d101160662068c08b0c3203440168077003e01ac7268deb072e00a46fd934f00fe137428b8e55056a2d840848e5281a3022c0cb40bb801602ea045c02d011502ae2d084d28117022c30c81a322e5022e0358077000a022c01486190c2e02ac0b8818f01c240848bb9453159a0344178938d09a502ae75880891d65022e04582270c3204740d7829501560fec0fe820103f246fc14240ab8f5e1ecc3d291bb015607e208ecfb1072e185c0848fb681171864892912f03360a541ef93150052137480484d9226e0ad40459272815707fc1424077820a00b4002808100d602ac08e8077026e007c72c80db1cc504de00f8e651c8a38ec09b92a11ccd01de1ca87970ee605bc89d84031d6e089c8ab93950f6a1dac03b411d805a041408e80ab03331864727411d815601ac30c819927d64be41ef93150346112c341811d0a160a942b485a3036b1bec61a870083470e5c08481a283331864055810522e502ae0028081015606640da8617005a05ec00f93251cb906d60b280aa833302ac016800502ca049c3cb801f033102ae0168093036a001404080ab03430c040de861903424f2c421838f24dd06f62ae82f103ee12d45e740ab8126001404080ab2796007c5bc4093805a001430c9171072e042404941b5805a001404081b5037a05949928ad8837b45543cb8fd2836b18640d7d14d072e04240a941978c32007c71f413f848e06c2089c433101e100c8d28c8516963102068c2f10e22199c269842f0c6901ae01280050226020403580fd020203440358313004a0014089808101fa000c0da857b005a00a4a24406b805a01aa068c0291db101ae0688025072a01ac09f8797003e052c6f0413f817e3cea035c02501a20e5409f8797003e01aa09fc197056a04fc01280d1000a044c040801f02d2376c7378d8101ee089c30b8c031e720bec981857706f504fe06880251e321e5c09f40d1805a03420d6d3032416515a0cfc39503790166388805917024cec1b78634824b185c0924197804a065c0168f20832f0e5c08486171e4d03ae1ca8196801f19ec00740e7886a428a019c0170d0603dc07580330986039a089c10502250186395806115ed066e7cd87971f31066630b8e6082f71dcc3f38d8082a7185c8a84113805a044a0a6c2ad167d04ae30c917082270344089802502ca067a089c0d1000a0094089932502ca185c7a04113804a03441ca81090c2e3ce2068c619004a3cac1cb81128127185c8be400582f6024c00280251dfe355c90a4093812615fc9ce93cf01a2054c2298005005a06b2049c15300ca04ac0028399029a15e45be91ff08024c1459d84550c3203fc00180bf012633dc0cd906e829b054c09580050c3241cc5b3814c82a7001430c8153273a4f3c2bf80d1004a106479641538c3204ac0128ee7005a06ba068c10106d1001606893a1000902ae30c912e800b00140a980ab1aae00140cc815381a22c7c0a940d1805a03440028399038207145b39047279e15fc20b8183014d07160e080d10732076c9ce93cf0afe114c0148fe902ce2f8c0bf83070b5234e466241c18382072c0ec41c181a2070431f81c48383070412780d1247207540ee41dfa8323be20eec499054e4c7426b80251e06070c7608299047a2efa0edc0d1000a0e648228615021241320e0c0d10382076c9ce8453213d076e00280d10382355c82341c181a207020ecc00501a206660128ede81a303440e581d881a300b40cc81d9000a12640688b671c190766016819902a64e74229857f279e019430c8029204203f40e38b2283ab0e640844153805a06640028d5702a506660168005033206bc0e5c419279d06f607e8196835f06f401281ae837b06f4012861708863bba0dec0251dd106d60148ed2835f00a476441998c320e6401281138c2e04247984005833206f40028112833300b40da8199060206f4089812b00ca12642109341037e4b8c2a881af17e1066601681bd022604ac21092e3213d044e01684990225051685c929b1fd1044e0de812b02262d9c66280d10379044e095839902261aa433f8144822706f46ab81bd00ca06d40958e8f1ef243340cc82b5022606bc1424113a1723de425c87c50ef606bc08941bd805a06f409581c5804a070e77d80df1e0106f609581b5073206f49508025028a19fc78241bd825607020a2c145037907060128ef4837f12d4178847a836b) (ReplayFast.packedGroup 6 0x2840e1801f0082374a093c025004e423c050909501be0104093404781be02b40234201820a3fb2056cc67269e02b202cc66700b101de03b83131f6107fe79a83131e5507f630a80891c4507ee0e3818a83f310843a341f78066431200cc033003107d605090a483e3028485941e5814243420efc7fb1026000c1da41d98cf60bc43888c2f06f507062ae82f1096a46d424f8403101e4ffca2b41bf8e322f5a0cec2850d6e0a2c9f0418f8142435a092c003050e2fc43e284b50ff604920bfc0fd010105c606590b082db0a54080416783ee1fec40993b7214504de0708015271504ce070801500a5006600c90c881cf0654305818c814318fc00c407d8c421b1200cc10500fa0064020800501ce355c1f790890142422c127909302e208fc04482a709ae06645df40e780321e5c03ec033211e335c019801902663de486390b9211e00a47f484b9062601f400a816f00ba514c07384d3281a10bc9bc40e785e20a9c0ab89a680fb00cc00c813301ce42b484f8f79218e42e484780291fd208f425c8e8f080a46d482381b7038e018c01990c721720c4c178807d05f60c1c5fd92cb055a06340948ba480fb0bc433d81c700c600cc86390b90626062c03e80952819039e07390c4826700cc0b38033026e4314863801902f6411c847813300fd04de01980e7800a423a050c19d000a3bca00cc01902da06fc050818f01ce05fc09b83ef01020c041cb88430eaa1f1c9e48287021206620c7c0cb000a424a09bcd57026d05fe07380a116ce02040659325031d039e05080e7072e05fc70c86150212388a0bfc3970212007c0bf4137872e42ec08481de81cf02840738e13007604dc0ec40e7814200ec09b80e680fb00cc863831317c615dc30a81e500fa432a065c0cb219d06fe70a801f2111006600c801b003e3bca0c7ce1d003e424200cc0191c2505c67b884b92119028601980a082db385c00f908a82cf335c847414d8082007c70e41338052512a073c01f03810286662908e812b05442828050806700cc04a80ff0269025601981fb06260252019c10502e204d4019809480fb1c449184033a8a201f421a83ef00660204073855d0ff21e24a21830110aa11ac0a6816c8067510c01980b300fa07e40508075026613740e38063005a01445d28f710286054415690eb212e4fcc36c8711031e4e6c0c540a180fa00cc0fc80a109ca04ce0df849d101a203c8d387f7074101f60fa81f1006607e4016813300ea00cc05981f9005a01f403290411ee23a2c0b384b9101618543bb909728ba47020fac02d212207d405941338c2a04ca0fac07d00ea071c0fa41fb806607e6016908c83eb019c9e7857f164504ce099909683cb071c9318ba482cf3dc484c84b916c900ce0b8813502ce00cc0594075804e01d20b3c1670129078e0bd808082cf02cc0f1801703ca00b40b341e383c607c6016909082cf0e5405f909881eb0e5400b8167085a017407080d501e9079621a84e50e9e12d45b2880d101e469c3fb8865077d078e01684190ee6324a0b8c02d212904d60169244822f000c004811680e701ac0394125a49a0fd2080c227243101ce039810101960fbc1cb8617264a0204084803b003a006c80181371e2501ce30b83ef00e60e5c0848e32820301ac30c8100808f199c0238c40819704141f780730196387c00f909281970fbc0398125003e04140654125820a0e5c30b8109223502b60568c40819701ac7184043852a3e3a020c79700820e5c084812480831e5c03981e303ca010486a93150052145c7f5404180e6079485d80cb026a078c0b88105072e009477e8f7b09721aa415a80291fd6010426e8503093a49cc5b0880d0516434c42486b70d9a010a0f2c06b03c701cc0de910082e30414a0a917a80e71e5c06581e503c601cc0b8810500d607c4202931525f2137421983f30ff220440df849c83e301ac1cb861502123a4a0b8c105074a05c2039c1f1020a078c1d281e503ea04140358e9125f2101421983f30ffa1d540128eff27d6435c11e91d50c92088432e80730c7107d60658171872e05c404041f183ca078c035839703d7185408490a683c707941cb80bf262a137408281e300d60e5c86182b5021243045b08f7683cb07940f4c6150c320e5c084909683cb4234080c397021204020e7c063020a1d2c91480c7039e1472065c79703ca032c8a78619215d032e0f281e903d607c40fa81f921aa07940af81050f96032a0fcd2a10bd643449f58efc83eb079485041f183d2079485d41eb83d2079484841e980d6186488081e58f2e07920f3c05d0b36167c9bc41e5a796079408283970c2a186408490d883cb04140f1d10300d642f20efc6150c32434a020c1c700c6059c0288ba5029e01041628357018907761c3824c83b7007c0ecc0291be9071630c9096838300747f041bd8c3242420d7ce8b0c323a620cdd41b217506660cc82950335068e00d8e2e83430a547c6419d9e1e01ac77e419b8532425a0cccf71052e3e4a092c1250ad905de0bb81de81070e04041419785ae16d2019c0ff006504a62cc81288217105c08541918736064205cc26f017101be244806e80b717c402d418f8cf2517a0bfd4372119054e429908a824f006c709411d8cce1022080c617220d03d69008f85013103465bb80d081271574180924110aa1eec60b408b844e)))) (q (q (ReplayFast.packedGroup 6 0x1bea038c397001a026406289ce80c300540308397001a0e641ae806f018617545ed842b08c5018602e800f072e0e6403880ef01da0384030846280e3003c02e839b00220e54006807100f217bc2f8845f0b8e134c03a8b25032a0d441258bdb070e09bc1508253014d01e6007864f0ca218fc02e839b00220e541cb800d073200540748b4525d62c94231805700aa04b42fd82f304de2d7c0a084d303624bc419c813b21c6157c44e8a231456170c03c40e980e2003c328805d002200342268247049203a407881370362098408641378c1a06fa086d39f002218340aa818b04c604e4362812081d317e411b4071801e193c006801500e210bc04c86050c6901c60078015073200341cb839b00ba020c03080710492193c2c091e501d2025c302863681d318cca0e8cee80e32c9423185fb09061d32030c64f0022117c038817716a6008c074400f80ba0e6c00883950c1a0e5c0068399002a04dc12a938d01c2061403080c3001e47940418483049a118494b825f021a17c42e681410d96134c069c2650241003e1cb8399026e09540c280c3072a0e6c03080e1271a017411f8011001a0054007809726de069423082a10be2171c26981950512094c13780a6801f0e5c1cc813704aa0e541cd81850186018407080a300ba0044006806906fa0d440ca85c708c2094c007848709ae22740698a22830b0e5c1cc825501c24e340068015018a17542308601090612148f28c49025904de02e823f030a003400a80e1235e031c1ae824d01061d2c09b41858c3204f61278397073209540bb8395220201b410489808263068487a412387360e541cb823a82430e6c1ca860d072e1a8c09040e982822faa053c9a7129207cc4b34095847a269a049c60d057e1b7c9a9408f847224a203ec033211d017602e814680c30ddc0ee405d87360e5c035805d00c2485202ec06b0246029c0478011072e025402e801880c301ac0538397001a0e64040807d055a018401981f7012607d2030c123014e023c0308bd10a924e42030c08f024601f416082ad073202040538015046a0c046018bfb044208c43a38213235e032403085a9159e078203ec06b0246029c070808f072e003400a813d044a141403e8515029e04c406280e90492020c0f381b10e36061203ec13316a21834395807c827b473c00c4123814e0384047839b072e0e6405a814f02a206a40918a6d027a01ac12890c521aa139415a89c2827b071c1cc808107360e5c0358235242a0e5c006802d01260ad48664123873600441cb800d018e05042e68518816b0384008813316a2048c977813d016a06a612f82c4824700340e98acf018d029e03a8619072a0e5c0d440358c1a029c01a409f87360e54306800d09ae503426985a10b46027c98586a0816b00440a782e70279029e3068232811f029c0918257007b0e6c30683970316098c363803d0a3602d4047418b85ea0bdc099412387360e5c28f82c904d2062c134839b05920e54603839b072e147c1ca8122814f029c133826980520e541ed42678736029c16483970a3e0e540c582670247048c6078fe882470e5427289c3056a048a133c39b072a301a0c5c39b072a0e5c15c89c309e213a41a640a7873618341cb800d0732029c0c5806b00ea03848d780c5039a0b0c01c872b252e0df49b74265825a18849c5418b814e095c0a2c39b0c1a0e5c00680e117d2031412f8a570071029e12b8145073600443068397001a01ac05380330e56091c12481b105120b0c0d280390315029e1cb80a6828b0e6c1ca839707320204035802d028a431a064c0e1001a03245f4426385d20b9c099426185de0bb4099425f801a0d5c1ac80c484b3009c8864223804600a40bbc2591e160e54084822302ed096630c807482ef3c4c12c81771e261e5c00f8dde84b300b479c425780d601d2129c4b505e2438a128d11500d6433a115c22b21cd090e07e8a7e84832e8c96c8c48842b106410a423f8142425211ec19902a508ee26b81208233270c46881191251048628f90e30472287202cc72b00b10176070805d038e1d2c09080f1089a08de0f38c2a82b736041f394550a8a056a11ac02d03e90896035801883eb08ac03581f500d602243a4806b044908be333821d14662b4c45041df9b422b843e281df289508b603590b8845701ac84f408d9ff602347fc8ffb0112502a046c797011a364c2298fe11ffa01cc7fb4137870e09bc09b421785e244420f8c61921fd051e03581f081e703cc1ea84cf028d07c60f8821701be01049df422980ea041486b80db2179063e06f8105031d089e00f8e20844b036c03a41fb85f607ea111c61700e90876333879500e2146210cc07b00a1085e035821681d3078407480f0842f00b4856421589860eb20d4c02d0351048602f80e108be0482109c05d272d034603180d0841f009479941498976052496f420d805a4982105c4b92369080e03180c5038e4e2a09fc20308c501ee6af94551b22348a000c001020a117402683c701a201ec8af4107849204fa068c1c7072e013422e80d08157307c05540e5a69e041c1c9841d01c9082621b843b22e9081e0168ad6840b01842314203990a174c9a341fb81fa07ea065c105019505c6082817083cf00540f341c987de01020e1c1050749049e0e481b080eb049c0e180751df5070e1db81271de6) (q (ReplayFast.packedGroup 6 0xbe0cf802f1c65012e82d80fd212e18fc8768063038a441c03f815d21f63a8c0cc810105f64bf41ba8381049a090201fc419006900f600d8e328073008488840378832042c07c818103c20f9410a4035a12206f488080fb006e05dc01a8e2f003a3ff401080f3221500de0d18035a1d20b2c8488e9d0c2e446407b90f50262040417d81d88017002c0b5402f803605da00ac00b02dd004e00a800b0025003e013817680170e6c008860d001e002c0178035014600dc32d865304e6092c5a9835d06a21b2c02d80390a2a1c0c61d859d122900e6005860d006e00bc1cd80350146003c32d865304e62d4c365801104960d7402d8351072e4c6c2f24037801e002c642800f005e1cdc39c80350146003400a824b04de09b401f80ed00ae025c04d854b09162da201ac02f001e01740bb872b006a003c005800d01c2031c00a8653006e04bc0254037801e002c32980e1005e183400a86c90d8900d6007800b235e092400680e1018e00bc1cd860d072e00f41618038805f002c007863f00ba0e6c1ca839700d200c401780a301c246bc01a8beb0a3e0b2411c8a0d1386228423a80d90eda21bc01b8a3d0c9a2b4c5194037868e1ca415b8152806b00bc007800b235e092412380b5029e06c406a8151001a03840638d7303a61d2c02e8011002a00d4066803703c206ac991941d042500de124824703621c5406a839b072a18341cc85fb091616042698c4f009e02e4352402f806e00bc005800f073600441cb800d002a014c1bc838701da08443378087058a015c32b854907d2020c1368a55012e05040d3811480a700bc005800f00a6195c1af824a80a7199c007404b80aa187c029403f802a0d7c12580ed0f7d00de017805d073605dc00583970a3e08e44908a0d125202c4054898911420d7c076824a805f0174005800f0cb6194c592827316a6092c1a88377073605dc03a839707320a84017851f047228344e189db13560a0c098843721e500be1ae8351073600443068397006e05040a885190b8a1c0a005c00f00221834030800b00e201e4017803f25e2023c92e85c70ba652340a0403f80f2002c017806f02a201c4030800f00ba0044006801501c2117c22680c503a203240f081e7006a0334584941d25860c2a01ac39b072a027c01a90e3054e0252017c07900160184007860d001a00bc07080c503a21cac32a803f017a36fc099861d0d8900fe070860d002a195436486c2805f01e4038839900160184007805d073600441ca860d072e003400a8031168a024404785ef24ba174c56781410caa1b0c01782c109a61b24076804b03620c3401f90e3054e26142af89a7145625241a4873f04b61f72047c397001a0e6400a808e81230e5c0068399002a1454047c4630bf612242419369013101e6038839900160184007839700f205145a2808f0176473a047c39707320b0c1ad834f0caa121c23185c70bc901e61cc800b01020184007863f00ba0e6c1cb80690062147c1648239131201e405180e1014d01e61cb839b0472147c5f581770372024449440718732002c0408061001e01741cd839706ee0dfc185807117d62fa40bb81d7037201e428f808e80f30e5c1cc85e50b8e0812038c00b001e053c049806f959e004405a92f1016d002e030800f00ba0e6c1ca8397073201c407780ed01c201bc2318b450bde002c2e385d309a601e4060809d029e2b3a060c60d0dbe1b0a04ec39b072e048c16482390dc6270c5178a3d143a28dc298819680f30e6c008860d072e003407381410d962fac0ac8239023101c60388061001e18fc02e839b0c1a0e5c0068069006201e405180c51892073404e82c3014e00e63958038814f0e6c1cb851f047222844e1825d01ae0d0c122876c813b0e6c1ca860d04c2062c01e80e902464e7c9f6407980c2003c02e801500f20dd41bb837905421ccc1cb8399168a0e6c00883950c1a003432a848708c617bc92e800b0b8e134c07381410d96034a03cc39707322d14030800f001a005404e8079014e02640d380c1021e4d1a060c05705e60152053c483085e18c40f6865480f30e5c1cc8b45001a025c04d81a70906273c0f680790ca902761cb8399168a0184007800d002a0df404e8097077606942e980c1036101c6030800f00220e5c0068399002a01c405380c3032a064c92e81a5019e2d1423192eb0906015c02a812d01360bcc13a8126819f0044038800d0186064c0d381a5001e01840ca925d014e223402e839b072a005403480a3089a31240e681e1273e261487180cf013603a40d88275040503a6130818b007a0482067c63f0c1a2f944c8862d0cd64bfc0d840c380e2029c0af8061001a005403480c3018a05d44738097013218cc0678996818701c4053806100ba0e6c1ca8397001a0e6400a8b45139e0264a0682531309029e0088397001a0e6407780e100de118c2e3819480e30184007805d07360e541cb839900e203bc070846302ee2d142f7800b0b8e134c4c4898d130a126c12c407180c2005400780a7072e00341cc80c5168a01c40d380c3013603a432a8355021e015c02a82f3058d03a66de934681870e5c1cc800d018a120c09f407180220034038818c814f057c1cb800d073201a4037925d030e05cc4468099131a239c241858b08c6028c03c865513221bbc5a08321132d01e63068dbd0c5a) (ReplayFast.packedGroup 6 0x44e404090c501160a547dc404f8ee6106410780348097000c0f1403d828e214a01dceb5002a395a01cc07508ba364c84e40378256431200cc0a1003207241134003800601fa019c00301d500be00180a4804b000c0be401580060052000c0010011007695081468013000c0318160800700240158002801b05ec01a4003803a000c2bd800d211e508401c401d801200ac00e40238016415200ec00d00460c4c87f8009003a355c111401d801a008c18990ff008238ac00e800880470414019802f004a008c0e190c680470034011910c806742c4012c619004900be0158008804b003488180090076013a006c02900130034012802f001201ac7f34009805e003400480ff0c3242c40e19214805f0094006800901fe4d448814025801203fc08b803b001a002407f8025242a0094006800901fe424a012c03b001a002407e80ff010201ac8868fdb21ee0a5494f802702ee4f6c008c08b01ea3a7a006c003002215ec008800d004a0104189806b23410096002800d8626423400480ff001a0c4c7c480fd20aa004414a90e50602022c3e182871d3208843e087c7234a087c056884300da062401a4011806600bc01280110626002407f90e5006e045c01a4037862643940bd80211c4d00ce0168010805f004401693fb004b0044189800901fa03fc0168025005e4152012c025002200b4019803502ce00440168033006a00dc0044033806600241898011005a009401e90f11f120a5401093990f8610849c38e2a80670094008802d062600cc8788f8903663a62019c03d00110096008802d0626009403a8033162e4232012c025002100de07f800d004205ec7144025805a00d4189942f21164234180855d024a05940cc4011862601441168051004a0c4c1158037009601ac862855d060200440ef8125219a058c0ab4051804a08ac0258313006e0c0488590ff1f1615740928295211d0096189800901fe009408b90fe804b0c4c11580370096002407f8025022e01da012c31301fe00f485c8295004a022c3e1820d03fe3ac411081f8807b03fc08b4037801203f407f906f005f045c0bf8009805e00dc0048055204201046fd801f011900be0178037820a00f4081400980a2000c0048117006e07ba028c05100ab0c4c30c820080a300bc8108d5702f23fe2017c02d1ff2186409a40238076440a00dd08f0027059401c400b805e004c005857f00464e841cc80510036185401e802b1ff24f3c20e818327310146017801303aa002a009c02f007a43c430c8012804700bc01e802300ae43c2009c02f2116004c011402f80d600140178171020a4852017c06b000a007c02a802f072e01040dd402f80aa014400f806b005e386c712803300b22d6a017c06b00b601440db805b00aa014412b806b006600bca1a405b805a015403590cd00b2006202ac06b00aa0064002806b003e0144044804116b50156333802d0d520144189801f093201ac002803d00b6017c30a80552195017e12b8063000a0104000816080b7095c035801503fa386a028c01f00d6001401e90bb009338640e4802d045900be333867f0e562bdc06e81bf020d004e0198075211613ac005400da1ee0c4c878400b8046003402f804900160c4c00986190165002e0178191004600ac7ff800b253d012601e800d00464a8c01e8023001649e2006c03d035e012401c861905e21c44011803d00563fe402880bf00b21774006828b24f6439409e81fb0201014601e802305e212d4082910300563fe4388867b076e44242728b65004e203440a817710921f1c0ce82ad174a04a410e81b4809300f4011908d0c2a006c17880330c7e009c1db81050212016433390932132501c27285a100420124117402380a200f4011803500e6423402bc1e900a1008e02883970212006c30a80511aae05dc01e802301ca3fe2028d08f03e200f602b861700ae072c02d803500c201cc0288105221a439c01e8f8a80c3015c02d805121e60176044803880af016c028814b211e015c11f405b839601ac050805b00320104113405b828e059403580510296016c08e8f7880b7052c0b2806b00a2016c08e90cc80b704140a5805102ca01ac12b805b023a432a02dc2b501420e7402d802916c213741e38fe902b6086202dc229218d015e0b2811c80a300b402881650035014630b810502960edc8458075212601f40b2821d02b6006c0cc8f7100f6384c0a480511fc10156a0380ab05e1014e0a38034809f00ac886404b828e43ca01fc6150212006a01ec15f052a00f482b803f02023a6c0b481f0807f00f47fd829500360bec10b9303096a154424f880f101620548d287f70eee1f1c0d683f70222047c1108143055a086c12180af02ed00f614a801b007a0bec10b9303096a154424f880b102a1ddc3e393d0807b0a5408092191d36007411182211c5a00543a38313085a43fa01cc617003500be30a801ba12e1de40178e33007a05dc01c801b01b6447a01ec03d005f186488383950036447c05f815a8037012c888802f006a00fc7199097003605dc2298d930ef100be84b804b222200bc082911b0c324c94883403f838a00fc883404ba12e186488380211c6600fe082911b005e05ec01f8772805f00bc80190970c32441c015801d22221e5c719402fa12e1de4025905b21f605dc017909700ce00d401380732221))) (q (ReplayFast.packedGroup 4 0x1d400a839700120104026845d0336058c0e7800101c601140428c40802b004400a80050101005603a801501be114c97c81db1a0e001c00f8e21003a389200ac14d0027001c0a383ef003e004c00a8081005a185400b80410382388a00ac01f00320fbc03a8063005a005c026804108ba00240148df5038e03443a58b77010a011a009c01f0091001e00d80070026422403a80252142007c0e48e14800f001c00a801303d5005600a801b8022008200ac01300360052010c0132111006e00980a0802b00e4852401380d6003a008c02d002d003e009947300ba005c00780110c32009c0bb80150602008a00ac0211c5600547c4816d1d31004601e800f802e003c01a8011004e05dc017811a8023005c00780350022005c013802102ee00bc6f34011963e0a54013802102ee01940178dc902024c3c2bf8e0a801f005c007810521ee04141f7929f004e00ac0bb8fff0c32440c001808100860042007c01707de003c0b3800b0101003e30c90f1023600cc0bd905300c6003a00bc017211e07c400d8017820a01ac00b83ef218e01d400f8e1b0062012c85c403180d61854865810500d6005c1f7909f028e431c0058030802f005c0028206806307040404017802e00c487f8619211d00c600b8005006d005e0188017009e009401d800300a6) (q (ReplayFast.packedGroup 2 0x2001c00f00030004001801700ea02843cb80db044e000c00b80750002036c11f4003816600b40828075000200bc0018081001a424a000c00b000242340029041020a001c849855d1ee208fc3f4820b02263292002c035073200fa000c001028e00140658010800b063c0084001800a004c0f280110026) (ReplayFast.packedGroup 0 0x300d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38559 : (runProg 6 (evenMask 217) (s38559,get4 s38559 0) p38559).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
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
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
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
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6259 := (m.poolC false [10, 34] [63] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6521 := (m.poolC false [24, 57] [15] 0 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  intro h3 h9 h50 h74 h82 h83 h85 h89 h115 h116 h118 h125
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u117 := (R u125 (R u118 (R u113 Z2712 113) 118) 125)
  have u54 := (R u118 Z2734 118)
  have u61 := (R u125 Z3105 125)
  have good : Claims4 f s38559 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3672,(R Z7328 u83 83),(R u65 Z20 65)⟩,⟨(R u3 Z953 3),Z4606,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨(R Z1923 u117 117),Z5752,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u112 Z2481 112),Z6772,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z282,Z3978,Z7464,Z282⟩,⟨Z1250,Z4773,Z1250,Z1250⟩,⟨(R u48 Z2050 48),Z6130,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2933 113),(R Z6914 u74 74),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4182,(R Z7589 u83 83),(R u65 Z450 65)⟩,⟨Z1483,Z4981,Z1483,Z1483⟩,⟨Z2223,Z6324,Z2223,Z2223⟩,⟨(R u125 (R Z3156 u117 117) 125),(R Z7091 u82 82),(R u125 (R Z3156 u117 117) 125),(R u125 (R Z3156 u117 117) 125)⟩⟩,⟨⟨Z656,Z4392,Z7752,Z656⟩,⟨(R u96 Z1649 96),Z5222,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2343,(R Z6528 u89 89),Z2343,Z2343⟩,⟨Z3433,(R (R Z7212 u74 74) u82 82),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z3735,Z7353,(R u3 (R u1 Z92 1) 3)⟩,⟨Z1095,Z4658,Z1095,Z1095⟩,⟨(R u118 Z1960 118),Z5872,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u116 Z2674 116),(R Z6802 u82 82),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z299,Z4028,(R (R Z7504 u82 82) u85 85),Z299⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z4900,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z6190 u74 74) u89 89),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R Z2994 u114 114),(R Z6967 u83 83),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R u3 Z529 3),Z4224,(R Z7628 u83 83),(R u3 Z529 3)⟩,⟨(R u32 Z1535 32),Z5057,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2240,(R Z6368 u82 82),Z2240,Z2240⟩,⟨(R Z3232 u61 61),(R Z7119 u89 89),(R Z3232 u61 61),(R Z3232 u61 61)⟩⟩,⟨⟨Z695,Z4434,Z695,Z695⟩,⟨(R u50 Z1724 50),Z5304,(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R u112 Z2385 112),Z6576,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3465,(R (R Z7235 u74 74) u85 85),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z178,Z3829,(R (R Z7398 u82 82) u83 83),Z178⟩,⟨Z1167,Z4698,Z1167,Z1167⟩,⟨Z2002,Z6020,Z2002,Z2002⟩,⟨Z2795,(R Z6830 u89 89),Z2795,Z2795⟩⟩,⟨⟨Z342,Z4074,(R Z7528 u82 82),Z342⟩,⟨Z1405,Z4921,Z1405,Z1405⟩,⟨Z2162,(R Z6242 u83 83),Z2162,Z2162⟩,⟨Z3044,(R (R Z7039 u74 74) u82 82),Z3044,Z3044⟩⟩,⟨⟨(R Z564 u67 67),Z4274,(R Z7658 u85 85),(R Z564 u67 67)⟩,⟨(R u32 Z1576 32),Z5108,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2275 112),(R Z6409 u83 83),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7149,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z747,Z4490,Z747,Z747⟩,⟨(R Z1812 u115 115),Z5525,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2410 48),Z6702,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3557,(R Z7263 u74 74),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3873,(R Z7425 u85 85),(R u65 Z227 65)⟩,⟨(R u32 Z1212 32),Z4738,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2024,Z6076,Z2024,Z2024⟩,⟨(R (R Z2862 u52 52) u54 54),Z6860,(R (R Z2862 u52 52) u54 54),(R (R Z2862 u52 52) u54 54)⟩⟩,⟨⟨Z380,Z4126,(R Z7564 u82 82),Z380⟩,⟨(R u32 Z1431 32),Z4942,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2198,Z6280,Z2198,Z2198⟩,⟨(R u116 Z3092 116),(R Z7069 u83 83),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z621,Z4334,(R Z7709 u89 89),Z621⟩,⟨(R u96 Z1608 96),Z5189,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R Z2318 u61 61),(R Z6482 u85 85),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3340,(R Z7186 u74 74),Z3340,Z3340⟩⟩,⟨⟨Z777,Z4542,Z777,Z777⟩,⟨(R u116 Z1856 116),Z5649,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u48 Z2460 48),Z6746,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3618,(R (R Z7307 u82 82) u83 83),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3684,(R Z7333 u85 85),(R u65 Z28 65)⟩,⟨Z992,Z4622,Z992,Z992⟩,⟨(R Z1945 u54 54),Z5800,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u112 Z2485 112),(R Z6779 u82 82),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z287,Z3990,(R (R (R Z7489 u82 82) u83 83) u85 85),Z287⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4777,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2065 112),Z6142,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2959,Z6930,Z2959,Z2959⟩⟩,⟨⟨Z475,Z4196,(R Z7595 u83 83),Z475⟩,⟨(R u125 Z1508 125),Z5001,(R u125 Z1508 125),(R u125 Z1508 125)⟩,⟨Z2228,(R (R Z6349 u82 82) u83 83),Z2228,Z2228⟩,⟨(R (R Z3180 u54 54) u61 61),(R (R Z7096 u83 83) u89 89),(R (R Z3180 u54 54) u61 61),(R (R Z3180 u54 54) u61 61)⟩⟩,⟨⟨Z663,Z4400,Z7774,Z663⟩,⟨(R u96 Z1653 96),Z5235,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2351 48),Z6538,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3446,(R (R Z7217 u74 74) u83 83),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z3758,Z7362,(R u3 (R u1 Z102 1) 3)⟩,⟨(R Z1119 u54 54),Z4670,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R u118 Z1967 118),Z5958,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R (R Z6807 u83 83) u89 89),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩⟩,⟨⟨Z309,Z4042,(R (R Z7510 u82 82) u85 85),Z309⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z4906,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨Z2125,(R Z6198 u74 74),Z2125,Z2125⟩,⟨Z2999,(R Z6980 u85 85),Z2999,Z2999⟩⟩,⟨⟨Z539,Z4232,(R (R Z7639 u85 85) u89 89),Z539⟩,⟨(R u96 Z1549 96),Z5062,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2247 48),(R Z6386 u82 82),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3236,(R Z7126 u89 89),Z3236,Z3236⟩⟩,⟨⟨Z707,Z4446,Z707,Z707⟩,⟨Z1753,Z5342,Z1753,Z1753⟩,⟨(R u112 Z2389 112),Z6601,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3512,(R (R Z7240 u74 74) u89 89),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z182,Z3852,(R Z7403 u82 82),Z182⟩,⟨Z1194,Z4714,Z1194,Z1194⟩,⟨Z2009,(R Z6036 u74 74),Z2009,Z2009⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6836 u89 89),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R Z349 u67 67),Z4086,(R Z7535 u82 82),(R Z349 u67 67)⟩,⟨(R (R Z1410 u83 83) u89 89),Z4926,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2168,(R Z6248 u85 85),Z2168,Z2168⟩,⟨(R Z3050 u115 115),Z7053,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z588,Z4288,(R Z7682 u85 85),Z588⟩,⟨(R u32 Z1580 32),Z5122,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2285 112),(R Z6414 u83 83),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7167,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z762,Z4502,Z762,Z762⟩,⟨Z1818,Z5538,Z1818,Z1818⟩,⟨(R u112 Z2430 112),(R Z6718 u83 83),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3566,(R Z7275 u74 74),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z247,Z3877,(R Z7435 u89 89),Z247⟩,⟨(R u32 Z1219 32),Z4743,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2028,Z6106,Z2028,Z2028⟩,⟨(R u118 Z2869 118),Z6878,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z386,Z4138,(R (R Z7570 u83 83) u85 85),Z386⟩,⟨(R u96 Z1445 96),Z4958,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2205,Z6287,Z2205,Z2205⟩,⟨Z3101,Z7073,Z3101,Z3101⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4346,(R Z7716 u89 89),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1630 32),Z5198,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u125 Z2327 125),(R Z6497 u89 89),(R u125 Z2327 125),(R u125 Z2327 125)⟩,⟨Z3376,(R Z7193 u74 74),Z3376,Z3376⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4558,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u116 Z1863 116),Z5681,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u48 Z2467 48),(R (R Z6753 u74 74) u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3644,(R Z7311 u82 82),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3703,(R Z7341 u85 85),(R u65 Z32 65)⟩,⟨(R u116 Z1034 116),Z4632,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1951,Z5849,Z1951,Z1951⟩,⟨(R u113 Z2520 113),Z6790,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z291,Z4002,(R (R Z7493 u82 82) u83 83),Z291⟩,⟨Z1312,Z4785,Z1312,Z1312⟩,⟨(R u112 Z2073 112),Z6159,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u50 Z2964 50),(R Z6952 u82 82),(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4206,(R Z7602 u83 83),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1521 32),Z5005,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2232,(R (R Z6354 u82 82) u85 85),Z2232,Z2232⟩,⟨(R u125 (R u118 Z3189 118) 125),(R Z7103 u83 83),(R u125 (R u118 Z3189 118) 125),(R u125 (R u118 Z3189 118) 125)⟩⟩,⟨⟨Z668,Z4408,Z7792,Z668⟩,⟨(R u96 Z1657 96),Z5240,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2361 48),Z6554,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3452,(R (R Z7223 u74 74) u83 83),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z141,Z3762,Z7374,Z141⟩,⟨Z1148,Z4678,Z1148,Z1148⟩,⟨Z1972,(R Z5978 u83 83),Z1972,Z1972⟩,⟨(R u118 Z2776 118),(R Z6811 u83 83),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z320,Z4054,(R (R Z7515 u82 82) u89 89),Z320⟩,⟨Z1371,Z4911,Z1371,Z1371⟩,⟨Z2134,(R Z6208 u74 74),Z2134,Z2134⟩,⟨Z3018,Z6992,Z3018,Z3018⟩⟩,⟨⟨Z545,Z4246,(R Z7645 u85 85),Z545⟩,⟨(R u96 Z1559 96),Z5066,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2254 48),(R Z6391 u82 82),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u125 Z3251 125),Z7134,(R u125 Z3251 125),(R u125 Z3251 125)⟩⟩,⟨⟨(R Z720 u74 74),Z4458,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R Z1761 u114 114),Z5417,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u48 Z2402 48),Z6618,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3521,(R Z7248 u74 74),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z187,Z3859,(R (R Z7411 u83 83) u85 85),Z187⟩,⟨(R Z1198 u85 85),Z4726,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2015,Z6041,Z2015,Z2015⟩,⟨Z2833,Z6844,Z2833,Z2833⟩⟩,⟨⟨Z356,Z4100,(R Z7542 u82 82),Z356⟩,⟨(R u32 Z1414 32),Z4930,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2183,Z6257,Z2183,Z2183⟩,⟨(R Z3074 u52 52),(R Z7057 u89 89),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z600,Z4302,(R Z7694 u89 89),Z600⟩,⟨(R u96 Z1600 96),Z5137,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2295,(R Z6422 u83 83),Z2295,Z2295⟩,⟨Z3322,(R (R Z7176 u74 74) u85 85),Z3322,Z3322⟩⟩,⟨⟨Z767,Z4514,Z767,Z767⟩,⟨Z1845,Z5568,Z1845,Z1845⟩,⟨(R u112 Z2434 112),Z6733,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3591,(R Z7290 u74 74),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z267,Z3881,Z7445,Z267⟩,⟨(R u96 Z1235 96),Z4749,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2035 48),(R Z6113 u82 82),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u118 (R u116 Z2878 116) 118),Z6897,(R u118 (R u116 Z2878 116) 118),(R u118 (R u116 Z2878 116) 118)⟩⟩,⟨⟨Z395,Z4154,(R (R Z7578 u83 83) u89 89),Z395⟩,⟨(R u96 Z1452 96),Z4963,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2209,(R Z6298 u83 83),Z2209,Z2209⟩,⟨(R u125 Z3137 125),Z7080,(R u125 Z3137 125),(R u125 Z3137 125)⟩⟩,⟨⟨Z646,Z4362,Z7733,Z646⟩,⟨(R u32 Z1639 32),Z5208,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u125 Z2331 125),(R Z6506 u89 89),(R u125 Z2331 125),(R u125 Z2331 125)⟩,⟨Z3394,(R (R (R Z7202 u74 74) u82 82) u83 83),Z3394,Z3394⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4574,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1873,Z5694,Z1873,Z1873⟩,⟨(R u112 Z2473 112),(R Z6761 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3660,(R Z7317 u82 82),Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3710,(R Z7346 u89 89),(R u65 Z68 65)⟩,⟨(R (R Z1063 u5 5) u17 17),Z4646,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R u118 Z1956 118),Z5865,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u50 (R u49 Z2532 49) 50),(R Z6796 u82 82),(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩⟩,⟨⟨Z295,Z4018,(R (R Z7499 u82 82) u83 83),Z295⟩,⟨Z1317,Z4831,Z1317,Z1317⟩,⟨Z2083,(R (R Z6178 u74 74) u82 82),Z2083,Z2083⟩,⟨Z2985,(R Z6961 u83 83),Z2985,Z2985⟩⟩,⟨⟨Z518,Z4216,(R Z7609 u83 83),Z518⟩,⟨(R u32 Z1531 32),Z5016,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2236,(R Z6362 u82 82),Z2236,Z2236⟩,⟨(R u125 (R u118 Z3193 118) 125),(R Z7109 u85 85),(R u125 (R u118 Z3193 118) 125),(R u125 (R u118 Z3193 118) 125)⟩⟩,⟨⟨Z676,Z4418,Z7813,Z676⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5258,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2375 112),Z6560,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3460,(R (R Z7228 u74 74) u85 85),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z158,Z3824,Z7381,Z158⟩,⟨Z1159,Z4686,Z1159,Z1159⟩,⟨Z1992,Z5996,Z1992,Z1992⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),(R Z6819 u85 85),(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩⟩,⟨⟨Z334,Z4064,(R Z7522 u82 82),Z334⟩,⟨Z1380,Z4916,Z1380,Z1380⟩,⟨Z2145,(R Z6224 u74 74),Z2145,Z2145⟩,⟨Z3031,Z7005,Z3031,Z3031⟩⟩,⟨⟨(R Z559 u67 67),Z4258,(R Z7652 u85 85),(R Z559 u67 67)⟩,⟨Z1572,Z5071,Z1572,Z1572⟩,⟨(R u48 Z2261 48),(R (R Z6404 u83 83) u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3255,Z7142,Z3255,Z3255⟩⟩,⟨⟨Z735,Z4474,Z735,Z735⟩,⟨Z1770,Z5492,Z1770,Z1770⟩,⟨(R u48 Z2406 48),Z6646,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3528,(R Z7257 u74 74),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3863,(R Z7415 u83 83),(R Z191 u67 67)⟩,⟨(R u32 Z1203 32),Z4734,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2020,(R Z6058 u89 89),Z2020,Z2020⟩,⟨(R Z2838 u115 115),Z6849,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z375,Z4114,(R Z7549 u82 82),Z375⟩,⟨(R u32 Z1424 32),Z4934,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2187 u74 74),Z6261,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u116 Z3080 116),Z7061,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨(R Z614 u74 74),Z4318,(R Z7701 u89 89),(R Z614 u74 74)⟩,⟨(R u96 Z1604 96),Z5163,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2306,(R (R Z6449 u85 85) u89 89),Z2306,Z2306⟩,⟨Z3333,(R Z7180 u74 74),Z3333,Z3333⟩⟩,⟨⟨Z772,Z4530,Z772,Z772⟩,⟨(R u116 Z1850 116),Z5592,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2453,(R Z6737 u89 89),Z2453,Z2453⟩,⟨Z3614,(R Z7296 u89 89),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z275,Z3885,Z7453,Z275⟩,⟨(R u96 Z1242 96),Z4768,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2044 48),(R Z6124 u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2921 113),(R (R Z6903 u74 74) u82 82),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z404,Z4166,(R (R Z7584 u83 83) u89 89),Z404⟩,⟨Z1463,Z4971,Z1463,Z1463⟩,⟨Z2214,Z6313,Z2214,Z2214⟩,⟨(R u125 Z3150 125),(R Z7085 u82 82),(R u125 Z3150 125),(R u125 Z3150 125)⟩⟩,⟨⟨Z651,Z4378,Z7739,Z651⟩,⟨(R u96 Z1645 96),Z5214,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u125 Z2338 125),(R Z6521 u89 89),(R u125 Z2338 125),(R u125 Z2338 125)⟩,⟨Z3417,(R (R Z7206 u74 74) u82 82),Z3417,Z3417⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4590,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1899,Z5706,Z1899,Z1899⟩,⟨(R u112 Z2477 112),(R Z6768 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3666,(R Z7322 u83 83),Z3666,Z3666⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3675,(R Z7329 u83 83),(R u65 Z21 65)⟩,⟨Z989,Z4610,Z989,Z989⟩,⟨Z1924,Z5785,Z1924,Z1924⟩,⟨(R u112 Z2482 112),Z6775,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z283,Z3982,Z7471,Z283⟩,⟨Z1255,Z4774,Z1255,Z1255⟩,⟨(R u112 Z2058 112),Z6133,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u125 (R u113 Z2936 113) 125),(R Z6915 u74 74),(R u125 (R u113 Z2936 113) 125),(R u125 (R u113 Z2936 113) 125)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4186,(R Z7590 u83 83),(R (R Z455 u74 74) u89 89)⟩,⟨(R Z1489 u61 61),Z4985,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨Z2224,Z6338,Z2224,Z2224⟩,⟨(R u125 (R Z3157 u117 117) 125),(R Z7092 u82 82),(R u125 (R Z3157 u117 117) 125),(R u125 (R Z3157 u117 117) 125)⟩⟩,⟨⟨Z658,Z4394,Z7763,Z658⟩,⟨(R u96 Z1650 96),Z5225,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2348,Z6533,Z2348,Z2348⟩,⟨Z3434,(R (R Z7213 u74 74) u82 82),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z3737,Z7355,(R u3 (R u1 Z99 1) 3)⟩,⟨Z1096,Z4660,Z1096,Z1096⟩,⟨(R u118 Z1962 118),Z5954,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R Z6803 u82 82),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩⟩,⟨⟨Z300,Z4030,(R (R Z7505 u82 82) u85 85),Z300⟩,⟨(R (R Z1355 u82 82) u89 89),Z4903,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2110,(R Z6193 u74 74),Z2110,Z2110⟩,⟨(R Z2996 u114 114),(R Z6968 u83 83),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R u3 Z530 3),Z4226,(R Z7630 u83 83),(R u3 Z530 3)⟩,⟨(R u96 Z1546 96),Z5058,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2241,(R Z6370 u82 82),Z2241,Z2241⟩,⟨(R Z3233 u61 61),(R Z7120 u89 89),(R Z3233 u61 61),(R Z3233 u61 61)⟩⟩,⟨⟨Z697,Z4438,Z697,Z697⟩,⟨(R u50 Z1726 50),Z5309,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u112 Z2386 112),Z6585,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3467,(R (R Z7236 u74 74) u85 85),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z179,Z3830,(R (R Z7400 u82 82) u89 89),Z179⟩,⟨Z1172,Z4702,Z1172,Z1172⟩,⟨Z2004,Z6029,Z2004,Z2004⟩,⟨Z2796,(R Z6831 u89 89),Z2796,Z2796⟩⟩,⟨⟨Z346,Z4078,(R Z7529 u82 82),Z346⟩,⟨(R (R Z1407 u83 83) u89 89),Z4922,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2164,(R Z6243 u83 83),Z2164,Z2164⟩,⟨(R Z3046 u115 115),(R (R Z7042 u74 74) u89 89),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z565,Z4278,(R Z7665 u85 85),Z565⟩,⟨(R u32 Z1577 32),Z5116,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2279 112),(R Z6410 u83 83),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7150,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z748,Z4492,Z748,Z748⟩,⟨(R (R Z1814 u67 67) u115 115),Z5529,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2411 48),Z6704,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3559,(R Z7269 u74 74),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3874,(R Z7427 u85 85),(R u65 Z231 65)⟩,⟨(R u32 Z1215 32),Z4740,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2025,Z6085,Z2025,Z2025⟩,⟨(R Z2865 u52 52),Z6865,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z382,Z4130,(R (R (R Z7567 u83 83) u85 85) u89 89),Z382⟩,⟨(R u32 Z1432 32),Z4953,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2199,Z6282,Z2199,Z2199⟩,⟨(R u116 Z3093 116),(R Z7070 u85 85),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z622,Z4338,(R Z7710 u89 89),Z622⟩,⟨Z1624,Z5192,Z1624,Z1624⟩,⟨(R Z2319 u61 61),(R Z6484 u85 85),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3341,(R (R Z7188 u74 74) u82 82),Z3341,Z3341⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4546,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1857,Z5652,Z1857,Z1857⟩,⟨(R u48 Z2462 48),(R Z6748 u74 74),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3619,(R (R Z7308 u82 82) u85 85),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3697,(R Z7334 u85 85),(R u65 Z29 65)⟩,⟨Z1010,Z4626,Z1010,Z1010⟩,⟨Z1946,Z5816,Z1946,Z1946⟩,⟨(R u112 Z2487 112),(R Z6780 u83 83),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z288,Z3994,(R (R (R Z7490 u82 82) u83 83) u89 89),Z288⟩,⟨Z1307,Z4778,Z1307,Z1307⟩,⟨(R u112 Z2067 112),Z6153,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u50 Z2960 50),(R (R Z6946 u82 82) u83 83),(R u50 Z2960 50),(R u50 Z2960 50)⟩⟩,⟨⟨Z478,Z4198,(R Z7597 u83 83),Z478⟩,⟨(R (R Z1513 u85 85) u89 89),Z5002,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2229,(R (R Z6350 u82 82) u83 83),Z2229,Z2229⟩,⟨(R Z3181 u61 61),(R Z7097 u83 83),(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩,⟨⟨Z665,Z4402,Z7779,Z665⟩,⟨(R u96 Z1654 96),Z5236,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2352 48),Z6541,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3447,(R (R Z7218 u74 74) u83 83),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z3759,Z7363,(R u3 (R u1 Z103 1) 3)⟩,⟨(R u118 Z1137 118),Z4672,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1968,(R Z5964 u74 74),Z1968,Z1968⟩,⟨(R u116 (R Z2680 u114 114) 116),(R Z6808 u83 83),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩⟩,⟨⟨Z310,Z4046,(R (R Z7512 u82 82) u89 89),Z310⟩,⟨(R (R Z1359 u74 74) u82 82),Z4907,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨Z2130,(R Z6201 u74 74),Z2130,Z2130⟩,⟨Z3005,(R Z6988 u89 89),Z3005,Z3005⟩⟩,⟨⟨Z541,Z4234,(R (R Z7640 u85 85) u89 89),Z541⟩,⟨(R u96 Z1556 96),Z5063,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2248 48),(R Z6388 u82 82),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u125 Z3248 125),Z7128,(R u125 Z3248 125),(R u125 Z3248 125)⟩⟩,⟨⟨Z717,Z4448,Z717,Z717⟩,⟨Z1756,Z5362,Z1756,Z1756⟩,⟨(R u112 Z2390 112),Z6613,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3514,(R (R Z7241 u74 74) u89 89),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z184,Z3854,(R Z7404 u82 82),Z184⟩,⟨(R (R Z1195 u83 83) u85 85),Z4718,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2010,Z6037,Z2010,Z2010⟩,⟨Z2821,(R Z6837 u89 89),Z2821,Z2821⟩⟩,⟨⟨(R Z352 u67 67),Z4090,(R Z7536 u82 82),(R Z352 u67 67)⟩,⟨(R Z1411 u83 83),Z4927,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2170,(R Z6250 u89 89),Z2170,Z2170⟩,⟨(R Z3051 u115 115),(R Z7054 u82 82),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z590,Z4290,(R Z7683 u85 85),Z590⟩,⟨(R u32 Z1581 32),Z5126,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2286 112),(R Z6416 u83 83),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7168,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z763,Z4506,Z763,Z763⟩,⟨Z1822,Z5541,Z1822,Z1822⟩,⟨(R u112 Z2431 112),(R Z6720 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3572,(R Z7276 u74 74),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z261,Z3878,(R Z7441 u89 89),Z261⟩,⟨(R u32 Z1221 32),Z4744,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2029,Z6108,Z2029,Z2029⟩,⟨(R u118 Z2870 118),(R Z6887 u82 82),(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z389,Z4142,(R (R Z7571 u83 83) u85 85),Z389⟩,⟨(R u96 Z1446 96),Z4959,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2206,Z6288,Z2206,Z2206⟩,⟨(R u125 Z3132 125),Z7074,(R u125 Z3132 125),(R u125 Z3132 125)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4350,(R Z7727 u89 89),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1634 32),Z5200,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2328,(R Z6498 u89 89),Z2328,Z2328⟩,⟨Z3378,(R Z7198 u74 74),Z3378,Z3378⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4562,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u116 Z1864 116),Z5687,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u48 Z2469 48),(R Z6754 u74 74),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3654,(R Z7312 u82 82),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3704,(R Z7343 u89 89),(R (R u65 Z34 65) u67 67)⟩,⟨(R u116 Z1035 116),Z4634,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u118 Z1953 118),Z5852,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117),(R (R Z6793 u82 82) u83 83),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117)⟩⟩,⟨⟨Z292,Z4006,(R (R Z7494 u82 82) u83 83),Z292⟩,⟨Z1313,Z4799,Z1313,Z1313⟩,⟨(R u112 Z2074 112),(R Z6172 u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2965,(R Z6956 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4210,(R Z7603 u83 83),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1522 32),Z5006,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2233,(R (R Z6357 u82 82) u89 89),Z2233,Z2233⟩,⟨(R u125 Z3190 125),(R Z7104 u83 83),(R u125 Z3190 125),(R u125 Z3190 125)⟩⟩,⟨⟨Z669,Z4410,Z7794,Z669⟩,⟨(R u96 Z1658 96),Z5241,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2362 48),Z6556,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3454,(R (R Z7224 u74 74) u83 83),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u3 Z146 3),Z3763,Z7375,(R u3 Z146 3)⟩,⟨Z1149,Z4680,Z1149,Z1149⟩,⟨Z1977,(R Z5980 u83 83),Z1977,Z1977⟩,⟨(R u118 Z2780 118),(R Z6815 u83 83),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z328,Z4056,(R (R Z7518 u82 82) u89 89),Z328⟩,⟨Z1374,Z4912,Z1374,Z1374⟩,⟨Z2135,(R Z6221 u74 74),Z2135,Z2135⟩,⟨(R (R Z3020 u51 51) u57 57),Z6998,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z548,Z4248,(R Z7648 u85 85),Z548⟩,⟨(R u96 Z1560 96),Z5067,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2255 48),(R Z6393 u82 82),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u125 Z3252 125),Z7137,(R u125 Z3252 125),(R u125 Z3252 125)⟩⟩,⟨⟨Z721,Z4462,Z721,Z721⟩,⟨(R Z1762 u114 114),Z5432,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u48 Z2403 48),Z6641,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3522,(R Z7250 u74 74),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3860,(R (R Z7412 u83 83) u89 89),(R Z188 u67 67)⟩,⟨(R Z1199 u83 83),Z4730,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨Z2016,(R Z6046 u82 82),Z2016,Z2016⟩,⟨(R (R Z2834 u115 115) u117 117),Z6845,(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨Z359,Z4102,(R Z7543 u82 82),Z359⟩,⟨(R u32 Z1418 32),Z4931,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2184 u74 74),Z6258,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3075,Z7058,Z3075,Z3075⟩⟩,⟨⟨Z601,Z4306,(R Z7695 u89 89),Z601⟩,⟨(R u96 Z1601 96),Z5145,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2300,(R Z6433 u83 83),Z2300,Z2300⟩,⟨Z3324,(R (R Z7177 u74 74) u89 89),Z3324,Z3324⟩⟩,⟨⟨Z768,Z4518,Z768,Z768⟩,⟨Z1846,Z5571,Z1846,Z1846⟩,⟨(R u112 Z2435 112),(R Z6734 u82 82),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3595,(R Z7293 u82 82),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3882,Z7446,(R (R Z268 u2 2) u5 5)⟩,⟨(R u96 Z1236 96),Z4751,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2038 48),(R Z6114 u82 82),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u118 (R u116 Z2879 116) 118),Z6898,(R u118 (R u116 Z2879 116) 118),(R u118 (R u116 Z2879 116) 118)⟩⟩,⟨⟨Z398,Z4158,(R (R Z7579 u83 83) u89 89),Z398⟩,⟨(R u96 Z1456 96),Z4968,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2211,(R Z6306 u89 89),Z2211,Z2211⟩,⟨(R u125 Z3141 125),(R (R Z7082 u82 82) u83 83),(R u125 Z3141 125),(R u125 Z3141 125)⟩⟩,⟨⟨Z647,Z4366,Z7734,Z647⟩,⟨(R u32 Z1642 32),Z5211,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u125 Z2333 125),(R Z6508 u89 89),(R u125 Z2333 125),(R u125 Z2333 125)⟩,⟨Z3395,(R (R (R Z7203 u74 74) u82 82) u85 85),Z3395,Z3395⟩⟩,⟨⟨Z894,Z4578,Z894,Z894⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5697,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2474 112),(R Z6762 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3661,(R Z7318 u82 82),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z3716,(R Z7349 u89 89),(R u3 (R u1 Z89 1) 3)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z4650,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1957,Z5868,Z1957,Z1957⟩,⟨(R u116 Z2671 116),(R Z6797 u82 82),(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z296,Z4022,(R (R (R Z7501 u82 82) u85 85) u89 89),Z296⟩,⟨Z1321,Z4861,Z1321,Z1321⟩,⟨Z2084,(R (R Z6180 u74 74) u82 82),Z2084,Z2084⟩,⟨Z2988,(R Z6962 u83 83),Z2988,Z2988⟩⟩,⟨⟨Z519,Z4218,(R Z7615 u83 83),Z519⟩,⟨(R u32 Z1532 32),Z5045,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2237,(R Z6364 u82 82),Z2237,Z2237⟩,⟨(R u125 Z3194 125),(R Z7114 u85 85),(R u125 Z3194 125),(R u125 Z3194 125)⟩⟩,⟨⟨Z692,Z4422,Z7815,Z692⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5259,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2376 112),Z6564,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3462,(R (R Z7229 u74 74) u85 85),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z159,Z3826,Z7392,Z159⟩,⟨Z1160,Z4690,Z1160,Z1160⟩,⟨Z1993,Z6002,Z1993,Z1993⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),(R Z6822 u85 85),(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩⟩,⟨⟨Z335,Z4066,(R Z7523 u82 82),Z335⟩,⟨Z1381,Z4917,Z1381,Z1381⟩,⟨Z2146,Z6234,Z2146,Z2146⟩,⟨Z3032,Z7007,Z3032,Z3032⟩⟩,⟨⟨(R Z560 u67 67),Z4262,(R Z7653 u85 85),(R Z560 u67 67)⟩,⟨(R u32 Z1573 32),Z5072,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2269 112),(R (R Z6405 u83 83) u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3262,Z7143,Z3262,Z3262⟩⟩,⟨⟨Z737,Z4478,Z737,Z737⟩,⟨(R u3 Z1774 3),Z5505,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u48 Z2407 48),Z6648,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3536,(R Z7258 u74 74),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3864,(R Z7420 u83 83),(R Z192 u67 67)⟩,⟨(R u32 Z1206 32),Z4735,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2021,Z6061,Z2021,Z2021⟩,⟨(R (R Z2839 u115 115) u117 117),Z6852,(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨Z377,Z4118,(R Z7550 u82 82),Z377⟩,⟨(R u32 Z1425 32),Z4935,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2188 u74 74),Z6262,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3081,Z7064,Z3081,Z3081⟩⟩,⟨⟨Z616,Z4322,(R Z7702 u89 89),Z616⟩,⟨(R u96 Z1605 96),Z5173,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2310,(R (R Z6450 u85 85) u89 89),Z2310,Z2310⟩,⟨Z3335,(R Z7181 u74 74),Z3335,Z3335⟩⟩,⟨⟨Z773,Z4532,Z773,Z773⟩,⟨Z1851,Z5603,Z1851,Z1851⟩,⟨(R u48 Z2456 48),Z6739,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3615,Z7297,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z276,Z3886,Z7454,Z276⟩,⟨(R u96 Z1244 96),Z4769,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2045 48),(R Z6126 u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u125 (R u113 Z2924 113) 125),(R (R Z6904 u74 74) u83 83),(R u125 (R u113 Z2924 113) 125),(R u125 (R u113 Z2924 113) 125)⟩⟩,⟨⟨Z405,Z4170,(R (R Z7585 u83 83) u89 89),Z405⟩,⟨Z1466,Z4972,Z1466,Z1466⟩,⟨Z2217,Z6314,Z2217,Z2217⟩,⟨(R u125 (R Z3152 u117 117) 125),(R Z7086 u82 82),(R u125 (R Z3152 u117 117) 125),(R u125 (R Z3152 u117 117) 125)⟩⟩,⟨⟨Z652,Z4382,Z7741,Z652⟩,⟨(R u96 Z1646 96),Z5215,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2339,(R Z6522 u89 89),Z2339,Z2339⟩,⟨Z3418,(R (R Z7207 u74 74) u82 82),Z3418,Z3418⟩⟩,⟨⟨Z941,Z4594,Z941,Z941⟩,⟨Z1919,Z5707,Z1919,Z1919⟩,⟨(R u112 Z2478 112),Z6769,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3668,(R Z7323 u83 83),Z3668,Z3668⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3680,(R Z7330 u83 83),(R u65 Z22 65)⟩,⟨Z990,Z4614,Z990,Z990⟩,⟨Z1931,Z5788,Z1931,Z1931⟩,⟨(R u112 Z2483 112),Z6776,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z285,Z3984,Z7472,Z285⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4775,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2061 112),Z6136,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2946,(R Z6919 u83 83),Z2946,Z2946⟩⟩,⟨⟨Z471,Z4190,(R Z7593 u83 83),Z471⟩,⟨(R Z1490 u61 61),Z4986,(R Z1490 u61 61),(R Z1490 u61 61)⟩,⟨Z2225,Z6340,Z2225,Z2225⟩,⟨Z3158,(R Z7093 u82 82),Z3158,Z3158⟩⟩,⟨⟨Z659,Z4396,Z7764,Z659⟩,⟨(R u96 Z1651 96),Z5226,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2349 48),Z6534,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3437,(R (R (R Z7215 u74 74) u83 83) u85 85),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3739,Z7359,(R u3 (R u1 Z100 1) 3)⟩,⟨Z1100,Z4662,Z1100,Z1100⟩,⟨Z1963,Z5955,Z1963,Z1963⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R Z6804 u82 82),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩⟩,⟨⟨(R u3 Z305 3),Z4034,(R (R Z7508 u82 82) u85 85),(R u3 Z305 3)⟩,⟨(R (R Z1356 u74 74) u89 89),Z4904,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2113,(R Z6194 u74 74),Z2113,Z2113⟩,⟨(R Z2997 u114 114),(R Z6969 u83 83),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z531,Z4228,(R (R Z7633 u85 85) u89 89),Z531⟩,⟨(R u96 Z1547 96),Z5059,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2242,(R Z6373 u82 82),Z2242,Z2242⟩,⟨(R Z3234 u61 61),(R Z7124 u89 89),(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨Z705,Z4442,Z705,Z705⟩,⟨(R (R Z1734 u2 2) u33 33),Z5312,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2387 112),Z6590,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3488,(R (R Z7238 u74 74) u89 89),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z180,Z3831,(R Z7401 u82 82),Z180⟩,⟨Z1173,Z4706,Z1173,Z1173⟩,⟨Z2006,(R Z6034 u74 74),Z2006,Z2006⟩,⟨Z2797,(R Z6832 u89 89),Z2797,Z2797⟩⟩,⟨⟨(R Z347 u67 67),Z4080,(R Z7531 u82 82),(R Z347 u67 67)⟩,⟨(R (R Z1408 u83 83) u89 89),Z4923,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2165,(R Z6244 u83 83),Z2165,Z2165⟩,⟨(R Z3047 u115 115),(R Z7049 u74 74),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z567,Z4282,(R Z7670 u85 85),Z567⟩,⟨(R u32 Z1578 32),Z5117,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2280 112),(R Z6412 u83 83),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7154,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z749,Z4494,Z749,Z749⟩,⟨(R (R Z1815 u67 67) u115 115),Z5530,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2428 112),(R Z6714 u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3560,(R Z7270 u74 74),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3875,(R Z7432 u85 85),(R u65 Z233 65)⟩,⟨(R u32 Z1216 32),Z4741,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2026,Z6090,Z2026,Z2026⟩,⟨(R (R Z2866 u52 52) u54 54),Z6866,(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨Z383,Z4134,(R (R Z7568 u83 83) u85 85),Z383⟩,⟨(R u96 Z1440 96),Z4956,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2203,Z6284,Z2203,Z2203⟩,⟨Z3094,(R Z7071 u89 89),Z3094,Z3094⟩⟩,⟨⟨Z628,Z4342,(R Z7714 u89 89),Z628⟩,⟨(R u32 Z1627 32),Z5194,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R Z2320 u61 61),(R Z6494 u89 89),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3372,(R (R Z7190 u74 74) u85 85),Z3372,Z3372⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4550,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u116 Z1858 116),Z5658,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u48 Z2464 48),(R (R Z6750 u74 74) u82 82),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3620,(R (R Z7309 u82 82) u89 89),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3699,(R Z7336 u85 85),(R u65 Z30 65)⟩,⟨(R Z1014 u52 52),Z4628,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1948 u54 54),Z5834,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u113 Z2518 113),Z6784,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z289,Z3996,(R (R Z7491 u82 82) u83 83),Z289⟩,⟨Z1309,Z4779,Z1309,Z1309⟩,⟨(R u112 Z2070 112),Z6155,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u50 Z2961 50),(R (R Z6948 u82 82) u89 89),(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4200,(R Z7598 u83 83),(R (R Z480 u2 2) u9 9)⟩,⟨Z1519,Z5003,Z1519,Z1519⟩,⟨Z2230,(R (R Z6352 u82 82) u83 83),Z2230,Z2230⟩,⟨(R (R Z3182 u54 54) u61 61),(R Z7098 u83 83),(R (R Z3182 u54 54) u61 61),(R (R Z3182 u54 54) u61 61)⟩⟩,⟨⟨Z666,Z4404,Z7780,Z666⟩,⟨(R u96 Z1655 96),Z5237,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2359 48),Z6542,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3449,(R (R Z7219 u74 74) u83 83),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3760,Z7367,(R u3 (R u1 Z104 1) 3)⟩,⟨(R u118 Z1141 118),Z4674,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u118 Z1969 118),Z5966,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 Z2774 118),(R Z6809 u83 83),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R u3 Z317 3),Z4050,(R (R Z7513 u82 82) u89 89),(R u3 Z317 3)⟩,⟨Z1360,Z4908,Z1360,Z1360⟩,⟨Z2131,(R Z6205 u74 74),Z2131,Z2131⟩,⟨Z3006,(R Z6989 u89 89),Z3006,Z3006⟩⟩,⟨⟨Z542,Z4238,(R (R Z7641 u85 85) u89 89),Z542⟩,⟨(R u96 Z1557 96),Z5064,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2249 48),(R Z6389 u82 82),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u125 Z3249 125),Z7130,(R u125 Z3249 125),(R u125 Z3249 125)⟩⟩,⟨⟨(R Z718 u74 74),Z4450,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R Z1759 u114 114),Z5414,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2399,Z6616,Z2399,Z2399⟩,⟨Z3515,(R (R Z7244 u74 74) u89 89),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z185,Z3857,(R Z7408 u82 82),Z185⟩,⟨(R (R Z1196 u83 83) u85 85),Z4720,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2013,Z6038,Z2013,Z2013⟩,⟨Z2822,Z6839,Z2822,Z2822⟩⟩,⟨⟨Z353,Z4094,(R Z7537 u82 82),Z353⟩,⟨(R (R Z1412 u83 83) u89 89),Z4928,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2176,Z6253,Z2176,Z2176⟩,⟨Z3052,(R Z7055 u83 83),Z3052,Z3052⟩⟩,⟨⟨Z591,Z4294,(R Z7688 u89 89),Z591⟩,⟨(R u32 Z1582 32),Z5127,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2287 112),(R Z6417 u83 83),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7174 u74 74) u82 82),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z764,Z4510,Z764,Z764⟩,⟨(R Z1843 u52 52),Z5559,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2432 112),Z6729,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3579,(R Z7287 u74 74),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z262,Z3879,(R Z7442 u89 89),Z262⟩,⟨(R u96 Z1229 96),Z4745,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2030,Z6110,Z2030,Z2030⟩,⟨(R u116 Z2872 116),(R Z6890 u89 89),(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨Z391,Z4146,(R (R Z7575 u83 83) u85 85),Z391⟩,⟨(R u96 Z1450 96),Z4960,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2207,(R Z6293 u82 82),Z2207,Z2207⟩,⟨(R u125 Z3134 125),Z7078,(R u125 Z3134 125),(R u125 Z3134 125)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4354,(R Z7728 u89 89),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1636 32),Z5202,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u125 Z2329 125),(R Z6501 u89 89),(R u125 Z2329 125),(R u125 Z2329 125)⟩,⟨Z3392,(R Z7199 u74 74),Z3392,Z3392⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4566,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1866,Z5689,Z1866,Z1866⟩,⟨(R u48 Z2471 48),(R Z6755 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3656,(R Z7313 u82 82),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3706,(R Z7344 u89 89),(R u65 Z62 65)⟩,⟨(R (R Z1036 u82 82) u83 83),Z4638,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z1954,Z5859,Z1954,Z1954⟩,⟨(R u50 (R u49 Z2530 49) 50),(R (R Z6794 u82 82) u85 85),(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩⟩,⟨⟨Z293,Z4010,(R (R Z7497 u82 82) u83 83),Z293⟩,⟨Z1315,Z4819,Z1315,Z1315⟩,⟨(R u112 Z2076 112),(R Z6176 u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u50 Z2966 50),(R Z6957 u82 82),(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨Z512,Z4212,(R Z7605 u83 83),Z512⟩,⟨(R u32 Z1523 32),Z5014,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2234,(R (R Z6358 u82 82) u89 89),Z2234,Z2234⟩,⟨(R u125 Z3191 125),(R (R Z7107 u85 85) u89 89),(R u125 Z3191 125),(R u125 Z3191 125)⟩⟩,⟨⟨Z670,Z4414,Z7801,Z670⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5242,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2363 48),Z6557,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3455,(R (R Z7225 u74 74) u83 83),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u3 Z147 3),Z3764,Z7379,(R u3 Z147 3)⟩,⟨Z1151,Z4682,Z1151,Z1151⟩,⟨Z1989,(R Z5986 u89 89),Z1989,Z1989⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),(R Z6816 u83 83),(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩⟩,⟨⟨Z329,Z4058,(R (R Z7519 u82 82) u89 89),Z329⟩,⟨Z1375,Z4913,Z1375,Z1375⟩,⟨Z2136,(R Z6222 u74 74),Z2136,Z2136⟩,⟨(R (R Z3021 u51 51) u57 57),Z7001,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z550,Z4250,(R Z7649 u85 85),Z550⟩,⟨(R u96 Z1561 96),Z5069,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2259 48),(R (R Z6401 u83 83) u85 85),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u125 Z3253 125),Z7138,(R u125 Z3253 125),(R u125 Z3253 125)⟩⟩,⟨⟨(R Z723 u74 74),Z4466,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R Z1763 u114 114),Z5436,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u48 Z2404 48),Z6642,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3524,(R Z7253 u74 74),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3861,(R Z7413 u83 83),(R Z189 u67 67)⟩,⟨(R (R Z1200 u83 83) u85 85),Z4732,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2018,(R Z6048 u82 82),Z2018,Z2018⟩,⟨(R (R Z2835 u115 115) u117 117),Z6846,(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨Z366,Z4106,(R Z7544 u82 82),Z366⟩,⟨(R u32 Z1419 32),Z4932,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2185 u74 74),Z6259,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z3077 u52 52),Z7059,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z611,Z4310,(R Z7697 u89 89),Z611⟩,⟨(R u96 Z1602 96),Z5158,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2302,(R Z6438 u83 83),Z2302,Z2302⟩,⟨Z3328,(R Z7178 u74 74),Z3328,Z3328⟩⟩,⟨⟨Z769,Z4522,Z769,Z769⟩,⟨(R u116 Z1847 116),Z5583,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u112 Z2436 112),(R Z6735 u83 83),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3596,(R Z7294 u83 83),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3883,Z7450,(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1238 96),Z4755,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2039 48),(R Z6115 u82 82),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u118 Z2882 118),Z6899,(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨Z401,Z4160,(R (R Z7580 u83 83) u89 89),Z401⟩,⟨(R u96 Z1457 96),Z4969,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2212,Z6309,Z2212,Z2212⟩,⟨(R u125 Z3143 125),(R (R Z7083 u82 82) u85 85),(R u125 Z3143 125),(R u125 Z3143 125)⟩⟩,⟨⟨Z648,Z4370,Z7737,Z648⟩,⟨(R u96 Z1643 96),Z5212,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u125 Z2335 125),(R Z6517 u89 89),(R u125 Z2335 125),(R u125 Z2335 125)⟩,⟨Z3397,(R (R (R Z7204 u74 74) u82 82) u89 89),Z3397,Z3397⟩⟩,⟨⟨(R u50 Z898 50),Z4582,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5704,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2475 112),(R Z6765 u82 82),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3663,(R (R Z7320 u83 83) u85 85),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z3719,(R Z7350 u89 89),(R u3 (R u1 Z90 1) 3)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z4652,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u118 Z1958 118),Z5870,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u116 Z2672 116),(R Z6798 u82 82),(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z297,Z4024,(R (R Z7502 u82 82) u85 85),Z297⟩,⟨Z1327,Z4862,Z1327,Z1327⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z6182 u74 74) u83 83),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2991,(R Z6963 u83 83),Z2991,Z2991⟩⟩,⟨⟨(R u3 Z520 3),Z4220,(R Z7616 u83 83),(R u3 Z520 3)⟩,⟨(R u32 Z1533 32),Z5053,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2238,(R Z6365 u82 82),Z2238,Z2238⟩,⟨(R u118 Z3201 118),(R Z7115 u85 85),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z693,Z4426,Z7828,Z693⟩,⟨Z1712,Z5261,Z1712,Z1712⟩,⟨(R u112 Z2377 112),Z6569,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3463,(R (R Z7230 u74 74) u85 85),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z160,Z3827,Z7393,Z160⟩,⟨Z1161,Z4692,Z1161,Z1161⟩,⟨Z1996,Z6004,Z1996,Z1996⟩,⟨(R u118 (R Z2786 u114 114) 118),(R Z6827 u85 85),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨Z336,Z4068,(R Z7524 u82 82),Z336⟩,⟨Z1385,Z4919,Z1385,Z1385⟩,⟨Z2156,(R Z6237 u82 82),Z2156,Z2156⟩,⟨Z3035,Z7014,Z3035,Z3035⟩⟩,⟨⟨(R Z562 u67 67),Z4266,(R Z7656 u85 85),(R Z562 u67 67)⟩,⟨(R u32 Z1574 32),Z5078,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2273 112),(R (R Z6406 u83 83) u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3264,Z7145,Z3264,Z3264⟩⟩,⟨⟨Z745,Z4482,Z745,Z745⟩,⟨(R u3 Z1783 3),Z5508,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u48 Z2408 48),Z6690,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3540,(R Z7261 u74 74),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3866,(R Z7421 u83 83),(R u65 Z221 65)⟩,⟨(R u32 Z1209 32),Z4736,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2022,Z6062,Z2022,Z2022⟩,⟨Z2840,Z6853,Z2840,Z2840⟩⟩,⟨⟨Z378,Z4122,(R Z7561 u82 82),Z378⟩,⟨(R u32 Z1426 32),Z4938,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2189,Z6266,Z2189,Z2189⟩,⟨(R u116 Z3086 116),Z7066,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R Z617 u74 74),Z4326,(R Z7703 u89 89),(R Z617 u74 74)⟩,⟨(R u96 Z1606 96),Z5176,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2313,(R Z6456 u85 85),Z2313,Z2313⟩,⟨Z3337,(R Z7184 u74 74),Z3337,Z3337⟩⟩,⟨⟨Z774,Z4534,Z774,Z774⟩,⟨(R u116 Z1852 116),Z5606,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u48 Z2457 48),Z6744,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3616,Z7303,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z277,Z3974,Z7458,Z277⟩,⟨(R u96 Z1245 96),Z4770,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2047 48),(R Z6127 u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2927 113),(R (R Z6905 u74 74) u85 85),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z443 65),Z4174,(R (R Z7586 u83 83) u89 89),(R u65 Z443 65)⟩,⟨Z1471,Z4979,Z1471,Z1471⟩,⟨Z2218,Z6315,Z2218,Z2218⟩,⟨(R u125 (R Z3153 u117 117) 125),(R Z7087 u82 82),(R u125 (R Z3153 u117 117) 125),(R u125 (R Z3153 u117 117) 125)⟩⟩,⟨⟨Z653,Z4386,Z7745,Z653⟩,⟨(R u96 Z1647 96),Z5216,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u125 Z2340 125),(R Z6524 u89 89),(R u125 Z2340 125),(R u125 Z2340 125)⟩,⟨Z3424,(R (R Z7208 u74 74) u82 82),Z3424,Z3424⟩⟩,⟨⟨(R u3 Z942 3),Z4598,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R Z1920 u117 117),Z5744,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u112 Z2479 112),Z6770,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3670,(R Z7324 u83 83),Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3683,(R (R Z7332 u85 85) u89 89),(R u65 Z23 65)⟩,⟨Z991,Z4618,Z991,Z991⟩,⟨Z1933,Z5797,Z1933,Z1933⟩,⟨(R u112 Z2484 112),Z6777,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z286,Z3986,Z7484,Z286⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4776,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2064 112),Z6137,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2958,Z6923,Z2958,Z2958⟩⟩,⟨⟨Z472,Z4194,(R Z7594 u83 83),Z472⟩,⟨(R u125 Z1502 125),Z4996,(R u125 Z1502 125),(R u125 Z1502 125)⟩,⟨Z2226,Z6344,Z2226,Z2226⟩,⟨(R (R Z3179 u54 54) u61 61),(R (R Z7095 u83 83) u85 85),(R (R Z3179 u54 54) u61 61),(R (R Z3179 u54 54) u61 61)⟩⟩,⟨⟨Z660,Z4398,Z7773,Z660⟩,⟨(R u96 Z1652 96),Z5228,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2350 48),Z6536,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3439,(R (R (R Z7216 u74 74) u83 83) u89 89),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3756,Z7360,(R u3 (R u1 Z101 1) 3)⟩,⟨Z1101,Z4666,Z1101,Z1101⟩,⟨(R u118 Z1966 118),Z5956,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R (R Z6806 u83 83) u85 85),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩⟩,⟨⟨Z308,Z4038,(R (R Z7509 u82 82) u85 85),Z308⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z4905,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨Z2119,(R Z6197 u74 74),Z2119,Z2119⟩,⟨(R Z2998 u114 114),(R (R Z6971 u85 85) u89 89),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R Z535 u9 9),Z4230,(R (R Z7634 u85 85) u89 89),(R Z535 u9 9)⟩,⟨(R u96 Z1548 96),Z5060,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2243 48),(R Z6385 u82 82),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3235 u61 61),(R Z7125 u89 89),(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨Z706,Z4444,Z706,Z706⟩,⟨Z1749,Z5330,Z1749,Z1749⟩,⟨(R u112 Z2388 112),Z6592,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3510,(R (R Z7239 u74 74) u89 89),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z181,Z3832,(R Z7402 u82 82),Z181⟩,⟨Z1184,Z4710,Z1184,Z1184⟩,⟨Z2007,(R Z6035 u74 74),Z2007,Z2007⟩,⟨Z2807,(R Z6835 u89 89),Z2807,Z2807⟩⟩,⟨⟨(R Z348 u67 67),Z4082,(R Z7532 u82 82),(R Z348 u67 67)⟩,⟨(R Z1409 u89 89),Z4924,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2167,(R Z6246 u85 85),Z2167,Z2167⟩,⟨(R Z3049 u115 115),(R Z7050 u74 74),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z587,Z4286,(R Z7671 u85 85),Z587⟩,⟨(R u32 Z1579 32),Z5120,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2281 112),(R Z6413 u83 83),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7155,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z761,Z4498,Z761,Z761⟩,⟨(R (R Z1817 u67 67) u115 115),Z5534,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2429 112),(R Z6717 u82 82),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3561,(R Z7274 u74 74),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3876,(R Z7434 u89 89),(R u65 Z238 65)⟩,⟨(R u32 Z1218 32),Z4742,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2027,(R Z6104 u74 74),Z2027,Z2027⟩,⟨(R u118 (R u116 Z2867 116) 118),Z6867,(R u118 (R u116 Z2867 116) 118),(R u118 (R u116 Z2867 116) 118)⟩⟩,⟨⟨Z385,Z4136,(R (R Z7569 u83 83) u85 85),Z385⟩,⟨(R u96 Z1444 96),Z4957,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2204,Z6285,Z2204,Z2204⟩,⟨(R u116 Z3098 116),Z7072,(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨Z634,Z4344,(R Z7715 u89 89),Z634⟩,⟨(R u32 Z1629 32),Z5197,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2326,(R Z6496 u89 89),Z2326,Z2326⟩,⟨Z3373,(R (R Z7191 u74 74) u89 89),Z3373,Z3373⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4554,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u116 Z1860 116),Z5671,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u48 Z2465 48),(R (R Z6751 u74 74) u83 83),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3639,(R Z7310 u82 82),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3701,(R Z7340 u85 85),(R u65 Z31 65)⟩,⟨(R Z1015 u52 52),Z4630,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R Z1950 u54 54),Z5837,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u113 Z2519 113),Z6785,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z290,Z3998,(R (R Z7492 u82 82) u83 83),Z290⟩,⟨Z1310,Z4782,Z1310,Z1310⟩,⟨(R u112 Z2071 112),Z6158,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2962,(R Z6950 u82 82),Z2962,Z2962⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4202,(R Z7601 u83 83),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1520 32),Z5004,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2231,(R (R Z6353 u82 82) u85 85),Z2231,Z2231⟩,⟨(R Z3184 u54 54),(R Z7099 u83 83),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z667,Z4406,Z7791,Z667⟩,⟨(R u96 Z1656 96),Z5239,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2360 48),Z6544,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3451,(R (R Z7220 u74 74) u83 83),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u3 Z113 3),Z3761,Z7368,(R u3 Z113 3)⟩,⟨(R (R Z1142 u82 82) u85 85),Z4676,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u118 Z1970 118),(R Z5974 u82 82),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 Z2775 118),(R Z6810 u83 83),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R u3 Z319 3),Z4052,(R (R Z7514 u82 82) u89 89),(R u3 Z319 3)⟩,⟨Z1362,Z4910,Z1362,Z1362⟩,⟨Z2133,(R Z6206 u74 74),Z2133,Z2133⟩,⟨Z3009,(R Z6990 u89 89),Z3009,Z3009⟩⟩,⟨⟨Z544,Z4242,(R Z7643 u85 85),Z544⟩,⟨(R u96 Z1558 96),Z5065,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2253 48),(R Z6390 u82 82),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u125 Z3250 125),Z7133,(R u125 Z3250 125),(R u125 Z3250 125)⟩⟩,⟨⟨(R Z719 u74 74),Z4454,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1760,Z5416,Z1760,Z1760⟩,⟨Z2401,Z6617,Z2401,Z2401⟩,⟨Z3517,(R (R Z7245 u74 74) u89 89),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z186,Z3858,(R Z7409 u82 82),Z186⟩,⟨(R (R Z1197 u83 83) u85 85),Z4722,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z2014,Z6040,Z2014,Z2014⟩,⟨Z2823,Z6841,Z2823,Z2823⟩⟩,⟨⟨Z354,Z4098,(R Z7539 u82 82),Z354⟩,⟨Z1413,Z4929,Z1413,Z1413⟩,⟨Z2179,Z6254,Z2179,Z2179⟩,⟨(R Z3073 u52 52),(R Z7056 u85 85),(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨Z599,Z4298,(R Z7689 u89 89),Z599⟩,⟨(R u96 Z1599 96),Z5132,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2292,(R Z6418 u83 83),Z2292,Z2292⟩,⟨Z3320,(R (R Z7175 u74 74) u83 83),Z3320,Z3320⟩⟩,⟨⟨Z765,Z4512,Z765,Z765⟩,⟨(R Z1844 u52 52),Z5567,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2433 112),Z6732,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3589,(R Z7288 u74 74),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z263,Z3880,Z7444,Z263⟩,⟨(R u96 Z1232 96),Z4746,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2032 48),Z6111,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u116 Z2873 116),Z6892,(R u116 Z2873 116),(R u116 Z2873 116)⟩⟩,⟨⟨Z392,Z4150,(R (R Z7576 u83 83) u85 85),Z392⟩,⟨(R u96 Z1451 96),Z4961,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2208,(R Z6294 u82 82),Z2208,Z2208⟩,⟨(R u125 Z3135 125),Z7079,(R u125 Z3135 125),(R u125 Z3135 125)⟩⟩,⟨⟨Z645,Z4358,(R Z7730 u89 89),Z645⟩,⟨(R u32 Z1637 32),Z5206,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2330,(R Z6502 u89 89),Z2330,Z2330⟩,⟨Z3393,(R Z7200 u74 74),Z3393,Z3393⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4570,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1871,Z5692,Z1871,Z1871⟩,⟨(R u112 Z2472 112),(R Z6760 u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3658,(R Z7316 u82 82),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3708,(R Z7345 u89 89),(R u65 Z65 65)⟩,⟨Z1044,Z4642,Z1044,Z1044⟩,⟨Z1955,Z5862,Z1955,Z1955⟩,⟨(R u50 (R u49 Z2531 49) 50),(R (R Z6795 u82 82) u89 89),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨Z294,Z4014,(R (R Z7498 u82 82) u83 83),Z294⟩,⟨Z1316,Z4828,Z1316,Z1316⟩,⟨Z2079,(R (R Z6177 u74 74) u82 82),Z2079,Z2079⟩,⟨Z2984,(R (R Z6960 u83 83) u89 89),Z2984,Z2984⟩⟩,⟨⟨(R u3 Z517 3),Z4214,(R Z7608 u83 83),(R u3 Z517 3)⟩,⟨(R u32 Z1530 32),Z5015,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2235,(R Z6361 u82 82),Z2235,Z2235⟩,⟨(R u125 (R u118 Z3192 118) 125),(R Z7108 u85 85),(R u125 (R u118 Z3192 118) 125),(R u125 (R u118 Z3192 118) 125)⟩⟩,⟨⟨Z671,Z4416,Z7812,Z671⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5247,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2364 48),Z6558,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3456,(R (R (R Z7227 u74 74) u85 85) u89 89),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u3 Z149 3),Z3823,Z7380,(R u3 Z149 3)⟩,⟨Z1154,Z4684,Z1154,Z1154⟩,⟨Z1990,Z5990,Z1990,Z1990⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),(R (R Z6818 u85 85) u89 89),(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩⟩,⟨⟨Z330,Z4062,(R (R Z7520 u82 82) u89 89),Z330⟩,⟨Z1376,Z4915,Z1376,Z1376⟩,⟨Z2144,(R Z6223 u74 74),Z2144,Z2144⟩,⟨(R (R Z3023 u51 51) u57 57),Z7002,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z557,Z4254,(R Z7650 u85 85),Z557⟩,⟨Z1570,Z5070,Z1570,Z1570⟩,⟨(R u48 Z2260 48),(R (R Z6402 u83 83) u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3254,Z7141,Z3254,Z3254⟩⟩,⟨⟨Z724,Z4470,Z724,Z724⟩,⟨Z1765,Z5441,Z1765,Z1765⟩,⟨(R u48 Z2405 48),Z6644,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3525,(R Z7254 u74 74),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3862,(R Z7414 u83 83),(R Z190 u67 67)⟩,⟨Z1201,Z4733,Z1201,Z1201⟩,⟨Z2019,(R Z6050 u83 83),Z2019,Z2019⟩,⟨(R (R Z2836 u115 115) u117 117),Z6848,(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨Z374,Z4110,(R Z7548 u82 82),Z374⟩,⟨(R u32 Z1420 32),Z4933,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2186 u74 74),Z6260,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R Z3078 u52 52),Z7060,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R Z612 u74 74),Z4314,(R Z7698 u89 89),(R Z612 u74 74)⟩,⟨(R u96 Z1603 96),Z5160,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2304,(R Z6440 u83 83),Z2304,Z2304⟩,⟨Z3331,(R Z7179 u74 74),Z3331,Z3331⟩⟩,⟨⟨Z771,Z4526,Z771,Z771⟩,⟨Z1848,Z5585,Z1848,Z1848⟩,⟨(R u112 Z2437 112),(R Z6736 u85 85),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3613,(R Z7295 u85 85),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3884,Z7451,(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1241 96),Z4758,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2041 48),(R Z6120 u83 83),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u116 Z2885 116),(R Z6901 u74 74),(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩,⟨⟨Z403,Z4162,(R (R Z7581 u83 83) u89 89),Z403⟩,⟨(R u96 Z1458 96),Z4970,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2213,Z6310,Z2213,Z2213⟩,⟨(R u125 Z3147 125),(R (R Z7084 u82 82) u89 89),(R u125 Z3147 125),(R u125 Z3147 125)⟩⟩,⟨⟨Z650,Z4374,Z7738,Z650⟩,⟨(R u96 Z1644 96),Z5213,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u125 Z2337 125),(R Z6519 u89 89),(R u125 Z2337 125),(R u125 Z2337 125)⟩,⟨Z3412,(R (R Z7205 u74 74) u82 82),Z3412,Z3412⟩⟩,⟨⟨(R u50 Z901 50),Z4586,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5705,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2476 112),(R Z6766 u83 83),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3665,(R (R Z7321 u83 83) u89 89),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z3733,(R Z7351 u89 89),(R u3 (R u1 Z91 1) 3)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z4654,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1959,Z5871,Z1959,Z1959⟩,⟨(R u116 Z2673 116),(R Z6799 u82 82),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z298,Z4026,(R (R Z7503 u82 82) u85 85),Z298⟩,⟨Z1333,Z4863,Z1333,Z1333⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6185 u74 74) u85 85),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R Z2993 u114 114),(R Z6964 u83 83),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z522,Z4222,(R Z7627 u83 83),Z522⟩,⟨(R u32 Z1534 32),Z5056,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2239,(R Z6366 u82 82),Z2239,Z2239⟩,⟨Z3211,(R Z7116 u85 85),Z3211,Z3211⟩⟩,⟨⟨Z694,Z4430,Z7830,Z694⟩,⟨Z1723,Z5265,Z1723,Z1723⟩,⟨(R u112 Z2378 112),Z6574,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3464,(R (R Z7231 u74 74) u85 85),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z161,Z3828,Z7395,Z161⟩,⟨Z1164,Z4694,Z1164,Z1164⟩,⟨Z2001,Z6018,Z2001,Z2001⟩,⟨Z2787,(R Z6829 u89 89),Z2787,Z2787⟩⟩,⟨⟨Z340,Z4070,(R Z7527 u82 82),Z340⟩,⟨Z1396,Z4920,Z1396,Z1396⟩,⟨Z2159,(R Z6238 u82 82),Z2159,Z2159⟩,⟨Z3041,Z7034,Z3041,Z3041⟩⟩,⟨⟨(R Z563 u67 67),Z4270,(R Z7657 u85 85),(R Z563 u67 67)⟩,⟨(R u32 Z1575 32),Z5089,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2274 112),(R (R Z6407 u83 83) u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7148,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z746,Z4486,Z746,Z746⟩,⟨(R (R Z1786 u33 33) u51 51),Z5514,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2409 48),Z6692,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3553,(R Z7262 u74 74),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3868,(R (R Z7423 u85 85) u89 89),(R u65 Z225 65)⟩,⟨(R u32 Z1210 32),Z4737,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2023,Z6065,Z2023,Z2023⟩,⟨(R (R Z2861 u52 52) u54 54),Z6854,(R (R Z2861 u52 52) u54 54),(R (R Z2861 u52 52) u54 54)⟩⟩,⟨⟨Z379,Z4124,(R Z7562 u82 82),Z379⟩,⟨(R u32 Z1430 32),Z4941,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2197,Z6278,Z2197,Z2197⟩,⟨(R u116 Z3087 116),(R Z7068 u82 82),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z618,Z4330,(R Z7708 u89 89),Z618⟩,⟨(R u96 Z1607 96),Z5184,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R Z2316 u61 61),(R Z6468 u85 85),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3339,(R Z7185 u74 74),Z3339,Z3339⟩⟩,⟨⟨Z775,Z4538,Z775,Z775⟩,⟨(R u116 Z1854 116),Z5636,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u48 Z2458 48),Z6745,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3617,Z7305,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z281,Z3976,Z7459,Z281⟩,⟨(R u96 Z1247 96),Z4771,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2048 48),Z6129,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u125 (R u113 Z2930 113) 125),(R (R Z6906 u74 74) u89 89),(R u125 (R u113 Z2930 113) 125),(R u125 (R u113 Z2930 113) 125)⟩⟩,⟨⟨(R u65 Z447 65),Z4178,(R Z7588 u83 83),(R u65 Z447 65)⟩,⟨Z1477,Z4980,Z1477,Z1477⟩,⟨Z2219,Z6317,Z2219,Z2219⟩,⟨(R u125 (R Z3155 u117 117) 125),(R Z7088 u82 82),(R u125 (R Z3155 u117 117) 125),(R u125 (R Z3155 u117 117) 125)⟩⟩,⟨⟨Z654,Z4390,Z7751,Z654⟩,⟨(R u96 Z1648 96),Z5217,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u125 Z2341 125),(R Z6525 u89 89),(R u125 Z2341 125),(R u125 Z2341 125)⟩,⟨Z3432,(R (R Z7211 u74 74) u82 82),Z3432,Z3432⟩⟩,⟨⟨(R u3 Z944 3),Z4602,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R Z1922 u117 117),Z5749,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u112 Z2480 112),Z6771,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3671,(R Z7325 u83 83),Z3671,Z3671⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38559 ok38559)
