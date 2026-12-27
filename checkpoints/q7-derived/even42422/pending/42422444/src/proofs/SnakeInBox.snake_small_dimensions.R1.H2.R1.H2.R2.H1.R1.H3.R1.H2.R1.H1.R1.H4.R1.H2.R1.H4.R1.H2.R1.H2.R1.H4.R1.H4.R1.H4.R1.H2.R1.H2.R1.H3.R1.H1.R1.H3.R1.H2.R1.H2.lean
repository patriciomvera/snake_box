import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s40896 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3449251) (lf 7748380198661611896868) (lf 1106053)) (node (lf 57727112241161) (lf 6420241640352802766872) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412670172896167502018) (lf 9371927890719907987540) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14832853149) (lf 1071931485487005704) (lf 14832853149) (lf 14832853149))) (node (node (lf 42334217707533) (lf 3522871) (lf 7748524314949199642662) (lf 42334217707533)) (node (lf 34637770711055) (lf 7895990182247599030312) (lf 34637770711055) (lf 34637770711055)) (node (lf 1486246157188956235) (lf 765700456734605324) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 16040911047) (lf 891789696731086860) (lf 16040911047) (lf 16040911047))) (node (node (lf 97316510998665) (lf 3244399) (lf 115461874925636) (lf 97316510998665)) (node (lf 65425170161703) (lf 9372080991117006307372) (lf 65425170161703) (lf 65425170161703)) (node (lf 8781650092566125297806) (lf 2105364) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13577380161132323012656) (lf 6125057700878335901710) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 990895282853224588) (lf 6346364587667236257808) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 16980091053) (lf 9372080996614564446262) (lf 16980091053) (lf 16980091053)) (node (lf 65427317907539) (lf 13154656324) (lf 65427317907539) (lf 65427317907539)) (node (lf 113643749955258445950812216) (lf 909817289648668692) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 11208302727) (lf 3490065) (lf 7453367401470543560740) (lf 11208302727)) (node (lf 101716168319113) (lf 7379409283991684235292) (lf 101716168319113) (lf 101716168319113)) (node (lf 118210990497927) (lf 9298276025712291807322) (lf 118210990497927) (lf 118210990497927)) (node (lf 14967070879) (lf 7748380183268449107976) (lf 14967070879) (lf 14967070879))) (node (node (lf 112711552835717) (lf 3227975) (lf 135251071254566) (lf 112711552835717)) (node (lf 131403384938639) (lf 7822320299542938452008) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535388921925) (lf 1098955282677243916) (lf 44535388921925) (lf 44535388921925)) (node (lf 136904835899593) (lf 91268860657676) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 29139004497941) (lf 3211639) (lf 8781560015069509140550) (lf 29139004497941)) (node (lf 16577388711) (lf 9371864819434403758126) (lf 16577388711) (lf 16577388711)) (node (lf 14027448465) (lf 17248321572) (lf 14027448465) (lf 14027448465)) (node (lf 68727597867123) (lf 9076545759876487626766) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1319069) (lf 7526983229984559317008) (lf 1319069) (lf 1319069)) (node (lf 17114325175) (lf 9150666026733141884986) (lf 17114325175) (lf 17114325175)) (node (lf 135804653068487) (lf 17248632906) (lf 135804653068487) (lf 135804653068487)) (node (lf 8389550171) (lf 882798990016725012) (lf 8389550171) (lf 8389550171)))) (node (node (node (lf 92918464454791) (lf 3473695) (lf 8781559996377811468324) (lf 92918464454791)) (node (lf 1342130966965370923) (lf 9371864809538799108124) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 57729259986953) (lf 141296371138568) (lf 57729259986953) (lf 57729259986953)) (node (lf 1826977) (lf 9076680864566774104072) (lf 1826977) (lf 1826977))) (node (node (lf 113809185431691) (lf 3457357) (lf 7748542331546732412970) (lf 113809185431691)) (node (lf 7583703057) (lf 9150548923247225389096) (lf 7583703057) (lf 7583703057)) (node (lf 936861435992506508) (lf 909815644944941070) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7181262891) (lf 8781541968785162420236) (lf 7181262891) (lf 7181262891))) (node (node (lf 117659959279750) (lf 3391869) (lf 8560235117180634153034) (lf 117659959279750)) (node (lf 12416622745) (lf 9298239972726016966702) (lf 12416622745) (lf 12416622745)) (node (lf 120410953392339) (lf 17248337958) (lf 120410953392339) (lf 120410953392339)) (node (lf 1135043461982748884) (lf 9076680867865308987406) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 99517413499013) (lf 7527055287578597376016) (lf 99517413499013) (lf 99517413499013)) (node (lf 1548473) (lf 8855419050058031251528) (lf 1548473) (lf 1548473)) (node (lf 16711885015) (lf 17248927854) (lf 16711885015) (lf 16711885015)) (node (lf 14020102025498824769596) (lf 1107993268392067092) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 7379454317793297612932) (lf 3506473) (lf 9076897052742051069988) (lf 7379454317793297612932)) (node (lf 97318390292645) (lf 7822320294045380313118) (lf 97318390292645) (lf 97318390292645)) (node (lf 119310502109321) (lf 1157552656710696968) (lf 119310502109321) (lf 119310502109321)) (node (lf 1925351) (lf 130851011411976) (lf 1925351) (lf 1925351))) (node (node (lf 9346855575561) (lf 3440993) (lf 134151828045866) (lf 9346855575561)) (node (lf 1482805) (lf 9297942734051098345516) (lf 1482805) (lf 1482805)) (node (lf 131405666967751) (lf 1157560353694859278) (lf 131405666967751) (lf 131405666967751)) (node (lf 13503584176538449985582) (lf 135249326424076) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 14698373279) (lf 1144021519950659638) (lf 9003056058540317540434) (lf 14698373279)) (node (lf 4094124077) (lf 8855337975369133785142) (lf 4094124077) (lf 4094124077)) (node (lf 119311307530437) (lf 1157540564364312618) (lf 119311307530437) (lf 119311307530437)) (node (lf 13798732086666477846582) (lf 8781596013080202592270) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 96218610196615) (lf 7600977371862391160848) (lf 96218610196615) (lf 96218610196615)) (node (lf 46734412161093) (lf 9298276018015710412876) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070931) (lf 7305550239107557474312) (lf 14967070931) (lf 14967070931)) (node (lf 9445881518900173848766) (lf 1098993765584617492) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 1597575) (lf 3383707) (lf 9002758795676143108132) (lf 1597575)) (node (lf 89464347826477860678565896) (lf 7379508360984463310872) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8412670172895966150788) (lf 9372062998708729348180) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 14832738461) (lf 6272631650169745866760) (lf 14832738461) (lf 14832738461))) (node (node (lf 1207006484530167821) (lf 3473729) (lf 8560199068592405823526) (lf 1207006484530167821)) (node (lf 131403519221931) (lf 7379508369780556333096) (lf 131403519221931) (lf 131403519221931)) (node (lf 113813212455051) (lf 1157532865769537548) (lf 113813212455051) (lf 113813212455051)) (node (lf 15503777959) (lf 9395404812) (lf 15503777959) (lf 15503777959))) (node (node (lf 6493974569610265067656) (lf 3342703) (lf 127556503011396) (lf 6493974569610265067656)) (node (lf 16577405111) (lf 7600878309163263246382) (lf 16577405111) (lf 16577405111)) (node (lf 5436465229) (lf 141303753916436) (lf 5436465229) (lf 5436465229)) (node (lf 132507192074417) (lf 7453223274187839537166) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1288081174635479071) (lf 7895891089861657165840) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 4228341791) (lf 8043699252721969889338) (lf 4228341791) (lf 4228341791)) (node (lf 119311441748167) (lf 909835987185123398) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775456473) (lf 1071946878649925652) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 13355835527) (lf 3424537) (lf 8781532974780047196196) (lf 13355835527)) (node (lf 128105521160329) (lf 7379454319987958022172) (lf 128105521160329) (lf 128105521160329)) (node (lf 127007486173319) (lf 9372081028500401651824) (lf 127007486173319) (lf 127007486173319)) (node (lf 17114587343) (lf 7231889363602151653384) (lf 17114587343) (lf 17114587343))) (node (node (lf 7527046286980976582794) (lf 3375433) (lf 7748515309948968140842) (lf 7527046286980976582794)) (node (lf 8781442908838841073806) (lf 9150485872852442087464) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 51132458639373) (lf 141296773791758) (lf 51132458639373) (lf 51132458639373)) (node (lf 9150666052579048063176) (lf 7748398199865981878284) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 12282224793) (lf 3342711) (lf 115462009143366) (lf 12282224793)) (node (lf 8120639543) (lf 8855364992568851546158) (lf 8120639543) (lf 8120639543)) (node (lf 16174948553) (lf 765703206922960934) (lf 16174948553) (lf 16174948553)) (node (lf 66528305913909) (lf 7748398200965493506062) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 29140078370853) (lf 6420223621556246741008) (lf 29140078370853) (lf 29140078370853)) (node (lf 9371806279240076607646) (lf 9372062984415078187066) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 9076798002144061571270) (lf 1157552661676752978) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523767899) (lf 1044928579017981972) (lf 8523767899) (lf 8523767899)))) (node (node (node (lf 92918464454789) (lf 3227941) (lf 115459727441956) (lf 92918464454789)) (node (lf 102815948431499) (lf 6346436652957855711262) (lf 102815948431499) (lf 102815948431499)) (node (lf 99135754527527676485861384) (lf 1157516372826439688) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1810593) (lf 9076689871766028861448) (lf 1810593) (lf 1810593))) (node (node (lf 113810124972175) (lf 3195219) (lf 9002920928561263624234) (lf 113810124972175)) (node (lf 16174686383) (lf 9371927866530652176424) (lf 16174686383) (lf 16174686383)) (node (lf 1695823) (lf 945833995731091470) (lf 1695823) (lf 1695823)) (node (lf 130857655943338) (lf 111060070252556) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 10330573028833030774804) (lf 3383707) (lf 9076743951245441122378) (lf 10330573028833030774804)) (node (lf 16711622809) (lf 9372080992216517935150) (lf 16711622809) (lf 16711622809)) (node (lf 119861130453186) (lf 1107976775717404705) (lf 119861130453186) (lf 119861130453186)) (node (lf 1135041811574325428) (lf 108861181181966) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1026919682631073957) (lf 8043564121643404345360) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1515697) (lf 9150666034429723279432) (lf 1515697) (lf 1515697)) (node (lf 14564368537) (lf 1157560360137310318) (lf 14564368537) (lf 14564368537)) (node (lf 2089087) (lf 13288128532) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1155211) (lf 3244331) (lf 7748398214159633039398) (lf 1155211)) (node (lf 103915460010125) (lf 9371864810638310735902) (lf 103915460010125) (lf 103915460010125)) (node (lf 8560262142083443769540) (lf 1071945231127920648) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443580645) (lf 6272532573176966791180) (lf 16443580645) (lf 16443580645))) (node (node (lf 44531361898505) (lf 3539297) (lf 7748524331441874059332) (lf 44531361898505)) (node (lf 11363716799950966136852) (lf 7527172396562072010796) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 131405532717255) (lf 141298384551956) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507191861423) (lf 738668406630416398) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 119859250970780) (lf 1080973874818842696) (lf 135254024044626) (lf 119859250970780)) (node (lf 8389107765) (lf 9371864823832450269238) (lf 8389107765) (lf 8389107765)) (node (lf 134704470319301) (lf 11409825834) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775308983) (lf 8781695092272004923406) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 127004935774343) (lf 8043708236831480463376) (lf 127004935774343) (lf 127004935774343)) (node (lf 178126521434181) (lf 9150548944137946316878) (lf 178126521434181) (lf 178126521434181)) (node (lf 6241869901) (lf 78074452492296) (lf 6241869901) (lf 6241869901)) (node (lf 1056889) (lf 1099005860212703252) (lf 1056889) (lf 1056889))))) (node (node (node (node (lf 11074084997) (lf 3326217) (lf 7453250307880231714852) (lf 11074084997)) (node (lf 128104447402149) (lf 8855337958876459368472) (lf 128104447402149) (lf 128104447402149)) (node (lf 1468220762757857351) (lf 9150666042126304673878) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 6376087583) (lf 7748371176069194350600) (lf 6376087583) (lf 6376087583))) (node (node (lf 112711552835723) (lf 3178821) (lf 8560235097389424853030) (lf 112711552835723)) (node (lf 105015105904807) (lf 9371765736944066543656) (lf 105015105904807) (lf 105015105904807)) (node (lf 120410416439435) (lf 945832893064945676) (lf 120410416439435) (lf 120410416439435)) (node (lf 66528037642281) (lf 6272631652368769122316) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7674638256168252833928) (lf 3457393) (lf 134153572876356) (lf 7674638256168252833928)) (node (lf 1564855) (lf 7600896323561772761134) (lf 1564855) (lf 1564855)) (node (lf 7583965261) (lf 891802896977936420) (lf 7583965261) (lf 7583965261)) (node (lf 1153054011328954544) (lf 8781388847497343172622) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 14966579343) (lf 7379400270195359711248) (lf 14966579343) (lf 14966579343)) (node (lf 4228243487) (lf 9298086856935755857978) (lf 4228243487) (lf 4228243487)) (node (lf 14564384967) (lf 17248600134) (lf 14564384967) (lf 14564384967)) (node (lf 9445854497302812360888) (lf 882796790993436692) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1122313) (lf 3375389) (lf 7748524313849688014884) (lf 1122313)) (node (lf 8560118009301034107016) (lf 7379481341585722294300) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8486430125394151096454) (lf 141302814277665) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 778329) (lf 8560054936911655288840) (lf 778329) (lf 778329))) (node (node (lf 25840603766799) (lf 3539273) (lf 9076680883258471776298) (lf 25840603766799)) (node (lf 3288719405) (lf 9298077839840896450600) (lf 3288719405) (lf 3288719405)) (node (lf 114912724082829) (lf 1157516373229092878) (lf 114912724082829) (lf 114912724082829)) (node (lf 9150666052579047833768) (lf 7453367388276404027404) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 12282224775) (lf 3473785) (lf 127556637229126) (lf 12282224775)) (node (lf 3825541145) (lf 8855401021365870575662) (lf 3825541145) (lf 3825541145)) (node (lf 63227757764691) (lf 1157533967026012198) (lf 63227757764691) (lf 63227757764691)) (node (lf 13724918087124272185396) (lf 9076563774274997141518) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 160532187643941) (lf 7379472327789397770256) (lf 160532187643941) (lf 160532187643941)) (node (lf 499769) (lf 9150512912042392404040) (lf 499769) (lf 499769)) (node (lf 5973401625) (lf 17248698450) (lf 5973401625) (lf 5973401625)) (node (lf 7718264891) (lf 1107978974740693012) (lf 7718264891) (lf 7718264891)))) (node (node (node (lf 110512261111941) (lf 3211559) (lf 127554355527716) (lf 110512261111941)) (node (lf 1053944578930204810) (lf 7379481342685233922078) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 110514274869385) (lf 882780302412906504) (lf 110514274869385) (lf 110514274869385)) (node (lf 2105553) (lf 8781559980984648679432) (lf 2105553) (lf 2105553))) (node (node (lf 113811198828687) (lf 3424597) (lf 8781596028473365381162) (lf 113811198828687)) (node (lf 11879653521) (lf 9298275998224501112872) (lf 11879653521) (lf 11879653521)) (node (lf 61028197556239) (lf 10805690382) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129856929839) (lf 115458116829196) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14563877001) (lf 954870333855924252) (lf 130855440597066) (lf 14563877001)) (node (lf 12685107371) (lf 8855355988668131672116) (lf 12685107371) (lf 12685107371)) (node (lf 46734814781461) (lf 882798996258062378) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528440377399) (lf 7748542316153569624078) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 1368103) (lf 7379517363785671557136) (lf 1368103) (lf 1368103)) (node (lf 2105521) (lf 9372062992111659581512) (lf 2105521) (lf 2105521)) (node (lf 9150562459341049888920) (lf 7231754255613330292744) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 8523735135) (lf 1044946171204288532) (lf 8523735135) (lf 8523735135)))) (node (node (node (lf 11476787339) (lf 3391789) (lf 7305793449980110340134) (lf 11476787339)) (node (lf 846773498580123788) (lf 9372026940224896368670) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 8560262142083443769480) (lf 725157614727577612) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443547813) (lf 8559928838321111941132) (lf 16443547813) (lf 16443547813))) (node (node (lf 82209907429036952849072136) (lf 3260771) (lf 9076689904751377694788) (lf 82209907429036952849072136)) (node (lf 12685058213) (lf 8855364991469339918380) (lf 12685058213) (lf 12685058213)) (node (lf 131405532717199) (lf 107762944606228) (lf 131405532717199) (lf 131405532717199)) (node (lf 9372026984762366017742) (lf 891790796242714638) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10478020867438799912972) (lf 1144026468625399884) (lf 130857453863016) (lf 10478020867438799912972)) (node (lf 12685107381) (lf 9371873831031705026614) (lf 12685107381) (lf 12685107381)) (node (lf 990910679573217476) (lf 1157559256062263338) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1144050661371723958) (lf 135249460641806) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 1035923583082487942) (lf 9372062961325334003728) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 112713432342661) (lf 9150666037728258162766) (lf 112713432342661) (lf 112713432342661)) (node (lf 8389369941) (lf 747672307484491784) (lf 8389369941) (lf 8389369941)) (node (lf 2105593) (lf 16509747220) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 13221798021) (lf 3293455) (lf 8781415881189735350308) (lf 13221798021)) (node (lf 128105521160359) (lf 7896134288639582126104) (lf 128105521160359) (lf 128105521160359)) (node (lf 118211393167559) (lf 9372062999808240975958) (lf 118211393167559) (lf 118211393167559)) (node (lf 8523603999) (lf 9002749773083725561864) (lf 8523603999) (lf 8523603999))) (node (node (lf 95118293082253) (lf 3293509) (lf 9076743931454231822374) (lf 95118293082253)) (node (lf 131404458746027) (lf 9150422822457658785832) (lf 131404458746027) (lf 131404458746027)) (node (lf 8634004080183119200394) (lf 1157552656979132428) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1621361844068098088) (lf 8781388846397831544844) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 5704458261) (lf 3178869) (lf 9076897070334237114436) (lf 5704458261)) (node (lf 2023607) (lf 8855337970971087274030) (lf 2023607) (lf 2023607)) (node (lf 7583965201) (lf 945846092506480676) (lf 7583965201) (lf 7583965201)) (node (lf 974963) (lf 7453232281387094294542) (lf 974963) (lf 974963))) (node (node (lf 270365) (lf 6198817656675055681552) (lf 270365) (lf 270365)) (node (lf 12819325087) (lf 9298122885732774887482) (lf 12819325087) (lf 12819325087)) (node (lf 14967038163) (lf 1157540566511796298) (lf 14967038163) (lf 14967038163)) (node (lf 8523849843) (lf 11140382740) (lf 8523849843) (lf 8523849843)))) (node (node (node (lf 40134926082057) (lf 3490077) (lf 9076689887159191650340) (lf 40134926082057)) (node (lf 1342104577880981547) (lf 7379508363183486566428) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 44535120453701) (lf 725157614459142152) (lf 44535120453701) (lf 44535120453701)) (node (lf 1827037) (lf 9076563770976462258184) (lf 1827037) (lf 1827037))) (node (node (lf 1215997190170869775) (lf 3260747) (lf 108863060230186) (lf 1215997190170869775)) (node (lf 3288702993) (lf 9150512894450206359592) (lf 3288702993) (lf 3288702993)) (node (lf 114912724033677) (lf 1157532865903755278) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449960523) (lf 8781532961585907662860) (lf 7449960523) (lf 7449960523))) (node (node (lf 100066162573446) (lf 3244411) (lf 134153707094086) (lf 100066162573446)) (node (lf 12416639145) (lf 8855419035764380090414) (lf 12416639145) (lf 12416639145)) (node (lf 6107619411) (lf 1157540564095877158) (lf 6107619411) (lf 6107619411)) (node (lf 136905641205941) (lf 8560172033800502018062) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 125905692598437) (lf 9371720687753653223440) (lf 125905692598437) (lf 125905692598437)) (node (lf 1564857) (lf 8855401035659521736776) (lf 1564857) (lf 1564857)) (node (lf 8120901705) (lf 1071984265468428392) (lf 8120901705) (lf 8120901705)) (node (lf 13946306035956746764346) (lf 1044942872669356052) (lf 13946306035956746764346) (lf 13946306035956746764346)))) (node (node (node (lf 110512261243017) (lf 3326247) (lf 134151425392676) (lf 110512261243017)) (node (lf 33538124898341) (lf 7379508364282998194206) (lf 33538124898341) (lf 33538124898341)) (node (lf 128106595147913) (lf 909815644542287880) (lf 128106595147913) (lf 128106595147913)) (node (lf 23757471850) (lf 8781596009781667708936) (lf 23757471850) (lf 23757471850))) (node (node (lf 7600842271574581174410) (lf 3490135) (lf 8781695107665167712298) (lf 7600842271574581174410)) (node (lf 12483739828) (lf 7600842279266732589100) (lf 12483739828) (lf 12483739828)) (node (lf 100949364644900102929465358) (lf 1157555955648282638) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826438094895) (lf 127552744914956) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 14698127499) (lf 918841537910636588) (lf 9076870052035007725642) (lf 14698127499)) (node (lf 1564859) (lf 9371900851529957670964) (lf 1564859) (lf 1564859)) (node (lf 64327672045637) (lf 909820594022334506) (lf 64327672045637) (lf 64327672045637)) (node (lf 69826975260759) (lf 9002920913168100835342) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 161631296618535) (lf 7600959357463881646096) (lf 161631296618535) (lf 161631296618535)) (node (lf 1630403) (lf 9298140910026889052236) (lf 1630403) (lf 1630403)) (node (lf 6107586635) (lf 76974940848136) (lf 6107586635) (lf 6107586635)) (node (lf 1153061708850118878) (lf 1107996566926999572) (lf 1153061708850118878) (lf 1153061708850118878)))) (node (node (node (lf 13624500363) (lf 3424565) (lf 8781532975879558823974) (lf 13624500363)) (node (lf 34637770743847) (lf 8043555127638289121320) (lf 34637770743847) (lf 34637770743847)) (node (lf 58829174317131) (lf 738678858970333196) (lf 58829174317131) (lf 58829174317131)) (node (lf 16577798375) (lf 9076437672385918910476) (lf 16577798375) (lf 16577798375))) (node (node (lf 114908697059469) (lf 3211625) (lf 8781560013969997512772) (lf 114908697059469)) (node (lf 134702859460773) (lf 9371927868729675431980) (lf 134702859460773) (lf 134702859460773)) (node (lf 131406606491791) (lf 141301337702420) (lf 131406606491791) (lf 131406606491791)) (node (lf 9372026984762097385646) (lf 9529622542) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 85837127663781805736230924) (lf 1144046259834699888) (lf 134156391448686) (lf 85837127663781805736230924)) (node (lf 12685058221) (lf 9150666024534118629430) (lf 12685058221) (lf 12685058221)) (node (lf 1098999269854716100) (lf 1157533969039278148) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 2039929) (lf 747687700647411732) (lf 2039929) (lf 2039929))) (node (node (lf 26940786663461) (lf 7895918115857467949080) (lf 26940786663461) (lf 26940786663461)) (node (lf 125908377247941) (lf 9372062995410194464846) (lf 125908377247941) (lf 125908377247941)) (node (lf 8389369885) (lf 909801896485748744) (lf 8389369885) (lf 8389369885)) (node (lf 3252619) (lf 6272640672762163413028) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 1138821) (lf 3482023) (lf 8560036937906308562980) (lf 1138821)) (node (lf 57727112224777) (lf 6641611576436974796824) (lf 57727112224777) (lf 57727112224777)) (node (lf 7822338331541218279556) (lf 9150666041026793046100) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14832804045) (lf 1098953083653881864) (lf 14832804045) (lf 14832804045))) (node (node (lf 42334217805837) (lf 3350935) (lf 108862791794726) (lf 42334217805837)) (node (lf 61026049777679) (lf 8855220874082240544808) (lf 61026049777679) (lf 61026049777679)) (node (lf 1486246157188972619) (lf 882782497342234636) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 16040911015) (lf 909804095509004300) (lf 16040911015) (lf 16040911015))) (node (node (lf 114908697043081) (lf 3260783) (lf 8781596042767016542276) (lf 114908697043081)) (node (lf 1396180759832100919) (lf 7379508373079091216430) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 8781650092566125265038) (lf 141303216979988) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 111225898279995991730552880) (lf 6272631653468280750094) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1302559) (lf 6420151563962208682000) (lf 1302559) (lf 1302559)) (node (lf 16980091037) (lf 7896107285733515526202) (lf 16980091037) (lf 16980091037)) (node (lf 65426781003847) (lf 17248583748) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643749955258445145505848) (lf 945846087204503572) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 13355786375) (lf 3522833) (lf 7748515306650433257508) (lf 13355786375)) (node (lf 128105521160357) (lf 7600770212876601507868) (lf 128105521160357) (lf 128105521160357)) (node (lf 127007083520135) (lf 9372063002007264231514) (lf 127007083520135) (lf 127007083520135)) (node (lf 14967038159) (lf 91268592222216) (lf 14967038159) (lf 14967038159))) (node (node (lf 6346382602072256233604) (lf 3260743) (lf 9076897053841562697766) (lf 6346382602072256233604)) (node (lf 131404458745999) (lf 7896107275837910876200) (lf 131404458745999) (lf 131404458745999)) (node (lf 51132458688581) (lf 1098966829160628236) (lf 51132458688581) (lf 51132458688581)) (node (lf 136904835899561) (lf 9076545758776975998988) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 46731190542357) (lf 3252619) (lf 9002920943954426413126) (lf 46731190542357)) (node (lf 3825655861) (lf 7822347324439237607470) (lf 3825655861) (lf 3825655861)) (node (lf 14027432137) (lf 1157555957124677668) (lf 14027432137) (lf 14027432137)) (node (lf 64329148440629) (lf 7231889366900686536718) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1319065) (lf 7895918111459421437968) (lf 1319065) (lf 1319065)) (node (lf 12819226783) (lf 9298239979323086733370) (lf 12819226783) (lf 12819226783)) (node (lf 14967038151) (lf 1071967772794011722) (lf 14967038151) (lf 14967038151)) (node (lf 8389550139) (lf 891806189405683732) (lf 8389550139) (lf 8389550139)))) (node (node (node (lf 110510650499207) (lf 3490079) (lf 9002920925262728740900) (lf 110510650499207)) (node (lf 102816082665643) (lf 9371900838335818137628) (lf 102816082665643) (lf 102816082665643)) (node (lf 57730333745221) (lf 738678858701897736) (lf 57730333745221) (lf 57730333745221)) (node (lf 1810649) (lf 7748524298456525225992) (lf 1810649) (lf 1810649))) (node (node (lf 96216999387271) (lf 3490125) (lf 8560199070791429079082) (lf 96216999387271)) (node (lf 11879702701) (lf 9371909852132142661672) (lf 11879702701) (lf 11879702701)) (node (lf 990906280989769868) (lf 909805198712061966) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16040943819) (lf 9002902897670079692812) (lf 16040943819) (lf 16040943819))) (node (node (lf 1253401) (lf 3416479) (lf 115462277578826) (lf 1253401)) (node (lf 16711622837) (lf 9372026949020989390894) (lf 16711622837) (lf 16711622837)) (node (lf 981902380739748034) (lf 1071947981584711718) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 1135043461982748852) (lf 7453376396575170412558) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 125906229502117) (lf 7600842263873569800208) (lf 125906229502117) (lf 125906229502117)) (node (lf 1548465) (lf 9150566955237920948296) (lf 1548465) (lf 1548465)) (node (lf 14564384921) (lf 17248977012) (lf 14564384921) (lf 14564384921)) (node (lf 140754468896956) (lf 909835981346619412) (lf 140754468896956) (lf 140754468896956)))) (node (node (node (lf 7379454317793767399558) (lf 3522857) (lf 7231889380094826070054) (lf 7379454317793767399558)) (node (lf 103915460059301) (lf 9150485867354883948574) (lf 103915460059301) (lf 103915460059301)) (node (lf 128106595131529) (lf 9127075848) (lf 128106595131529) (lf 128106595131529)) (node (lf 1892547) (lf 134149546344456) (lf 1892547) (lf 1892547))) (node (node (lf 26939175854093) (lf 3473761) (lf 135251339690026) (lf 26939175854093)) (node (lf 64325255864357) (lf 9371729710346070769708) (lf 64325255864357) (lf 64325255864357)) (node (lf 114912858267791) (lf 90170758299668) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203907735787) (lf 9003083041655174840332) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14698373259) (lf 900827140340645946) (lf 9076843034835289964626) (lf 14698373259)) (node (lf 8389107771) (lf 9150485880549023481910) (lf 8389107771) (lf 8389107771)) (node (lf 134704738771155) (lf 1044928582843695146) (lf 134704738771155) (lf 134704738771155)) (node (lf 13798705064518622036022) (lf 9002956941965119864846) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 127005338443943) (lf 7896125277042280857616) (lf 127005338443943) (lf 127005338443943)) (node (lf 1459212463857270853) (lf 9372062994310682837068) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967070923) (lf 7453124191697502322696) (lf 14967070923) (lf 14967070923)) (node (lf 2105473) (lf 1108000964973576212) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1597579) (lf 3178761) (lf 9076545771971115532324) (lf 1597579)) (node (lf 97318121824421) (lf 9371765728147973521432) (lf 97318121824421) (lf 97318121824421)) (node (lf 1630279) (lf 9372081013107238862932) (lf 1630279) (lf 1630279)) (node (lf 16980353181) (lf 7231862342004387381256) (lf 16980353181) (lf 16980353181))) (node (node (lf 95117487743115) (lf 3506497) (lf 111061815083046) (lf 95117487743115)) (node (lf 97318524477583) (lf 7379517376979811090472) (lf 97318524477583) (lf 97318524477583)) (node (lf 129207314784459) (lf 891801246301208588) (lf 129207314784459) (lf 129207314784459)) (node (lf 9076870068535266164902) (lf 1071933684510261260) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7674566190327676371080) (lf 3375473) (lf 8781695121958818873412) (lf 7674566190327676371080)) (node (lf 12416639143) (lf 7896026214343152943150) (lf 12416639143) (lf 12416639143)) (node (lf 7583965263) (lf 747687708901818404) (lf 7583965263) (lf 7583965263)) (node (lf 132507191877809) (lf 7748371179367729233934) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10551960982613844549646) (lf 5829873768000938803216) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 8523341883) (lf 9298077849736501100602) (lf 8523341883) (lf 8523341883)) (node (lf 135804250415315) (lf 1157536168196784198) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775456441) (lf 1098968476816801812) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1368199) (lf 3473689) (lf 9002893903664964468772) (lf 1368199)) (node (lf 6789194545579406164104) (lf 6420241642551826022428) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 127008023044231) (lf 9372081032898448162936) (lf 127008023044231) (lf 127008023044231)) (node (lf 14966972575) (lf 7305676339897124077576) (lf 14966972575) (lf 14966972575))) (node (node (lf 7527046286980775231620) (lf 3424585) (lf 107763548586026) (lf 7527046286980775231620)) (node (lf 8781505959783715651726) (lf 9298059825442386935848) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12249052440094493458444) (lf 738678859104550926) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 9150666052579048063144) (lf 93467883945996) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 14429708441) (lf 3408249) (lf 8781596043866528170054) (lf 14429708441)) (node (lf 3825639465) (lf 9150512897748741242926) (lf 3825639465) (lf 3825639465)) (node (lf 14027399313) (lf 1157518573862993958) (lf 14027399313) (lf 14027399313)) (node (lf 68727329169461) (lf 8560054940210190172174) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1315079681447624741) (lf 7527028265980833103888) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 516157) (lf 9371864833728054919240) (lf 516157) (lf 516157)) (node (lf 5973401685) (lf 14093533217) (lf 5973401685) (lf 5973401685)) (node (lf 8523767867) (lf 11408850964) (lf 8523767867) (lf 8523767867)))) (node (node (node (lf 110510650499205) (lf 3309861) (lf 8781596025174830497828) (lf 110510650499205)) (node (lf 129205167038635) (lf 7379454321087469649950) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912455614661) (lf 765700456466169864) (lf 114912455614661) (lf 114912455614661)) (node (lf 1777873) (lf 7748542312855034740744) (lf 1777873) (lf 1777873))) (node (node (lf 113811198713999) (lf 3277139) (lf 9076707904856236048426) (lf 113811198713999)) (node (lf 11879686313) (lf 9150666016837537234984) (lf 11879686313) (lf 11879686313)) (node (lf 52232104534087) (lf 1157540562485264398) (lf 52232104534087) (lf 52232104534087)) (node (lf 1957999) (lf 8781559983183671934988) (lf 1957999) (lf 1957999))) (node (node (lf 10330573028833030774792) (lf 900827137522073616) (lf 127556905664586) (lf 10330573028833030774792)) (node (lf 1531963) (lf 9371765743541136310324) (lf 1531963) (lf 1531963)) (node (lf 1744981) (lf 1107976778603741222) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 8781541969884674048014) (lf 2023543) (lf 2023543))) (node (node (lf 1026915284316102788) (lf 9297942718657935556624) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1515681) (lf 9298239987019668127816) (lf 1515681) (lf 1515681)) (node (lf 16711885001) (lf 1157560360539963508) (lf 16711885001) (lf 16711885001)) (node (lf 8523800687) (lf 1071965570347876372) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 11476770955) (lf 3309867) (lf 8560054953404329705510) (lf 11476770955)) (node (lf 6936768500368374268044) (lf 8043708244528061857822) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7969930299079227113608) (lf 1157555955245629448) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638241477) (lf 7231763265011608305676) (lf 15638241477) (lf 15638241477))) (node (node (lf 82208726765350394861289480) (lf 3162467) (lf 108864805060676) (lf 82208726765350394861289480)) (node (lf 93091568025198314593222676) (lf 8855355984270085161004) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 113813078204559) (lf 93461307203604) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203773485263) (lf 747675606019375118) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 119859250954378) (lf 1144024269602144328) (lf 9003083080138081812562) (lf 119859250954378)) (node (lf 4094009373) (lf 7896134305132256542774) (lf 4094009373) (lf 4094009373)) (node (lf 134704738771141) (lf 17248370730) (lf 134704738771141) (lf 134704738771141)) (node (lf 140204310192311) (lf 9076842997451894620174) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 127005875364007) (lf 9150512881256066826256) (lf 127005875364007) (lf 127005875364007)) (node (lf 178126521466949) (lf 9371909873022863589454) (lf 178126521466949) (lf 178126521466949)) (node (lf 8389369947) (lf 8781289765007005958152) (lf 8389369947) (lf 8389369947)) (node (lf 1056881) (lf 1108013059601661972) (lf 1056881) (lf 1056881))))) (node (node (node (node (lf 13221568645) (lf 3293453) (lf 7748398213060121411620) (lf 13221568645)) (node (lf 97318121824393) (lf 9298059816646293913624) (lf 97318121824393) (lf 97318121824393)) (node (lf 179225630408775) (lf 9298239994716249522262) (lf 179225630408775) (lf 179225630408775)) (node (lf 6376054863) (lf 8560027915313891016712) (lf 6376054863) (lf 6376054863))) (node (node (lf 86321394720901) (lf 3195205) (lf 115459861659686) (lf 86321394720901)) (node (lf 96218744414351) (lf 7379535391378320605224) (lf 96218744414351) (lf 96218744414351)) (node (lf 129206509461643) (lf 945844441829752844) (lf 129206509461643) (lf 129206509461643)) (node (lf 62129453998121) (lf 7305649320498383061004) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 679957) (lf 3482023) (lf 135253084520516) (lf 679957)) (node (lf 16577454263) (lf 8855274920576303972398) (lf 16577454263) (lf 16577454263)) (node (lf 5436448785) (lf 1157533966891794468) (lf 5436448785) (lf 5436448785)) (node (lf 7986913395) (lf 9002749776382260445198) (lf 7986913395) (lf 7986913395))) (node (node (lf 12819095695) (lf 7600761199080276983824) (lf 12819095695) (lf 12819095695)) (node (lf 8523341855) (lf 9371873833230728282170) (lf 8523341855) (lf 8523341855)) (node (lf 16577667287) (lf 1071965573770756166) (lf 16577667287) (lf 16577667287)) (node (lf 9445854497302812229816) (lf 891803990382395412) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 22541666230281) (lf 3391773) (lf 108862657576996) (lf 22541666230281)) (node (lf 1400875) (lf 7527055294175667142684) (lf 1400875) (lf 1400875)) (node (lf 8486466154191170060422) (lf 2105377) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 761945) (lf 93467615510536) (lf 761945) (lf 761945))) (node (node (lf 43432789811215) (lf 3162443) (lf 7453376411968333201450) (lf 43432789811215)) (node (lf 3288719401) (lf 9371864816135868874792) (lf 3288719401) (lf 3288719401)) (node (lf 121509793849541) (lf 765700456868823054) (lf 121509793849541) (lf 121509793849541)) (node (lf 9150666052578913616040) (lf 7748515293456293724172) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 14429708423) (lf 3506553) (lf 8781695123058330501190) (lf 14429708423)) (node (lf 8120639529) (lf 9150548926545760272430) (lf 8120639529) (lf 8120639529)) (node (lf 5839167571) (lf 909818394999078950) (lf 5839167571) (lf 5839167571)) (node (lf 13724936101522781667380) (lf 7305793436785970806798) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 160532187676709) (lf 7527046280379342618640) (lf 160532187676709) (lf 160532187676709)) (node (lf 499761) (lf 9298086864632337252424) (lf 499761) (lf 499761)) (node (lf 5973385289) (lf 1157555960211685458) (lf 5973385289) (lf 5973385289)) (node (lf 13946306041454841905242) (lf 891820483057057812) (lf 13946306041454841905242) (lf 13946306041454841905242)))) (node (node (node (lf 92919001391241) (lf 3227943) (lf 8781695104366632828964) (lf 92919001391241)) (node (lf 1053944579064422538) (lf 7895990176750040891422) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 128107132035271) (lf 1157532865501102088) (lf 128107132035271) (lf 128107132035271)) (node (lf 1712289) (lf 9076707886164538376200) (lf 1712289) (lf 1712289))) (node (node (lf 6420178585566483398790) (lf 3490133) (lf 9002956957358282653738) (lf 6420178585566483398790)) (node (lf 16174686377) (lf 9372062974519473537064) (lf 16174686377) (lf 16174686377)) (node (lf 61029271330887) (lf 9530515470) (lf 61029271330887) (lf 61029271330887)) (node (lf 69826572574799) (lf 8781596011980690964492) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 119309428007049) (lf 900827138461597726) (lf 134153975529546) (lf 119309428007049)) (node (lf 1548475) (lf 9371864822732938641460) (lf 1548475) (lf 1548475)) (node (lf 64327135158293) (lf 1157532867782803498) (lf 64327135158293) (lf 64327135158293)) (node (lf 69827109511255) (lf 8560199055398266290190) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 30239724216359) (lf 9371765723749927010320) (lf 30239724216359) (lf 30239724216359)) (node (lf 2105505) (lf 9372081006510169096264) (lf 2105505) (lf 2105505)) (node (lf 1794139) (lf 7305541231908302716936) (lf 1794139) (lf 1794139)) (node (lf 8523735103) (lf 13556596756) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 13624270987) (lf 3457325) (lf 7453367402570055188518) (lf 13624270987)) (node (lf 846771849111306380) (lf 9372080983420424912926) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8560262142083443753096) (lf 1157503178955145228) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15369543845) (lf 78074720927756) (lf 15369543845) (lf 15369543845))) (node (node (lf 82209907429036952849055752) (lf 3309923) (lf 7748542345840383574084) (lf 82209907429036952849055752)) (node (lf 16443220149) (lf 9298086849239174463532) (lf 16443220149) (lf 16443220149)) (node (lf 131406606491847) (lf 141300398063636) (lf 131406606491847) (lf 131406606491847)) (node (lf 9372026984762366017710) (lf 909805195020632078) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10478164982626875768844) (lf 954876383787122766) (lf 134155988795496) (lf 10478164982626875768844)) (node (lf 12685107373) (lf 9371900852629469298742) (lf 12685107373) (lf 12685107373)) (node (lf 1098999269854716114) (lf 1107978977626996778) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1144050661371592886) (lf 9003083042754686468110) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1035927981128999046) (lf 9372080975723843518480) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 125908377215173) (lf 9298239990318203011150) (lf 125908377215173) (lf 125908377215173)) (node (lf 6241820701) (lf 765686706262409224) (lf 6241820701) (lf 6241820701)) (node (lf 2105585) (lf 1099009158747635732) (lf 2105585) (lf 2105585))))) (node (node (node (node (lf 882795696314450053) (lf 3408145) (lf 9002776810074652622884) (lf 882795696314450053)) (node (lf 128104447402121) (lf 9372026936926361485336) (lf 128104447402121) (lf 128104447402121)) (node (lf 127007486189767) (lf 9372081014206750490710) (lf 127007486189767) (lf 127007486189767)) (node (lf 14967070935) (lf 9076536749378697986056) (lf 14967070935) (lf 14967070935))) (node (node (lf 112711552868493) (lf 3342661) (lf 127554489745446) (lf 112711552868493)) (node (lf 131403384971407) (lf 9297996775047603634216) (lf 131403384971407) (lf 131403384971407)) (node (lf 8634058123378647646346) (lf 10805673996) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1621357445551554600) (lf 7231871351402665394188) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 3557007381) (lf 3277173) (lf 7748542346939895201862) (lf 3557007381)) (node (lf 12819292327) (lf 9150485876150976970798) (lf 12819292327) (lf 12819292327)) (node (lf 14027448525) (lf 1157540563961659428) (lf 14027448525) (lf 14027448525)) (node (lf 7986896979) (lf 7748380186566983991310) (lf 7986896979) (lf 7986896979))) (node (node (lf 270361) (lf 6346391609265000529936) (lf 270361) (lf 270361)) (node (lf 17114325179) (lf 9371909862027747311674) (lf 17114325179) (lf 17114325179)) (node (lf 135804116164807) (lf 1044946175029739594) (lf 135804116164807) (lf 135804116164807)) (node (lf 8523849835) (lf 1071947978161569812) (lf 8523849835) (lf 8523849835)))) (node (node (node (lf 1188989885655154697) (lf 3359007) (lf 7748542328248197529636) (lf 1188989885655154697)) (node (lf 10994736881380318609451) (lf 9371765730346996776988) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 48933166964805) (lf 1157503178686709768) (lf 48933166964805) (lf 48933166964805)) (node (lf 1827033) (lf 7305793433487435923464) (lf 1827033) (lf 1827033))) (node (node (lf 1216014783430656015) (lf 3293515) (lf 8781541985277836836906) (lf 1216014783430656015)) (node (lf 7583703085) (lf 9371873823335123632168) (lf 7583703085) (lf 7583703085)) (node (lf 121509793800333) (lf 891801246435426318) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449960491) (lf 9076680866765797359628) (lf 7449960491) (lf 7449960491))) (node (node (lf 117658348617862) (lf 3277179) (lf 135253218738246) (lf 117658348617862)) (node (lf 12416639129) (lf 9298140893534214635566) (lf 12416639129) (lf 12416639129)) (node (lf 7718232147) (lf 1044926383820439590) (lf 7718232147) (lf 7718232147)) (node (lf 136905641074869) (lf 107761669537806) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 99517145063557) (lf 6715398548333900709904) (lf 99517145063557) (lf 99517145063557)) (node (lf 1564849) (lf 9150548940839411433544) (lf 1564849) (lf 1564849)) (node (lf 8120901657) (lf 1157555961688080488) (lf 8120901657) (lf 8120901657)) (node (lf 2072701) (lf 13153894420) (lf 2072701) (lf 2072701)))) (node (node (node (lf 6198790635083801870468) (lf 3408169) (lf 135250937036836) (lf 6198790635083801870468)) (node (lf 24741897609229) (lf 7379517371482252951582) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107132035269) (lf 1157536164036034568) (lf 128107132035269) (lf 128107132035269)) (node (lf 1892581) (lf 9002956938666584981512) (lf 1892581) (lf 1892581))) (node (node (lf 7600842271574581174406) (lf 3539287) (lf 9003056036550084984874) (lf 7600842271574581174406)) (node (lf 1491124) (lf 7822203208151649861676) (lf 1491124) (lf 1491124)) (node (lf 114912858300615) (lf 1098966829294845966) (lf 114912858300615) (lf 114912858300615)) (node (lf 13503584177088541573198) (lf 8781695091172493295628) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 14698373277) (lf 954870334929666092) (lf 9076897073632771997770) (lf 14698373277)) (node (lf 1532075) (lf 9298239976024551850036) (lf 1532075) (lf 1532075)) (node (lf 64327135043605) (lf 945849385739436065) (lf 64327135043605) (lf 64327135043605)) (node (lf 65428660084791) (lf 9076707889463073259534) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 161631833489447) (lf 7822320286348798918672) (lf 161631833489447) (lf 161631833489447)) (node (lf 1663171) (lf 9150666036628746534988) (lf 1663171) (lf 1663171)) (node (lf 121510733439179) (lf 639585915219591176) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153061708850118846) (lf 1044950569250865172) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 1155085) (lf 3473717) (lf 9002893904764476096550) (lf 1155085)) (node (lf 25841409253391) (lf 7379481348182792060968) (lf 25841409253391) (lf 25841409253391)) (node (lf 12175328519692063703115) (lf 1157515273583230988) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 15638257863) (lf 747674506507747340) (lf 15638257863) (lf 15638257863))) (node (node (lf 97316511015049) (lf 3309929) (lf 9002920942854914785348) (lf 97316511015049)) (node (lf 1098981675520925860) (lf 9372026947921477763116) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 8781650092566125297862) (lf 141302814277652) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9372022478413690945710) (lf 1071934784021889038) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 12684861581) (lf 1135043458626453624) (lf 135255903092846) (lf 12684861581)) (node (lf 12685058205) (lf 9298239977124063477814) (lf 12685058205) (lf 12685058205)) (node (lf 1761367) (lf 1157540566109143108) (lf 1761367) (lf 1761367)) (node (lf 66528440393833) (lf 765702099425329172) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 31338833174565) (lf 6346436649659320827928) (lf 31338833174565) (lf 31338833174565)) (node (lf 117111747289221) (lf 9372081009808703979598) (lf 117111747289221) (lf 117111747289221)) (node (lf 14832853205) (lf 945830694041583624) (lf 14832853205) (lf 14832853205)) (node (lf 3318163) (lf 7231871364596804927524) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 1597573) (lf 3514795) (lf 91270471270436) (lf 1597573)) (node (lf 89462576903014139050622984) (lf 7379481339386699038744) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 8412634141899923931268) (lf 9298239993616737894484) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16980353237) (lf 1107960283042840584) (lf 16980353237) (lf 16980353237))) (node (node (lf 1206988891270283277) (lf 3408193) (lf 8781541983078813581350) (lf 1206988891270283277)) (node (lf 97318524510375) (lf 9150368779262130241576) (lf 97318524510375) (lf 97318524510375)) (node (lf 120410416455883) (lf 882794047046451212) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577781959) (lf 945832893064839180) (lf 16577781959) (lf 16577781959))) (node (node (lf 114910844559501) (lf 3285391) (lf 9002956971651933814852) (lf 114910844559501)) (node (lf 12416639143) (lf 7600869301964008489006) (lf 12416639143) (lf 12416639143)) (node (lf 8781650092016033906830) (lf 141303619682324) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577380161131920359472) (lf 7231862345302922264590) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 1288063580436160526) (lf 7379382255796850196496) (lf 1288063580436160526) (lf 1288063580436160526)) (node (lf 4228341815) (lf 8855337977568157040698) (lf 4228341815) (lf 4228341815)) (node (lf 65427317907527) (lf 1157555959272161348) (lf 65427317907527) (lf 65427317907527)) (node (lf 113643749955257345633878072) (lf 1044925280483049492) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 1171591) (lf 3391763) (lf 8560172045895129923620) (lf 1171591)) (node (lf 128104447385737) (lf 6346436651858344083484) (lf 128104447385737) (lf 128104447385737)) (node (lf 127008023109831) (lf 9298276037806919712880) (lf 127008023109831) (lf 127008023109831)) (node (lf 17114587351) (lf 8781397851398063046664) (lf 17114587351) (lf 17114587351))) (node (node (lf 7526974222789667537028) (lf 3293511) (lf 7305793452179133595690) (lf 7526974222789667537028)) (node (lf 7010555477762724118670) (lf 8043681228427855724584) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 42336231399437) (lf 1157559254048997388) (lf 42336231399437) (lf 42336231399437)) (node (lf 128108474212521) (lf 7231889365801174908940) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 46732801155093) (lf 3277175) (lf 9076707920249398837318) (lf 46732801155093)) (node (lf 3825655849) (lf 7896134300734210031662) (lf 3825655849) (lf 3825655849)) (node (lf 16174948557) (lf 1157559255659610148) (lf 16174948557) (lf 16174948557)) (node (lf 68727597867093) (lf 7305676343195658960910) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1319057) (lf 8043492064049366286352) (lf 1319057) (lf 1319057)) (node (lf 17114325167) (lf 9372026955618059157562) (lf 17114325167) (lf 17114325167)) (node (lf 16577716439) (lf 1157555959674814538) (lf 16577716439) (lf 16577716439)) (node (lf 8389484603) (lf 909820588183601172) (lf 8389484603) (lf 8389484603)))) (node (node (node (lf 110512261111943) (lf 3178789) (lf 9076707901557701165092) (lf 110512261111943)) (node (lf 96218878664843) (lf 9372026939125384740892) (lf 96218878664843) (lf 96218878664843)) (node (lf 57729259970569) (lf 1157515273314795528) (lf 57729259970569) (lf 57729259970569)) (node (lf 1810641) (lf 108860778528776) (lf 1810641) (lf 1810641))) (node (node (lf 113809185431687) (lf 3457359) (lf 111062083518506) (lf 113809185431687)) (node (lf 11879702697) (lf 9150566937645734903848) (lf 11879702697) (lf 11879702697)) (node (lf 990904631520952460) (lf 1157536164438687758) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040943787) (lf 9076689873965052117004) (lf 16040943787) (lf 16040943787))) (node (node (lf 31337759285257) (lf 3473789) (lf 8781596046065551425610) (lf 31337759285257)) (node (lf 12416524441) (lf 9298276001523035996206) (lf 12416524441) (lf 12416524441)) (node (lf 117661972979906) (lf 1157555957258895398) (lf 117661972979906) (lf 117661972979906)) (node (lf 1135043461982617780) (lf 7748524301755060109326) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 125906229436549) (lf 7822203192758487072784) (lf 125906229436549) (lf 125906229436549)) (node (lf 1548449) (lf 9298140907827865796680) (lf 1548449) (lf 1548449)) (node (lf 14564368585) (lf 17248993398) (lf 14564368585) (lf 14564368585)) (node (lf 1153060609204125884) (lf 945864778902454292) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 7379454317793767399556) (lf 3162411) (lf 7305676356389798494246) (lf 7379454317793767399556)) (node (lf 95119232770189) (lf 9298059819944828796958) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035209) (lf 9127862280) (lf 128107132035209) (lf 128107132035209)) (node (lf 1925315) (lf 135249057988616) (lf 1925315) (lf 1925315))) (node (node (lf 44531361898509) (lf 3490145) (lf 9076870034442821681194) (lf 44531361898509)) (node (lf 64324987297813) (lf 7379508371979579588652) (lf 64324987297813) (lf 64324987297813)) (node (lf 131405666967695) (lf 141298250317844) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192090831) (lf 9076870017950147264524) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 102265185861770) (lf 954870335869190202) (lf 130855977467986) (lf 102265185861770)) (node (lf 4094074925) (lf 9371846809433940754486) (lf 4094074925) (lf 4094074925)) (node (lf 121510330785989) (lf 1157552658992398378) (lf 121510330785989) (lf 121510330785989)) (node (lf 13798732086116386258998) (lf 9076743918260092289038) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 100616656707719) (lf 9371864802941729341456) (lf 100616656707719) (lf 100616656707719)) (node (lf 1459212463857270853) (lf 9372081008709192351820) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14698569931) (lf 7748272096877392019464) (lf 14698569931) (lf 14698569931)) (node (lf 1056895) (lf 15570108436) (lf 1056895) (lf 1056895))))) (node (node (node (node (lf 106661890015364) (lf 3211529) (lf 7231889378995314442276) (lf 106661890015364)) (node (lf 101716168335525) (lf 7600959361861928157208) (lf 101716168335525) (lf 101716168335525)) (node (lf 47834058006599) (lf 9298140915524447191126) (lf 47834058006599) (lf 47834058006599)) (node (lf 6376087639) (lf 7305649318299359805448) (lf 6376087639) (lf 6376087639))) (node (node (lf 112709673787531) (lf 3522881) (lf 8781559997477323096102) (lf 112709673787531)) (node (lf 131403519221927) (lf 8855256902879259574312) (lf 131403519221927) (lf 131403519221927)) (node (lf 120410282221707) (lf 1157533965281181708) (lf 120410282221707) (lf 120410282221707)) (node (lf 1908841) (lf 1098955282677137420) (lf 1908841) (lf 1908841))) (node (node (lf 7674638256168252850316) (lf 3408241) (lf 9076843027138708570180) (lf 7674638256168252850316)) (node (lf 135802102669479) (lf 9150404811357684154414) (lf 135802102669479) (lf 135802102669479)) (node (lf 5436465169) (lf 765702107411333156) (lf 5436465169) (lf 5436465169)) (node (lf 132506789224625) (lf 8560027918612425900046) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1302671) (lf 6198808649475800924176) (lf 1302671) (lf 1302671)) (node (lf 4228309039) (lf 9371864826031473524794) (lf 4228309039) (lf 4228309039)) (node (lf 14564384979) (lf 1044943976006484038) (lf 14564384979) (lf 14564384979)) (node (lf 136905641238745) (lf 1107975676205760532) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1630343) (lf 3490073) (lf 9076680879959936892964) (lf 1630343)) (node (lf 8560118009301034123428) (lf 7379472334386467536924) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8486466157489772093634) (lf 10805583892) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 17114587295) (lf 7453250292487068925960) (lf 17114587295) (lf 17114587295))) (node (node (lf 7527046286980976582788) (lf 3457353) (lf 8781532978078582079530) (lf 7527046286980976582788)) (node (lf 8781505959783715618958) (lf 9371846801737359360040) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12249052440094493409292) (lf 1157515273717448718) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 8855486620552901755048) (lf 8781415867995595816972) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14429659271) (lf 3424633) (lf 9002956972751445442630) (lf 14429659271)) (node (lf 3825639449) (lf 9298086850338686091310) (lf 3825639449) (lf 3825639449)) (node (lf 16174948497) (lf 882796797234806822) (lf 16174948497) (lf 16174948497)) (node (lf 13724936103172250681428) (lf 93468018163726) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 1315079681447624741) (lf 8043537100045640073232) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 516153) (lf 7896134315027861192776) (lf 516153) (lf 516153)) (node (lf 5973401673) (lf 14094180434) (lf 5973401673) (lf 5973401673)) (node (lf 8523702331) (lf 1071950177184858132) (lf 8523702331) (lf 8523702331)))) (node (node (node (lf 92919001325701) (lf 3326245) (lf 9002956954059747770404) (lf 92919001325701)) (node (lf 837765199746654346) (lf 6420241643651337650206) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 119310502125765) (lf 882780298318979080) (lf 119310502125765) (lf 119310502125765)) (node (lf 2105561) (lf 8560199052099731406856) (lf 2105561) (lf 2105561))) (node (node (lf 113811198697611) (lf 3293523) (lf 8560235099588448108586) (lf 113811198697611)) (node (lf 11879686289) (lf 9298239969427482083368) (lf 11879686289) (lf 11879686289)) (node (lf 61028197556295) (lf 1157552657113350158) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826572574827) (lf 9076707888363561631756) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 84628054252200188107194376) (lf 927848735286345744) (lf 8781695125257353756746) (lf 84628054252200188107194376)) (node (lf 4094124075) (lf 7822320306140008218676) (lf 4094124075) (lf 4094124075)) (node (lf 48933972369477) (lf 1107976776456257574) (lf 48933972369477) (lf 48933972369477)) (node (lf 69827109511283) (lf 9002902898769591320590) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1026919682362613892) (lf 9371729694952907980816) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 2105529) (lf 9372026963314640552008) (lf 2105529) (lf 2105529)) (node (lf 14564270233) (lf 630578715964833800) (lf 14564270233) (lf 14564270233)) (node (lf 8523800671) (lf 1098987168514752532) (lf 8523800671) (lf 8523800671)))) (node (node (node (lf 13624254603) (lf 3326251) (lf 93469628776486) (lf 13624254603)) (node (lf 846773498580123812) (lf 9150512888952648220702) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 8560226109437932765320) (lf 1157559253780561928) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638241445) (lf 7453124193896525578252) (lf 15638241445) (lf 15638241445))) (node (node (lf 82209907356971112272592904) (lf 3195235) (lf 8781541999571487998020) (lf 82209907356971112272592904)) (node (lf 12416622757) (lf 9298077842039919706156) (lf 12416622757) (lf 12416622757)) (node (lf 131406606491851) (lf 93469293232148) (lf 131406606491851) (lf 131406606491851)) (node (lf 131407411798191) (lf 765690004797292558) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 119859250970762) (lf 927853686511222860) (lf 9076870056433054236754) (lf 119859250970762)) (node (lf 8389107757) (lf 8043708257722201391158) (lf 8389107757) (lf 8389107757)) (node (lf 134705007206597) (lf 1071950180607967274) (lf 134705007206597) (lf 134705007206597)) (node (lf 135805189939383) (lf 130851414065166) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 819750800968704134) (lf 9371873810140984098832) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 117111747322053) (lf 9298140911126400680014) (lf 117111747322053) (lf 117111747322053)) (node (lf 6241869853) (lf 9076437670186895654920) (lf 6241869853) (lf 6241869853)) (node (lf 2105599) (lf 15972810772) (lf 2105599) (lf 2105599))))) (node (node (node (node (lf 11074117765) (lf 3211535) (lf 8560054952304818077732) (lf 11074117765)) (node (lf 128104984289447) (lf 9371846792941266337816) (lf 128104984289447) (lf 128104984289447)) (node (lf 179226167279687) (lf 9372026971011221946454) (lf 179226167279687) (lf 179226167279687)) (node (lf 6376054815) (lf 90169080578056) (lf 6376054815) (lf 6376054815))) (node (node (lf 95117487743109) (lf 3227973) (lf 8781596026274342125606) (lf 95117487743109)) (node (lf 131403384971431) (lf 8043618178033072422952) (lf 131403384971431) (lf 131403384971431)) (node (lf 8634058124478226456770) (lf 945832896219463692) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 66527500509225) (lf 7748371178268217606156) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 18388500500) (lf 3506545) (lf 9003083072441500418116) (lf 18388500500)) (node (lf 1499303) (lf 9371783754641110941742) (lf 1499303) (lf 1499303)) (node (lf 7583965257) (lf 909817295487451172) (lf 7583965257) (lf 7583965257)) (node (lf 958579) (lf 9076536752677232869390) (lf 958579) (lf 958579))) (node (node (lf 1318945) (lf 7895909104260166680592) (lf 1318945) (lf 1318945)) (node (lf 12819325111) (lf 8043744288718243676218) (lf 12819325111) (lf 12819325111)) (node (lf 122609976631495) (lf 1157555959406379078) (lf 122609976631495) (lf 122609976631495)) (node (lf 9445854497302006923448) (lf 945847186716147732) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 40133852274697) (lf 3440925) (lf 8781541981979301953572) (lf 40133852274697)) (node (lf 32438747504683) (lf 7600842270470639566876) (lf 32438747504683) (lf 32438747504683)) (node (lf 8486466157489704943750) (lf 725156514947497992) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 729169) (lf 8781415865796572561416) (lf 729169) (lf 729169))) (node (node (lf 43433863553039) (lf 3195211) (lf 7748524317148222898218) (lf 43433863553039)) (node (lf 3288719377) (lf 7896134297435675148328) (lf 3288719377) (lf 3288719377)) (node (lf 112713566560397) (lf 1157518572252381198) (lf 112713566560397) (lf 112713566560397)) (node (lf 1925227) (lf 8560172032700990390284) (lf 1925227) (lf 1925227))) (node (node (lf 14429905055) (lf 3187075) (lf 9076843028238220197958) (lf 14429905055)) (node (lf 8120639513) (lf 9298122879135705120814) (lf 8120639513) (lf 8120639513)) (node (lf 6107603027) (lf 1157536166049300518) (lf 6107603027) (lf 6107603027)) (node (lf 139104933028053) (lf 7453367389375915655182) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 99517413531813) (lf 7600833256674315042832) (lf 99517413531813) (lf 99517413531813)) (node (lf 96718788214909369626001440) (lf 9371873840927309676616) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8120901717) (lf 1157560358258262098) (lf 8120901717) (lf 8120901717)) (node (lf 13946306041454841905210) (lf 909834881834975252) (lf 13946306041454841905210) (lf 13946306041454841905210)))) (node (node (node (lf 110511187435657) (lf 3260711) (lf 9076843009546522525732) (lf 110511187435657)) (node (lf 1417261) (lf 8043564129339985739806) (lf 1417261) (lf 1417261)) (node (lf 114912455614601) (lf 891801246032773128) (lf 114912455614601) (lf 114912455614601)) (node (lf 9445732885817342951584) (lf 8560235080896750436360) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 7600770206283894702214) (lf 3539285) (lf 9076743933653255077930) (lf 7600770206283894702214)) (node (lf 16174686353) (lf 9372080988917983051816) (lf 16174686353) (lf 16174686353)) (node (lf 52232104501263) (lf 17248141326) (lf 52232104501263) (lf 52232104501263)) (node (lf 69826572574767) (lf 9002956940865608237068) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 972878685320454280) (lf 927848736225869854) (lf 135253487173706) (lf 972878685320454280)) (node (lf 12685107371) (lf 8855392017465150701620) (lf 12685107371) (lf 12685107371)) (node (lf 64327403610181) (lf 891806195512819754) (lf 64327403610181) (lf 64327403610181)) (node (lf 69827109511223) (lf 111060204470286) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1324087980348211239) (lf 9297996761853464100880) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 9445588753034933305504) (lf 8043735291414593568844) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6241869899) (lf 7748263089678137262088) (lf 6241869899) (lf 6241869899)) (node (lf 140204310388959) (lf 1071967769371164692) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1400971) (lf 3506477) (lf 7748515307749944885286) (lf 1400971)) (node (lf 846773498580074636) (lf 6420241649148895789096) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1663051) (lf 88520081440780) (lf 1663051) (lf 1663051)) (node (lf 1099005867796758692) (lf 8781289767206029213708) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 79724190736521) (lf 3342691) (lf 8560199085085080240196) (lf 79724190736521)) (node (lf 16443154597) (lf 9371873825534146887724) (lf 16443154597) (lf 16443154597)) (node (lf 122609439662223) (lf 141300532297748) (lf 122609439662223) (lf 122609439662223)) (node (lf 8855513644349823500462) (lf 945833992576466958) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10478164998020239958036) (lf 1117009268907638868) (lf 135255500439656) (lf 10478164998020239958036)) (node (lf 12685107357) (lf 9371909859828724056118) (lf 12685107357) (lf 12685107357)) (node (lf 1098997070630109380) (lf 1157560355573907498) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1117028512710705334) (lf 9076870019049658892302) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1035927981531652230) (lf 7379400274593406222360) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 117111478853765) (lf 9372026966613175435342) (lf 117111478853765) (lf 117111478853765)) (node (lf 8389369933) (lf 882780298318872584) (lf 8389369933) (lf 8389369933)) (node (lf 3187075) (lf 1108016358136594452) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 9597689991) (lf 3440913) (lf 9076563786369625047076) (lf 9597689991)) (node (lf 97318121808009) (lf 9372080980121890029592) (lf 97318121808009) (lf 97318121808009)) (node (lf 113812943986823) (lf 9298239996915272777818) (lf 113812943986823) (lf 113812943986823)) (node (lf 14967070927) (lf 7231871349203642138632) (lf 14967070927) (lf 14967070927))) (node (node (lf 95118293049477) (lf 3162439) (lf 130853024677926) (lf 95118293049477)) (node (lf 105015105872015) (lf 9371783751342576058408) (lf 105015105872015) (lf 105015105872015)) (node (lf 8634058124478159274122) (lf 17248124940) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1621361843598065704) (lf 7305658327697637818380) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 5704491029) (lf 3309941) (lf 8560199086184591867974) (lf 5704491029)) (node (lf 135802505322663) (lf 9371846805035894243374) (lf 135802505322663) (lf 135802505322663)) (node (lf 14027448521) (lf 1044925284308811812) (lf 14027448521) (lf 14027448521)) (node (lf 942163) (lf 91268994875406) (lf 942163) (lf 942163))) (node (node (lf 270353) (lf 6420178585559972954128) (lf 270353) (lf 270353)) (node (lf 12819292335) (lf 8855419042361449857082) (lf 12819292335) (lf 12819292335)) (node (lf 14430134471) (lf 1157552661139882058) (lf 14430134471) (lf 14430134471)) (node (lf 8523849819) (lf 1098969576328445972) (lf 8523849819) (lf 8523849819)))) (node (node (node (lf 1188989886728896521) (lf 3408159) (lf 8560199067492894195748) (lf 1188989886728896521)) (node (lf 1342130966160048171) (lf 7527172387765978988572) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 57729259987013) (lf 74769005445128) (lf 57729259987013) (lf 57729259987013)) (node (lf 1827025) (lf 7748515291257270468616) (lf 1827025) (lf 1827025))) (node (node (lf 1216014783430770703) (lf 3342667) (lf 9002902914162754109482) (lf 1216014783430770703)) (node (lf 3288670225) (lf 9150539916047970631720) (lf 3288670225) (lf 3288670225)) (node (lf 990906280989769924) (lf 1157533965415399438) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 876619) (lf 7748524300655548481548) (lf 876619) (lf 876619))) (node (node (lf 117659959279768) (lf 3309947) (lf 9076870049835984470086) (lf 117659959279768)) (node (lf 16711622839) (lf 9371927869829187059758) (lf 16711622839) (lf 16711622839)) (node (lf 7718264915) (lf 1157552658723962918) (lf 7718264915) (lf 7718264915)) (node (lf 139104664330421) (lf 8781532962685419290638) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 125906229469349) (lf 6862972500923845558288) (lf 125906229469349) (lf 125906229469349)) (node (lf 1564833) (lf 9298122893429356281928) (lf 1564833) (lf 1564833)) (node (lf 14564384981) (lf 1157559260223012968) (lf 14564384981) (lf 14564384981)) (node (lf 8389566557) (lf 1071964470836232212) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 7379382255801213173892) (lf 3424553) (lf 9003083054849314373668) (lf 7379382255801213173892)) (node (lf 90671650296583557193433100) (lf 9371765731446508404766) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912455598217) (lf 945844441561317384) (lf 114912455598217) (lf 114912455598217)) (node (lf 1925349) (lf 9076743914961557405704) (lf 1925349) (lf 1925349))) (node (node (lf 7600842271574514024582) (lf 3318163) (lf 9076843012845057409066) (lf 7600842271574514024582)) (node (lf 1523892) (lf 7895990184446622285868) (lf 1523892) (lf 1523892)) (node (lf 131405666967755) (lf 1157559254183215118) (lf 131405666967755) (lf 131405666967755)) (node (lf 13503584177088541573166) (lf 130851279847436) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 12550660235) (lf 927848737299611694) (lf 127557442535506) (lf 12550660235)) (node (lf 1548349) (lf 9372026952319524274228) (lf 1548349) (lf 1548349)) (node (lf 102762974726248130400632852) (lf 945849391041364010) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69826975031351) (lf 8560235084195285319694) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 161631833538599) (lf 7896107262643771342864) (lf 161631833538599) (lf 161631833538599)) (node (lf 1728707) (lf 9298239989218691383372) (lf 1728707) (lf 1728707)) (node (lf 14832853203) (lf 6051171642093026263048) (lf 14832853203) (lf 14832853203)) (node (lf 1153061708849987774) (lf 14093533204) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 24740957921293) (lf 3506485) (lf 9076680881059448520742) (lf 24740957921293)) (node (lf 61026049810471) (lf 7600842277067709333544) (lf 61026049810471) (lf 61026049810471)) (node (lf 1486237360290627659) (lf 747686058225090572) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 15638257831) (lf 765688905285664780) (lf 15638257831) (lf 15638257831))) (node (node (lf 114908697059465) (lf 3342697) (lf 9076707919149887209540) (lf 114908697059465)) (node (lf 1499191) (lf 9298276000423524368428) (lf 1499191) (lf 1499191)) (node (lf 8191291231262545068174) (lf 270356) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1974385) (lf 1098956382188765198) (lf 1974385) (lf 1974385))) (node (node (lf 14832345229) (lf 1144052856904466556) (lf 135256305746036) (lf 14832345229)) (node (lf 16980091061) (lf 9372026953419035902006) (lf 16980091061) (lf 16980091061)) (node (lf 65426915254343) (lf 1044942876494856260) (lf 65426915254343) (lf 65426915254343)) (node (lf 113643749955258445950943320) (lf 882795691481792532) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 22542605918217) (lf 6420223625954293252120) (lf 22542605918217) (lf 22542605918217)) (node (lf 125907840311429) (lf 9150566961834990714964) (lf 125907840311429) (lf 125907840311429)) (node (lf 14832853197) (lf 1044909887320129544) (lf 14832853197) (lf 14832853197)) (node (lf 3350935) (lf 7305658340891777351716) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 1138823) (lf 3547567) (lf 8781397866791225835556) (lf 1138823)) (node (lf 89464347826477860678582280) (lf 7600842268271616311320) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8412670170696942895236) (lf 9372026969911710318676) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14832803997) (lf 6125057697579801018376) (lf 14832803997) (lf 14832803997))) (node (node (lf 1207006484530069517) (lf 3440961) (lf 9076689888258703278118) (lf 1207006484530069517)) (node (lf 97318524510351) (lf 9371729708147047514152) (lf 97318524510351) (lf 97318524510351)) (node (lf 129206509478091) (lf 882782501436162060) (lf 129206509478091) (lf 129206509478091)) (node (lf 16577781927) (lf 1044912086343385100) (lf 16577781927) (lf 16577781927))) (node (node (lf 114910844559497) (lf 3309935) (lf 9076743947946906239044) (lf 114910844559497)) (node (lf 1515703) (lf 7379517380278345973806) (lf 1515703) (lf 1515703)) (node (lf 1712209) (lf 135250735710228) (lf 1712209) (lf 1712209)) (node (lf 132507192074449) (lf 7305649321597894688782) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1288081172622204942) (lf 7600743184681767469072) (lf 1288081172622204942) (lf 1288081172622204942)) (node (lf 4228341807) (lf 9150485882748046737466) (lf 4228341807) (lf 4228341807)) (node (lf 12618104422856315822162) (lf 1157560357318737988) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 136905775554793) (lf 11006148628) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 11208351879) (lf 3408153) (lf 107763145932836) (lf 11208351879)) (node (lf 128104984289417) (lf 6420223628153316507676) (lf 128104984289417) (lf 128104984289417)) (node (lf 118211393151111) (lf 9372063014101892137072) (lf 118211393151111) (lf 118211393151111)) (node (lf 14967038111) (lf 9076545756577952743432) (lf 14967038111) (lf 14967038111))) (node (node (lf 7527046280383705464964) (lf 3342663) (lf 7453367404769078444074) (lf 7527046280383705464964)) (node (lf 8781505959783715651750) (lf 8855337967672552390696) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535388872717) (lf 88520215658510) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789159081) (lf 7305676342096147333132) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 46732801187861) (lf 3309943) (lf 8560235114981610897478) (lf 46732801187861)) (node (lf 3825655833) (lf 8043708253324154880046) (lf 3825655833) (lf 3825655833)) (node (lf 14027432081) (lf 1157560355171254308) (lf 14027432081) (lf 14027432081)) (node (lf 68727597867061) (lf 7453250295785603809294) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1351717) (lf 6346436645261274316816) (lf 1351717) (lf 1351717)) (node (lf 17114325151) (lf 9298276008120105762874) (lf 17114325151) (lf 17114325151)) (node (lf 16577650887) (lf 1157560357721391178) (lf 16577650887) (lf 16577650887)) (node (lf 8389353531) (lf 945849385739436052) (lf 8389353531) (lf 8389353531)))) (node (node (node (lf 84122371432581) (lf 3195173) (lf 8560235096289913225252) (lf 84122371432581)) (node (lf 129204361732267) (lf 9372080982320913285148) (lf 129204361732267) (lf 129204361732267)) (node (lf 99135754527527676485877768) (lf 747686057956655112) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 2105565) (lf 8781541966586139164680) (lf 2105565) (lf 2105565))) (node (node (lf 96217938927759) (lf 3539279) (lf 8781559999676346351658) (lf 96217938927759)) (node (lf 11879702673) (lf 9298140890235679752232) (lf 11879702673) (lf 11879702673)) (node (lf 990906280989720716) (lf 945844441963970574) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 15772246187) (lf 7748542315054057996300) (lf 15772246187) (lf 15772246187))) (node (node (lf 48932092846089) (lf 3506557) (lf 9002956974950468698186) (lf 48932092846089)) (node (lf 16711622825) (lf 9372062977818008420398) (lf 16711622825) (lf 16711622825)) (node (lf 119860996235458) (lf 1157559255793827878) (lf 119860996235458) (lf 119860996235458)) (node (lf 1117027413064843444) (lf 8560181040999756775438) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 810742502202318980) (lf 7895990169053459496976) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 2105533) (lf 9371927884122838220872) (lf 2105533) (lf 2105533)) (node (lf 16711885013) (lf 1157559260625666158) (lf 16711885013) (lf 16711885013)) (node (lf 140754468700348) (lf 1044943972181000212) (lf 140754468700348) (lf 140754468700348)))) (node (node (node (lf 9597722763) (lf 3195179) (lf 7453250308979743342630) (lf 9597722763)) (node (lf 97318390243469) (lf 7600977379558972555294) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107668906121) (lf 17248092168) (lf 128107668906121) (lf 128107668906121)) (node (lf 128658297356482) (lf 639588114242846732) (lf 128658297356482) (lf 128658297356482))) (node (node (lf 26939175854089) (lf 3514795) (lf 9076897056040585953322) (lf 26939175854089)) (node (lf 11363716799950966136868) (lf 9371765739143089799212) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 122609439695047) (lf 91270269943828) (lf 122609439695047) (lf 122609439695047)) (node (lf 132507192090799) (lf 9076897039547911536652) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 119857371906186) (lf 927851487487967304) (lf 134154512400466) (lf 119857371906186)) (node (lf 4094074909) (lf 9298077847537477845046) (lf 4094074909) (lf 4094074909)) (node (lf 134705007206611) (lf 11408850977) (lf 134705007206611) (lf 134705007206611)) (node (lf 140204444672215) (lf 127552879132686) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 127005875314855) (lf 7896134284241535614992) (lf 127005875314855) (lf 127005875314855)) (node (lf 178125984563269) (lf 8855401038958056620110) (lf 178125984563269) (lf 178125984563269)) (node (lf 999920078253867210) (lf 8559928836122088685576) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 1056893) (lf 1071984262045827092) (lf 1056893) (lf 1056893))))) (node (node (node (node (lf 9463472261) (lf 3293449) (lf 7305676355290286866468) (lf 9463472261)) (node (lf 92919941079177) (lf 7822320290746845429784) (lf 92919941079177) (lf 92919941079177)) (node (lf 1468220762757857351) (lf 9371927891819419615318) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 6376087631) (lf 7453223270889304653832) (lf 6376087631) (lf 6376087631))) (node (node (lf 112710479093899) (lf 3547567) (lf 9076707902657212792870) (lf 112710479093899)) (node (lf 131403519221903) (lf 9150404808059149271080) (lf 131403519221903) (lf 131403519221903)) (node (lf 129207314800843) (lf 909815644810723340) (lf 129207314800843) (lf 129207314800843)) (node (lf 66528037642313) (lf 1107962482066096140) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7674638256168252850312) (lf 3441009) (lf 130855037943876) (lf 7674638256168252850312)) (node (lf 12819292327) (lf 9371765740242601426990) (lf 12819292327) (lf 12819292327)) (node (lf 5436448841) (lf 882795697723179044) (lf 5436448841) (lf 5436448841)) (node (lf 1153054011731607728) (lf 90169483231246) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 1564831) (lf 6420169578360718196752) (lf 1564831) (lf 1564831)) (node (lf 4228309023) (lf 8043708259921224646714) (lf 4228309023) (lf 4228309023)) (node (lf 135804250415303) (lf 1157552660871446598) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905641238713) (lf 765703198936973332) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 13356032135) (lf 3522841) (lf 7453376408669798318116) (lf 13356032135)) (node (lf 8560118009301034123400) (lf 9371720694350722990108) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 7896134315035445444742) (lf 93469293944874) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 778333) (lf 7748398197666958622728) (lf 778333) (lf 778333))) (node (node (lf 1171471) (lf 3490121) (lf 9002893906963499352106) (lf 1171471)) (node (lf 8781505959233624260750) (lf 8855355982071061905448) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724082885) (lf 747686058359308302) (lf 114912724082885) (lf 114912724082885)) (node (lf 9150634525732254580904) (lf 9076563773175485513740) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 14429905049) (lf 3449251) (lf 9076743949046417866822) (lf 14429905049)) (node (lf 8120639541) (lf 9371873826633658515502) (lf 8120639541) (lf 8120639541)) (node (lf 1728595) (lf 891803996489564198) (lf 1728595) (lf 1728595)) (node (lf 13724936103172250681396) (lf 8781415869095107444750) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 160531650773029) (lf 6420241635954756255760) (lf 160531650773029) (lf 160531650773029)) (node (lf 516145) (lf 8855365006862502707272) (lf 516145) (lf 516145)) (node (lf 8120901719) (lf 14093918290) (lf 8120901719) (lf 8120901719)) (node (lf 8523571259) (lf 1098971775351734292) (lf 8523571259) (lf 8523571259)))) (node (node (node (lf 110511187370117) (lf 3162407) (lf 9076743930354720194596) (lf 110511187370117)) (node (lf 1053937981860438154) (lf 6715398556030482104350) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 128106595147973) (lf 882794046778015752) (lf 128106595147973) (lf 128106595147973)) (node (lf 1777825) (lf 111059801817096) (lf 1777825) (lf 1777825))) (node (node (lf 113811198697607) (lf 3391829) (lf 115460130095146) (lf 113811198697607)) (node (lf 16174686381) (lf 9372026945722454507560) (lf 16174686381) (lf 16174686381)) (node (lf 43435743043599) (lf 9529729038) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129856929871) (lf 8560235083095773691916) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 12416393353) (lf 954870333587488792) (lf 9076843030437243453514) (lf 12416393353)) (node (lf 4228341803) (lf 8855337974269622157364) (lf 4228341803) (lf 4228341803)) (node (lf 64327135158341) (lf 1157560355305472038) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528440377431) (lf 9076689875064563744782) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 1026919682631049348) (lf 7379508356586416799760) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1450145) (lf 9298276015816687157320) (lf 1450145) (lf 1450145)) (node (lf 16711884953) (lf 6272523563778688778248) (lf 16711884953) (lf 16711884953)) (node (lf 8523800639) (lf 1107994367903711252) (lf 8523800639) (lf 8523800639)))) (node (node (node (lf 1171595) (lf 3375405) (lf 9076563787469136674854) (lf 1171595)) (node (lf 792728653582860428) (lf 9371873817837565493278) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8560262138234951729288) (lf 1157560353292206088) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443547845) (lf 7748272099076415275020) (lf 16443547845) (lf 16443547845))) (node (node (lf 82209907429036952849072140) (lf 3228003) (lf 9002902928456405270596) (lf 82209907429036952849072140)) (node (lf 16443187381) (lf 9371864818334892130348) (lf 16443187381) (lf 16443187381)) (node (lf 122609439694991) (lf 141298653020180) (lf 122609439694991) (lf 122609439694991)) (node (lf 131407143362735) (lf 882783596853755918) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 1286173) (lf 954875284275494988) (lf 9076897078030818508882) (lf 1286173)) (node (lf 8389107741) (lf 9298086854736732602422) (lf 8389107741) (lf 8389107741)) (node (lf 9003002018649834406084) (lf 1157555957527330858) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1144050661371723990) (lf 134149948997646) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 1035927981531660455) (lf 9372026932528314974224) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 125907840344261) (lf 9371927887421373104206) (lf 125907840344261) (lf 125907840344261)) (node (lf 6241820749) (lf 738665108095533064) (lf 6241820749) (lf 6241820749)) (node (lf 2105597) (lf 16375513108) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 13221601413) (lf 3244303) (lf 93469494558756) (lf 13221601413)) (node (lf 101716168335497) (lf 9371864807339775852568) (lf 101716168335497) (lf 101716168335497)) (node (lf 179226167328839) (lf 9298276023513268551766) (lf 179226167328839) (lf 179226167328839)) (node (lf 6375989279) (lf 8781388844198808289288) (lf 6375989279) (lf 6375989279))) (node (node (lf 112709673787525) (lf 3260741) (lf 9002956955159259398182) (lf 112709673787525)) (node (lf 105015105904783) (lf 8855274917277769089064) (lf 105015105904783) (lf 105015105904783)) (node (lf 8043708269824413548682) (lf 1157540562351046668) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1621361844068098120) (lf 90169349013516) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 1946361877) (lf 3539313) (lf 9076870048736472842308) (lf 1946361877)) (node (lf 16577388711) (lf 7600959373956556062766) (lf 16577388711) (lf 16577388711)) (node (lf 5436416017) (lf 1157536165915082788) (lf 5436416017) (lf 5436416017)) (node (lf 7852679251) (lf 7231871352502177021966) (lf 7852679251) (lf 7852679251))) (node (node (lf 270367) (lf 9371648630159615164432) (lf 270367) (lf 270367)) (node (lf 12819325103) (lf 9150548933142830039098) (lf 12819325103) (lf 12819325103)) (node (lf 135804653068499) (lf 1157560357452955718) (lf 135804653068499) (lf 135804653068499)) (node (lf 9445854496202495295672) (lf 1044926379994693652) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 40134926016521) (lf 3473693) (lf 9002902910864219226148) (lf 40134926016521)) (node (lf 58827026571307) (lf 7895990175650529263644) (lf 58827026571307) (lf 58827026571307)) (node (lf 1646665) (lf 1157502079175065608) (lf 1646665) (lf 1646665)) (node (lf 106390194915959185433296928) (lf 9002776794681489833992) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 43433863667727) (lf 3244363) (lf 8560181056392919564330) (lf 43433863667727)) (node (lf 7583703087) (lf 8855364989270316662824) (lf 7583703087) (lf 7583703087)) (node (lf 121509793849485) (lf 882794047180668942) (lf 121509793849485) (lf 121509793849485)) (node (lf 909419) (lf 107761535320076) (lf 909419) (lf 909419))) (node (node (lf 14429905031) (lf 3219847) (lf 130855172161606) (lf 14429905031)) (node (lf 12416639157) (lf 9371909855430677545006) (lf 12416639157) (lf 12416639157)) (node (lf 7718215763) (lf 945847192018108454) (lf 7718215763) (lf 7718215763)) (node (lf 136905641205973) (lf 7748515294555805351950) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 95119098552453) (lf 7895981161854204739600) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564861) (lf 9371900862525073948744) (lf 1564861) (lf 1564861)) (node (lf 5973385241) (lf 17248878696) (lf 5973385241) (lf 5973385241)) (node (lf 13946297028757492023354) (lf 945863679390810132) (lf 13946297028757492023354) (lf 13946297028757492023354)))) (node (node (node (lf 110512261177481) (lf 3309863) (lf 130852890460196) (lf 110512261177481)) (node (lf 26941055131685) (lf 9371729702649489375262) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107668906183) (lf 1157533965012746248) (lf 128107668906183) (lf 128107668906183)) (node (lf 942187) (lf 115457848393736) (lf 942187) (lf 942187))) (node (node (lf 7600842263877932630150) (lf 3424599) (lf 127554758180906) (lf 7600842263877932630150)) (node (lf 12550856885) (lf 7527055302971760164908) (lf 12550856885) (lf 12550856885)) (node (lf 61028197523471) (lf 1071945231530573838) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856700463) (lf 9076743917160580661260) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 12550660253) (lf 954870334661230632) (lf 9003083075740035301450) (lf 12550660253)) (node (lf 12819325099) (lf 9298113875234985246772) (lf 12819325099) (lf 12819325099)) (node (lf 48933972254741) (lf 1157533967294447658) (lf 48933972254741) (lf 48933972254741)) (node (lf 66528440148023) (lf 8781559984283183562766) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1324087980348211239) (lf 7527172381168909221904) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1614019) (lf 9371900864724097204300) (lf 1614019) (lf 1614019)) (node (lf 6376087627) (lf 8559919828922833928200) (lf 6376087627) (lf 6376087627)) (node (lf 140204310388927) (lf 1098989367538040852) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1663115) (lf 3391797) (lf 107763280150566) (lf 1663115)) (node (lf 1433647) (lf 7527046293573482151976) (lf 1433647) (lf 1433647)) (node (lf 50033081294923) (lf 141296639574028) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040927463) (lf 9002650696090946486284) (lf 16040927463) (lf 16040927463))) (node (node (lf 97316511015053) (lf 3178857) (lf 111063828348996) (lf 97316511015053)) (node (lf 134702591025317) (lf 9371900847131911159852) (lf 134702591025317) (lf 134702591025317)) (node (lf 131405532684431) (lf 115459526115348) (lf 131405532684431) (lf 131405532684431)) (node (lf 9372026984762365821102) (lf 1044913185855012878) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10478164998020239958028) (lf 1135039060579942512) (lf 9076870068527682142312) (lf 10478164998020239958028)) (node (lf 16980091067) (lf 9371927874227233570870) (lf 16980091067) (lf 16980091067)) (node (lf 1098999269653364932) (lf 891820489163980868) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1144050110474928310) (lf 9076897040647423164430) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1384489) (lf 7379409281792660979736) (lf 1384489) (lf 1384489)) (node (lf 125907571875973) (lf 9298276019115222040654) (lf 125907571875973) (lf 125907571875973)) (node (lf 6241755165) (lf 891787497707831304) (lf 6241755165) (lf 6241755165)) (node (lf 3219847) (lf 1108019656671526932) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1122439) (lf 3457297) (lf 7305793448880598712356) (lf 1122439)) (node (lf 128104984289445) (lf 6346391615862070296604) (lf 128104984289445) (lf 128104984289445)) (node (lf 127008023060679) (lf 9372026973210245202010) (lf 127008023060679) (lf 127008023060679)) (node (lf 17114587355) (lf 7305658325498614562824) (lf 17114587355) (lf 17114587355))) (node (node (lf 112710479093893) (lf 3211591) (lf 134151559610406) (lf 112710479093893)) (node (lf 131404458746023) (lf 7600959370658021179432) (lf 131404458746023) (lf 131404458746023)) (node (lf 1679437) (lf 1071945231396356108) (lf 1679437) (lf 1679437)) (node (lf 128108608430249) (lf 7748380185467472363532) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 5704687637) (lf 3342709) (lf 111063962566726) (lf 5704687637)) (node (lf 16577454263) (lf 9298077843139431333934) (lf 16577454263) (lf 16577454263)) (node (lf 16174948559) (lf 1157552658589745188) (lf 16174948559) (lf 16174948559)) (node (lf 2007157) (lf 9002758783581515202574) (lf 2007157) (lf 2007157))) (node (node (lf 1319071) (lf 7379409277394614468624) (lf 1319071) (lf 1319071)) (node (lf 12819292319) (lf 9150566947541339553850) (lf 12819292319) (lf 12819292319)) (node (lf 16577650899) (lf 13557309514) (lf 16577650899) (lf 16577650899)) (node (lf 8523849787) (lf 1107976775717404692) (lf 8523849787) (lf 8523849787)))) (node (node (node (lf 1188989886728962057) (lf 3440927) (lf 111061680865316) (lf 1188989886728962057)) (node (lf 1342130966965354539) (lf 7822320292945868685340) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 40136939708425) (lf 88519813005320) (lf 40136939708425) (lf 40136939708425)) (node (lf 2105567) (lf 107761266884616) (lf 2105567) (lf 2105567))) (node (node (lf 96216999387275) (lf 3391821) (lf 9076689890457726533674) (lf 96216999387275)) (node (lf 7583703081) (lf 8855401018067335692328) (lf 7583703081) (lf 7583703081)) (node (lf 8117504253868195217548) (lf 909805195020738574) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 876587) (lf 108861046964236) (lf 876587) (lf 876587))) (node (node (lf 117659959230598) (lf 3342715) (lf 9076897071433748742214) (lf 117659959230598)) (node (lf 12416622761) (lf 9150666020136072118318) (lf 12416622761) (lf 12416622761)) (node (lf 12470512453668972429395) (lf 11141390374) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 134705544077493) (lf 9002893891570336563214) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 125905424130181) (lf 7379481334988652527632) (lf 125905424130181) (lf 125905424130181)) (node (lf 2105535) (lf 9371909869724328706120) (lf 2105535) (lf 2105535)) (node (lf 14564384969) (lf 1157560359734657128) (lf 14564384969) (lf 14564384969)) (node (lf 8389566525) (lf 1098986069003108372) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 7379454313395251101828) (lf 3457321) (lf 9076870031144286797860) (lf 7379454313395251101828)) (node (lf 11068316686594672459788) (lf 7600959365160463040542) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 128107668906181) (lf 1044923633363648520) (lf 128107668906181) (lf 128107668906181)) (node (lf 1876163) (lf 127552476479496) (lf 1876163) (lf 1876163))) (node (node (lf 1187857) (lf 3408225) (lf 130853293113386) (lf 1187857)) (node (lf 1523894) (lf 8855220876281263800364) (lf 1523894) (lf 1523894)) (node (lf 114912858300559) (lf 1107974028549603342) (lf 114912858300559) (lf 114912858300559)) (node (lf 13503521126143666798638) (lf 134149814779916) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 14698143883) (lf 954870335063883822) (lf 8781695129655400267858) (lf 14698143883)) (node (lf 4094124085) (lf 9372080995515052818484) (lf 4094124085) (lf 4094124085)) (node (lf 102762974726248130400518164) (lf 945849388893880362) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13798732086666477846614) (lf 115458251046926) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 100617059377319) (lf 9371846788543219826704) (lf 100617059377319) (lf 100617059377319)) (node (lf 1613893) (lf 9372026965513663807564) (lf 1613893) (lf 1613893)) (node (lf 122610245066955) (lf 7231763262812585050120) (lf 122610245066955) (lf 122610245066955)) (node (lf 1153061708313116862) (lf 1071972167417741332) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 42333143965709) (lf 3506487) (lf 7453376409769309945894) (lf 42333143965709)) (node (lf 61026049810447) (lf 7822203205952626606120) (lf 61026049810447) (lf 61026049810447)) (node (lf 1486246156383649867) (lf 1157516373094875148) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 16577847527) (lf 882782497342128140) (lf 16577847527) (lf 16577847527))) (node (node (lf 114910844559503) (lf 3211631) (lf 8560235113882099269700) (lf 114910844559503)) (node (lf 65424767508519) (lf 9372062976718496792620) (lf 65424767508519) (lf 65424767508519)) (node (lf 8781587041621250719886) (lf 1318932) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 13577380161132323209264) (lf 1107963581577723918) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 14832607389) (lf 6198790635077291409424) (lf 9076897093423981297774) (lf 14832607389)) (node (lf 12684992669) (lf 9372062982216054931510) (lf 12684992669) (lf 12684992669)) (node (lf 52232641470535) (lf 1157552660737228868) (lf 52232641470535) (lf 52232641470535)) (node (lf 113643749955258445950943288) (lf 891802890870751252) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 57727112241189) (lf 7379454317788934766616) (lf 57727112241189) (lf 57727112241189)) (node (lf 125908377182341) (lf 9298140914424935563348) (lf 125908377182341) (lf 125908377182341)) (node (lf 16980353243) (lf 9126969352) (lf 16980353243) (lf 16980353243)) (node (lf 3416479) (lf 7453232293481722200100) (lf 3416479) (lf 3416479)))))))
set_option maxRecDepth 524288 in
private def p40896 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c3e414814aa61b023c006530b81220032980c6690e811bfe3f687f116fe1fcc5be87ef17021f8c6338db708b2118c97f86ff121e2004496930326022dcc39285b50f094c063f687f116fe319c9818db708b2118c6c18d91086e152c98085af26131054983c3e9260b473444e530386660cd4548805914154c066338db708b2118c3f687f316fa4bfc37f890f100224b43f88b7f0fc6193432387850e3e15e237fc7ed0fe62df43f186510c8e18fc38286ff0a22142c28c86cb16d22dc44e984c701ea140a97fc2bf05822a4402b89d2a5fb0b0428c8704a5f70dbc2fc87850f8224ac97cc94312814a1e8ce823e8be31c942da85f10f0a1574943892aa5ef0fac44d884d03654bd692681daa5e7212c978c8dd11314bbe38080af0d960aaa976c807105d4bae0c08a3aa5d30fb43a052e7808a014400652e580de4702684cd090ef633ea52ecb710c2e2972971c65911224b8649a88ea8df335ac64e825b1a411bde37c86610ded4b7e1ad82dea5bb19341e983cd003e055296dc35b05b14b6603a800ca5af1c6432c52d59ad6370413e8d40a5a719c48f852d180de05b2966d2cd1b614b3e3408434a59b044c68052cb831a059a964c069001947ae25291eaa58f19443268017001e11ca962c84f101724d440552c38006191c1e983c702ce4b060498180a47b216491e8414a57f0f441df802f00520a9295ec3d1077e00ac01282a4a577167421a52b9805a10d295bc06f00194ad617281b29a07340c0898db2a5670b2c0da929aa5630b2c0da822aa55f1fa42d7860d0c6d10d61ec8434a54f148c953528f8c7e1fb494752ad80d2029a952c1a10c024a92955c1a106ea0e541ea52a9858609c2953c3ed08d54a9630e8654a54717142b952a187ae147430e8ce514be195424285c508114a7e0f0822a9913321464483d4a53b0fb430184be8e231fcc3884ce58bf617f42044ce399ca338c1ea5293910a0ed28cdc659233608f252fc51d25261952528ca5f016a02cc5284a5f94be02c458b529b845608c494cc67d03e94a5e1eb8406a52b06d41185293889a13f2948c3d9083a0032947c4fd0a061b0c379528d80d2028a945c80711d149de93b8170a513250c43852879286233a472c80511ca18da942c63b09f921d62fa825f095a21d4461c8e711854a0e4a18876a50308bc0178470a4ff19ac2034c7b861e0b7a63ccc7b18f20f5293ec2cb06f206d4135487982f20bac41a892f10f149ee33e8666a4f319cc25e527790720ed4402888aa4eb339c67483d49a5334a469583d4a4e733b467783d4a4e311fc8f4d1e9047d205640a8937116924f646e893ca427196490981d8a4df02f440b88a0a4db19fc333526b817a214c40bc923102d49a61ed86c7093910b61ec842ca4cf250c41952658fd61c0c444c3b51222244c444526392862432930c9231271497e1eb844f08594976338866697e71fcc3f787ed17f61b545f9525b84fa0a0c65a525987a20efc36186c7054d495e3288647003e0034009800f098d2a661e883c70032005c13a4a978ca20f4c1e8809b02192a4e3f987f115322a4c3478a96a46748cc20951ad91ba22923fcc7f92359495613b8240a4a709ec120522da45a104a928c1d9249f06c4926d201109d492e033920a98231fcc3f88c108ffb1ff443652498d82491e24191e9048149168e98412a4870774920c7fd10b148fe42c8417247b1ff4453523b926e205291cc59d005a050291bc011039548d63f987f10d521aac21b81f708260764919c8a511ba215a918c6770d5148be009800ca45b0f7421e84411b0e48ac6374b798fe61fc4349869516f12326464841698231a4c34a8c10a457004c8dd48c9913e24dc46451efa3de1962914c923116d21363fe884ca44f0f6c00b84b5081148960d99223a40221928c5c6bb2315488600f800ca43f2374466521d8cb223c4465c9051195486e22786a8a43309f411e521783ae485632c921390a224dc476521183fe06c2907c28303b9483621e8412a417005c0065209824a3412903c65b0fe61fc4328864d0cf611ac35952058c9a191c00c8578a40715a43a05201926a21128ffd1e5090147f68cc88b6a3f7010c08751f981ea007403380d6a3ef1d745a351f586321dca8f9c75d0eae2fe28f8c7f10fde0bd43a151ef91e647b68f38482a3d712048e783e6a3d321ac8f3c8dd1175345e68b81ff1b39479645d86590ff623ca8c6c27d238a46328f1d195231947863fa889107d1477e3fb885103ad2b2e3f987f10fda2b4c56586d5150947768e382dea3b7019c014800ca3b313348ebc48323ab105c8e9d1af1169474624083eb239f22cc8e6c9351121472e3f887ed0b361dba8e4c1f703b1471e17e81dca38b219c3fb885103b12ce63f987ed16722cf43698482a387019c8e0c025001946fe0078665237b019c8ddc01d001946e6033800ca36f1c4c32c51b5a32609028d9c659082e46c647691af926e227a8d6c869047d46ae32c919b048146a64918868a34f1fe48d2c8ef0cb1468e3f887ef160a2cac3938b2ca3431fdc42881dca33f16742a4518ba316467632c919b90d2466649188eea32f09f48c5919583ba464e4339191926e21428c7c7f30fda0a54379518d84fa1aec120518b84fa09028c4c27d03b9461e3438770a30b145415f86930e05460e1e883cd03be08b28c0c41908d1) (ReplayFast.packedGroup 6 0x463e362918ea503194432683d1079a011494052eb805e08ba5bec7ed0fe22f8c3f98bdf10b61a3c5d5869115662f5c4f2864707a60f1c5778c9d00fa2df20b7c7ed0fe22f8c3f98bdf10b61a3c5d5869115662f5c4f287ef17ca191c1e983c70e4e2d4c0da81bb15de05bc5be4bd78ca20f4c1e880570221216e3f6864707a60f1c42d92eb16fb0604520485b96fa36dc3f687f117c61fbc5f287f30ca2193432383d307a20f3455986b110b61c945eb857908c604440aa89e5142e00cc633485b9b6e1fcc3f887ed17c62acc19986b1034e216a5becdb70fda069c3f88be30fe6191c1e983c70e3e060452092eb15661ac4199885b8fda1fbc5f283c70c8e0f4c0c08a4106de17e432683cd2602279442d803116f9216e3f987ed17be0afc3f78be50fc6082442d87ff12821f02980c7f30fda2f7c15f87f117c61f8c32883d307a2044401880550412285c42f85bb100624c64988784a5d71fb49758b531b6e19441e983d1036a06ec1128aef022205bc4f252ef8cda1fcc3f8867d04221aaa975cdb70cda1fc43f68be30fde2f94170872723fb1d0c6e14d258b5e1e12629c65923fa11fa5bfc9e516fb00cc5734b7780de2dd6013800c96e70f9c5b8d2f3035d2da617d8b5296cb20cc4a188269697200c4884ae782aa285a51dc3cd078e0bea505c3d1078e282c0e0800f04e9282e32883d307a20f1c00689d3036a017c045810d00e209c24e9c3d1078e09d4035826c82df05bc12a807d015a3272359c7f30fe236f469282250d631acc32d86b092c3315c629843d18c122b63c284491262244c456490d803222ae00982308feb0f441e6822d045e092600891ba818f1fcc3f887ed0fc619343238b7d16fe031c5b285150b721a3c3fa8a3b12c22b9c15d8705121e2004455824916d21122124c90d00f61fb41248a0b018e2d9432883d307a200c401a811113a524363f687f316fa031c5b285150fe22dfc34787ef1702258457387e305761c1448687ff10e228ec6e1872716960db41e683c704be069c17d49618fda28ec3f98b7d0fe22dfc0638b650d1e1fbc5c083cd078e25843938b4b1b6e0bec3f987f1038606d43594b6987be15e24b0ca3b1b85092651d8dc316d228ec3fa80c70fda1fc45bf87ef17022584326864707a20f341e38727169615e417d8a990ce62c3c16f8405012209241384b6994761fd43f687f316fa1fc45bf80c716ca1a3c3f78b810c9a191c1e983cd078e36dc6e18727169615e417d81550cd6004c548c225039528ee3f687f316fa1fc45bf80c716ca1a3c2dc85150fde2e044b087e30c9a0f4c1e6871f15222b9c15d836d0e0a243448787ff1002250449687c10f0a17e42f585f5066a28ec5bb8b69141605540ac925695232a4433487f10fde1fcc06386a90e8619f4359871f0fda25841e883cd078e4ac40da803104da09d4035800f16e22c3c5054b7180f61fb43f98b7d0fe22dfc0638b650d1e16e428a87e3066a1e14496880116e2066c40e8a3b0132274c16080f296e31fb43f98b7d0fe22dfc0638b650d1e16e43f78b810fc64bea587d2dd00191fd63f787ed17021fc45bf8b730e4a1fd4548c7ed0fe62df40638b650fe22dfc37fc68f1b6d031e3f687f116fe1fbc5c086510c9a1bfc01880c716e61c946e183e5260211ca1f2c7f10fde19bc3a040c78fda1fcc5be83e516d214443f78b810bea1bfc01887e30ca2193432383d3078e4c0c1ef80c708e21a345488b0f13a60b04382890d0ffe22fc256807b00fe4baa587c7ed0fe62df437f80310ca20f4c1e8810f018603145878b710dee1b5c6e04a918ca21bfc018864d018e11c4346930307ea0f7c3f687f316fa0f945b485110fde2e042fa89610fc60f4c1e8930d00f612b445f87ff121a1c1416089d314bb492c08740c7a6060fd41ef87ed0fe62df43f78b8107ca2da461985110bea1bfc01887f116fe1f8c1e883cd077e113c0168db70d222a44118822f0d1207d4986807b00d212b45ba88bf0ffe206c46f890d0c6e031c4e980a7058203bc13292ee818f1fb432883d307a2043c06580c714b94c363f683e516d21bfc018865107a60f44088931913a54c0e37f80310c9a1944235802d0c8e0f4c1e6815525ff15c43fbc59d027d0f9637f80310fe61fc4328864d0c8e0f943fb83ed08e6481c35586690af11fde3f787ed17021fc45bf8b730e4a1fcc5be83e515221a446db87f59b8619a43fa43e58dfe00c43f689610ca2193432383d307a20f341e383e50d1a11cc238822f07da0fc40178b731a020554505812314764c340c043e5a5fe370c6db86a507ca1fd63f887ef0e810f966db86a50d3e07dc24f86ff006210dc3f689610ca21934323854b07da4a9c6c184bd07ca224444987f50fee213c40693030ae2199c24392baa6071bfc21b87ed005200bc20e803d19aa35045b880b503a94bfe3f687f116fe1fbc5c0864d0c8e1c7c3928b7307da15e25bac7ed0fe22dfc4b085af16ea108400646ff98ce1fb43f98b7d0fe22dfc37f869115224bfc9818059008a015c0288a0b13a6066c2dd8519262a2da498993198fda25841e883c7193a020457392d904e14c563f687f316fa1fc45bf86ff0d222a4402b89d300b2282c028804526064bfc4b086510c8e4c54261931780ee003298ac7ed0fe62df428c87f116fe16ec0cd931380f64c46079881d1002)) (q (ReplayFast.packedGroup 6 0x1bdc05a82b519b232f407784d3099a207c6628803096a238c0b785f50c6d4a463f987ed07a20efc0f082a5055a234e36286f081d71fb43f989ef000e00044408a1b033601ec5678033057a007c59088d31002207407980eb0a1a02bc5fa92912661234e01987ed0fe21fcc61383350b76066c9874805900a234a999c66d0d514cc63f687f30ca20f441e9810f13de193431f850d0a2e144c5fa8bcd02de13f425a846a91034b749984807900e2202998d32d0fe61fb44bc92c8a65f09fc6a2532d8c9a0f4c1e6800f02a94cae328864700ee12fa994c93311ce20b2993c43d1b0e160c6bd53259a62355c13e8d94a64701cc5ba4bab8d262eaa8ddc3210ee135e61b7817896a70cbc3c2496196a625846bc84411afd2f7e3f987ed17be1a3c8dd4bdf8fe61fb45ef8bcca6430f441e6929495cf1a44573531f8c6e03bc471931d9006207a485c90b2637252441d53198b3a151298ac14d16ca05e2989c93712414c361078be2a6031fc43f69300a607140421a53018b4e1dba045c08b00192d4e4b0844516a54bee6c88db10b063712941c07904e1498e036800ca413274c00651bb8d2a2b3a5f1c67103992bbe56a868f15dd2f7e3488aac975700dc6304b8d8fde1fb43f88c2b0fe630a4328864d08e62f4c347803518c12dfe5a486d717f52df63f787ed0ca20f4c1e883c7022209d44f98b0116d3020464e4b53887e363a590c7f30fe21ac43f68c2714362b3c5e6869515df00e46304ab38fe61fc4328864d07a20f34115846b0cfa1aa2534c2ad04a529063939208942f00ac006474f8e9e19624f2c7fb07cd25c6231840491330fac3fdd2f30361091e3f987f10cfa086c355416f82de0db412387ed12e24b220b7c01f0056319c0b78d210fda0f441e687fa86db091c0b787ed12e20f441e3827515de1be403a800d003e091c0b787ed078e0f4413a8aef0df20db44f2807512e2003464e8d21079a319c0708cd5004e1fee1158d4103fa2aca1b6c16f0fda0f1c1e8827515de1be412389710ca20f4c088810d05d701c48dd424785d605bc3f687f30fe2191c1e983d1078e091c1b6827515de32746338181148201f44f2804900961ac21b6c247001e319a123c2eb0d1a05bc3f887ed17c61fbc5f287e30c9a0f4c1e683c700622df40aa8a170b760cd412389e50126290468092fb02421c7c5b442478fe21fb45f183d3079a00c43268b7d02aa285c19a85bb0336005c03d82eb07a205bc5348ab3045619f434687ef17ca1fcc5ef82c10a3200d45d586a506da2bbc04e8a4106de091c5a9862f0e4e04846824247878e0f440b7826d05d61a343f689710fe22f8c3f183cd05f61c7c3c28667125a091c125880116422e34443838707690db63f1836d0e0a360c48783e71002226449687fb0f0a212c39381b096fb00c41e683d102de1fb45348ab30456000c000865107a60f1c13a811115de279437c8c9d00fa03845208cd5052609340ab80d294d300c43f686510c9a0f4c1e883cd14d204445bf4a698fe21fb45f1833303ee00c4175868d02de1fbc5f287f30fc619341e983cd078e005c0aa9207142e1aac2dd80330cd2279417d809316a6290439392fa85d705bc3f887ed17c61fcc5ef83d1078e0bac13a8a6915661a445be92c7001e02545d58c61006e27925bec7f10fda2f8c3f98bdf14d22acc348816f1a3e0bac4e98971001a00ac69e81fd003e3182573c03318c129a60b782eb13a60f1c1e882750fda25c44a2c3cd046208b40108369801e0032175c16f0fda25c43f88be30fe62f7c1e883cd15de36dc347869117562acc940823100ae014495692d90df105be3f687f117c61fcc5ef816f002a0bac559869106d2072c43cc66d1b6d21ce8d8865886d31fc43f68be30fe62f7c1758ab30d220da46db485b804e07c21b4c7ed0fe20da40e1816f04ca1fcc17583d1077e4bbc3558677054e4b5459043698fe21fb45f187f317be0bac559869102de00543f78be516a6073439386710cda36f2175c16f00f6069c3f687f117c61fbc5f287f317be1f8c1758bab0b721454347836d15de06d45a9872706d20cbc3c2885b125518be3f887ef0e850db615d836d04be1c14931887085d705bc03d81a70fda1fbc5f287f317be18bc018805713ca0674160851901e6206c3ff887105d62d4c0da8aef06da097a175c7ed0c5e016450b87f117c61fbc5f2872705d518be0b780150fda25c43f88be30fde2f9432883d307a218bc3938b53036a01a4053800d10df009408748098ca20f4c1e880ad0156019c087462f82de005403d81a70fe21fb45f187ef17ca194432683d307a20f345be89e5021e019c3178a41015617e41b781b516a60cbc404812115cd20260cc88788c5f19441e883d3021e02bc0b7807b034e1fb43f78be50fe62f7c3f1809915de0aec1b68c3304be21bc4398809100620ec4a287c10c5e061c0c68a6896fb05bc00a80df16fa06d49564b7d8fda19341e983cd16a62b9c175c7f10fda2f8c19787ef17ca0da40b78015034e16ec03482eb10b71ffc43b82e685d71fc43f68be3065e25c43f1892b0f0a1a34940800c82df069c3f887ed17c61fbc5f287f317be193432383d3079a0f1c42d868f0d222eac5598bd713ca05bc0ce8b7d036a2d4c1b4818114820bac0aa8a1702423402175c32f0062016450b85bb024205341759283104d) (q (ReplayFast.packedGroup 6 0x1fcc614836f0bf21f8c0de81b5041e089457d812d02561c7c3e0412b8fe61fb44bc864d0c8e15e4202812b0fe904b63f787ed0fe630a41b780eb0ca20f4c1e8810d13de01f415c8c7f04ba31cc1198802825703ac328864700e6130a076c0730019039607187ff0fda1fcc0af871f025604b43f687f301c61ffc07680e5180d04ae3f987ed01da301c32883d107a603ac08889ef117e1fbc61485f90c9a191c095857907be0fb40b7807f0a2612b20afc7f30fda038c3ff89410fde30a41b785f90fc61f02095c7ed0fe60f4c1e6864d02aa286c0908b5d0ca20f44075811113de2f34590812b036a01f457d412d979a1fb43f9865107a20f4c075811113de19341e68155188200d450d40ed8fda1fcc32883d107a603ac08889ef119e20cc3f78c290bf206643f88c270c8e1c942da80ed1af2157c03f83df098e0db2076c7f30fda19341e983cd024603b2095c7ed0fe619441e883d301d604444f7864d079a30dc01a80ed82aa286a072c7ed0fe619441e883d301d604444f780e30ffe20cc3f78c2906de17e40cc80e507da05bc03f817681cb193432392d30af1038e3f787ed0fe630a41b7819901d61fc461387e30ca2193432383d307a2209c49580e316ba039450d85bb066a052c0a480310246044460389ef006600d45678bcd0256069c0da8afb00fa04b423980ed0af104b615c83df07da05bc289887482571f8c1e883cd078e0bec11880ed8e3e1a343c240e5925603ac3f687f10fe6309c3f1865107a60f440768c150b5e04ac4f78111261e014c02a8acf0d620ccc64c80e50f0504ae3f687f10fe6309c0768c1502560ccc0968ace82571fb43f980e316ba03b460a888503321fbc3f687f318520dbc3f1892b0fe2309c2d7812b076a237c32683d3079a0f1c0aa812d02be004494f82fb0e3e1e120afd2dd07a60f34326815501be1fb43f9897900be00343f687f10fe6309c2d787ef185217e40cc80eb0fc6194431f815f14e218541c886371686144c286836d17ea4cac066848908a213f20afc7f30fda04a4063838502ba2e92096c3d3079a19340aa92dd0fda1fc43f98c270b5e237c3f78c290bf206644bc87e300b201345e685170c6e4abc30a8c1f14e2057c006412b81d61fcc3f689790c9a0f4c1e682bd05720ad45678afb168649f41228155009a2c3a076c7ed0fe622143f78c2906de06643f88c270fc604ac097812d14e2031c194838f076a1fb43f980e316ba20f40cc80eb0ca219341e983d1079a055407689ef021a02bc0c240ed81d61fcc3f68979057a0ae415a8acf15f62d0c026927d048a0032071c885107a209c3f787ed0fe630a41b7819901d61fc461387e30ca20f4c1e8832f2406286c07686310b5e3054095812f14e2031c1c783b5031602bc08689ef030e1fcc3f683af01c6062c0958a70830f1fb43f987f1184e03b42dc8bcd0b5e305431888272406286c1978885107a1fbc614836f033203ac3f1812b025e29c4063838f076a062c15e80e7159e016461b40ed8fda1fcc3f88c27104e480c50d832f0fde30a439382e11256206c0cc80eb12f21f8c32683d3079a1e14680812702aa4b746038031253e00340c3930f13de4c3465280ed01e54c3607587f30fda144c28b836d179a0fb499540ed806203ac3f987ed07a20f1c1df82bd05720ad45678afb168601641228bcd04d6145c98680ed015e0a92987c05300aa2f7a0c3c3d30fda1fcc3f88c27104e480c50d832f0fde30a439387e312561e04442883d06de0664075865107a2039460a812b025e29c4063838f030a0ed405780e3261d039646f883d0fde1fb43f98c290bf2066407587f1184e1f8c32883d307a21d5c063812914e2185431b8187015e0394987c10d13dd4a7e027804d17bd480e19781990b7604840a44d099a12341242fc7f10fda1a1c8dd4205840a20ac489885e9483066c98a48818fe21fbc9014829876a052c4438801925e20a23fbc65107a60f44065810e81d701a407587ed0fe625e40068017002a220450d87ef18521fc4613864d0c8e0f341e38a41261e4b4c38f80eb0fda1fc43f98c271102286c19a85bb0fde1f8c326864707a20f340078017266208c434686690f0a1d04559892d0ae2200444387f7253e1fb43f887f3184e220450d833503361fbc61487e305ae077c5d28b4306c60e1c1da82b5056227bc04a8afaa663005c00788810fe61fc4328864d16424b1c235867b0cd21aaa987d2d300d203ac44087f30fda25e43f887ef07a20f343a18669001a003c963823116414a7e07587f30fda25e496487ed0fe6220450d87ef18521fc461386510c9a191c1e883cd078e0054007801704562c84963846b0cf61aac3348a418af20bec6038a4116b9207e33586a890071fcc3f683d1077e02bc13d82a5168503ae07580250ca20f4c1e8801f021d03ae00f80ea89a71fcc3f68651251e1bda075c0eb0fda1fcc4f78881143619441e883cd005a200c5e680350a2e009440f8cc5045e25840f081e9251e134a662c7f30fe21fb41e883cd0cee1aa432e866d253e1bca40fcc3b18ae1fcc3f686510c7e140c63584d717e9200e01287f301d600b4326865108d64a0434f8007000218fc1e883cd077e4cc426984fd251e12d40f082a5014e099411544d381d61fb43f989ef0fe2309c4408a1b0b76066c03d87ef18521f8c5fa92911686) (ReplayFast.packedGroup 6 0x1fb44be83688dff007c3f687ef25ba28743f88c2b01c60f4c328864d07a21c145e9928108e22b540148ae7021e27ca2c0c7ef0fda1fc461580e307a619441e8858125ba28743be87050dfe2f4c088928113e62b9c56a477d803e160237fc7ed0fde160496e8a1d0002001c1e986510c9a0f4437f870517a611c43c08029021e0292382c7ed0fde4b7450e86ff07be1fc461583350e3e038c3f183d30ca20f44401803510de27ca37fc7ef0fda0f4c328864d07a211cc5c68bd313e62584014810e8b031fb43f786ff16be1fc4615897d01c60f4c328864d07a20f342c0870502aa11cc50e8bd3171a1a3c4b089f318c203ac087803900ce2b5411881bb00191c162c087ed0fde291c0cc87f11856038c328864d00621c1419a85bb0efa1a3c3488bd315aa11a402b80eb13e601ec160851926211df63f787ed0fe230ac38285bb066a00c44428a468e0b00c42c087ef0fda291c0cc871f0fe230ac07187e30ca2193450e870508d2015402c80eb13e62b5403d82c10a321a4419980f30efa20842ce88e7183624cc69247058fda1fbc37f8a470e3e1fc461580e30fc62f4c28a868f0b721dfc56a82bf06661e14496892f121e1c123bfc7ed0fde28745af897d009a014c00689f30fde1fb40348075193249f403e8b008efb1fbc3f6864d0c8e15c44388c0a8b031fb43f78a4703321c7c3f88c2b01c61f8c1ef86150efe2f4c28a868f0b7236a44048031100611241d68329066a22a44578b81143a2524473883b126604bc094877d183629cc2c081889013038c3f787ed0fe230ac347897d07a6194432683d1079a05546308a1d006a27cc52e81108eff1fb43f786ff16be291c3f88c2b12fa038c1e986510c9a0f343bf815508e2287407580170f0220249908ad515ce022c4f9478189121fc43f792e88eff1fbc3f687f118561dfc199833515aa016450e477f88a200c430a871f0fde1fb43f88c2b01c61f8c3bf8a1d0b7622243488ad500ae27cc1608519115a1e044678be507da302c0918cf910ea33d2467c19900fe4c42456c0e30a320b043f787ed0fe230ac2dd8199125a24cc49788e7103a20b4079814d00fe048c5f283ed181522263f787ed0fe230ac3bf8a1d0b7600c4442c1990e3e22063f188778f0a24cc473882d02951dfe22880310c2a0664244871f0fde1fb43f88c2b01c61f8c02a805913e62b5416085190d2236a46c788750efe24b43a0892f07da20745f2807f01e521d63f787ed0c9a18fc3a585830b52306a401c5150d1e16e445646ff89121fc43f782e10e8512263f787ed12fa19bc3388669091221d437f873f16be21dc58089d31006291c90487ef0fda1fc461580e30ca2193496e8a1d024233ec347869117a62b540228472900721d43f787ed12fa026440189f290ef1fb43f786ff0e7e2d7c3388669091221d433787f1185625f4328864d07a20f344408069001a008c0108469045a21da440c7ef0fda1fc461586510c9a0f441e6823108e621de56a8bdf0352347a244c66f0fde1fb41e98647078e12243ff818116022f9464e8083148d21d63f787ed0fe230ac07183d1079a4b1c996800f17a628741188aee8dff1fbc3f886690cde1fb461580e30ca2193443a84690dfe2f4a43ac8750fde1fb44be931890eb19a433787ef0fda1fc461580e30ca219343238571181621c4347869117a62b542348473008a01443f787ed12fa4b24075487199f635fc2a88da8907319a4413c6790ccd200e006802d003e0af607187ef0fda194432683d1079a08c42388ad5030f2eac5e940eb857a03ac1ec87ed0ca2191c1e983d1078e0604413816f193a061c0868111031a00343f681870026011c40188338b3a04ea413c7ff0a1b19bc3f887ef0a1a1d0240dc3d90026114420248039b6234043f6864d0c8e15c46c185511486020c57b47ff8ca2191c26346158cde22022fcc54b0e8116be0cd83350b76052499487848abf239c41c45178fe61fc42af42bd891203ac1ec82bd0a2e00322afc67b0d55145e0e0862e8a270634156450d87f60032244c3d1078e19c413a43fd8ca2191c26383fd1101101e1ec919e870b1a44199836f91121c121b6c0e30fe21fb45d4869115390b9e3378666857b0f441e3827481d7194432383d307a20f1c0378075021a06040758245848a05ba12ec1d31a7909163f683d1078e32741388187830e265c04189b8830f01fc0408a2e81d7191c03b86510985038e3f987ed0c8e0f4c1e380eb01c60604522417780220032095c89107d503962a0857081c71fb43f980eb078e0f44071827515f6191c32880e5098625e41e98c9d0df201f403c89ef24ae0442072c0e301d61fcc3f683d1078e05bc13a8afb01063272071c12b01ca004407187ff119e1fbc3f687f3185217e407589790fe2309c328864707a20f1c0bb84c709860f7c1f68673180e1c942da855f0246286c02c92572506072a0bbc0e5025605bc00880eb193a03ac3f987ed12f219441e983d1078e01fc04189ef15f60434021827102bf01c4006412b81c61ffc4a087ef0fda1fcc614836f0bf21fc461387e30256301c39287c0825b19cc203412b834e038c3ff88770fde1fb43f98c2906de1fc4613812d02562d74393832f05cd04b6072801101d61fcc3f689790ca20f4c1e8801f00be4adc086412b81ca00440d380e30ffe250443887ef0fda)))) (q (q (ReplayFast.packedGroup 6 0x1fb415f82c115aa015c4f9432f8062010c3f787ed0fe230ac07187e317a614542dc841d143a0cbc6de8ccd1b1e33ec0f08449115e239c48a85590e0646141608ad500a627ca2acc7ef0fda194431f86cb09ae140c5fd41e180861fbc3f6864d0c8e0f7c2ad81e0865f1fb43f7841d143a1fc46158bd30b72038c28a80430fe61f8c1e683c70d62086c112805305f627cc5af82c1065e030c36586770e061aa4488866b1226135449840c38ca218fc1e883bf018510763f787ed0fe230ac5e985b901c6145401887f30fc6066c19a814b105a20bc473888f126622c43c2844907be1074358822509ab010c3f787ed0fe230ac3268647079a0f1c17d857916be1ca4605441d8fde1fb43f88c2b0fc60cd45e985b90062066c0a5882d11ce24cc3c1874b01c61454417888f1162111c474897d0ca2193431f8ccd083a18dc26a858517f6306c27e85030b5201dc2f286c324ae126a20ec0e30fde1fb45e9851500621fc461585b903360cd40a5882f111e22c422483df0fc620b447389330f0a010c32686470ab2078215ecdc31a420b94680408f803e023a0f0c5791815030e28182ad0839023e01680e30fde1fb43f88c2b011e2f4c34786510c7e030c6668d8f057a367427e84cf17f5030e3f687ef0ca20f441e9810f13e6023c3f987f10c7e0efc35880c30a0610740f082ac883b1fbc3f68bfb01c62d2436b8580857b1fb43f7865107a20f4c08789f301c61fc4615808f17a61a3c000897d199a318415e896101c219cc20284b51931030e3f987f1198a1ac2047c7f30fde1fb4328864d0c7e030c4f9808f0992107427e877f003e11c433b928f04ee030c3f987f10ca219341e883cd077e11c4235866b0d56078411582a50d3e1c143c092351892038463f478198ae038464647058002001c13284b5014d1a7e65e92351961023e3f687ef018627cc3f986510c9a0f441df8bfb011e007c016802b08e2160415692bd0cee234a2c0c7ef0fda2fec3f98b490dee02d466c4489922a239c41040c387a619441e891fa811f1fbc3f680e307a20efc36586d7169200ac15640438fde1fb43f88c2b01c61f8c38f85810d1a023c96e8a1d03360cd42dd8785125a24bc40e890f091201ec061804313e60b0428c870301e61b2c01a803317a62b5434f877f17f64a44382477f8ca218fc20e850280871fcc3f883d30ca20f44087804300821ac2061c48900f61fbc3f687f118561c7c04792dd143a0cd42c0868d0fc616ec3c2892d125e243c40e819b01c602bc37f89f3018603145a48bfb056e142c36b87028dff0b0428c80ee89131fbc3f687f118561c7c04792dd143a0cd42c0868d0fc616ec3c2892d125e20740cd80e307a6193432383cd078e0604523848913e60b0428c86ff0efe02bc014802701de03c403e807f006a00cc5808be517a62b5495892a70e891dfe07187ed0fde023c24489f305821f8c3f88c2b0e3e4b7450e83350b021a342dd8785125a24bc48785190e061b2c328863f07a20efc016802b0a060ab45bf47058dae2d2237fc01f011d12261e9865107a2044400e810c811f1604346871f0fde1fb43f88c2b0fc60f4c32383c7011e00c43bf8181148e06642448a1d066a16ec43b44898fde1fb41e3864707a61dfc0c08a47011e1c1437f84890fe225f432883d100aa27cc3a0800d193a01f403f8b0117ca4a7403c91f104d51dfe2c0808f0e0a1bfc244824700621a343f787ed0fe230ac4be80e30fc60f441df807b0efe287402a805913e62b540ce82c10a320ccc0798821001a239c035806710c2245415282070e06496c5a4477f8fde1fb43f88c2b0b760cd4047803103361c7c2c0868d11011c1637f84890b02023c123868d0e3e1fbc3f687f11856038c3f987e30ca218fc1e883bf17a61aa428a85b90cf619dc382877f143a017419a80f50f0a140c156892d17f62d2449786d7056e243c381477f8fde1fb44be8069161d1c161e38581011e1fcc3f886b109121fbc3a187ed12fa0f4c3238181148e1c1450e805313e6282c3f787ed160201f464e47058b02023c3f987f10d62089424487ef0e861fb437f897d07a619441e8814300ba0434006807124fa1be458046ff811e00c42c0868d09121c7c3f787ed0fe230ac4be80e30fe61f8c1e98647078e003c3178181148e066437f8bd30d6214542dc804d009228744f9833505821e14496892f103a03cc03e8a0b16011bfe3f787ed078e191c1e9800f0302291c0cc801100621604346871f0fe230ac07187e307a2013c0258a1d13e60cd42dd82c10a321e14496892f103a03cc03e82751601023e2c084890fde1fc41e986510c9a191c1e883cd02aa1bfc047846b01d6145c286801504560c5497f8740811f1fbc3f683d30dfe194432383d1078e1c1404783ed17ca14340c08111148e27cc3bec07f193914363f787ed12fa4b22047c7ef0fda25f437f87050fc61c7c2c0868d07a60f343268155143a1fc461585af0912191c1e38c0b0812048c5238181011e1432382c3f507c91bfe3f883cd0b0212243f983d10d621aa433e91f104550236046800c8b031fbc3f687f1185625f407183d30c9a191c1e683c70b02060403486ff0e0a055450e877d17a61a3c630803513e6024c006477d8fde1fb41e986ff078e191c2c0818100d225f4963800c8e0b1bfc1e3864707a616040c080690fde) (q (ReplayFast.packedGroup 6 0x19dc323863f0ba6179c24188b5116e24dc491889f11de36dc96b8159245a365a458c015039522be32c87a38f561e8c02148ad910a2fbc3cf8bec91531f2c6e2486390c63702447c00f24412226331865b002e1012442c7ef0fda2e3c5c9879d172121de3f7816f17161e745c4486f8d8249c20acc15900ee368241dc7ed00862cf43d38b1489ab2b7c3698ad882b321bc05780751ad61fbc3f683d1077e11d443b8821055605644428dc104fe08d65978b2d0f3a2c9a0acc86f015e0f441e9865100d204341df807508ea208415588771ad61fbc0ac81631076135444288891b8208d413f8b10846b08d43cf8b2c91131fcc5788ad90daa3702442c47510de02bc03a882109a2370241dc06910752206328863f0d061a2427d487780ea11d403788758ca218fc410850090e310f41f3486f80de3352431c4cd1b21218610781ca907701d41e883c704e11b6636c86d701c520be4e089e1016e2682416c82d134a02dc4e4482d816602d452a482b8c2a35840898cee904719648d8841290431984328863f00ca1a0427e481f962e2ed436a8bae903b29444ec40658fe61fb41e883bf0dee1bc434182a480c70194000806290130b340864803a3ce241a3c2c6250b511e0e58691f7166511be42888ff1242075c36e86910ec111b6236864b08dd1e0629185fd0ca91c0e3f587028efb14ac086473d856e1c02382c73d0c0a1f12359c1a1030116e612192a88b030b341384559802619ac4b845178c7218f4261450d8b7e188c28e8654895b0f8428784ac888f0094069420983320dac03e817880b301b424b404384120164021806f088d1356328864709860912021c0430fde1fb43f88c2b07a61944326864707a20f341e38013002e00640c0811105f6055452389f316be28740908d0518821ca401a8c0b07ea2f4a223c0590fde1fb44be91c0830f48f40ed40c38986100a046c29304a501663f787ed0fe230ac07183d1079a030c0468059030e1074666868f0d222f4c56a8451046110763f987f10cf60786227881e830f023402c804309aa33720a5cb7107d1016604680c30296016422c844f00861fbc3f683d30c9a191c1e683c705f6055426a857916be28740c38d0480b3052c04680c300861fbc3f687f11856038c326864707a20f341e382fb03c22d7c3488ad5046208b422880590ab215e450e8187824a302a0a5c08d0fde1fb43f88c2b01c62f4c347814b030e07860218dbd1a3e1fbc3f683cd078e16020c3c0e30fde1fb45e985150fe230ac2dc80c308161a3c22388af11ce24cc04680430fe61f8c1e683c70cf61aa433582fb09aa2d4c5af414b8fde1fb45e983d30ca20f44018810f13e603840c3408f99ba33343bd8ce0811b069c061808f00861fbc3f687f1185625f407187f307a619441e8814b13e6043c0868011083a2f4c34786b3011a078433d9332811b19cc0468404883b010c3f787ed0fe230ac071845108b2015c0f08ad50d2236f20a5c0c300861fbc3f687f11856038c1e9864d0c8e0f1c0a58011083a0604523850d08a211642bc81e1181636f46828ca5024e1a4403e8b5f15aa06d4580450d8fde1fb40a5803101c61464061840b0fe230ac3f18bd30d1e16e422388af11ce245497e441d811e14320f0c7ef0fda1fc461580430c9a191c2bc8c0b083a154c0f08d7b1afe1dec6c384498d0a472a20ecd0519e634242a78685239633e20a5c08f0fde1fb44be814b065f005496441878fda1fbc1e983cd0c9a055450e80430fe230ac0718035089231b40f08c4082971fb43f783d3079a19340aa8a1d0186010c0718647078e06043828a47024604846058b5f0af219cc64e807d00fe2c045f281b507da2b5428b818681871fbc3f683d30ca2193432383d1079a0f1c0a5810f13e610740aa8181143a291c3828123065e302c06192a70efa2f923bfc6770d55030e20e87ed0fde19441e883d30296043c4f987f11856038c5e9868f0186333463080e11931030e3bf86730fda1fbc32883d107a6052c08789f30fe61fc497780c28eff10743f687ef0ca20f441e9814b021e27cc3f987f10c9a11ac3bf8bd312c24bbc33680c3a462030a3bfc6510fde1fb432384c716fa2f92382cc7718820384654469f896a01b405244498b761464160819d0d1e00d407984491046223c458441d811e1fbc3f6897d2592005c104414b8fde1fb43f88c2b01c600c40a5868f0d222f4c56a841d00b2015c50e89f303360cd42dd851926221fb43f780e30fe230ac0a5868f17a61a4456a805713e6016450e841d00620f4c32383c700f61a7c10780c30d961c140c08a4700fa048458081b516bd1c1607185190fde1fb43f88c2b143a16ec19a819b0fc6053441688e7122a1c0234fc07b01c61fb43f787f11856052c3478bd30d222b5402c8a1d0d1a0f441e6822d065e156602187ef0fda1fc4615885f1a110cbe02187ef0fda0f4c32383cd078e060417d8a4702422d7a0a5c32f0296118c104c0431b86360c0f08d0082970cbc20e80e30fde1fb43f183d30ca2193431f83d1199a11a46c7855902961c0c28c850b0a2227cc5fd8be5021a12d427e414b865e010c6de841d00621fbc3f687f118560f341e38911122e244c44788630296287402c8ad5066608240d3858199f60bec1728b5e829720ac61887ef0fda1fc461583350b76052a20ec0e30fde) (ReplayFast.packedGroup 6 0x2b62047c24902b219841e883bf011e19fc56f408f997a1fb4328863f07a20efc6708ae7011e332c2c18979055a336428187cb114a1b6459b4979999633842c18ad5196124e63f787ed12f22e52047cae719c21c6412481590cc619841e883bf0a92174c04782ad19b2094c35b87cb069622063dc91a71271023e65e824906b619dc6668ce119621fc416e808f13de28744ec8acf11022bbe3a98aa895cf338465e8cb10492056433083d1077e15ec56a8adf855a2b661ad825295ab1fc433b8a1d199a2764567818705fa0b6c4f789b90eaa2aa2567c1590cc610f42208cb913e630ea047c24902b2198412982df04ee0bf404781dc959b1adc8d94ac3a65a0f4c32383c703012a0e3f987f115052a060128a8095831adc3e58a439246240437048d397f22cac36a8bf0914b1fcc3f688d31649023e42c88831252215c46e88a5199a338420a8763087a290c0474abf98222b023d6c7f30f5920863318159001a196c3f887ef0c9a191c1e883cd078e0b6c0f681bb10412ade18a8140953f1aec8d54a8f8992291e13b86f6849309246b5491193721fcc3f8846f0f3e2a4c5d08695170911be3f987f10fde2442124c46f062a09224a0d1ad082d1eb655f8c111771092623786870d1209240ac86630f5a009c0068941150126e63f887ed01c62f7c440869317a125061e9864d0c8e18fc1e385a90bca063409c8167265a0602410d29b002615c43a082fa8f5b11bc34386890f5a09240ac86630cc21fb4328864d0c7e0f441df8cd9055633842818cbd0f9612742f28ccb0b52160c3c186d917d511be3d6824907a20efc15389b90cf61a144108cd9199a32c467086bf148e09f438c87cb05fa2504237482182b2198c33084eb0052208424e4a478d0a19ec3f887ed19b233346588ce104fa1f2c3c180e3168e107c3478b1c93731eb45238a8f063226e252ec7f30fe229724dcc3d1077e0a9c4dc4a9d8d221a4c58d4a83967e2a0c34a8b18951f336465886bf04fa0c6433c8ccd05be0d2c8da89d903b1291e1e883bf0f5a0a9c12481590cc60f4c328864d0c7e2a3c0c68025088e003454e85a9148e04ea54ec5e525852a3e0ac86630cc21fb4328864d0c7e33646588ce10a0632f413e87cb093a179466585a90b062cda546c663151717942a449b982b2063401289b9088d2a060c6814094e71fc43f680e318321a445614a718e3a36d252ecb3315021a44598417786320b7a022c22d045e01140bb4a55862a0b7a496c86d0f72220c49f47ad925a35aa3d2c7a50f5a010a496c6810cfe09240ac86630cc2193431f892d09e212742f289490b52058452a48f191e2196252ac1590cc60f4c32883d1004a04ec00680d5148f4cb40238110945f1fcc3f88a2f16f22d843488b62948b349c0088c6e925b1a0c340867f0cee19846708ccd196232f403286bf099224b417e89d903b6215c42c88dd1106229447a8417082646dc2c1843d19ba332c521c615197124b63408cbd0cfe338438c8683196219dc66687f10fde0b6c16f834b13b227bc50e8881145e1d54568879d125928be3f987f1151a2a3c3478a8a943b1a0433b8a1b82b2198c328864d08d211c44f9c013244127be341867702b2198c1e883cd045a08bc0dd922093c348540ed49d982b2198c0ff8201195a30ec4e4c011244109261248d6a924305641e98647078e24824dcc66302b200341e9864d079a04e40238154849309246d0486986960b7a124c24902b2194431f83d1077e21a43438685054e13ec45b8cd493432c4c3cf8b4091df1b043f787ed165e2cb4474c79f0f3a491a457cab715721a3c54f48818fe21fb45ef8ad290d31b0466a88af110223a46e289a103d60b7c1a5824110d2248c47792d6934b1f2c37049a19102056445b47838fe21fb43c149978fe61fc45958b290d1e2c5a474c15904ee22da469cbeb0daa2f9a457c24919aa0564328863f07a20efc15388af0cf613ec45b47838f06234c3aa87531615234e3f687f10f06031c3ab8b36916f00940c680dc915f09241e883bf054e1b043458029132e22dc38c88af11a60d2c8d548b784920f441df82a7132e1a2c01486c10cc6372445788d30696090443588dd11762ce42ec919f1b6922be36088e9116e22ec49188dd11de21ac457824091ff24dc47f499784924b52474c5d31042132424148cfa47e0772410c15901ba05844a442498cee1a0c33f8821119e09dc4748d351b4e1afc38c824892e31a3c56042498492484a474c8cf0dde09dc410867f0d8225c41208869124623bc474497d838248824bccc0d0f3e303a4b8c34b1293056433183d30c8e0f1c012818d001a248406a4931a42a0772495c8f50cb1233e34088210cfe1a0c33b87f30fda1bdc26488cf1b4e362c35f8719125624c48d94941926e24ce47686589263198c2bd85830a923662495cda70e321afc69a85d312560924496c6590e3223b447789371246227c4288939082e076c3ae87b8849336740ac86631a2e08041248c5a9257056433183d30c8e0f1c1a58025031a111c0068921a5820592467c7f30fda1bdc2648681104219fc33186c1119e23a447688f3126e237444f88bb090617646c88db10a92245e2bd84169223309456686951795243e0ac86630ca21934234922b08e123a636092d71b891e9e3d787a70085234e0ac818d02d9233e36086810cfe))) (q (ReplayFast.packedGroup 6 0xf4415686850cf6056433186610ca2191c49f84251b7e1e6c21186cf09a2369c24c800d258e0fc426346cf8fe61fc453e8b2b0d222ca2212c92110da023c12e86890d022a0c3d684250af602bc1df83d1055a1fc43f6878305fa483c42c888311ea295c54380e3168e1b3c3a74a878fe61fc43a986d3167d295e3f887ed165e1d4c595493f8fe21fb469e8d4f0f96038c5a38691150d2486436808f04ba1a243408a830f5a10942bd80af077e0f4415686850cf6132420d879b1a7a36fc6b287830d760bf40ee8859110624244d2486d84ba1a04681442b85ae1d0a212c25d0d120f4433d81590cc60f34487808f04ba1a243408a830f5a02bc1df83d1055a1a1433d81590cc619843f68a5d084a107c215879b1a7a36ec6df8da90e362a4c2688d9d093a21b43e582df001a04d44908a5690db174c6b286bb0696494c43688830f9624fc3dc4a938d0a19ec6df86811b761a2404780af077e0f4415687ed150b1f2c5974a5d811e02bc34483bf07a21a0415686850cf61fb459b8a5d1b761f2c6df49a382b2198404780af13452a0e12e868102b2198404780af0d12268e1df83d115bd243e116822f00222296011800c9043286c3cd425d84ba1a1c97d808f04ba1a0c31f80af0c9a1a1c2d483d1077e243c15588a503d2079c41048a582b21984331863f0ca2023c05786830a0622941b184990cfa2724326875d08e2268c53dc0210019229634386830cfa1fcc3f887ed17ce2fac5f488a51b9236ec3aa869116d6079c55a4a57939a02cc52b49c99b1e135c6dd497192e237224d1c6510c9a0fc42344949816a02dc4d1490f84ba0564330835b12911e6e3f8879a915f1fcc3f888ae919b07dc909476d952e353a3a6cd8f1b7e160c6d4425d811e097433f8679119a1eb43a6876d05be27bc1a5890f139234c426b8d449393198c0ac8a7b1aae36546c786bb236a076410081ff18ae27246894a7b811e056433184d71ade36ec35f91b503b2287610081ff18d62724691490f811e1eb405783bf07a20ab431f86510a061fcc3f88b29165629f43488db6846b18fc328808f015e140c0ac86630cc21fbc3f6849d06c608d2466c08f015e0efc1e8825d0cfe0ab4573474d960209721b1c363121e365212ec08f015e194431f83d1077e09746cb8d4f1b6a1d3415288cd0a06372426b87ef011e35d413d8b2d0fda2cbc35d871d0f3e467492948cd811e353c6ba827b07a20efc05782a50fe219dc6df8a1d13de1e6e5418a9d150a1a3c53d474d811e02bc0ac866107a20efc56f825d1b6a1c746a787f10fde19dc6df8a1d13de26e4573827725be0bf40ee8859110623d41ad89110cb21e943cd8a930d222e9a199cac50d1e2a9212ec64d0c7e16a404780af07a20efc19982a504ba1eb497d878305fa18fc328808f015e140c0ac86630cc2196c3f987f10fde1fb45928b31166e2cd459986d30e9a35146ca8db303ba133c42b8da511ba127446685d30a7e152c39287411b8d1eb63d6827b050635ba3d6d32f1a550976199808f015e193431f85a90cc219dc03284c9143a097417e89ef25f61eb254bcd310b0634e23d6c75d0f5927be0ac866307a20f3411689c9045d1eb60478d8f1a7a2a5c467475d8fe21eb458b425d943a19dc1e883bf011e02bc152878305b627bc54b8a2f0eba097254bcd6504f634f24eec417071746bc4334333811e02bc0ac866107a20efc1998ade86c7134426b8d8a86670ccc33081590cc60f4c32383c70cee2b9c96f836304a20b7413281c1001a0604098816486c7196c1e883cd04860b5c0e781c9002208ba199c1590cc20ccc1ad825086670f441e6808f015e0efc57382ad0cee08b437786cb04ee193431f85a902b2198c33087f10fde191c12a824305be0bf450e82dd05c22ab42f38499152e0ccc1b1838b1a62363c68989b903fe1d4c549879f15a10e2e1e883cd045a1fc420685831b5234e468d891103fe1a3c55c436387a20f3411687ad1a7a347c0ee8851126e211c0d9433387a20f3411687f106660e2c2c18d311b1e0d8c689438b87a20f3411687f11b5234e468d8363937207fc57743338fe61fc43f787ed175a2efc5dc8bbd17762a8c5c189dd0a161a4419982bf07160d8c0ce9264955b05643318647078e05ac0b681311417003404e86b292e336542c18db28f5b1fc43d68c1112e1243e2678da48ebb1fc44dc87550eba2afa12ec7f10fda243c4dc825d1559243e3aa875d17750926026813e811f335404786890cfa09240ac86610526009c487824f062a282a58bc7ad17761a445514a0b8cc60f3416d81ed14164aca534c1b3108b196497088449293094c0f582de811f0924047868102b219841e883bf06b629a4331815900520034330835b04a6252421280d102762b0c0b24ac98fe21fb40718c230d222b220dbc7f30fde038c60e879f1739023e124808f036e2c3e1ad8176961b105c36f8b0b92462282580c7f10fda47d240fc7f30fda207a57dd23303b924e63f787ed12721e9c5cd879d17312bde52188a09247248c4804ae782b2198456c41b786b606da4bcc6b70e321f2c44041b78cc625e434581590cc2094401281b693b3464444941b7801a27640db4ad58e321f2c3dc4acfa5c60faa0dbc3d1078e2a6413a81b70022481a4ecc66302b200341e883cd2496003c00a822b240d25e60ac86610536) (q (ReplayFast.packedGroup 6 0x3614492c43d12234c1c20941598cbe0f441e681590459224642880790302197c32e81d1035a194431f92690936151c2a484c90a06127c047854b07f215ec3fa8417113a24d444883eb1afe361c6c287cb1371216642880790302197c32e81d1035a193431f83d1077e16a41ad8858921f4c141f348519b221fc43f6804503c606b445681810cbe0d6c16f82dd05fa01d442848ad8d6e1af46d2488585fa0b6a2d7c6c70b5d144e44287a70a2506060c08875808a1fc43f681e28a271fbc3f688ac8303144c3638d910d6a060403a83dd06b60b7c16e82fd10a306b44288dc50ca218fc27d81d10f9636dc07187f10fda0f441e68da1099a2fe43bd86911b862aec969822c90a336ec6e487190cb223b449b885103ba076c13b81ff04020934691897d18d501960c6800d00ca059a289c18107ba21b21e9c1ad1b8106060e881ad0c8e18fc28986650d8e179c098c07507a6191c1e883c7077e0d6c16f816d02d604c40c6800d055a093404e81808a270744436800b07b606b4323863f07a20efc2f3835b02da144c129486d808a199a42cc253055a20860c6802502ca04ec561800c9033063496847ff8d6e37023cdc00f25911d3e1e883cd078e08ac13a801f00a24b220d6cb0f03591d3621e86cf8a9e0fa20d6c0450fda1fcc36286f30536463c0d686510de218fc27e807907b60d6c36785e505be152409a816c8d9f34e40898ce88b5f0f6c33341ad808a1fb43f986c50de60a6c32886f10c7e13f41ed835b035a199c0f5c3cd078e19b433482fb05b906b632887ed008a1fcc36286f10c7e1bcc14d84fd00f20d6c12882770992463c12a83db008a199c16f82dd05fa0b840f581c30b5e363c68981ff03ba49340d645af85ba070c17082df05fa0f6c46781dd15f615ec4288937108e2a2c21b82550e9a4c9c220891115321a4c91081ad1889108e02287f10fda1dc43b783fd85fa15ec46743f3a4d6077212ec8dd103108d6328864d244211c420141eb87a20f340de822c83d3194432683f308d1078e18c877082b308bc0df9220811f194432683ef08d101965618138808b019404780af02b2198c33086510c7e0f441e681eb008a19f4344868703d2078c0f3893f0a06003416d81bb0462004c00782350ffe12641b18dc1103e097413f874f07f909766ab8d65087a354a11ac065008a079c96f404580ca056433183d1079a011433d890e808b07ac12e808f015e056433186610ca218fc281886d011e07ac21187ad0c7e19440578503077e0f44156825d00ca05643318661079a1e0c11a868d008a265a211c1eb1345107e53780b113d90fee53680b113d507ae03286770d0627ba032c065127e0f440f583bf011e02bc34182ab0d1218fc32885030d0e19f43f683fb0f3636ec4e48a851b7d0fee03286830cfa07ac04783fb1aca09fc6dd43fb9416019603283fb0cf636da1fdc06503d6097404780af02b2198c33086510c7e0fec2818783046b18fc328808f015e140c3f683d1077e0a943d68363165e1fbc59687f31652107c33c823507f9107e4928d3c87fb369c4778d74846b18fc328808f015e140c3f88b2b04ba1f8c3a78a5707fa2c9416b812f046a468c5828a070a8216bc0928b2287fb1fbc3f68b2f165a1e7c58843fb80ca19dc6db43f585fa21a2032c0650d1a0f441df81eb011e02bc152825d02b2198c330864d0c8e0fec34086850f5a37243cd84230836107c00686cf0a8a4b1c1fa84d11b4e12641fe857887f709741e883bf03d6023c05782a502b2198c33086510c7e0fec28187ad10da1b3a1fdc0650d1a0f441df81eb011e02bc152867f1aea353c13d882080cb1d2c34683d1077e07ac04780af054a09740ac86630cc2193432383fb00ca1eb4345879b0d9e108c20f800d14ba151496383f50af203ac5438dc087f70f441df81eb011e02bc152887507f61a0420d87ad0f350fee12e81590cc6198432383c7151a179424d83fb026a04dc0b3800d013e1aca1fdc25d0d1a286c4dc81590cc619842f2849b0a8e28bc3aa875910b20fec92b896090b30564331866104ba179424d8a8d07a6191c1e39221001a258409984b50302059a3acc7f10fde2f3c3ce8bc283d71d64344863f0ca2023c05786830a061a1c33e893f03d636fc6cb8dc909ae22ba0f5c7590d1218fc328808f015e1a0c281867d14fa363c6dd89c90d6e1f2c573827703d61b840638907235a216253ec7591417097449f86890c7e194404780af0d06140c0ac86630cc221b4457493f8d1219f40ac86630ca2193423484711277008491747598eb2350247ac69115551d6604780af077e0f4457382ad0cfe371404780af077e0f4457382ad0cee1d646db48598fe21fb48f984168eb3097404780af077e0f4457382ad0d0219dc377827702b2198c3308647078e0d6c3c1825105be0bf40ee8a1b10b222bc44188f50eb21d7409a8137141605923acc9b90ea61d6449d8d8b0d7a196249dc7f10fde10345c3879f179d22be3f988af12761a543488bae92771fcc3f88bf10d262ec2492c08f06c61fc43f6868b1b1e36ec6ce86cd0f3a120c45a8937113e214420b920f0af60bf43b949218402076a436c3630f07179424e474f96121fc43f68b2f0eaa2caa212c90512490fc6482893a84bb0fc412e86890cf627ba1f8c92110da023c12e86890d022a0c3d680af077e) (ReplayFast.packedGroup 6 0x2a4e2648a92966709ec0ee48c5918a18da598c44f08652cae439841496531ab43548347164b17043c94b238cee2c6a590c34b02c92c6e1eb866b0ccd2c5e8e7847e962308049094b05a34a09ec8d4823c960309ec577c1fd24252b9e21e841495bf0fd44984ad985c20d2c16c4ac587d614d42404ac384f608f255fc0f500bd2aee22084149573197c9644ab78ef61cc255ac1a3033e04ea559c4cf23aa11fa556c43708292aa60c684468c17132462943838c160e0c3594aa789761022552c0e1010d2a8e0898f88953b0b8416c4a97887e1052549c7c90df5250e4a18430951b080c0d74a8b8af6132421a4a8780d2482a542c1f503e609dc0fb8a7c950713242184a7d847a29ce91181ae94e30c540fa4a6f86962952536c069002e29761eb800c94af19cc2044a458ce600642044a2f805a0f641974943899211fa49bc47f086e127c202491387b2244a49ac45100460172497c1131f3123e611f834b11f1246e8d291a9047e29a448cc34b1209244e01692c8920b0b8416e48f985ba0b840d94385899e105a15fc2bf070923de0cc927681870f5c06145f18fce17c2473c045251d237602292348f0701dc3c1473d8fd61cf2256c5ef09592366047932482eb06640ba4171833205c20b9c19902e505e60cc817881e7067407940ef833a03ba0a6c19b029905260cd81488f831f9c3e047018fd61c02441c8e711b1210e47388429023220c408481391ba204a407c8dd101d231648988c49183244c46048d7925e235a468c92f11a104564a18114917f250c45f48f3920a246a471c93711f1203649b880c91c324d448c48df926a23da32cc8f30cb118de47186369117238431b482591be18da1dac88b076904564128114943b1fcc02287ed0de1286e3e586b70dc1065e1eb924a8313065c0c44185832e0612078c19d01e1062e0cb818a8e0b1fbc3824809834a20223bec1a50ef91a7e00b869e825b0064096405987b601622dcc3730b711bfe0ce86fe94171fac97e49ef805a4aea269c04509a527b6022930093d70f5c67249c9867e4ac24d1c3d724fd265e36c8bf282230694088410b834a042a084c1a50211043e0d2810e880b0f5c202410d834a043224cc3db09311c3e3f9870e88070f5c201440987ae10222a2c3dd0a89150e1ee854292fb1b04240440187ae1002219c3d9086510be1ec842e88630f64218454787ba151a24ac3db092912761ed849c82ab068c0aa449787b6125a24dc3db09351e5e3f887968fc31fb43f047958fe21e523c9c7f10f251e463f887908fbf1fb43ef47dd8fda1f723edc7ed0fb51f663f687d88f8f1fbc3e347c58fde1f123e1c7ef0f8515661eb855892e301e49344887811e355a42ec683231d081e10383b5110e24bc42e488d876a18dc945888c92c3063406a493f8ba6206249ec029086924e603380f5014d24060ff81da916f1af435f90c4904301bc45b474f8d7a160c2ec91d68a0b19648cc890089ff0a0c13f9064855f141431e84fe85530aa41dd82ae8a271ae46d041eba5de01143f987f10d56091c559408f83d2023a0d6c283165d04c62bd8a80811f01143f8808f0fe607ac32e86ab0d5204c41ee81ad07a20efc28982ad00ea0d6c16e824d036a1d3a289c131008a1fc404787f30cba1aac35483dd07a20f34038835b05ba0094973800d037608aa063c7ef018e2dbc3ce8b6c83d704c41ee808f008a199c1ad81ea83c7104c0c0d1af108d04c66c881e90c7e191c0c086c70bce06b43328130830321d40f48513035a0efc1e882ad030201e456c418183c60602289c5130c9a18fc2d483db00e20d6c41048ed8e3229c2289c6470c7e179c1ad881883c7191c31f85e70ca206b427d864d0b52078c47684cd06b6144a476cda70b0636620c0c6470c7e179c32685a9035a25c40c048eb908a06ba45dc8eb0cb1023e0478d90811b01c4046489180ea2b62047c875011d1e968f284830ba622442a4476d8d7247ba0acc469002611c2047c76d011e1b1c03c815907ba06b4328863f0f4a140c3c148a980562ada44fc7f10fda038c5fc868f1769023e0478d408f731ee449e88ba8edb023c0ac876d0ca206b431f84fb03d21fc43f686510c9a34f46a78d350f9613340718bf90ef61a3c6a38bb50c2a11a2448c57b236521668f2885189061ffe2e9854987ba15223d2c045062a08d23b6c1ad011e07a46a2475da3a6120a1e9c02b028105661e981e902b108d6149802703e907a618a92de83c7191c31f85e703030d6c49c41598c9a18fc2d4808f07a20f3469e8d4f0eda1f2c0ac8a730ef608b49698d4682b31fc43f787ed182e30643cf835b172d023e6c887f10fda01140f1808e825724d4095408f90a201e40c0865d011e0d2c3d187a505be094c32c82fd04ee4684476408f90b222442e981ad011e36ec4bc8dbe811f07440c0885100f2056442c8891035a07a42bd8541011e26e445480790cbe19746e487190ffe19644768937113e105c20a84c90882126492b8c6a811f197c328864d08d2023c1fb823483d307440c0885100f2056442c865f0fe615140f489b90eba24fc3e5896109ae10343698ce1154e00940ff8201148a00324b0c54b0cbe06b4328863f115e140c012800d07fe24946c3493f9372197c0d687f11b921d4c49f840d143a2aa249fc54b0cbe06b4328863f115e140c012800d07fe))))) (q (q (q (ReplayFast.packedGroup 6 0x10f4220857b1b06319c4868405237e127c5598cd48e5b1a3421b868f1b422b445a2807b18422bf415d87f10fde1fb461586bd0a2a194432387190f9a1f2c478870111e624544618be1097a22ac30a854b0e5a370a461c8c318661f8c256872d1b8618546c18443094623925a2c7f10fde194432384c3193a2f842528d651b052bf63f887ef12f61fb4615868d07a20f1c57e8b4517c230848dd8dc50f9637048dc8275193a34142528d82a37701141e883c70892023c333827123721b22610c7f10fde191c31f8db10bce17646104b458fde1fc457e87ed18561944323863f07a20f3424f84c32372370436a86d3168a2a545fb8d6b0a020994149822ca3731fc43f783d1078e46e41368d6b036a2a3c38a91fc9acb24342024a8f8d7a24ac8d287fd2452359454751b987a20f34132885d04592a3e3f987ed047a2a3c2414cef91c222ea486c3d1079a2432455c3d719de22aa6d9c7151b6546de98e8840a36707fc0ec51b1862a04e2568c4370fe21fbc23786930d1e2b426d4cda90861469e00c800ca3430b940d8519f84b64ad28ccc7130cb12e9e26488ce82b31944326815896e3191c31f85410bcd0f8e97183e2952b1b0454a4ac783fe06bc92681d895370bf417082da952b2dc423f436d952a0db43d38ac886d3008c1b44a958fe61fc43f78a950f4e1e745d18ba70d222a6a54ac7ef036e2e7c3488ac70f3e2a525cfc7f10fde30843cf8b9ea31f1af46295185808a0f441df82ab054e009c0f94dcb808a1fcc3f683d1077e0a9c15284f10de1372621e88229b8f17942034dbf8c8e0f1c2f286b302cd36f635b86589b771aec11e4db5a35a104a496c92d048136ce02287f10fda1c648dd8dca9b530f441df8029005e0ab2436c3d910d9369e14181d89b4b152c5e64beda43e4bc42a78d9d17da0fa26cec7170a9e14fa6ccc023086533ee6d4811319f5365e13e81d88db346a491482410db2120a539ca73047d26863f987ef134107060e082dc9b2b01bc6c7c18d01a5362e02581109b0f01bc0b2809301a5361697183e89aff35c43b24d7ba3da21aa469cb1d0fe61fc43f688d296831b4c5a04d798e2a1dec3e58d758ec235c621288f09acb1e9c11f48ab8ca2191c1e883cd025a22ac0614b158b4e10d2589c7f30fda2c4c58a4d6187a20f341e383bf24b632c46944d5781424c2a589c6d316251b3636686589aa700bc1154d4fa5ea06ba6a2c93311c61a7269cc13501b534d626686b91a63491423f4d2b9ae21c544114cbd89a2133465e48d9811e0f441e683c7077e23646958cb51a521eb446e4d2b91de32c613f827d1961236644388d911dd349e013819689ab1fcc3f684d49a4b09f48cd4d2388e2101258cc20f1631347e0b1800c968f1e643ce91ee967f1e7c8d54b1d8db21fcc3f887ed167e1b4c5a34ae3a4521e648d247a18f421ea402144d595e213545714af18db21fcc3f68af10daa2bd258cc02103e1207e3f987ed103e1b6458c86d3163923ae12d88ea8feb009c3fa490f887a243a68dd3050825243e4878412928b0f444a24d1787b20032684c33d0f29341600c84049a070dfc1384cf985921c3a67ac02f03e933ce15482ab005e0b140f94cef802e4a5a674c4370d59339616e82db06960bf48f14ce181ba035466ec2c702211d8e3bc8762999b160c20b4ccb862a07b2662c65f001932e6266847e995310dc2194ca5827232662e18154992f0c540f94bbf8a962efa466c27b119932362bd8c7f8a96151263bc57b0a96150a639c10f014d31be264841698db0f749644c6b87ba4ada630c37905860f5262dc6810861315e64b8c9307a931260898e8a988b1dec34e472f8ef61cba61dc23d04aa47240e548cd919a30ea620c5250e2130ee0e58255233530de0898e809863153c7ce4c29859e1c3a613d1a50cb248a48d6884890ab109442a4c0d8cfa303260fc1390b8616a260dc4cf08fd2ab620291af155930660898ef6982f160c20a4c1582263bc2608c6030985303e28f8430981b08440f84c0b867e08ba603c4c90af610ba5fdc2f505b52fe60898fbc97eb044c7c94bf385ee2f8a5f8c01523712fbe336822508b21ab25f6c4370af610ca5b8cb7111792fae32d843097d31ff44844be78cf610c25f2c5d30a922d762bd8b489507118c5ae40ad9506120a054c0ad000602a25efc4e116d92f4e19e8792979b16742a24bbf8ba6151a49bc43703ee2dca424c4cf126d1fe63fc8848926f24dc209457d887615f420a4b3d84f62cf49294bbda34a196491492f109022eee2e985470a960faa5dcc66b089e10125d8c4c913dd250e21b8942975f15ec3ff4bad868e1e4a5d5c6770ccd2ea621b8404974b16fc2a24ba18aca151a5cec5690a892b168d2865924524bc45624b9b8a6a0faa5cac67d17292e6632c8b97899e25025cac219061607ca5c9c1131ef92e462668c52971f14943874b8d8a3e1c3a5c5d1ad08292e260b381a102fa19525c3c6690ccd2e160898df4970709744354b818026017a5bfc02b03e12df60178b3096f3044c7c84b718ffa08f25b7c01308a24a5a5b6c44b08612dae33d844f08612d8e0fe81ae96c321cc5a44b5f84fe08f25aec01313452d4e28d8404966319ec598440f886e103a5a4c4cd082d2d0e266840e967b0d2c8ee4adfa34a46a456f82409673210c1da4b378ba6120a59ac4c923ad) (q (ReplayFast.packedGroup 6 0x22b40fb8d830d3222bc21e868f0856364464e8b1d15a7129462948af808a1fc43f68d450ef637143b7857b0cb246b45a189ed1b2110ae328863f087a11146c88c67085624e4280469995a622bc34c4ad3968a360c3f9864d0c8e1dec39287271b8a2d3c5aa843d15a52d166c187f30fe21fbc326864716b630945e587290ef610f46028dc515a73644224856e95971fcc3f887ef17ba2f6c3938b5091df1c546e1473f9b860f8c1e883cd045a1cfc389885b90be371239fcd2107c607dc47388ad117648046e191a11a011b661f188e70cba194431f808f0856140436c8071049d0fbe47386510c8e0fbc25e43e391ce370428986510c7e0f441df8da107c6023c27d88631ad61a544779185054e1a5c1908dc48d2f286c38c85048d2b35ac022827704fe4b5442d8cd487c737041f189ed1b8a1a544738da10fda1934323863f0f96010c34b8acb0e7e179c5648db70cd619a42b78dc30e4a300239fc9ed1b8a239c6d08acb12f20d2c1e683c70a8a0b7439f82fa9597174c2ec85491b611a5e6e089ed11ce368456585d90d2d2b2e6e288e70a261c6447884250f9615ec3b282fd0ec321a44bc46978b3a36c234ac3e31a42370434a866b1b6e1d843e586968ec31fc43f68ad31372080c2288c668d2b0f8c69088e71b82144c02287f10fda194432686950cd236dc4f68dc50e3223c421287cb0ec22b4c4dc82fd03fe11cc6a0802303e52afe5d88482957b00bc0f946cd8e3235c43af469587c6360c6e087f30fe219d46e186b1086e22c44738513117647341f4855b1a010f8e47386730ce219b46c18dc30d2a0f8c2a5854f179a36c21f1cdc10ce619c433688e70d2a370c45885130d9a0f8c45d867323c2360a457c8df11750f8e3398671240a37043368db711ce1a541f188af1b06197c328863f086e11143498b4518ce2b2c2808023019a0032366cdc10ce619c43368db711ce1a541f188af1b8622c46c187f10fda302455e86cd0d262abe97883e8915f22bc6e143e38ce2370c47386730cda1a546db83e3115f1dec34bc9ed1b890f8e3398d8311ce36846e085130ca2191c93c86711b8619b46db83e3094a327400a8695116218fc45d88df0d2e10dc2228b4518ce14040118abe8d2b36dc6d086510c9a18fc27d846910c622ba1f1c7f30fe22ac45ed8aaf0e421c9434a83e295631fcc3f887ef17ba2ac43488be0983b0f441e680231aa5304e0478d6a9683010c3f987ef16822cb25e7c4370d612e8e170854b0e892e0e90a920e91cf239c9664b7b803a31aa5b8c0770bca126a5a3c241170602f2572c07904a1291e03c825291cf239c523497780da12d424c48e79476239c4bb4a999b22360c21f8c66947717942a448e78cba1fcc328802d004a00ac0478dcb11cd25de54c8977153228ec39f85e50a8d2a6632e865f05b604d403b85e51b7e059c006809f093528ee32f864d0c8e28ec0e28579001a12442a34a478cba197c3c14977879a0f1c48ac67311cb19bc17d48b18e261c5c61048ab899e34c230ac715234a47fc8d487a70481056630a8da1015a370c455864d0ca21a340ac84690c2a370c6d0808f1ad602b402287f10fde1fb42bd876f1b8a1dec5e882bb179d056630a8da1015a1a340ac8dc3011e35ac36080450fe21fb4455857b11621dbc6e2877b0e26151449988f10a96238c479869d0e6207dc17081cd057922c643a92fa82b3023c1e683c702b2005c54c80190df20af417d8ae491571c540478d6b0d822cac6c846159156185496648ab815a1fc43f78d830e82152c1f4889b109a4b4c3f887ef0e860b840228d21036207dc0ff82031a82319c0108c969057023c415489f804e29c2436c02f0865218608992748f5b0994458472d8f5a336236cc6510c7e217414985008a2b194431f86ed019a1402237c01110c1110e6e1877b1b8910ae02283d1079a10c401192ea836f20c498d8188815b02b402287f30fde368435e81b712ee110c60e87a10bb21e9c49586591b622e8c3fe91e708563714224808f1b22199c6b5889f0d92127c461442b8fde1fc43f98c2501c61dec3aa8dc308562dea221c7ef0fe21fcc05681b7184a10dc23780e3088637143bd87531b86304c5b887408887191c31f85e7086e1a3402287f10fda11246c8876f087a2dc44558d82836f368405680e30c8e18fc3ce82bb1ad6023c57e8dc10f96371422485e706b606da15dc7990f3a1e7c35e87f30fda2d1c49591a509921ff436c8241148e3702056c4370d1a0f441e6872d015a1c6438a87991b8a370c4dc92d310be08b2056cda1086e1a3c3968d471ad630cc35e8515008a1f8c32c91e71b52127c2fa886d1b822a3c15d8701122a227c6c891b91b0611142218c6711ca008c2eb80aca373341420280170df1227e21b843d0882360c6338013080921b635e86510c7e1b2c364886d10c613ec5a3889e9b531af432c91e712561ff462988c3099237045a288629acb00b42184d47811e1af402286510c7e2bf46e08b450a0200a4219857b185624cc989875f0b4e37123afc7cb0ebd30ae38e8719184336c42248dc4968b01146d488d2963b01142648da916392bf604783d9008a2b46362866692f7484c6a348c38d7a1fcc3f6847f12fa13243d392550ded1cb656887f10fde1a3c4bd8da10d7a10dc34680450fda30845a2872d1b8a11246c886670ede) (ReplayFast.packedGroup 6 0x1fb41e684c90de21994037800d1b6e1aac35480510455015e06580450fe61fc41e883cd0d561aa402b822a89a7074406584d30c1723746c843639b4232f41b18cd88a2701bc23980cb008a1fcc3f886510c9a1aac354822508d6091e1eb91a68373032c3f980450fe2144c35486ab0ca218fc12384fd09f611cc6a082a1037236520f5c08f01964bbc0f581970df1144e12380cb02b234f4328863f09f613f42398045054229c2123c4d51a82032c3f980450fe21aa421b86ab011e36843f6824725de07ac30586f7143a09dc15081df0d6a1a644438cb5099e144a34cc65107a2043c04783c704da368434c86f9002e364466a88ab093e4ab234cc08f078e0f441368da10d321fbc3f68af511d22bca34ccda108e601145428d13099e32b2305cda110c6370406587f3008a1fc4354843725de07ac30588ad07ae023c1e383d104da11cc6c88413114246a434c8a870df11a66578823c8c173684456808f110e35bc2668513905634aa239c473005a304a26ac0cb02b236da239c02b005a11ca269c23319621cb2239c0cb008a0f440128233077e0a9426980090d92199a1f1c06f12c106f638c865883731944326805717ae065c23540cf80ea05b2065c8e71b4206f4065806b11ce19743288647019e49e400a826507c60942067c0cf000211ca067c0cb06b60b7c16e80cb011e0f440dc885d079a06f4067800f0456239c02286470c7e0f1c17d82d70cd24b1c219859d0bce0db46db40cf837a033c06544738196023c48981bc87c706f4065806b011e19743f987ed008a06e437986f10cbe090c39f88a50fed033e0358cc4819719743f987ed008a06e437982770de213246b586c10196127c23f88bd0ffa09043d387a323fd032e1f180cb0cd219bc3f6865d008a1fcc0dc86f109921bcc13b8d6b0d82033c0de87ef07a20f346c18db71a422ae400792c70856319c11888e904061114555442b87a20f3400792c7046226e2065c7ed0cba01143f981b90de2132437982771ad60f8c36087ef0c9a191c1e683c7019619ac6c18dc3057a15e468082fb0ab62d5c4748b5881970f8c0de80cb0ce90f8e06781bd002a2ae20dfcc6d1b61033e32e87f30fda01140dc86f30de2239c328863f257e033c27e40cb878e0f44339826d002e19bc32e87f30fda01140dc86f30de2239c328864d0c8e18fc1df92ad0fee032c15284fd004211446368573080506f60de81bf116219bc6e188b10cd61af438a8d211b6e0f8c6b586f9151e06e21f1c65d0fe61fb402281b90de609dc42e8d4103fe484a0dfc3e30e2a06fa1f1c3e31b6e19a46e143e3837a239c3288647098606e41f1868d078e0f4413a87ef079a2ac4576822d10ba1be21f1c6bd11ce194432384c302de1e641f143ef8f32314a0dec879037a239c3288647098619cc4588ab102de1e640dfc7ed0cba01143f981b90de213248c741bd8ce622c447381b9037a06fc42e88b70e2a0f8e3f6865d008a1fcc0dc860b0de106fe0df865f25ca19b41e883cd045e06fc47386510cba1fcc3f6804503721bcc378865f0c7e0efc15284fd00ea22920dec6711b8506e639288e708560fbc1f184d5037206fc32686a50ca219cc2398057115e1cfc6e08513041e11a40de867103ee30ac6e186991163360c2528c9c8d3305bc56586d50d3122be26a83e308561a9432881bf2502239c31f88af0a02197c95b48af89aa0f8c326842b0d4a19443398473041e0f441df82a700ae11a40de9281008a10d44578d3905b522be326865108560f8c35284d50ce611a402289ef08560f8c32686a50ca21354339847311ce06f41078671115e0f441df82a703ee23b46e0851319aa35846d084d1234625ea457c64d0ca210ac1f186a509aa19cc4f6846889ab0f1c1e888af04da10ac1f183cd0d4a08c402b805125020fbc473865f1b824ab437c92b709a922be21583cd07c60f44352823100a24a0432f92d8903f077c09c473f80d6029a215c8e708563682392c8e71b411356328863f07a20efc28082ab09a91b6600789388c2b479c425442b885619b433488e7115a0f8c0fb83d1078e34846e1861504aa09b40d7808f240222c445d461587c610ac33686691b86194447388ad03ee1974022863f0c2a023c60e843111621404038824f04ee0a4c34cd2131a8118561f1842b0cda1a646e086690cd6239c3f786510c7e0f441df86150db213ec5d9899715322d0410d82a68db3010c6c18dc311ce1fbc32686470c7e1f2c6e284490ade36c42f3854f0bb22ffa34cc0450992218c60e84308c2b239c4568dc11ad60f8c0fb842b0cda1944323866b097a19a46e18d830d321b6469086150fe21fb4326868f17a20f842bc8c088e4348040d846d98daa1b4c474469987c607dc47388ad0ca2191c215866b097a37043368d210cd2370c6c18d6b0c2a1fcc3f8864d0d1e2f241f0857918051a3e39087270d3118563f987f10fde05bc30a8bdd0d1e2f6a30ac6d50c291a3e3938725113110ae47388ad07c601143f986510c8e0f441e6868f0cde19c425e8231045a008439f86d91ad637046908d8308561be464e8a85094a460c0b78ad70daa2baa215cdb71b82194431f83d1077e003c49c842b0a020aac40f473f87c60f1c1e8827513a6197c4a24699908a06c2347cdb71b82370c47783e30e7e06f432888e70c8e49e40df81b90ce6))) (q (ReplayFast.packedGroup 6 0x350496a88cf163e364404084eb021a272a0f5c05101960f6c0228667091e37043f783d1078e09b40f580430f96371442f925925aa2cec57087a7046107ae02880cb07b6011433383c707a209b4247836303d608c492c92d506961e7c41d423180a2032c1ed80450cce13246e08d6b0d7e0adc8ce81eb1a824b54929869719aa371427584231b2107ae37c8051099237046b586bf07a20f3442f8dc50d2e09fc34a8cd509d646fc01381eb04610d8e6b586bf056e0db48ce836286db1fb43d3879f15f10d8e11f8d6a86671fe40d942e3a5e22472020c05107b6032c32883d100da00540538059039600340628041021d0af64cb8b408577268407142b780a2032c1ed80450cce1b1c36182b710be49643f887ed0ee21e8c38a87ef1856370c6a08dc125aa36443a1842305ae2c4a12bc7fb07d109162648412837f12d42ac416f802e12f2075c0b301622a52063c0f500b902b60cb84bc80a301446d086510c8e1af4056841d097a031c61580eb02de1f2c6e284491b6203c62ec91fe81d70144056841d1b06032c3f980450fe21aa461584370d5607dc6d086bd08e61fbc323863f116203ac2f38c6d002a348432c88bb25e248041f481b10a960b843a282bc81d7368402880eb0bb2101c6d840eb80a202b420e8d8301961fcc02287f10d5230ac06384370d5607dc6d086bd01d64bbc690885b0fe21fbc3f687cb0cb222ec0218c2325e2480434783e903622e8c6e140eb9b420144056841d1162032c3f980450fe21aa422c86ab08e60f441e6822b002a4b4c63680f0818f031c07592d301e336846d885d90c8e18fc2f38051015a10746c18651097a19346e1856f0a9e2f544588015066503ae6d08db10bb2191c31f85e700a202b420e8d8301961fcc02287f10d5607dc3f7864d1a4203c442581b105c203ac6e1856f0a9e2ffc3938bfc81e336843f887f3008a032c05686a900a210746c185d9086e11cc3f792f117da0fa42fc8dc281d7032c31740c79b4202b4028841d1856032c3f980450fe21aa422c84491b82031c6b58dc51b0630cc21b86ab03ee1a3435e84730fde469432c88bb151e46a491492f12402230c1f484a11162152c07592ef1a42095c12c81b105c21d146e1872b0e520b8c0218c250f9e4992075c3d1079a08ac00a8c6c818f032c57e40ad80a20f640658045018e35ac0568ad11b8102b602880f10892371461580c71ad636dc06580ad1b421af423980450fe21fb4328864707a21f2c0df84c301d632740b78dc311621dec6bc881b05fa0444633893313e2238c070869d19aa080411a8d40837f01441ec847300d6003400a842a837308040ec41598032072a078ccfb01e2031c0ac81bf1ad5056606580ad01e2191c31f85e71b4205640dc41bf88e601ac68b805081e3368435e81bf1b621c746d0805108e601148ff80f11162152c1f28dc30aa634020dfcda102b317646d840c79b4205642ec87a10f4e1af423982bb234a46a411f80c7002e06fa063cdb702b2194432384c300a2032c40d836307a2044411983c704e20f3437c8019039608bc06386b30489031e11983d1078e09c406586f9039e368423b87a70ba601441ec8473008a1fc43f7879d06da0b5c063800d03ea199c28a8bf686db1fbc5b489d4818f08cc1e883c704e2032c37c81cf00a20f64239804505ae003442f81f50cce371428a8755018d0d8e11983d1078e09c43d385d301961fc43f783cd02de21dc3ce8ab117c22434118822f039e217c16b8dc50eaa2d9a15dc1590f42368435e87f30fde194432384bd057622c40b7879d17ba469462991a924521b4c4618dc0857705646d085d908e60aec00a81be85770f441e682bb0462003c199c05107b211cc96442bb9b6e05642e980cb015a01441ec84730fe61fbc034800d258e10ac3ac879d11ea2f2a0accda10d7a014402286470c7e05642f384491b8a1c648d29229157d0ade38c8dc482b3368435e87ef0ca2191c0ac84bd056e12040b78ae317b10ade0ac8da10d7a014415b8d83185636c46d0805108e601148d286592452487c24184c9086a15ec29f85511a010ade6db84731b42056445880cb015a31b40dcc7f30fe20f441e692c7001e00545e18bc104621a44199415987a2194402880cb056e127c40d81b9022208cc1e386470d66056412241b9856e06e4239801718d90ade6db8051056e0aec22881588577032c0568da10d7a014423980450fde10c45e284c907dd0ade0658db7015a368435e80510fe21fbc3f683d1079a2b240b78bc707da11448ff822f0e8236ca0dccdb71b421af402884730196011424f81b9159230ac6d8890d0812469432c854b2452487c2418a8b0a7d06e602880cb093e206c0accdb700a236841e883cd185605641a5836d173e08c411792d310be110a0acc6bd234a0aec93087b681e3487429f857b086a13248f7408f801e31b202bc7191255014606581591b6e015c289805080af06e40e8808f1b42032c3f987ed0ca218fc1e883bf09fa0a9437b84d506c6134c46c8d6e80a3023c1e383d104da06e40e880cb02b2368402287f30fe2194432383cd015e014426a86ab0d52015c115803108c612f436c88b10df22b5c4d9816f15d60adc36a85190e06122407840518372032c0ac827700a236dc065860a80a306e40e883d1011e0efc15380cb02b211cc02287f30fe2) (q (ReplayFast.packedGroup 6 0x68c0fb803300c630d2542c1a3034227d44e780010c8d29c61c98a1494bf048c0908256939f273c63a4a2d8002000c0d2819f14bd273e4e78a71145a06940d180630c9a006c6428001033e04ec0728a0f0ab6049c65182f514110396327864901c929c60cf800314af06840b349cf945a06940d18063186a31f4326801b14ae0004327819f0c92048c090813b0af6273c0198aa1030e15c42ce8c8a939f193c0d2864913b6273c17a857894af00040cf81a314ad28b663e8001033e068c63a8a2d14af0bf409c4a2d83ee000400181a5033e068c516898513ee295c52fc2770162034c6384a578c9a32141e583c5079e0ef452b8c35002231e40ea8857109e4bc490083e9024e06c252bc03f258a0752516c1f70c9a3214000864f0796067c1e28649079e0ef40d181230242095c63c81bb169a15c409d857b0b3a061c6454a1d8062193464283cb034a06841e781a3132227d40198a2913fe09dc50c82fd03be08ac63e81bb03aa31d451c8857024a2aba50cc1a3033e000409c49ff8342067c51081a51322000400180d313fd19360008003079606940cf81a1079e068c00c8013002e30d43268991144227d40198a29027208ac0ef844713ff2864518464d8026005c61a83bd079e0f2c1e2801918f227fc0fe864d18f927fe00b8c75022e27fa50cc0b118e127fe009801900020f2c1e781a313fe27e6323822a8c9b005c0e880010c9927c6222843d18a927b619f833703e527562ad80db888a1dec1f489030d39036606c800701b5274e037818d1032272e0b289b98c021aca4d9c459004610c24d8c2db04e70dc416f426f84de0f0c13949a189ae48324cbc6b9197126261ee83d907b6188c27e864b0b510e460588391031525ee19c82c503be08ba4b0c7131afd251600f8140927316643108548911312d4444491d8cc224360fa81f305b60b7c1cb82c5067e0bcc0f542698b8a16f4219426784ce09a40f5470586fa1c12481d2f111f5121e21a84870ded23d636184f1093123be015831b03e923b633e81f291cf083c00880210cda19f460681cd08de23760f9839d066e010246cc6730399234e2ff87c6918700040dd81f09163093c001800703e2196c0e547ad8f8e1d221eac265049e09441ea87ac915f187c3ee48ad8d8e0e741ca8a46913f0e843ee48878de21bec164871090ff00643398a57093634142e2861d0bf6147411847258c361c92431c4a507cd1eb600a82650f5a205443181ce90f309dc127486386e2218a43bc4a5162e0faa43ac6c70d2a093c1cb8863858a07aa42fc6090d65217630386b290b7073c19f81ca9087004411081ca9077004411081cc905711141f3481584ca00543d6833f039d1fee008820f0fe91fe60138683054207d23fbc60304611fd60e5837903991fce2d3813e8fe3084433e81cb000207ca3f7c02f08691fb603c84988fc70dc40e744c588de083c32d81f28983131432284c08f9f1dc43bb87a78b821e5a3d1c6290fbd1e8621f83e68f030d1409c47598042085c0f647558d1233d22b7c56f0d391d1630e873f8c461522396c25306e6093a393c5db04611c962df83be8e07134424146f9884a240a36ac3950da70ce434846a584a61a44127469989a2120c40a80bc8d2b1b1c572469185960dcc0f5468f8ab60fa232ac2110cfa1aba328c41909f918be0d281a3004218ba326c64718f918be008862e8c8f067c0d191b08c7f067c0d0835b02c918be107805a87df1a141f7460b834a067c0d18a19131202cc4fc45f9887a1a6c209856fa35a23ea28ac01f2591144e2de850d8c4608c2285d191235e10543ab81da8a0b1da45e944d58b821e52269c677170d124e2cf8544890f18941d0876b0fb911ce2e7834902a91126224807f010626c2224ca2d01022642221c2d5022110ae2df85cd027d108e373870e883b003c35943ef805a2c520b8c3ad075605c41f6cb6502910f962e7879687ab01ac127839704a10f462fe86030a8d0f3605580a5059a043a10cc219061a07ca020c04118c10f1e0208b88877f01043c0438b808214321b6c04125410af602092a48577010495542b78082297a118c0410ca907ae02083d4836b0e2c20940e38d7e46aa065c5d309921272032c84d0361014624f804589921262021c84310fd010602883db0196011402086c70ccd010602883db0196011402086c30ccd01066e08d6b008a010413b92d504fe227c66a4041808237046b586bf18660adc3f687e307a20efc021834b069e0d3416f82fd062a0a9c6a088d305760af43cf8b2f0a160afc90b4043808237046b586bf056e090443391910086217c6e287cb125a174c02883db008a0f441df802b062a07d4155807700c9010e06580451b821fcc3f883d1077e0a9c6a088d310ea20846e28cd50f96369c07181f70d221aac6db4041899235ac35f82b703d6010402192d52335010e9698dc31b8235ac35f87f10fda4bbc42f8db71b8a1f2c3bd8aff1af21a5c17e8695036a0b6a020c1eb25a6370c02880cb07b601143338493091e121c2648dc11ad61afc12a8041008608c4977885f1b6e37146bc869705fa09dc13f869503ea1fd466a42319b8235ac35f82b725aa08c41b1c5050dc108c635f82b7167d010e64e805101960f6c0228667090e13246e087f10fde1fb432883d100861f2c6e2876f0ee2217c2bd82fd24b2) (ReplayFast.packedGroup 6 0xac14681f494af1a1c19081f494970c6416d4a3f85860a9251ccf471ed213347a94a318cc2196c25784050a3a126245fc61f0fbd20a62dd833510510dbe160851906dd209641288bf095528b60cf81a3000204ea514c06d0935288612d8a68942b1aec69246978d6e1a5a509c59f0a9127a60d2819f14d627a40588b26876b13c41da4a1197d21b82380c2c10e01283e3e5876486cf0d9c0724a0d8e3a29a2504c5690a8d28160cf81a102d127e6329864907b60f5c25e49f78cd21e1c35449f58cd21e1c35549df89a209fc54a48d79116235c2c349db805607ca4e7c9cf1f16154481549cf8a9e154c7be499186a60b724c2c25b035d251e331801d256d066621e8b2a810b06640ce808491ef0d0441fc5c902a920de36286f48fdb1b1c3f6483586861cec3cb456d859a04422b5c56b0ada08c2419c6c50536094a418d2cf0e4a316a3fcc3210ff1207e219851d08690cce32b83329003126c28d849c8f8b0bc416e476b8026100a261c5fd098505be05480a30bfa05ba39ac8e3108d1cae2288d988dff000c96546d386b61a52326c62d0fb918d635d8658852f0bd43a44287852e0a1c0f54633802e2a9a318c2dd066e0b7a2f9c4b5092d157e1ca81cf0da62f8a2a6c44d252d144e28d83d10a92144c2a3447987ce11e420943ed8ac2268a1dac6c3093904b61eb812c87630c4c16f43af801e46f21d6c67916350eae33d844f0cd61ab21c8c1a503420f143298649079e12f4054826d057306940d080150149090e35b921284130bf409e41d5834a067c1e783bd01b2035401382a6836f04e409e802d0b51061601280d482f31c3c3584175886e07dc35741738ca6192458d84c682e349340d74147887e07f45b94033887e00ca093c19f034620ca090c7870e8503a64be86c123d103960db8174806706940cf81a10346000c000864d006626444c280e90246276c55a80e502cd03a60d2819f0066267c0d1898503422644326800100060ef455a8a1901ca276c2f985b7027203a409381890c3204844ef4127907a20fc933880102f20ec40a441218ed622ba074c3ab075a0fb2019c9cf001e0054326800100060f2c1e283cf077a048461f8c2d19e2338c0748033024e051c31985f304ae052c1968367057205c447b4147800600044e78015001e04840748127187e00cc1e283cb079e0ef4671864d028e06140cf8cf10c9e19242db85bb04ae052c5308a6306ce08242bc87350abe1c7c53289470f81051e0018001139e0054007812101d2049c61f80330c9a33c41e283cb079e0ef46718c2d033e06540d081a302e618c42db814707d2095c0a5889306ce0ae4104813b02724644418855f05fa4c6c1da83910726075493a8167064203944578bb682e7000c00089cf002a003c09080e9024e30fc0198172824f30fc01983cb033e06841e781a3145208ac40f81a1033e28840d280d3024e28c20c2c9cf001e048461f80e900660f2c00a83cf0002067c0b989f9149505ce1e283cb079e0ef467183cb033e0f141e783bd034605cc0b88831106a04e498d880105fa06140a480b1065a06c4423919103aa191c93a41278162329a074c1a3034227d432680010006067c0b381270be603a2093c1a3033e283c072813a81d3273c00a83cb078a19240d180e90e3e0bec3e28a090e56284a074c54b0242068c0d089f502e620dc98e883511a220c498d80e90a5e067c4fb80030aba18c431a8545024e062c1d780ee824f067c0d081670bca068c4fb86410ca602bc0598a0d0b3a13f2074c0030342067c4e7812102ca059c0d189f713ea19343278641034a19242b88a0f0be605cc2f3812701d202c40598ced140a28341218485015103a609081a3034227d432689cf0c9e19242b88a0f0be605cc9338cf719e21534001819f02ca0d2c0b385d313ee30b40078c3f032a1afc38e8127016203a449686191049049e0cf80030242068c4fb80010c8206941de8ca701aa034c27886ff0fbe29c2090c64d0242049a37fc1a3033e27dc1de8831106e4c6c98e818b0dfe18645088a150dd21e8a093c0010006049a50ec2d70271049e50c89ff034606844fa819f027604e40728a0f024e0b5c5044a19833e295a090c9cf001e00543268001033e068c0908c4f006604ec09c82fd0c8e15ec32783cb034219241e78d2d0456061c5148d77024616742b88aa08243045c09041df8cd21e1c3574121800600044e78015001e0484019864d03be193c0cf81a10c92068c09d857b13fe0b5c51c8125147e0fa42b888930b3a46bc20a8c5493ff067c0d0816483bf067c0d18138824304841e581a1079e297c4fc8a2882430f2c0d2819f03420f3c0d18c43006604e40908a21145208ac0ef80d3143228c2090c1a3033e310c09c8033079606941e7812113fe2a2452c822b03be034c5818a19816232aa4ffc1a3033e04e40d082d702c9273e32683cb034a067c0d083c5079e0ef46428a85139e267c5108a87149631d40908a5f14b206ec63c49cf98ea2a140d281a1139e045c4c849cf98ea2a143268c8507960f141e783bd145a2a1c4ff8c7d139e286450e82fd186a0754008884f151631e24ffca85150e31d43268c85079606941e283cf077a068c5478c350c5e018c63c8a5f13fe077c50c4a8f98ea2a3c54243ed87da05e2547c11714392a2e8e6920107d204940d84a87834a)))) (q (q (ReplayFast.packedGroup 6 0x21340d982550da505e655b8b6700da0f7c33a82e10cba2f4427382fb093e0f2419f834302f212625b3c06d06d3197c1b44b1784da2c5c5b344e791323c72171c2e30e6105be32e8bc6821f196c1ef867515fa0bec1e183c506f60de41b88bd5086610d440f8457021e02a4273816f02d52f5e16782d5014d2f56000802316b52f1e1f58bc7093e13a424c4bc78cba0fac1f4849f086e2f1c24c4bd186f60dc416f8bcd826a05925e5c65d06ae0b7c1ce825297930d441bc825082f3136c20c84e902f1139e27384b0978f2e343584b8990522e225e2c3430f2d2d8635c8b60976f11145db4bc3a5c629aa5e0c6bd0d7e3c9a5dbc20304ad2ece0d081a50145216621e885896b70dec1bc8b5b07860dec1bc810f01452ec62de857897471bf43584b9f862e07ba5cac1f703612e265c48f6f0ab63be25c4cf4901963c3c1708f1d15c637a45b9c0690bd12da635d892a96cf09b46394b65874a1dc25adc0ab0a4e028a570c39503d512c62588ae096b30e545ac47818cb61e025acc3970ea91e062c482690a8914362868f570d763c9a286c6b90d823cba24ec49d10021432185c02b06161e040f94b578c7218ec2bc4b558c8a192c2bc4b51804207ca047c021011d2d3e7a7877b1e8d2d36052837f014d2d062a28b410a912d162668f54968317ec2bc48858e8a13f242cc43f1bcd032e06588298cb620a2418c4e9093a20c424c46a1862a0b6a2a1c6a10ee911ee18b82da8197032c42c854b110a20945a08f731eb21ae432c91ad23ce11ec5e68f4c88f71ae42a584cd1692104c2bd83e108f6150a5a0cda50ab62d0477d86b91de52d062ad854b168219648d685450af63bc45a48ef29683152c7ab8f4b0a8a19642a3857b235a479c2e9841507c21202442c8251b4a22145a0855b0d6e3dca5a0c6b71df52c5e29080a6910b152c442854492c309f48d948858a96221432c91ad00da19742a385db0bbe163411884b1093215ec26484171e91216658b86b7118a258442c4b3b8b3a15da58bc0cb1ed921660658b3b1eda2c5c06588c516763db47a48659235a3d542668b490af6216259dc8c501962cec59fc6b71ed92cee32e8acf093e2dc2593c34b05b92c7e21f83e8963b09f47944b178d723d52565c02d08ae16442194ac982263bea55fc5151bd52ade78581131dd12a4e2fd8603093520964128abf1ec5032e0658f49118a0f7c53849618b3a2582538c65b0cea33444f7802d0b3a101c27084f3086615142fd8457046111ee2e9847a92c3196c32c92f107d200b465448c98d82120a462cf5f02263be244bc1131dfd221666d855b194d20962a78aca8e4f3d342ad8ef08c1f30547a240cb9e1e292c065860f157e1c9c7b7854b0ab620942ad8ef5118a221444b806b1de61b047764885887e07f444248c58ab6152c32c91ad23ce10541f085470ba6120477948978bd2376a393c7271edd221644281868e4f152c55f855b194e19744288ef50a8a151c30d858d0e4d214603684dd09621262412c57b0a8a3bd2399c58d0a89183e78f855b1dd5161621e814b87d24c1460b40cb9ede3c7436580cb02963dc4307865925e2479c1f48f551ebe16142bd840d10a1161649592410cb246b453882db04ee0bf432e865b082e2a4c4b0414b8cba01b47b885850bd237a4564843f03fa0fa40a5889304aa4644127827703b117d621f93088bd3197c447458580da11d44788659159e23cc8d692f1156e15f41f48585087e10e42f4873319a6333c2fa88248bd301b432f82e5111e376a065c0cb1ee217a4307cf550d822be479645e98b0623c432c8acf119646b429f857d182e105c2f4843908ee183c26c8cc3197e2312065c65d00da3dc42c188c9093e0fac4498897235e232c20b80cb0a7d23260368a290932174c26488c90a7d2c560fe8b6303b221e612a88788a27144c24e4ab78cba46b49788ab69627171c2a24b038bf608c257fc92b05fa49040ed4afd804611642194af986b60b7257ac5a70aef00b421945758aee190c2ba4af38a660fa2578c1131de52bb635e8f5491332264575c1fd1bd12b960ff843d04ad2b8e21f81fd04ad2b8625b82309597156c77a4ac98d7e3cb255fc54f0aa23bf255bc41700a20faa55ac30905b52ac636088cc94c309f467246cd8d6e1b32414c02b14c1066e0cd882886df06741b7492d8d7e24b2555c0011b0d0f1e03483c6857f1fa415f44878d02121a2afc6710abd21d603c887490ff21fc24c475f8e321d7a397c7130e5d2a9e3898ab691d31af447447018a361c02244c2c1091114560078514818f003c06349f78cf227da4fac67913e90a5e338829687db117c1f645f380da17ca211c2c30845086633c8218898b008426247f18cda1fc232ac66d0ca9033e1ad80ce95431b0423f4a998cf62fba3c1c3dd0f05295e0158a56951f0e6c45f48358b8e20d2419c0711065049e01681268fdf1a243f749b38cf626ca326c3a70c9921b6344886c91cf18bc473463f80ea18fa1f2c34907c914162e08504888714b422148af873622ba523c6c7148d2a263398d04950f00ac5ca4a858a161a72538d1c705b529ae22283e894cb148408643818702298e30287c694c30c5453089ed05b5298618a82db05be297e1b882fa8e031914325851d080a100c3378572895717bc25544898a3203bc2448700941f1c645074a598d06) (q (ReplayFast.packedGroup 6 0xa7e14f88eea3b70b6c16e83390575475e19089daa3ab19ec33351cf8402275236ac2db05ba073436a81cea39719ac22d86ac844f07f49284107820e089c232806285130a6414451c98d8e01e41ab829104a533e6015813897632ec42a348d98032236224eca9309391ba628f86e919f146f617a8671039146ee18c8776a373124c2cf8319149646c64a288f70279469e182802b231e0b6a458c2851161468e18b86870eed20c60168830a33b22d483dc8ff14350dfe03a837f02c930c6618907520f6154c7c84c31a33a30c47ca519d8ab6154484b518f860e0d0409c518582ca460e1cf82de9163082c4585173804e07b2461c2f106a20b62458c2611162198432e88c2999700ac665515386b601d4126509585aa0432815c3570fb922c6130828511613e9e00082f505b6157e2af82dc9517202c0fe8a8b007d3dce2a280010cde1c92606c39d059207aa211c2110cda07340e48001084630327acc2110cfa1fc421181ee8b2300b42c881550271144e3308513093512762de849c8e4b1c9494b4f1f894a120219ec337067a1d0a392c4090e4a151a77ec61f0a91303e30e82308fef4a5c20285bd0fed114e2298c0f0d513bae25a84049b9742b414190629b8b09ec13f909498cf153c6334dc384fa490c5b44dc191a61d226dfc67b0d0a4372065c07b01950dbe3f5836e985730ac63c446f804211ba22bc67b08ad00163368004824319a40904d6b8d0e35aa12bc68304ad24d60098934959719ec56548518d86214257ec67b15f92bd63428af48c8f00ac3234db7801e03d400e805e9b670cfc1154db1817a174c1a5818302d936a61ec91da85130a240f54da5898e125a6d0cf7f002237da6ccc1ff1a9d2d462948c289187072446181ca91bb19b446e421b8cfa086c5a843d580d60f526cad0430d82406a6c8c22500220732002c00500122372689c3db264524f6275893c99d3344c6744a218d762882674d1af2322104c67481d8978f21e48d692f1178d2e561708b949b0f1a0c8ac469384fa076434986de9b0709f48e34d79887a07fc0c34d718ef21aba476c21111d935be80b86c7207d35ae18e829d03e93586363911e8fcf14946a347e58fca1f9c3da4d538d5e351e169870e955f10f455788789a831b0c93648dd8cfa237243cc84b10ae21e269ec6790b5d34e635f86bd216534c635f86b7217534ae92088789a4b1adc82047b38f961eca42ac855141d348631287d89a371f2c4964ce983ee33a268bc27b1ec1334e35b8cd29a271bf436f4d05a482483a680d0cb0d76456263ccc79218933ee2528ea099eb07dc0ed4cf18d7e1adc8684ced8d7a40ea672c6bf0d7a4302671c6bd0d6e454266dc27f04812e261708b890e8d327638e8c9c99b318943ef4cd58f0e33143a186050ae1115e22b878d0d511e8e3d1876e99a723c4667c425141d18be30383cc88df18bc2374cc58f0e1d1a661c2770696291a65fc5d3092d32f60be83cc987709f461d4883910621f258cc7870edd0e063a383810e851fee38c914888df1fec58c820f08de07cc0e682c3073a27b40f54cb989ee26ca46ecc0d0422073446e81ca996b27b402042f985f2073a658c7490e820d0c26a48318d8620c2656c437085d32a612a824c99471c648274c9d8e3243523f4c7790a961d1a0cdc7e90335325e32d85a70ee9321678786711edd31e635d9150981309546044c738d7224aa633c55b1f4d31867b386691edd30ce89886692271138e27a84e30461250e97891e712860f9a616c6b909a247ba615c6b90d82437a612c6b90cb121e60ff88789847032c7394c2181ea02920b8c1ff04fa05c23d1c77507421e8a60ecfbb0cd63f9260ac2d505a6017a609c33d0f2d1d76267875d0709302624f86d8980b230431b4b6796ce19bc335917297ff184c46b4bfd97fe2ff2601d09b0cd2427a600d0d70cd243825ffc66d0ce245ca5fed0590cd24142468c8d10ab90ace159915c97ef3fbc3348fe497df452c3349152848b09148fc4bed9d2e19cc75b4be98cde3ada5f1c4c9122d2f865f091050cd645825f0c6690cde43fa159c66922cd081e159820682e305c48d94bd197a222ea1bfc37f04a12f662a88bd897bb15442a78fee97b719c474b4bd98a9e3eba063c5c50b92031a5ead26f08252f468e688708f4310fc3d04045893e01142094bc9887a229c44d8bc7882601444384b0d84fe135c5864b898ef21a725b3d1110cd2442243cc1af10f246ca59fcb3f1f7e19ac7f44b3f8cd219bc7dc4b1781ea028a576c65d0cb6221a3d0cd1b0f412bae21e8e12957310fc209493780ba24dc02d476b88c21daa55bc43f0d1d29c642691a09133156c8b3486d8c72191427d4829887e2442273c3170ee90da62a785511f990a5695a82550db1095e14a81f482f316f42b840cb9052032a087c4370af621b2065c0cb021e2e220b7c1ff03fa379a087c10f1b4a043c1ef82e102de3c3c78e8f5516e637a40fe81b1240222ec35c8a711ed905be170806d1e1e0da478e816f09d22cfc45d920115d606c20b7c65d0932127c44c410f821e0b847878f1d02de37a40fe81b124022bb445d416f801e008c55c410f904a05e45b38ab700da0b8432e865b02de139c24f849904ae10dc219800117aa2c5c1e4810e84af095c5758f1c82df01b41ef867505c219745e482fb07920cfc1a1816f1136) (ReplayFast.packedGroup 6 0x194c3248163004a00cc0618c8b015a02a2061c03302c60094360812707ba191c2e981a5033e0f3c1de80c3088e03540068277054e132437686ef0906492433388bd06961ff416e8861038a096c68840c380de058a019c033033e068c0b1802502720bf409d85410af61b0409385d3034a033400180671912030c59a80d88187194c324827703ba215c8d691e7082a25f421b80c3186a12946c040cd804a06940cf844705720352019c163004a049c1ee80e90c8e34bc0668c7d00ce0ebc0cb8bb3188e00cc69640cd8c8e049c0b1802507ba174c1e783bd083e0a9c066806f0309033613b86c10992033437686ef090649240068667117a0d2c3fe82dd10c2071412d8d0a883f067c01281a500de034a208c8b5117a46441fdc7fd1679058e07483cf077a191c1528cd10c820ef40cf91b90fba194c09388850d820f7432385d30c9e0f2c0d281a10c92068c0b1816506961044516813d251a488417e84c311ca133c924827b083e352c6238c7d0ea626d41fd84bf173a1e4a472cd2f0d4f27fc92944c38d8206943ae8d2f1916315413d80e1138d10463608127033e068432981a30af61d74697925304f6219c435919103ba479c17e897d027247b424f898b00020f3464541638c820ef40cf91b90fba194c09388850d82174c32481a30006001c034816302760b742bd854105c2130c25f8411138615e461a89b50eba3152208c5d30c9e069432981a3086e11ac234805b044a1a9c0fb86f7146a120c45a88b3235e480420881b11a21130e1e583c50986291447284088987194c26140338c9e194c2058032812306940d08bb301220292019c46b0065270e0d281a3138511260d281a1089228f44eb807d15d110462088cc11686335a208ca35082135f6267838523a611f26bdc67d163535de0fe81d898d330e426b8c6899ff113c4d14c89834a068c02d805d03ee317621b81868ddb19040d2819f0ca613f437680d2987f19fc3b886e38dc61aa250fc19f034633fa503cc3f022631724dac1a5033e262c070882e931706940cf89b5140e262c041899b016e26ba4c5c1a5033e06844c780b71315281e0cf81a1010202cc03f8a1e936b264c03f8a06932706940d089b50106264a61ac3cb078a0f3c1de8c35191610fc6444d1b8e32346a6b4c06f02cd03a632380e8974f09fc34b49a589a209fc4d2499f974e267c6bb41ef842219f40f748618d8208f20eac8611a6d03a60ea80e899ff0c6409c4ba7933e35f42208c4e949f09ec6b64a35946a362467f8d92946b133c26b8da294472b0c4ffd193166507561e283cf00d209c2074ca4f0c9e19040d2819f034607540748025088e061437686ef027204ec18c85a907ba35ea15cc277174d08260cf81a3235e464420b81dd0af60822074c0e9198235a4699827b04aa067c0d082b9164208e215cc0e9198235a4699827b149e36241de8a3f04da06940cf81a310ce46bc8c88b3303b20bf40fb82b918b204f42bd8415007200dc4c142b9834a068c00891e081d309b41e283cf057235a412a8a190ba603a41a589fe940f067c0d08a350162288a15cc49f057209c24e1c01f00b90e461e283cf04e107563208653149e13ec0ea83cf077a0a9c1368255034a06841e281a304e20e4400a80a507ae127c0068d8d23be36246998da31982135c14186bb1586281c4e18867235e104c00f803518b1477e9168cbb13be364a6c6c3cf077a0a9c320865309f60f2c0d283c5034635646b68d291aaa32cc35c8cff050622ac00f8a07138600d46254b09a3be219a527c26d078a0f3c517827093772c244dd80b3149d35ee13683c5079e199c138867307212d7e1e583c5079e0ef413f82831a5127a635d8b5e905b06940cf882d13d133fe26684d11975317e6bd823c94a32c9c11f49f984f62b1a4f8c4d7082d06160d2819f030910a63208653085219fc281481d994e044c6634579834a067c40e40ed87b603b2050c4f1054d0246136809107be27e4050864f0c9227c452885470a9215e400682f5026e0b6a528c3df0bca0e424f8cdad022633fa4cfc9f118be10fc6c6481d94a220744df80b7133d20760d2819f103909b61e283cf04d948b69168cd7195e48be13e84cd152948b626789df152a09ec6a14937834a068c00f89368fe700b43f94d918cda3642076c01d01d948763018572a42f326467c520d85da0b6a905c66b0d5d48260f382daa40f47dc0fa83a303d5481617a86710e8d480e21e9308a3fb12948e851838732460a8fdc01911b21a440e74273862e09cc23d4b9f8d0e2e7a3d3c07301b9135626a847b106a0bd43d3854489ab1e5426a8b12a3f3135c37051f783e60b140fa51a38f86234c28887c6a30f170c2e48544978b461c8d185c1178946062df9180a3eb0b440884a918cda2a428f9c39d072e0b7a8f8c025027d47b600f8138a3d30f6c98b51e3858e1bda8f0c01f00b5425633981ca9ab717e416e4d03858e093a675c52d21290996035826504992d2e130821d0395157e17a855e921f0b2c681487b9ab6044c675473d859a0b440e346d1826a05a22fcc37b0d6516d61bd885c8a23159c2a3432983fe10f448785f908262444288889d114e46bc2f7920111be49040d8869d03b607641b283290b6a1ca408f82e910f621f45a588050e7a157436891dd8a6e24ca570c33715c1243633180091219))) (q (ReplayFast.packedGroup 6 0x30c6ac8d3318b2033468a40c3894a030a08ac1a51aa234b46278d0f019b09ec05940c3879e0f2c11581a50186342c6218d0d04f603844e040c3879606941e283cf077a030c6948c4b03fa03844d540c384b621ba054c3cf079608ac324865300f612fc0748c39195632bc6598cc1196e096c0fe84a514ed029604180910066067c0d080a9195632cc6608cb704b6129405289368153068c0cf8083003e04ec01983cf077a191c15286490ca601ec25f80e90c82068403e84fd0832270c052c00302cd02463238091010603a40198a050c9e06940cf81a10ca619241e783bd0346029400f91ed0022270c02d822502760bf421b918103ee11a416b8127039e49e405480c3015e0a94416807d1b3e176464940c3993606940cf881d01b209dc69f81d710ae4bc46cf88631b010296019819f0342059c04180e9006628141e5819f079e068c001800702720b5c0e781c70cda08ba048c08301d200cc502819f0342068c00c8673039e0b5c048813881431b04267827b24a608244334091800e059a041c0770066286201ac1fd04023472019c1a5033e0f3c1de8647006600d40128073088e028406a4035806a179401940358346067c01a857b027600b409e83191b5a02440418d730b063552048ccdf0b0632ea041c1a3033e15ec09d802d000e04f418c82fd0c8e06840b2834b0106160c0898d0681071afc4724035879e0ef432382a50c9e19041e581a5033e06841e28649034600d40008a2d143e04e42d482fd010624d4008800f0ae209ac06180911aba331c62b8cf71a3209ec12d8adb1402048c515409180060f2c1e283cf077a044c04892728107067c0d18035000204e417e864f143e190451685a90066191c1e581a503420f1432483cf077a020c34f80150ae207541e783cb0456000c1de82a5140e03340488cf71a3207f4052827b198d02960d081a314fe27f40918a268123067c0d0816506960242041c647006600d40008a1f0c9e190451685a90186067c0d1813905fa000c1e783bd054a068406680a5187209ec59981650696020a066c0030ba619040cf81a1077a35cc0b287dd069625e46b686c30d0213a437d40a5833e00d400183cf077a191c15281a116420292059c0e104b626ba052c19f0346000409c8a1f079606940d083c5079e0ef40528cc718ae09ec0708983131e26744de88af139a045c08a8619072620f40c440a585fa02460898ca704f62ccc041c6bf236900d632380350185010e12d8332806b191c01981a30c9e19040cf803505fa06dc8f6813d0b4e04e452583cf077a0a940038083103a0b7c1a580431896315404884170992058c6344091914246a435f92528087191c01981a30c9e19040cf803505fa06dc8f6813d0b4e04e452583cf077a0a940038083103a06941e2865300863554645827b01c202944df846b08e219e404883ad1382123c138898a814b06941e783bd054a068c4c1800701060f2c21b80a5007202cc11789a88087191c01981a30c9e19040cf803505fa06dc8f6813d0b4e04e452583cf077a0a940038083103a010c20b84150992135c21b80a50882058c0598db880870bf40d1864f0c82067c0db8033079e0ef432382a5149604f42d391ed0272001c041874b034a229c92080cd01c2010c21b80a5088202cc6b1827b03b200e44c140cd9926044c63a40439142205c44e880b01c200ec01e833103a602e405d8617071e06240218302806b191c019819f034600d418c8a4b143e1fcc8f680cd1039058e32983cf0d8619fc24c86f502e61c42066c3cf077a0a9400380830c9e0f1432980cd08d611c433c83ad01221b0c2478271038a01f45af8c9e819b0f3c1de82a5019a02940c2840502c6121433f81c516be293c6a141c5834a067c4dd418587960f1448a416387b6199c2458404816719e4335809108090296003808307b602944cf8429091e02cc33340cd834a067c4e88b070162296a059c3cb078a20e433682fa814b0f141e78579133e30d433c809104e201f2048c48b02e5020e1ed864f034a0684329869f079a2ecc048846b04da121424581c3196e15e43338679133d00d61e783bd0c8e0a9401983db0c9e19040d2819f0342194c0d181b7010601b434f80a5001a48840488485005a04dc6a88d2d196e313c235860b04f615e401a89c681070e440d1864f0c82067c0db83cf077a191c152803307b606940d080b3195e31f40668485092200349108137188e03844ca89b70106278a066c3db0c8e06940cf807d091a00349108137188e0334070894913cd02ce0d1864f0c82067c0db8033016647a203ec1a5033e06844c5882f02c62b5c03e8a3282c702c405a8a6681670f3c1de8647054a00cc0d2819f034200b400f8137016632cc6408c4b019a03844a48995136e279c041848513c502ce0598cd0819b06940d08a37138e01f456e40b3834a067c0d0827b146e294c4e38add016601f44678c8a8067190432480330bcd030e69b811319cd02b60898c928067367c09380e90c8e174c1e581a5033e0f1432983cf077a068c0198d551a5202b444282a51966133c061847d1afa22d42bd91af232204f409d841305fa007c0ed8c4b006e00e44c340c3834a068424f898b01523202056c3bd07960f1432383cf1a52049c6aa819f0346009409d81390af60bf403780cc8067049c07481a50342) (q (ReplayFast.packedGroup 6 0x16336800524f5266e1ec91d493330e540e781cd067208224cac6791631264e14581ec876f0edc1e182a4931f133c209433785ba0cdc16f458b8a8e15142ed858b036d189e2f284b5095e12cc03b8561036e26343138a3a931b05b40b3837510bd06d64f484d7036908be16282a5077208ba4c5c7130ef635124c3c25b10c1260e13e8dba915b134435c84a508fd0cde19b8a470d2a22b402049818d122af22d1c6811aca4ae422685a283c711040f18a8c80cb080c032464f888e193c06e431b91de0c6c1d18cf892ff24d432c4949899e1e9249bd2f5036124d68d692f1082a24762bd8c7f07d124562e991fe921b10fc0fe89e491eb13346da8c2480a346b4978841300a20f9a46ec43d11b901164998bd1235e0112472c87107ce23762228e4291a309fc8d543bd8bca0ef42a441a18b3e068424941a38b3a068a467ccef0e61226632c844117150ef632e85e500ee0ef205ac1d9016a00f20d1c1a30a91222e00080070be612d4264849b082619745d448858a8a176c0ea487f8a920ef61de854690ef0c543aa487585ba18c4020486585a60ce40d54831803e47a2079d31d01e520be0038001015520b61db83c30555207695482c3076e0aaa404c61d0a011fde1d287dc8fdf125424b865d000610221a3c66b19fe486c1d58001068e2c9459843d587aa2fea3e0c2d523c51e0622f89a282934bb40a4418b8712062a3b3c16502d201dc2f345cf8dfe4b921a4c5cf06921e4a3a9c7670c4a1f7239bc39b0fb91c962cb85488bd717ac3e046ef9e36371483446ed83ea47dc4f682df0dab0dc41cb81aa879b19f401583150cd209ac1e6866681e31c7407844298e3a10a21e3c019005e1a240f88abd11b242541ce83c68d4b15840db46a38cba198459441eb8d8612d40f54691899a09f492446538e3621cc60b43b58ad20ed2327c52123e919261e183b704a2093436282ac8c8f063409c46419ef208047c245a38b4606da31fcdef0226384230bc1ff1be118467068aeb1c15182e2e28ba489c313840db45ed8a36029a2bcc9cf204641342ad8f828aa7319c85485531f4115ae5ec90ae8abf15ac2af8bdd113115ae88091110aa63eea2afcfbb17ba3f72289c25b1d4113a60c6816489c7234444544c38d121fbc40f861d036d04ee30e85fb0ac20adc0db81c716a5049e09d81410b92049a25fc025031a04ea258d1b90b3e05dc0b0854882b300940ac449d84b606ca248c67b005a27bc203859d1596187440f85dd036d0dfe1aa837e891f1adc5c1448d8d6e13448ce8482842f084c10b81aa890b146c22d840488fb188c202851b078911a62b483ca8117008c1ec800f016e0894045844988b2008c02f44298bb247ba20fc27b168d0f2e1e58544883748fc0ec40db8402036a20cc1131ef500ce01986d487ab00cc2af43cf80663e9a1e6c03312190f2e0198724878f00cc65a428980660a221e2c0330fed0efe0198c0c877b00cc24e43b580663dca1c8c0330a250e3e0198ae0871700cc8fd436d806620c21b5c033240d0016019800486cf00cc46e433380660f5215bc03309c50a1e01984b0850300cc2b542678066099a136c033050d09ae019891c846300cc352422d806621d2104c0330d2107ae019887e808300cc02041d780660efa0eac0330715071e019836c838b00cc15b41b7806608c20d5c03303d506962a791d0834700b4019865b086a187440f85450f022c0a0d0c65b00560c840f987750d460d1c39b85c70f2d06562578195033f000c24c4195889612bc24c8405000e2faa0c2c073076905ce037819119c1058e32b8876821b04344048d0282b3063454081458276049e19d815481d700cc00984510b3a10bc219865b01d64a5c20383d10a36158460741238b3217842a441158cf6497a075c65b08361012074c67302b1039600980ec819b19ec58d40c38bb2120205bc011152102ce12d823c815b01cc47a40a9894a25f2052d225158502861a5897881230d2c199408385061a5a03fd201234101f63628b22806718fc019403983fa06c201ad23d03b900ce019864f0c82067c32983c70c8e00d463e8c750072322c09380ac807300d40418c8f190200cc502834b014200e46384035806600d401cc19f034235a201ac083012203a40198a0506960f2c0cf81a1079e0ef40d180a5015200d461c8cab1966191c12d86c1054a08ac657823f03fa219453c8a49144a27ec53a92010c2217b413c811706ce06aa01ac0a90122020c0748033079606940cf819503420f141e783bd0346191c152822b006a30bc6948c4b1a1a07f407089ad131a25fc4cc89a9134e17b41b5861105620a040728189028a2ce201ac3cf01220f2c054864704560ef415280a500fa020c0748033140a0d2c0d281a300fe342c62180a104f6038468889a9130600e401a844f137d01fe36081a5033e068412d823f10d6219440992010166311c13d89af149a28ac03f80ea8167096c32081a5033e194c0d180e101662a94546899b1302269c05b827b093e264c69d803909fa113c22440a980fa02441e581a5079e068c00f80131386016c23186470459029603e8091010603a40d283cf077a35646608d150c8e096c1528d3304f602cc5638c591b36004c23189c280fb01ec048808301d200cc502834b034a194c32483cf077a12fc32382a5014a02a403e84c9022a) (ReplayFast.packedGroup 6 0x300a683c5450a660aca681d241109a2af267bc3bd0566044c5fb4cef9cc619a472f4ce79dbe19a476c4cdb80560c5466d4ce183660b843504bcb8cba01d45e5862899bf009c4f64cdb8cb628f2501c02501b9046e08b811b14051b5619f86d499af014c8f640418682010266ac34102a9334e19c833f05b5334638c8b6886770cec1a082da966748545994cc787b6498a662c4d104fe4922660c77b0e2635d265dc5831f1932de54985c5196b13bc0db444d889a16242194cb38402365a657c4b5015932ae38a9166994f12ec2014c9f91fe1b7a64dc84d1a55324e0be84bc991f46a462d47e78d5e1f9c3544c8b8402369a644cd530d512f8e6448be31e2d32266e5827b04fe41e245fc5db036d1dd63c389950eea0e8445f47438e861d242e38d088b2300b42c88140990311041008a8591c62a1263fc1fd126d31f6384877e8ca3188c3284c759cde096c78543d386420f4a261c5fb04d2130a380c70116d91e5e01686710cb60c6457a82db0b4e1dd421582ed0f2d31c610181b08c9f00943274c3f8cba30fa634c66919a9319e35c91d8918310f446041498b6e0522078c6bd01e105ce31e8172978b0c5c5e2415f8052057a3d9c6b70f652c2e0098b0a898700bc2614c5f86b2461226ac9ad09a90e2e339838a961b1aec58642cb867e0b2a064c62b0191279600f89e4933b19a44ce4993804e264a62dc6bb19b531661ed8d4097bf1a045ef4c57802e3baa5a5c01116951f161a887c488df00442374c558cd2331256bc4f715ad234e1bb88d2934f17f44d3429f8d060a7a61dc6bb1875313e38c8cd298971e1c334874106fa3312312c7750c4a1dc2623c1ab04ce087c074413f80560c5409f44858cf612124cfc4050cf2267c4fb87870c7a351c9054c438b8206da2bbc6810aed30e61d1839d027130d6787825b1ce530be31186250df5309612d8f2c968b2d147b64c178a3e14022c7c623036e163c27d4be397c63cf2607c5bf0a5606da606c5c302712fae7de827d1f412f8e13e8f2297bb1b0462f4b3981aa13e459c4bb3822639525d4c54f240517262e4813e974b413c0898f8c97172a8c8254b8384b6115a5afcf551e7612947394b539f0e096c7444b3989ca06da320d215120116ce1cb804085970b2c94a432d8b660cb43204b35858e06aa594c4d7174d2b3626b8acc96432e2c0de4b19943e17840db4b0b88c204b42e4805c96130c640bb859f151e2c1a376c47b062e1a1c3764b0785b615242a287730eee19e441a462980ea0d6c448887504a10c7601683d9063205dc34286290ccd0c3618e830d03552c0e17782f303552bf60078da895d72ba482484b10e32416a574c1131f0d1ece38c87b295c31adc66d827f20f6219a022c43d0089069625281a4956b0bbc55a4add888236d40de4adb86b60cda3c0c5c70f012b5e0148c5a846f06a411b89e09597226c426889323222af60ed8a91953606c2546cab725e64682541c27b238a2b0a53fc02f0d1207c21b3c02b06cd115e6cb919313050d1e33d844f0cd61aa422b87890b8e0d1a4dac9b5143529e626b8da70506214c49186de890b113c2424a778f521b8246ac7af0dc123062098911235e4772388c00308d319bc234432d83fa080c7cb4149824a0cb42ae814911a903261ec83db019213f231bc1132209185e5c990228b6737f430b8dee8ad7143c2564553873e06aa256c5ef0b6618dc46084ac8a5b154c2b590d285ab14b416a87110cee1c3a53ac01906cd29c601583151479299e0ea8404923f0b9455381ff14e2247a52dc8b5235e2d22529c4af036d293e21e868e949b07fc49b477385be1dd43b9867f151d0b4e0008321138d08ae3c3865d0cc227dc35782d30455292638e88ba947b1bb416d4a378bbe18f431c85490c4636920cac4db032928d65fd8d09240928ce3ba8771073633624f6d1f703ea27b436a4a2d87922c94330865d0d460b4c3574a2b8b3a00b4513c1270a89289638a8e36943f15242a38a198b2a281e2b281b6940b1c4c6778aa6940319743a349ff803233fa4fec65b0e8d27ee28e852b01a9267e94b89f70a4a0a0239cc65b0eea1ce416d491d887a247457344858cd610cc21884850cd6267a075c02301d5279e29283c493cb16340a8813e93c7173c30389d093af489c25a806d0cba12624e8c5cf10320dd61ba86b288531af421449cf8a2a17e20f5c06d03d527360128196938f04fc239877489c313cc27049c38d7a27062678428937f1fd413849bd84f62c2492946a785b60b741a582fd0d4d26ee0138d6a820b06ac08280a2936f10f460b49af9502164e09c859302a91f864108be315011f6e0d58267043e072a316c71d0e3245ba146c3150519139e38a871d22090a364d68a5509ce0a3436a82da89cf0e9427386870fc2189431688a889cf26bc1d289ad0fbe33643ed863b062e139c3f88bfb0f2d26d65858416935f0e944d682670b72010416c83170fb526b6182920c93570bb402049a98c964a12381c6b90e051a6635c8698886b15242a28435103e18742fd8269036d18a634284350eee18a41cd86eb0fbd062e38c8dbc81df03bc8db818a871f0dc41c749a78c3a146c0db49a38b961e4a4cfc6230789206e335801315fa2a0c40d89b30b7a180c3118485036d10b6227867b0cd6166c219842d000233fc09d8548933b1e1c66286050e85)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34ee4fe8d3b0e810f8e01283e29a8b15242a285e10d4904460098b7a80930b442938097009204426a1c023085d34ee1be87c696db0de413847819662294c000878094bb000459847ef80262972030c01f00c112562de8a0684eb08c4127872d077609d2213c5890b2a12cc3f784270cba12523f7c58909b6286445f8546892b16542c484b3084e198424a844b1a762db224ac5950b1212cc50c88bf0fdd109e0ca88bf092910860368017001a109c21089770cba315a6a0ced104b6412269fc017198d08b600a8cc684130cdc669835106ae08241164d3b800210122ffc66f196217fc5044ca7836e18cc653866b08e1329e00b8565194d18ce2b286329a6f191432585731a5f112c94b8401000234ba699c343164934be28d8b6c94a719ec227866b1911117622e81b6896712cc529419f8802102428e819e9a5b4b94037882101aa0b1c6c54d2b893e03c2694c45d0809296e52d89969a3b0634037881902ca0b641bd89b889871a242a284c30a910fee92083fa872301dc2f28390925b0d2c496436d80ee0db268cc6c307b62e1a68ac6bf219d31064ec882a917f177c45f4887910e1fdc3ee86f507763102688c525098d343638b8ff69a134404683c1131f75340e8548cf782263e8234dc2010d35309661a8e69184a3c0a677c6c31645328613d81b8930709f48ca898298c3082c10681aa94a3113c56b426b862a09aa44ac3eb25ee225417091a914a1300e25c801725592fb694b921d08092f6e1ab81aa957b13c44104a938b060e121b1c6b906c52756389871b2209264e389862c910b43a43f5c1131f651f3632e874509f61f3444285468f9b2a4c2e281b68bd31c5438c8ee6850b0a141a881aa888b188c06a40bf817e17a45f6844518c11e5e1a182fa898700bc2614675909a49040ff8a91120115be3e6888c895722ec495920124822af21fbc7190d7a24aa1f2c5df0bb61a942a2422986320f9205fc0bf0d1a069c3cb871f0cea08a432f8bcb1d5615bc2558e7300524adc00983f71bb23a2456b820323423b744268b68895715bc5e58eab095602fa394c1ff04f6484a2b7c7150f2d12ae66d8ea103fe09ec35f9212817f275466d80bf1d41060663881811575052e2a7814a8453336c1144489840611042b78aba84533a8475f8c030912240442b91ad25e208a448e8c0309122404427920103fe264c8d08e888453300c24484ab13263b4438b8c03091229341148d988957240442788df2402215c978924103fe2f6c21e8d7903620fa434d869d0fd61ca46508ed5095614c44954ce783ba325e26486d6980b01e443f44898912300e7508ed90cd602fc75b448989123a824f2c7150d7e22ea244c2fd03fe3afc16d848905c246b40d888472322076413b8bcb0fc23aac13d8e728957226c453843d08261054438847907d2184c28484ab0bde16ac60249d59db219ac75b479793262f6c76f44899096215c55e40bf817e339a11bc2fd1a9d08a65e58eab05c20b6c16e82fd069608dc07140bf888a17a40d38ed917b63b7c1ef80bf0912376400f8e890ab61e5c17e89e505be0b6c5a083710af60bec19d8229231e0d0c984843700c61ac40c68cea8f2f2f6c76f87150f2d1fce8c38b408f2f0ef45e58ec9116e3aac3d28933166613248c88e7303ba1b5e13b8820891311142f481fd0912152c2a2857b152e340c4534489887e11142f481fd1805111667384451bb2007c2448ebf087a2f6c1ef868d0cea11146ec80111dbe3a242ad8911077a31ac76484cf1ce512262058cee888b2f6c76f8201088a122442b884f235a4bc446f8a6b0d9e1a742a58ed10ef6151448e8ee10b363afa244c44504022f6c1ef868d0cea3b7c0dc8e8913aa1a3c77088930f2e46bc40688e31d7e2ae401e869b0dae02d424443e58fe60f9464b4bdb97b633be05f8ce79d12044c7684c018a964c225edcbdb1da23004630ccdb1d412f6e38f82b317b6480c2a88e8897b7336c75085330e3e0acc5ed81ff186710f4601cacb07d130065ed871f05662fa60ff8d031596229c48e499397d23b7a05fc1a31d7d001e003800300c2016c05f82c70ef91b8e32e86e28427084c4c9408d84620d5c04645b58a8e0b742da816a97fb0ef462c49dd89ae277462d4bf78e321afc5994bef899e1d3a5b9cb9d141215ec2e9875c952b044c74345e99db219b474b45558aaa10ec1f442b3952a339c1598c0100d62fdc6198bfd19b617a46018d1519dd0ace68482b318c209ec5f78cef152a2dcc6734bef97ee30cc5fe8d1103fa49040ec4b67806e02ea54ac2b318c233dc5f78b6717fa129454a8bcb1802096c6838c33004633bc55288131a392a5668c8cdb18060acc630827b1529341e1598c6119ee2fbc5b384a5099e341c5508d189a0f33dc5f782b318c2133c5b388b5116646bc8e6841707d615ec2a58d06952b33dc5f78b67094a0acc6308bfd0cb61b0412d8987152a21ac267894318650ace684865f1a1a33bc1d78ce70566346468ec86b109633dc5f78bfd0d8223e612d88f8856733dc5f7865f075e339c5b384a525e2479c1f5854b179630044be85d31736151c1594d1997963002686cd1918662fde5fb81131a1934665fe8d1583fa340c688cb67087e33dc5f788a7113611e454b83e9125615ec2a585310a8a0aca687c34b066d34360d182b29a17003c6634d0999b6) (ReplayFast.packedGroup 6 0x77e33c81dea3bb19ac2004ce989ae0a0c67451d984f607fc35391b305c2493a8ebc6c11679475638d87171eed474e17e82e1126d474612d8b04a38b15442a78fd6a37319ac22f8c56a36f14546f2409fa5ca027c2e7519d805a331a4bbc4d7128225da8cad095044d1cae12d872a8d37110434d5193887e01424bbc86b10ae25da8c6c27d1b860fd454f518587ea46aa59ec85710d62cf28c0c3af1be935760fe8a8c996f212c42b8d5c94630b841134a23944600fa514c25b0471288e4068847007102d60fe8ab9087e02d211cc27b04711cae511872b160908e6525817705c20d2c0d99223047125de35d8b3c911309f435d9212838f28c432d8889002e12d44bb81c7145128c6036865b1112489c4bb8a31196d29865308226a2e73b4c86889f91ec1115e0fe845694c30b8453051338d7609f4577511d8046342a84ac2e10d4d35d635d825b1aea06ca833c4b1217d2a6e00f8d0a93f3096c4fc418783fe11040c08a9b030d1db6266876ca0b70d2c0ff8aff95fe0b7a7d3c28309193dee8f388c89ee709dc6654f1b84ee2e563508b9519953bae42291a091eb110447a4ee7805a101c2ce85d30a8a47bc2a58cad899232b46c24d9f899a367a44ac6c104b6129444a4163899a058a734c2831435382e1778dcb860e0b6a545c43f15722a2c44e4dc58d722f926dec5691ae536ee1fd892a82c7058c2a58d729307096c50a40919306096c17e809114292f4e3c98bd306860b6a6dcd1ad23ce21225cbcb970379080e3bd82030d3936d6268842891ab1af449587fd126623fc13f8c5b185a134446a4dad86962a740d847b98d7a1ee44644da585fa313a6d1c4cd08512f96266865923de46b45f24d9f887a1b0459bc413122222842a59229166e151a639d18f05f51fbe4268c728edf0ed438887ee8c3f187c3b7428185fa0a026cdc4b90809364e5d783849b1b005c6d44d8b80e247024cdc81b089e18923d1ca3305bd0fbe3c383ef0f451bae2ec854287df266c1f785a70dd626523d1c3ef0b4e1e8a2a1c65925e2487c36791ef081a367218ec3190b4e2bd42a1831c83a7074c0d84d89887e2a2a39cc177063228ca114c2290b4e0c6439c831c903f207c981490583fe2584427918d24020d2c48292109b0313343d04ce991fe33a2695c43718a92eb66958558868f08044f041e1875607841a38bac9afb13343a7472b85fa024223ec01300461cac228847d086108de11b80909af307f44754d75a44648626b9c5470a8a174c2bd8c668b37166c5ce4763a6261d8a6b6c1ff07ee27844268a909ad71af447888cb0bb2160c329853f07c203c262acc55086135a62528942999f26cc62ac4c90851284635e827d099a0d8c50887ab0f621b8440188c89423133413e86bd0d2209043d48a1086c709f435e91ab23de1ebc1b1488f80d6223a452c00f11493116252887096fb09f45be4ac1958207725bec1dd099a2b06560885296cb12945de486983fe12aa3b1c76302e91ba60ff8acb10e1168621b8db681230b6c16f82e10121114e43491aa861b07f44f0428185c231fa135c4410ca50866015826a842b1e1c3358687005e2df437484530432168410a830d0502312a53fcccf11451ba60178b6b14fe1ba41d5430d8d0e0c340d58b650ea92e2649588bb1b0a213446f854b171206c261fc1b105c2315254cc68723ad1f7e2c18a968e032c0c16e443380261a14228802308661c042d083c48c4b19e41eb8787107208ac90583b9067218943b88c3f0fbd12162278af48453169c114831c889300b4242441b80320f52060c4d70506106a045c011044a26cc0458a99089203046754ba98b062ea2481c6cf120631126b2c01107a9052e21f814a9ac707f449988bb232248046aec1db153600e2535c66d104d1fc64d683150d4207b416f47358ce20bd45fd82dd11a61d0a2d9d2e3156d131601588ec841f311439a81b083db083c01084c50b6607b20f7c1ef0b661fc24ecc67d14e105d68d79191082a05d40ed459b8b3616542c4866f0ad217fc69781b6837329ac4ec81b8856f0adc21744358b3a00b421a4d59862a2fea4cdc669133522961ec88a495ef2d242668af688c3158c2c542438506090a22ec46108b934a6694849496132c242a44d5580421bb2609c4cd04fa304a53dc59d17391d464539241113a237c10089210ea21a72003c027032e084c10b801314f606ac8b98341000d2d1e4ee8b470af6354e0c188a882f315040bc4a399472354c8a684cf2265354e26b84d12239310e30d8c4295a713345694191832203524c1c25b1305354691f81da9a8716340db44ad881a12b429f4c13888248cc0dc4a83862e1a1c0158a3c94cb096c541477d872e0a9a084c1090efa29946a1476f8ede304c3bb4a07805a1674217840708961884503854494cf1674016814094bb29745dc41958896136c0ca849914cd353e7108e5503fe38422c5c58b0bbe151a531c37714c51f362b287cc94cf197420247cd8bca0ef42a48a670be5100e20184090a3a1f3265ac45b0801137e26f8cb49a97352c141827f20cd352e78c827d1e4d2c763658b1c8933000400184990cc210c258ec6ef05062c72404c6390c7615ca3b5c5db1741126e2b0876a828b1b0c24c849b09ba22fa0a0c145028115de2bb8809080d351e01281268d4b180c35247ad9a761e541e083430f59)) (q (ReplayFast.packedGroup 6 0x130c0f084b1092200b43148d4b16621adc599908f229e47648654b338d6e1c646568696966341cc87a90a70d6e476253dc7191305279e01691e89347268c355422fa55208bc07446d18da20b7a2cdc6c1215511362cd844c921f1a042ff45778e321c547bb41e183c215dc2cdc3d505ea004416e840702c228aa2bbc1e1027611d4226c59d005a15145a08b550b8a15dc21741a38e2a446209dc1a3005a167400c80eb0a9204ec1e5444b839a243c0e7442d8d0211320f0c4b103c2478435e8491085a3c547888f0d0e3200b42ce84070a8a174c2a5897906960b741708a051e262e7469d8f04885b07847b881e10d7a166c38c91a51ac648a42ce802d080e15142e9854b0bf617842418d3b099210bc30581b7089611546ef428195f20a0496f41e18b3612440f091e10d7a287c21a84070ba610b482f8b33203910b635e89e7085a07fc8ec90e50506369c9208a76885b1af46df917704f60fec53b41e183c212442cd91e114f61af4216859d005a101c2a285d30a962cc2216c59d005a101c2a285d30a9610b2599c4110e052cc638c8fa71a7640a2216c6bd0e323e9c69d84ab03fe442a0f0d1e1085a1af42cd8491143e0784598905f171a4072598c71513cf24ac1fd886921b910b62cd91e116621af450f89e70e2624ac1fd842d20312cc62cd849123c2287c35e84f389e60bf416f840702c248e2279c4f30e2624cc59989e1232207fc90790d889e71c642794a1f886a27be330862893cf11d480d8d950f630fec1fb44f3966627840ff90da83c3439c8bf827b09a20d8c7bd8a770f621ff492940cd83c213cc066844f00021b945f348378e321c5487346a58e322cc2226c3b5089a287a2ffc9ef106e2cea216c4d10105045621681e10bfe045428f86a489e7078467f84f30e0e279a279c1e10e0e13ca53bc4d1117a242453b87028b372c642cd4b8d8e2a23525b5c8b10f8a06aa4e5c35b00ea033c3e289ca96631c548be4a0784fe2a7a34cc34b23f5166e25884910d32281c60b8b6b0b13166c3378ba1173a15a42c487ac940f10d433084070d3217843148b308d333b9c20385d3086a1a0435e859d0a8a152c8fe8a07171a198401683d9145e18a428a926f180a34a4093818302c20b741708bb71c4a09fc34c4ee78d7a3b9a6b5c6c50c512cc621a86810d7a16742a284070bf6174c01684b123de46942648923085e182c0db844b166134ee65691ee9a531c648374b319e2e2cc48314c178e2a1c648514c058e32402a5c6c7191e412dae38c907c940f1c64751494384ee1a5a3ffc4a5128504ee09d8561140e050237cc6850869123637c827f0af61ffc2464b31a0fa269483c4a5d802a0f52045c3d900460044045800c934b1afc4d24a53802634a250cc71b1ad5266e0128d2c8aef16742bb47758cf21dd2216c42708591f3600b87cc8f03196c69d45ff8c961e021f7c5690bfd0a4633d83ee842b08544cd41e18cf607820cfc4af033d0a16148828493cf158450c46e38cee1b8a3b9c7730a91071e00b81c6863b19ec18e41798bf605e2210c3d90841264e3a58992933f1b1c602479387ba4972328c51d0ca1065625781948dab0b1436a40c98a420322349c6bb0d251656334899e85a71a1c16940958d8a0252216c42d0cf617340f085950f251736335867b076a17323c9c7930002305c5b54793889e19ac4f38bb88d4b19ec0f08a53171a0f243c944f39662045452e800109e61a9467f526f89222c6484d4ae185f60de43244629a5be18a41ce8890943f2f7c50f46f989a21be41fa8ae0a4db0d645814b198d1229c237cc6c1141e1be44d24a1f9632177450f4d2f85e62642533d02915c240b241bc02d01d61134533862b106d2e862ee851095eb1a8c37a87f70de120de0e285dd174117365988b6b0ad2165469785008b4f0f6497285a715ea12fc02785cd02b115b60898f7e82bf1c5c83040958d020f640af84f715ae01c414d8029106e035c1278529009602542b6526b8e264132934cb0305b532560c191ec9923324464a929298bb0bf462e5181a30239fa933ce87075e37f211bc25b046e497a1bfc9fb1a5902760c6837f02ca02744e95265923206c2931c06f24552c9e1708b272315497e8d288bb2352480447c525b83fe23aa4a1c9430cb149662668538a4af077c5a889f4a4ab0ebc4f15251822637da926c2fd0fc134b60c68d2ca49715ec17e8a80a493044c6f94539926647bc8d78539082d2d4e5a98a14a48f044c7da4b15a322480458a5245966e2ffe21f8e3297cb1ae40b18be48aaf155c5ff52439c5a481e9038cb783fa32da91fd199235a2ae24eac9d5220d074e17e82df05b60d2c17081d323552efe0fb85a0912b22545df923e94c309f4530522b87ae48aa91fc6c11e3e22cc45e92010ffa23e291ec66908c6004c4cf52359bb6206c77848a59de222946ed523388161b2c26b82a9055e2572918c1131f5127ce1eb89f2a45b272c0b64a9395261c6c439522582263f22911c1131f4548760898fb0a437044c7d543fd8cf20ff290cc1131f4948360898fd4a41705dc86544898ef6122259bc4cd0d722cda903c43f126947fe0358c9aa3f71b0412051e38af6289a8f0c681086903066d380c110ae15ec8f38549132b174c3814771a1f61c4c87e43fd8f0e26541fe8770a3af147c27e4f7b9ef6475a8efc1ff22b9) (q (ReplayFast.packedGroup 6 0x9f435d840b1b623c244e6818d00de26342e985dd1a360d2c16e85f902c92d9e4248b6704e71bb423d82730d0e0c5c1da87970f452d9e25d9045191a2ca47844849974a21248248dc700260f5c9728907920e05dc1a58cc5124f1764348490782263292424cba51ba221245d28e112002304c82389070bc6413a483c27d099a2df450d89b505fa241c484857b235a09749208a810826365c5b38f0a9093336c541802b1c2229b46468e95099a1aec785892704fe038400188489ba32e946e88e138226384a662ccc51e011be603486f89c2737bc7bc8c131f0a35f42f18f8c9ba3371c5d24cc58bb233126e3c113150632966be8f8c991b0c540c68a81234e485a5d2c4bb174a40ea445c67911152e9625d8cbc96a7135c13f89b494bf36f480848498176205c91d88a1116a21224c6c3d713c60634037898d13a21004322886d1335290e7078d7d1c3528ce337864b08be28563c68c88941f160c50749298f92290a493d04b209e249c78544bb89760f5c03b893b167632341e6c67d150e00ac18a83cd125207d48fb882d05560bec1ac82d89253009c5438315031a329454044bb881611d43a885e309751f9e33c866b0026118c2ac923d0fce1e245f6488b85be1ce63c38a328bc719e439c8a4b02ee1e2c3c38a5e89772cec20584750ea219ac3518ba5125206fc8dc8c5708b6273438c8d3f097606dc2f18873111524a63518b8b0d462e9466e871912522d4c7bc49299252044c80049298e32044c6a08a14924f135c13f89b51436160c4838e9504ba27cc05d80e11c211d9664c82fd0eca249c49491ad2482339c20b4c99804a063416d8a8102720bbc64c4dbf89ae0a0c4da4db187f624246d0c4d71cd11a8e205847500ee130c2f28a2b17ce151c2a48a090ea2159431384970c46140c0ea851f143e1a8a692c4d7199932365f38a83174a2f9c6468be700ee0f6c49d863f0882194c824440380da100a5f3c39114e11d463a88be71a4a35ac35f90109b2b1ad43144d6f80ea27ca5f3cbe70ea134ee2c28f8c991b32348234be797ce2ba6574904899bb10648094be78d6a130a59dc6bf0d6e40623a8cb3b0ea240bc6908f7f022640c23a8cb3b19ba1d44598ccbd20751d4681e8751204210f45f38b308ea3275c7ff8751125640f45848e0f1a7604447844d3b87f635ac8084751a07a275c38990430ede2e74707857b08821d4455d4cdd95d23372694c0732381126e24d814488c31b0c036885110fe118445f4d218d86130a67fc43d16632cc40cc4cdd8d86130c8244b3b92ee2cec65ec1131f01208e22088229677401459d8976995b014432c4b3b967632360898f84935f292c18c8025031a463c4d74b3b967640d438e8c8d205210f40cc91a50ca615ec8d4905f02ee0c6456d834b150240649298f10991b1c7403b8c8d20321b1c4488277162232b2646c077191a32b64f98e16991b1c741008b1104ee09ec788865913c246b49264c8b8226368263cc5511b09310666e83e298431b1c3698891055b0b0c8f982ac96772cec56d841896771c748c64977a00a41244bb9041167646345f3c71913ad2cee8088d6f0c5125de8029049206617942a4857b0a8e152c03b887f133e2f9c6108b3b20a63c344bb90149677310463c902920322cec5734c7992ee35ba620d2031e09308603b85e50a9215ec4cf8547077a100c50486270b6a125c1a584c90c46105c52988a7235e12c49208c2120a63c344ee9014984324cc2bb871922f6322c70d4be78bca15242bd85470a9628ac610902517ce17d47094c21945617942a4857b0a8e152c901902697cf17945dbc54707ba4952515c5e50a8e15242de80770aca189c5154b8d80ee27ca4ebc4b12089100e25a80170f9a100c4eb4b6b87b64882345c68b0ccd2cee8d68b3c96671c645908b31991a3612584cc8112652b163e58f149457137c24b4a1f8b3e2c2225dc01700d212ec65e47578eae233a487ca1b209d1be638184d104fe36c462d464f831a193a2ffc4a5158917ee12d84a513bd17363608b6904fe29da2cec1131fb1162612d823e856f1afc86440cd80ce17f43008c20809f013c2c480cc809f16742a485450bf61674066802907b24b9425f8151009e0ada2c4c18d145513ce38a8ff6889b28b43578cd3035510d62ad91fc885b149c24c4427935a0c3c5b544078e32358a1f2cd631ba10876620892083c31af4692413b8d7a432208ac21d246d03366e380cc81d71a5c88940cd819a04ec22680cd886a0f9421a890f03c2033408a84350df23d6c38c8f091e323d5c35b80eb1ac6378a08ac4070869033621a83e5019a07842138435085a0454066843503c240f42798719048608040758e0e89e7243c82040cd886a0f940f086f922aa10d437c80cd086a243c21a81150df2162450f8ce309e510b633d85fe822b10d41f28b30819b045421680cc822b173408a4b319632078484544278df24112203c6890bfd0f96213819507ca101a248c3370922267a21acdc708691f666908efd0fb1130e2f2807710fd12461a585d312f110d68f081e10b3a12c420384c30ba610d48208f09208a3ffc38c897907ea123a21ac4350cc2167426181e1096212445989159211a45340ff8719095618a463c4b31880e174c2ce84c3092212c40f08b311eb63c647a9871912f21adc82d4b318b3a15142a584350cc2) (ReplayFast.packedGroup 6 0x10f459b40938816039c23a8093055e133435d813108da0aa42588d730fb2109413f848d165e23a480544259e2a1094780446d8126039c266813102b211b42778a71062a19f416f834b0dfe367c786848d20a91bfe5338f0489df167c52b8a9907a60e8c277446d881611d415784cd096235cc53883150d421f6433e82df11ee11b41a5813f0af627747828ddd158a10fc5da409381ce04c404981b507ba0ebc258825f0ba61a44602876c8df3129474b40938262039c0ac80928c7f381c093c43f166d024e6b9802507ba0634972806f0c7e049c2bd8541169220642e788a10696024c8d4844704ee47ea31fc3dd0c2f006c9724425899a09f43488baf136910661f58417093e132424b40f798de125a073c13101ee039c78484b116f9039e07b80e7026212c482283dd075e063403781b51ffe09f412f85d306c3346c1a589d305ba0dec0b2425f87ba10620dac18d062a469c35082df1362084c93682fa81ef039c09880f71536185a07bc0e7153612ec09840e781ee1aec2128e0f087e18fc78484d704fe06d45ea8ab91142205c8d489230176090437080e101ce0d841c48619031220f4944825e8c7f03dc2128131191a3ffc2589045004a383c35d818d0e321f2c7c085b32086478c3b244df8af63002212c13102b2102c26f8be70ea218fc50f840b077a0e442f285490af616642c6828700b21324281851d0a3e105c35486ad1146229c3bc81f7084a49043af8d97201518fe098815909be185e03b85e50a9216d42bd834b13ba3c3a26fc3dd00e6470404f802507ba01cc00d800c813f0f742f2809f0dfd0b4e2cf82d281ef0564810815901ee2a6c35d8131143e40b45f38ffb1b6212ec78240f782b204c450f902d0d762f9c7fd827d1b6203dc78244bb87ba179420cc9e30a8d03de09883dd00e647040ac8a1f205a006c2f280f70a9213242bd89b4813f027c0be8a3b00b2163426f413182622e2a0d6c3af1d2904c620c90130d76056481181ad097611d4098900104fa185c78592330a2a3a5420888ac8c2f133430b88a110a62d24925918882630c54541821b209e411c38c843d0c6a23548d68f0b02622d0a25dc41920261aec0d6840b207618fc800897704fa178c82784bb00ee007c8f48a9b08161c1422284c905fa2b0231fc077003e47a420583151506413c22284bb96523c2a20cc41902b21be46e384bb120e1ae426686170eb2178c31f47599142044c65d8b488df332f420c840b0df22a0c2f187508df306b420581130df21d4454d8f8d0f3a3de42c1870504fa13244da46f9862a007c20591e900ee11147c68b291dd111160c6831b803e47b44a28151008e11142d4404d803e0c8452b8a990d0e1be48fb804d0636063415546f986422a6402691ec89df20b410b41ad9716337427781ad0eb21df437c8e131c211be63ac877d099a10fc55c8d351142129440b91a92452384c74a86f91e151df623a802b0dda1df45218e108efb133455c88a12452248c46485d91e1626948274759899a323430b88a110a62d2455c857b1c0e360c5404617a35248a446485d310320d2c8fd827d0bb24002277c1590c2d12ee7fd9023097605dc1a58926897713343ac41ad96621aec0ac840b09de06b425d877d0ea21ebc7088b1d157222842f18923121d1ebe089879d8bc63de47748f8d0b0636fa3bec6bb09762a0c1e6863f1e162e9c827463f822623047c241ad8d76408c782871d09ae09fc0d6817706962342277c159081632343a887af01ee178c26484ef0eb21df417e879d157218fa3d7c3db25ca056400d479d9146229c212924123124004507900a8977135c785871d09751df6012818d183e2a023accffb04fa06b2382c025031a1e9c1f182c7054e0d641ce8d1c89773c2c6ee8ee9087e31e207bc02507b64b940c680770f4e0f8c04980f70efa05920d6c1ad136a40b21ffc873157106b68118583205905661ff84bb035a40640ac801308d2417482084b120be1c4c360811112923c420acc1ad07fe406425d90410d82102c258905f0fb21d648038159055e3c4415484cf04f63dec3538b2f0ba61e74382854682b34104258905f0eb2401c38c8e1708160634037802502b215142a385990b1a17740db89fb0f4a477458490528f4b149c4d383e28eb3385c6468a711e2219f42678add20a5103e0138c6a87ff06b48258aa3035b12ec3d29011081e404c0d6876f20361c546e241ad8f4a103c80984bb14be406c80886b9099a102c258901d0fb235cc3e5854b0eb23fe40ac82af1e060aa40d6415987ae4b941ff81588eb31a841e682e1140a4052207c7a508310ee62bd840e800f1dbc1eb86a1062a26c417d83b907921d6400382aa8f4b1e9442484bb174a24ec08884cd0ede12c43d7857b0a92174c464869116ce402a49dc3d712761dbc60947af8d762d2463391ad194a09fc4ee87af15ed329678a91991e25304e350831505be26c40ae91a705f52e963b781110d763c248218715174a36ec7ff4ba580421bb45becb292089275e7b991aa8f4b212425887a48d23133446488b523221a441fa91888f4b21244eb8dbd099a1aec5be90610e2a1e92474c6a711d21c163828b2c96fb133435d87190f492d9e45a88ff091a3c0413e8a1a82b315844e6898d0a8205624e3c68700560c842cf89c693af212425d840b16ce3ffc3a8866b13ae)))) (q (q (ReplayFast.packedGroup 6 0x243e4878f2c827711d4360813a932b1c544a4453d8a7a1ae429c498d899e14e24bbc1131bb5251e3c387411896468a48bc733220508c626b8917082643cc88384410d2e08c487f4941975e1db249dd1ef175e2e62494c4d7128218d2493cd5f11ad080e2208202924b1ad4049491789ae2ae20e3c661038d245672d843f2209168e01592c889c313842d14469802e11a2487c6bb1ed9020e0418f88920f446c207c1131f850c6e38a831a8493009c124840e89bf152426f854690c7174c12f47ad887e218a3cac3dd170d1d9612d8e828e7f024c727448b8d6e1cfa1f7c5690a8a15a432d83ef0eca1eb21bec66f0ad228245ce848b196210048d1837d0b7e0f043ca8a0091df122c65a88be90574b8c41548e98dfa1ab2468c71b0e2e44fa456c6a106960b8445648c98d823402451c92b109a2954350834b05c2228a456c92b109a228e0d881f713ad21562a18849810640d241ec0c10a871a0c538415f8e36057a23bd1990a864bc429c847717351fe692c853d8a7614f463344fb8d8240fa222c08320950f4e3318a708093012468943218d7e497a149c6bd0d6e451211ac86d083905ce30e8172809b0134046c07105260c5466582352412198419f808c809b2c64026431d81062a8a18dc2e51441013618d84450ff20132185c21b228101364dd806f004e06341858321153201341e9821719ae169406a84fb10da146c2f38b4d063911160378c8d062a11144a38a70905b17f42f3480381ea003c02d480182263f3a3d7cc9f12651e7638c91628ebf31c449987598e32397218dc0270dda01cc6898315031a0c6c646462d8e2a18b239fc6bf21bd1a8e4d186ac85431c6476b40498d060122026c04d0615012603984f105420124056463f82f21dd2308c6691429084e10981aa88bf192c3c4845f191117e6322864b0ae50dd62c1875e86c3245c25f41f1887a10fc7264049804e035c02481f0857705b415d8166863b0634037881906ea059a13ac6390c8616a40a0408395d2013c365808304ea3c1c1b08ffd05060c7461092df205e0bf4268920f07e6215c0c191e7132a033a1b0c1e9063b2ba402786cb010609d4783900f0d6e0c747fe83fb0962334481c431d809e1b2c0418f07201e0c745f3902e863b013c3658083091a2a0c81c427584ea078457442758d96020c574804f201e0f740da8ffd04fa17e41b0901f031a12c401290390c221e6c13a8e930992129418e461195d2289c2bd858d0c020bf416d8cd50271180642a81dc86c309f403786cb01062ba402789cd04be063425885d306c240e22fccae9009e1b2c041809f205d06d60da8c8c863b286c4018aa084530c7411445d18d120c5443b91f319e5164e0108d0a86171a1c013818d06420f4c18585928a4301d4027873e883b18742f342c78c02179a13ad2e510420f8c163804718720a9a0accc411041030682b808382b209d404187590076409c96f83150fb24b7c18a8d730a960c4417e862915f20d6c5e58075099a0f745d082f31606158c39d80c12442223c20e85b502ca17840948925036e041c82840c18cc213342058f0f0c7e0a0c0608afb03ee10dc21f86af0c2109d601d875903c301c41ee91c106b62be40c68631103205942ee85f906f609b4555415984ea078429081591e123ffc1418759143e1e720f0c0830a4240840f087590076287c822871900e20f741ad8af9031a20640b285dd139e024c70742858e2a024a13ac08304ea1d64142902103c205642e88a1f2089174638c8dc913b240f2142c7590076267c104833702c20a12165c6b715a90a1666591a7050909d63ac803b05260f743d780710d4229c44ec82751996198400782cb049d020e2e887590076020c3518dbd0fb301d41ad8af90c622b82351c1e90075020e3ac8a1f0ba200ec0f486a31ffe0564784808320891a8e35187588ba31d6401d840b145617423d7c07116e91e7634b90448e7f1b1c39f478d894a34d23bec6c7033d1cfe2f2878310021cfc281476b836e116c3d284008ecb17043c0419f8cde15a45048b9d0ed6067c2ef8d428eb32e2c824803b0a420784089871d0eca14e41ad8177208a160c3ac4765899a3e023acc35b1b4a0b7a399c43f195908c613b8a870cfa1b1c03c88ef04622dfa382c1dd07fa24a442946ff94fe2d2204ec3db00f24704363835b013a1b4a2e8c07106b62f2c4e6818d131a05943008d5a84eb0c54149823519961984904833f04e9148656d803a88db19e43564159899a135c784413187f63dec4538d92807700ec2368f1102b204c480c8b3b143e40a482f871919fe414c4ec8dbb200d11b60988a1f007604c482f87191676056481483dd08da0ebc74c85212082129448a825e8a43027c098446d8262287c0ac803b2052385c21f813116762ccc82f4093887e25fa01dc093167605648068131143e407438c803b1e06135c6e4901513b2020c7fc403b812604c450f901d02b240341ee802508da133401d83af1d2212944cb8a5b116a15ec47f8a1b04ee0634972806f097e13be02380d28077133423a802502b2024c80681310816382421f8ab9113a22844058923143609dc0c6806f1042034c06f8521007613ec0a18599097d12ee2528bd088db027c80842d38c16158c0a8858d0f1a174204fc3dd1a52027c25d42498b3e0c8454c824905a510962b1873281cf) (q (ReplayFast.packedGroup 6 0x9dc37081f30f521d720f9c1f32195095e389894884371c646e24219a29e041c72941f3a18e1c6456640438a86010a0f2c30f060a079463e81aa80cb01a45ad89908087043c027821b04ae043c0f4821b0432010c0f984b1112a013c1ee8ec513b21a8428a913505c2392403285cc843707cc087804f03d21af410d90bb062a1c641e6421b89a2086c4a18b94843721341fb404383e6043c027821b042e07a410c804304af12c489e404384e6013c01583150d4229b416f82e11d8a23541a58042842f013c10b421b821e013c10d90ed005607a438c90bb14da0c84760421b83e6043c02781e90436276400386a105c21c6424690b71c561fbc638421b809e12348524219809e419a0f9c10f009e07cc0c586b6842f12c487841f3821e013c0c591210e3207a418a848b2165062e5f3810f821e3d7c2a18a830432043c149821703e6062c8a4916d062a07a486a8a710bf609fc331867d132e122c76b8a770d42458c8d78515109a0b843af42178a8607cc087821903160a4c10b84cf03d20c5410d871907fe37242bf421b8e962ca410d421785261d2c8a287fb062a135c1ff8dc90616392a0fac229229107ce2e8810f83e6043c0c581f514322a0c44b41f583e6043c0c582190e3a2a0c7ad81e91e4e2f0419081bd1cda46b43ef8de307a614520f9c10f043207cc0fa85d9062a2a0c7a781e91e4a1d845338f4a83eb07d43448a4283eb043c08981e91dd907ce58c8f42821f043c4e18a830e5a043c0fa821914e229546c3410f9506062c0fa859d04ae085c4008683005e044c2ec831510ee0a7c52c81f304ee49a40fb8ff70ff24bc490f86cf021e367210bc1f50b3a1aec10b825783ea09ac5418257243916760fa82190d6e00bc376859c83eb08640f481f510e62a4c2a18c2a90e7150c0fa858303d21c6c3a58219134e24a490647f9909621ac0d88ad923f51cb610c81e9243107d62a1871b043209ac4eb81f5224217640898a7e8d772a0c6da913c8d6f2a0c892426b843229c434489ef216636d485d42198a8609ac10c8f5e84631aec1188b68843309ac0c586b70e5a086418a8a8322da29c44cb82df11420d2c647421987be1afc594871906423b4c03685931cb23f7c48b85b3043245aa396c72d04d62a0c3d7cadb21a91cb635b826b03161cb456d90d08e5b1d2c26b831515b633c410dcc9d150e372410d90cc8d6f09ac2e8cb19225115fe72c821b22bd0e261ac81aa84d7150c135818b0ba20e2438e8233121e228a29ec27708a50e2654183890e3a044c7fa81130b061afc5908199087e0c541908e011536086c743438989ae1aec29e88c10e3a09fc35d84d70c6a24a43d7825d0afe02ec05e8a0b0712242a2e8c5d102262b6c77645d1950617440898adb1f591746135811315b6327456685831f6114f64ee853b140d122e16f834b140d09ae4eb871d04d608cc69888a2879b22b416f4231846246aa135c9d703d2488a118c84d1e35085e11985d083eb29bc503418b8a86286c245818b1e6e2a0c883910303d2085a0c5c18b0916286c0fa83cd1e6a35f42a18f3c83eb2a0c50d818b091608c412b871d03ea43f429e898c83eb1a0c015831503ea07cc13b81f717de295c85342319436122c0c5871d03d230ac118898d21f908c661587f917de43e20c5c48b143609ac79b8a83220e1c640c591030d06095c85486bf117648040158315053e29640f9926903ee44148d08fb68317441c0c58217965242a20c5c4d7220e11d403c91c90d8e062c34b91ad04ee08c4665872d042e38f2135c48b143621cc13583cd95063d02135c26b0d0600ac18a825703ea07cc52d8f2284d71c6c79e86b715b63c8c1908e6b0b260f346ef826b1e7121ce54185431436122c0898fbd1f82135c2c189b516a609dc7d0835b148d1fe64398d248917286c24587f9153d211661390c08ff3150c7af8d550ff233c4010801307ae21148a1831519b6309c64e86a105be0b841a580430f363b42550c7151cb52a7e2a18a9e94ab1aec13f84d714aa0d2c5a34a9f89162a7c7af4a87a1aa00ac18a8a8712864a6254fca1b091607a454183cd153e135c8b24a9f99e2395c8ae8add22d12a1e71790d515ba43324e0c71922d1232635e8fa48a7b1afc29e4845802600848f447f9802600841eb92d88917150c245453d8d7a432a245ca8303d2286c24588450a7a14347ba87f91eb514f629e88c91382455229cc71d0a7114f687290cb09ae14f24d3cc2b134d211661588450e36160c32c91ad168a105a422cc2b108a2a1a54cc27f161a02ec05e86e1141618641c9890b92160622422c71b0b062112543cc2b0e36160c4d3cb990cb246b44d34845973224a48a8448b83d2286c2458f710e3a044c7d88ff5125218d413f84d70af609746a980bc8917122c38d81e9121e21140158d3f184a3382245c1e91436044c38d848b0cb246b46928fec94ff30b47e54a678d06290e35f802b062a07cc0fa81f704ee290a52fcb69109a29545ca834b04ee2a7a50dc5431435296e13b81f714af1afc521425780560c5412b4a438e3a29248d592011b59286e4eb8a15a44a44a2507c1131f81280613b89e384aa454a4ebc1e90ba1273e35e903e93771afc80b44fb89f6405a4d3d0c72196349486049a596be2f424d1c89b114e10f45798414932f1a1c33e916d1342458a2cdc59b21ed) (ReplayFast.packedGroup 6 0x3782168c043132e005401982ed05e20f540d5826703960b444e485470a8a31b4946815b026e0b7a4e4cb55251a324c95644b9940a3d3a021c3dd097226fc339801500660bc417684b913ae0f741d789c90796010c1ea8495046622dc4ddc673137623347b749bb846622dc339803305c20f2c2a583d5092a23347b38a051ee112e600a867300660bb417883cb0ac218cc25c84038356099c07482d11806100c2cc8d448973074411989bb139222dc33980150796158401983bb2306302c074825506220b7c8d8834b0af6166411f840310ce12e455644958aee03cc05d40438626010c2cb8a53097212524ebc1ab04ce04523e7c67f06261f5c3e747b18ce600cc17083cb0a960f5402789d7227e448c3d88f4c93af1c544668b4f119d272625889bb046622dc027801507aa19cc01982e10796152c4e4913b140a44c24e4c673002a44fc38c89cd119a3d324dfc0b70ab2007c6ab49bb802a19cc01982f105da265c62349a786220b7a4cbc31112fb0d6416f4943802208944df80b69277004441847f59df23d9c79d8a4f190916060088225016e118c3fa858100bd24a65bd8e70922f2ac4778490f89a63be2485c4f1015a06141e981588b2b113c2ca48d5a4324302460c9c918fa2db2456d2e51ed90dfe0c6802907b22b5c27b837e9153167c43948a39f460db47d648778bca137a095c9e50ab604aa439c7750a9118ee31d865889c33f5c25284e090ab46bc8c88ce71571212638a8f3e90831c54857483d92923c8a41ac1cb0fea160402d47ad8cb24bc449991af01262474718463b924a464a30fc13302cd13b626784d121d90d567378de51e8a1eb47a842899bca1ccc7a2424f80ea0a24127424d84c2072c162824c84c701d413183550c91094e31d861b0c3d093e12984ed049d13ce27990b4902f464c42b4803a5e2479c3fcc4a5177602a23f7d0a7099a42b23efc7df012638d46e28e2c8fbf429c6e290ac8d731ae45c847cda18223347a847a584ce072a3b9c18d004a04e23b0c27d099a2f723afc2a30326034a3aec27705460a3c90981ab03ee1fd2396c6ab16a21aba375c27d1a2d1b863fe924118751aee0ed81d905fa09dc1d446b78e2a3b0a308c7152259162e38e858a8bf73d241d78ebe8ba31c7438a90d28b9b1c5476a459d84ee1f822c5c715228d15fe114862c8a9b1c547b1450f919a3d12270c5d912f909a6016868117be1384134854c8a1b00a495b44fb85121bda279c36d21a113b61308bda89a719cc558426b8d7a09aa22fc67908bd12be3258610895b1ae4569448b809a353a219c04f1a6d100e0278ca681771c6405d404380860b6a1fcc47509f50fbe38c84f287a7192c3d242b7809e100a09dc13b056d0f3625a87cc87270074401436387b634a2066c00f0199031e00e80c68617013c2194305a00201360268006853f143c25642938cee2bd20cec19d263d015e02b8f0e84d71c74375425d89a20d8a120c66f08f9060636184d2821f134c3a840b98cee346202bcae9000e043c02b8181009e3ff44248711076a15a4120876f0a8a151c81784691c1a1af474980e11ad6403c13d86a7167a0bcc12e89b90172060c2c6816519aa2872120c475009e090436188488483013c3a88b231091060602b804f206e08c4807804f00ae001c0c08ffc8463001c3ec421b87ba1b0c33f86670436162c32584af0289086e2b083f9028904c6276897080af030402b86c308ea043c02780070461015e003810f00ae03043628241139e12c42678b73017a24ea02bc007021e12c427d80570436404202bc4fb026203cc02b421b84362522120c04f04632c8c3a841319ff23ffc3608b730261043e0279033021e405c6b580c084371c6480e41f38d7a2522087c04f011e001c258810e83031afc38a8dba821f013c087903282631b04079894920161c4c804410f8466043c33b89bb026206043618795017a24ac1fd9004830308cc4dd8fff00af41141fd8056826303cc802410f809e1d4426786c101e63fec6028dc9200503ce36084cf026102f638c871520c1001e0798007021e00ac18a8181206202f43408a3c8303001c087804f10a9043e003883c81e714bc2a180bd800e1114003831c811f03044244007821e12c42a1810f017a001c0798be703e6086c4ec86a104e60b842bd82311ed63d6c0c08895011d08c6139857b0d420b844ec83dd04623da438c832103022afc73a4231862a0b7c1a587190461086e0f481f3809e3d2c0c58a5e811f39e40478dec83d33cd47a0821b1e7903ce087800717ce013c0f9827303d215ec79780f316c23c9a0f9c1e91e49062e38c8f4e8313013c7a440f38e323cc205ec543021e001c05e818b046614343648d7b005629c43508a6d07de0b8461a857714d102f600381e91e59001e2a1800681771c548ad40438a8a20d43b940078086043c0f98233096229c413983910af630ac05d831505be0d2c1198007070a2274450920123523c6c12040078d420b844ec914d22b206045908e51087a001c87c40bb84fe135c58689dd13e20d2c45082dd102e46a449182e1017602f44f486e10a320b0430c83930312096c54c8841030203ca0f9c10f0962043c0218be703d230ac139857b04d607cc5cb90e484e70c5416f854902c222a2135c04313e22284491889d240246bc26b810f17ce07a46158933172a))) (q (ReplayFast.packedGroup 6 0x26540db43bd916e12c406c801907aa0f7497281c3892a26ea0a0c63d0a2e348a06cc6510086036409dc5e500ee151c51b885d02ce17942a3854909861b0c03b804f013e04d45fd815b16aa0f44281849681b3070c06c84b121c20f3c5fd8d6505ea0bf416e813b0282010c6b290c521be3aac5ff878c828342c485690a71ae61bfc2b1857b0a9205840a0413b8ca2010c0e180d90962438417a8bfb0ce204ea06cc04f07ba074425880d90ce211741de8c2b026e0bd435382dd06b20d2c5fd82fd07aa359425b8e0b0b8e46f412a823f10ce398442a8f6c88bb03642cd84b7221e0ef606c804305ea19c45fd84b10ca204ee09d91a30e8507c638c910c82770bd416e83590ce235945fd83d50ca2013c33b91a3067a0a5c0d585c70ac61c248de86ad255211ac31e851d0fba1bda06cc4b101b2010c0e1813b03e20ef48ab80bb08b90ef61de86591b8a4bc48f387f91dc50ef62f481630e3245fa0f8d0fb1422445206cc1c3027612c406c80430ca20f7488881f1092a097c9728025031a274c2f085dd0022289c1ac88af0b1a06dc13281ab06930bb46e540d9896203642e5834884cb139413241c38086013c38f81c30986179403b86c308d907c602186591b764bc48f381f100222dec4bf843d0dc107c632c91e725e2024c4bf843d03e21fe46eb41c3877a1c7c45b81c3096220dc862894921561b7c796868b80222dea0e1c71f077a22dc02184b103861a2c0088b7b092a19646dd92f123ce1b8a345c7150dbd070e258871f077a22dc34581c300222dec79d41c3916e070c49991092226320471f41c38e3e070a371c9a50dc324a43fc8f528dbf024c4bf843d1cbd0ef638f8043009e0f7433683bd0bca01dc201846d8a8e056c51b8b5507a2125c04f8502889b09f436f43cd84be274c2e9892c877b1c7c45b846d09620ef41e68011089a20dc3ef444d8e2a113422e910e889b19648f392f10ff21cfa1e6c66d00660b8425888b70e3e010c22686e10d760f342ad87708dc31c7c41b88b70cda233c3bc86e11c662dec4a180b7044a0f341678bcf12fd1b8645b865925e21b8a226c3bd116e19b41ee8715125636ec37088ac877b12c4336871f089a00442e582ed03760ef4354cbd3164a2c4a1dec677009e1abc30583bc889b19b41ee86770cce12c445b871f0ca2010c01982e10d5220dc32c8933235a1b942a585450af634cc20a8175086e0bf44be844c8dcb1c7c45b88370cb24bc447888f30e621de43728e330dc7024c3718fa08dcb19b44a1822518f91b8e38f83dd156e4b941e646a98e3e0d22236c8b700861aa423680110e2a1b8c73f87c11d051b8e75b85b31bb11aee1ee92e48d53010c45b871f09621aa400885cb01b23a9441b8e7d0b66373a2e5c6770cda194416e82db06b20c1c2e381ab0e1231f435685cb17a51aa6021871f06923aaa328c2f11321171e0dd821f132206aa236c0431d5619b438f88b707ba0d243648a6b25ca010c24a91a5126636ec8d49191187639d21a4c66d0066010c23680d985e222dc021804f0d762d5406c8b4117a619441a4846a81b319b41ee86770cce0bb417880430c16171c37186a90d5e1c2437386e503ee08948fa80d903551aee17888b70a8e15142f085dd0af634cc3288437181e075420a83e3235e125449946518cda0f7433b8667116e010c3718a2d0d521abc22689430dce1b9422181f701b3460c1ac80d90d76125490a446d8cda00cc17682f1009e0c4c0d5821f0e12072c63e846d25521e245a087530dee194428e8b7b08d51c36386821f0d612656383845b0d511606339801f0b012476130821f237920f62ad8715159d20be0088b4b00660bb40d548158e2a07ca3edc54b052d1f0e0d58357134d1f066e681271d151eb63628baa8693007c6b280110cda364411280b705e209c441a8c7d09620d223bfd2a901ad18ce0278fc8896f09f45fd82f505fa0b748c4834b23690a1635f828488bb09f48c28dc288071b0c5d54265851e1f0406c413384e2302c0e54043802a01a403280430ce60f2c31980330ac20bc4176813313ae460c1ac816d0bc211746cd81b682670054339803305da0bc41e585610c66265c201406580d200545e5835b0f8a205496f8265049a0e740d5404387ba1454021801518da0f541ee84b125ca01944cb82d10266179425b413380d215240ad813302fa059a25bc837009e22dc3bf87ad096d1dfe02790a52162429c2cd90af04ae3c8a3b8cfa51f5e265477644b79f4642f471590b7239e42fa1e6c8b7009e4294853884110790ef633b877f0d5e1c1c2354043802a0f540218cc700da0f342f283bd02b600cc25b817d05da20bc62f82668e4f0e5c4eb43cd802a19cc1e683ca80870f7428a804286270c4c4be468b81e61dc46dd42d1802a19b401982ed0fb5010e00a80430cda00cc17882ed132e1f6a0e1c7130345041603380150209056e5d88548826f1b243454043802a010c033810587ba4702021c99705a2005402185470a8a186c0348c6d00ca177409b858d05b60b7c0db82ed0386056c08241e993921c9c799404385a21afc0278043046600541ea81d10a962d545ab84fd00ca1f0c25887dd15da0aa40f489c904f636ec05d81b90f332cb43cc8b2e837313b42688a390372391a0f4c6bf092a19646dd91ad25e207a448e8f6693933ccc2bb8f471786) (q (ReplayFast.packedGroup 6 0x171c4de897b03b6215c978864f06a904ee328804300222fec17a82dd072a0d2c17e80030d820f3c11f886710d646449788e0b03561a9c09d8cf5237904ee2dc82cd1b1e0d52084c11304d100b609d837f002a36a4021802d0b160c2c35f8dbb1de500b609d81090776044c7f787170d8200b21ddc37f0276042404581130086139c1de83bb1f710ef600a83d9077a37d41f9c0230f350eee33686c1002a23341dd43bd8d822c4413d83bb9b523bba1bfc37f0276042436083bb02260ef474684e10e3a47921dec717005b153c4788d85119610dc2ec8429005a301c6ce43bb8212022c683413b8212022c021813b002a0eec2c583bd238a0c2c7e18fd70d7e19649788d850e9a10dc21f8fd11bf219b411288cd1b6e3bca1dec08b021204ec92383bb8776044c7e4826b1fdd0eee36080150086139c0898fb3142210a44e18fbd09923bbc8e188210cbe09dc3ae830708a504ee084808b02760dfe7e9830b8226042209dc6c11a0e044c09d8e8d0e3a17fa09dc54f0bb247f41358e8082130424517813a852f010c8a142698086022c880422f8abe2b3a0ddc06f06fd0426045813b00863f74084804322cd042602186bf0212156c0dd866d045e089400a87151b0a23342d08f5e845f010c8948715038b16cc72b41bb808627948e6915d149e44a20bcc55b1b0a23740638e548277010c8a180431fba010c045916700861afc084883d094a3b42084c0432201038633682ed04460732063d1270b6643fa045c01907aa022c0dd921a811706ec09d80190ce60f5c0218ce5216a434c0708e2f0046022c185845116de433486a8bed0a9628143258b0b0b7a0b84063873d0a1a0422070c1bb008604ec85a8a2f0376010c09d90b519ca174400c867307ae07440e28ea9219a0804588892b0a1a2c744088f2921a20384134803d0c8605e20ddc01907aa08bc0dd829707ae0064021858b0ce6044c35f88cd0a1a3bca14bc22f037604ec207422f837604ec1178113008608a431680190ce60a5c5588ef8852f0f5c972422f82261c7400c867307ae4b9448b40c7804611f42288b6f0d022fb440480c70b7a140421741c58cf619cc219801913fe30445dc41bb80320f540dd41c3a5ca143a0ddc6bf027606ec02183d700324b9400c8673119a3d7a0ddc0430c5a08a430841418e2a3f8209dc13b028248640a0813b0e3a22dc00c867302260f5c61392e51dd904ee00c83d5028204ec02188b7003219cc1eb85d1108a470c794414180320f540a0813b116e010c0dd858b0226006433983d7119a470c77941bb80320f5c38e84d30226470c77c41b9a386376a0a0c01907aa04ec45b80430282162c0dc83d70032470a0a0c141008627347af4183939a379209dc01907aa010c09d88d5027600641eb818303764b944e18eec8377044c0c1c0430276174400c867319ca0f5c42292e51e5105e621b8bec828300643398168827704ec0218673003205040bc88b707ae173c0c1858b0372006433988cd15e106e600c86730f99060e0c1871d0032044c4874183803219cc021818309a63d7a0c1c1690a9904ee00c867308960dec09d417993d6179a0b4cdb9167905064048517081104ee42e885f081104ce73780d98226399a021c04f0086194406c8bcb1ad618a41ad8af900ea272c4f792df0d6a1b1c31882f50306460c17e81ab105e09841269153003206ec13b826d059204d425885451682152c30581dd0d5a464449980bb0aee0fcc26781b881b3194402181330276036209ec5c72379036606c804f217205040088b7b1aca03640278d390266010c258813c828319448d180d9009e34e409980430282151c14b85d302d242948598ea71f4610d485e41698282151c2e9865123460a5c06c804f1a7204cc021804f2272013c87587150cb2479c88f80a91d7d050606c804f217203640278d390266010c2588141027a0bd43538f48827b013c09e8f488283009412f818d02f2289a09ec04f167a10446dd92f10d6e1c5405d87f921dd04ce32880430ce600641e5885d0266179403b91e90c3e1522099c0d9009e34e400c8043096204cc08885810f6242e2099c67300320f2c2b083d509622f4c0198651008621740e888f7026619cc00c803305da0f2c2b28651027904ce339804f07ba04cc09b40d981b219cc00c83cb0aca05042f280770c4e152420281d5092d05060b480d90ce6006401982ed0ca2010c1e5885d0ac215941ea804f07ba074445b8141218a12c45e98137077a15246a285d308b6101424f852509021ac445a81f7043e46440ed81ab05fa25f20a0c16901b200641ea84b1106e050408888b71e5a2524862414181b219cc00c83cb0ac20f542588bd302d220dc45b803305da194402181d10266230407481f7043e06ac1ac8afe826719cc00c83cb0ac215940198651009e0f740a08133036e0eec38587dd25ca08bc37b851b038a10120b4c0d90ce600641e5856107aa12c45e9803305da1944021885d0aca013c1ee81d1038623dc0b48137027b0ef46a2845b080a1494358821f0356460c188813c877b0064339803305da0f2c2b085650ca215042cc86d1036e0d6422d870d0355070e45b84b101b200641ea8043022216040e1416981b219cc00c83cb0ac20f542588bd300660bb4328804310ba15940e883bd118219dc074821f0356460c1ac81690bc2) (ReplayFast.packedGroup 6 0x6ac19e878f14c64812045c037005a0bd416e835114960bd416e8bfb0ce21d0c53187c70c8628d2043c1131f71019631c86210d660202021c6bd0bb2069201bc02d179600b403280df008600dc0168065011600b40e8826300ea0d6c35a8ce31122094412782990189010e0168043161e18b201bc02d00ca010c1ad883319c6021c1ad87c50c5a18a4318803704da454a06fc7c50d8e272c369889104c20e8c0d580c593560c1c96d408b805a021e4959241010e022c13b91c725bd022e1ad81c122a5021e016835b00ea272c12687c506b64b7c318855281030d6c03a816a806f098412583b1035500b60168fab0226021c016c081002a0f540168037010200548ce4037805a0204036801507b6488401680370102044c1ed808b0e3a1afc00a80431b763f240dc843f1b0a470c412408b810200b400a803702261afc04583db0086139c6dd91c31ddd022e0218673038e031423e813a810300b404582f501be020435f8bfb05ba0bf41a591970211037e04080df01160bd43388037005a1c7435f83d50006004407f8bfb05ea0b741a582fd0d7e465c7f640ff87b61b0c20186a712163bc477780451ded037e20d808b8236022a054c01101d9022e01b802d0116020435f80df008615d41b681d113ce02a415481091f763fbc13e871d0a9e03fc8c58889234a24cc6c284c909b60d3c1a6892323221134349810b03ba2714192836e82130db47f640ff8a9e36145678437093e1262054c4eb0002000c05440df805a042404540a982b20f8c0c689fb0859022e040808b003200040018037005a1c7435f80a901be3f2407f8fef0d7e1c742a78195126636141a7834d11fe4c4c21f8439187a381470087cb06ea09f444482bf0db903fe0e88fc117d63ef42c18b530c0226d477782fd0992063468e87a701aa05641ac80ff054d037e7e4831902ee0d2c06f819523163fca0cac54f2316361421f8e0081bf2fac22940a9806e0204045802d1f92006435f871d1f761b0c00187331bfd022e01b802d07b6022c06f866d00ee470416d82fd0d7e1c7435381130151037e019808b806e022c08986bf0e3a24cc8c88fed04fa471c229408b85da0bc435f80370e3a00b402181a70116196c339866d038629246dd91cd01be1fd40f440df8cb6037c0ca838883870bb417886bf0e3a1f3c0d58195022636ec77c41958d86061405684f1051e17f468886f481bf1b0c0c280ad09e226e42fe84c70c7a14943b3864d0de1022e0168081006e1c7404540a99bb60d1c77b408b8d7e0d8c4668ef88103044c01bc02d006e0f3c1168081006e1afc01682f505ba0d2c5fd82fd00861a9c8cb865117f60bd416e839506da3d842758e0b10422cd41f14081806e35940218081005a1afc01b82f50ce20f540018bfb0d4e022c5fd82f505ba0d2c17e919700864592045c2fd0d7e0f6c3618c590806022c0548e431e8a449c056849f105502a6361804512163d72045c7190f3a397489788171241020635f8037005a359402182f507aa00645fd82dd0d4e3cdc17e834b1216465c881403781be00b401b8a2f00863f740458015010201b45b5408180861afc32c92f1002a01b423a83db015219b4040849f032a0054466892b248246948d480431876470c7b041958d8602b40e1408187be20f41f38915225900de0168195006e004401191e8806f010c7ee8043005a065435f80df0afe010c1ef857513ce459c1b681d10ab604ac8d28d85093e46a421b849909d6136c15486eb0216484c4e280371baa020411e4195805a24ec0ca41c3919a0a220cac04301be065465586bf008644a40e29166832b0f7c0a08dfb1f8a1afc21f855f1b0902a61ef817922c2396c054912c827701b400a8673244e065421081c7096a315c951893d0c5d031600a83db008619cc91381eb18ae2024951864513d6181c2f9869f0a0603145f8411b802220c401640df805a24ec01680df00864404084c01913cd037e02186bf01be43a402180190ce6184401683db0385037e021802d1cae037c045810900324402084c02d0cda1afc466804306c63d7a06fc6bf08ea010c04580a921fe19cc00c8363119a3d72054c93311c624ac9208659101e46b422082011622320455d8ca1124232cc34d84130d3a00fc01e82790a32184c19a84d90606201c463408b808632aa016c02d1f56044c01680878086433a016c02d1fa600b40898296805b00b404581091f76021c05491bd0d822fec17e82f505ba0d2c0fb89bd072a0f5438e85d901be129478f88b3117247341f887b70f761f6c1f540df8672004400a80031cce193c2e3897a81530bd416e834b0d82095411f886b23ce0f5400a85d901523a22043cfbb14ba0bd40218e85094a0f54001801117f60b746fd82fd072a08747ed8087237a0ce42e3408786963a1436083cf04aa0dcc11f886f10d613244098087154a037c3bf8ef48213044c0168a5d021200b409d83d51c162fec17a82dd072a0d2c17e801100061b0402186510356046c8de81f70b8e0b144de864f1cde37947ae84a50439046e1ea8bfb05ea0b741ca8e0b0ca206ac1a5801100061b0433883cf008609542dc82cf059a08fc1c08d8f10d611cc4098269094a21bc04484c90236121c37542698d4e39ba09dc109005a0f54021801117f60bd416e839506960bf400186c1027609548de81f70672))))) (q (q (q (ReplayFast.packedGroup 6 0x2940b48f3b1b761c6438e821721d105a604380a502d236ec79d4169810e0cd405281691e75068e38e8719220d05a60b4827b07f624240f881a3221e1c5438c84d723f2444488987c907f9068e1ed81810962068a0f8c02d00ae476425881f084eb480419e40a5866a021c13a834d1b7609ec01680570d4e0b84113802d06aa0d3c05281131cae06fc6a04355869e47640e4434f8e3a3f721a6c02d00ae36ec35382e104f6089c26186c3056e029412d8dd90ede1c5476f433f8962062a13ac275067e0a3c01680570642358c73981bf1bd10d1e60c8f5c867f0a3c0168057117648047b3833d83fe2a443204275867200b402b8d21056e09d219dc4b500da126a19cc71909623dc219ac087021643dc79d90eb064b03cc4e1910082d31c74880410b810e042c50a8f491b7600b402b86a705c205a423481838e321c54258913e82d309ec11380a504b6374c3b786b68217021c08581691b76060a17bcb0513861d920c1c16905ee060c1eb802d00ae358c28a8dda83070bdc016805707ae358c08981828617044c7af42f7805a015c14fc321026505a61eb802d00ae1c7438a829f002e0a3c353827b05c2089c8ec8be102d2145472541838a2a060a14fc71d005a015c14786a705c23504052428f8e3a3d7a085c10b051e36ec01680571ac60f5c149c5151bd10a3e0858dbb005a015c13ac3211ce504de258857682171c64258915501e63dc2043c13704ea021c14940b38cf21ce2043d0eb02160f6c043828f01660a7c1d7871d17f222240fe8b84853f1c7414f898317f10a7e38e892b248246944918ebb1d72160c329827d0f961b344448961086e1b743bc81f717463ad2059c4f1015a02cc1b1809707c502ce147871d157a242c13b8031234a46a405983db02264602147c3db220e1c64147910304fa29ec14f428f8e320f6c55e8277051e0a7e75983af15de38f2147c25b2335021e08583db005a0a3c14f85e3010e0ebc4d740878e3a021c0ff925b11123ae214fc02d2206292c17085e321fe07fc9278960851f292c18c8177004a2af41b88647072e0a3c19d81aa82174404923910105ee0a7c192830b02162fe2185c5d906163aec88b825b0ec10c9638e832500ce03d4166829985320b7a192c71d22261d3c264882104ee1d3c26585830bb224ac32c80f10ca61ff490f853f130e321c641856a861735f45fc429fa2020bdc17c85d900f610a407884cb0e3a196490f8d631c823134628829f0ca50be638e832107c9033606681910bcd0bde17b9100857f019c15f42f7863205dc1a5871d126646ac8d7859c859b0bf4122429993620a6215fc0f50531091649989e1235e46440fb81dd1b6e09dc21b8244857307fc53942a385fa240214cc2a3004a191c0a7829885470a8c1cc8446853306ac1478aa8852700b413a8137204600b45c94275826e0a4c14c89cd04ea0ae4072871d057e044c48589831af2380215fc1131d110ae607282b906423b4215cc2a104b6242c38c8e5d08ae45b214cc9cd05260f5c09b826104eb0f5c9318173804a063413a89d102e6179a149d263135d0a1e016821d949605dc012818d06e231ca0f4c33f0d6104de0f484b1026e0872125c3dd0d86061427880ad030221442ef85db050e221c2b1854518861e0210ec09f04960f7410e83af052643c42038e3a85270874127cba107ba0ebc0338e0b004a0634513857b0b3216340aa81b70c8e03e417e83e30572111a10ec293043a43b487887190f9609f469783cc843b092c149821d07ba01bc5d0824f057e097c0c682d30ba617840db829901fa096c1f18447099209dc11e8bdd10ce41ec87c42bfa1fa445c4318690849f00b430b421d84be174c14c825b043a093c88542999d621a4475c424b846600b41258293052f00941ee83af00ce2e840c68a270b3216340db80f916710a4e01683dd0c2e09460378ba104be06342f08425033f00740db80fd167104de50485690cde04dc0cf86610d860df451988ee826f08cc1288b9d1412074409b866f0ad22e842c6861b0ed504de33783dd026d0a2638c8ec484a311a412842698e3240e2131c18509e202b42ed84c70a46192c38382931681098623a802d03a21d44047866b080507a625883dd04c207a40d18263075e0c8475b426383d2068c6b18e3e83471c640d1426189622734130926300de009412f818d02e6177451385410b1a06dc1e989fb08021a9419080be84c32734016808f04a3498c037802504be06340b985dd144e15042c681b7167213941e989fb0886280c20087f70cb61974378424f81222844758424d8af63172125c03b203d08b617e888a843b07fc6cc83f514e5080616f82dd0ed20bcc8d1874083d7124c2cf818d1a8d07a601690268393044c8ae41c7802a0654338826705f2275a0e2c3910f25030e35e80c2838700a427b80dc838319c417b8223039106e60ef81f71aa104561338115054d05d62bd81748217133413e86c10216219c45a8861181211fa0d2d1af10aa492c54b419180d203d400e84f9032106561108bf282b30b5403141318bbe04c209dc3dd1b15046e22f844f17d9042e8c891af08262efc0ec410980ce2c5a07fc3dd137d037e0898ebc806f00dc72a40c7802a1e92062c2291d79022e38d8d0c806f45848b18fdb0e26031a016c037011600b448e82f50ce22fec16e835706a2) (q (ReplayFast.packedGroup 6 0xcf449991910476044c0e991891d1508ee38f89332322469493091a91d9e3b4c13e8889231207ec0fc82fd05be0d2c059823b1dae09643e58301059632443da92f90bd5092e45d9201067a358c1ed818106420f6c767822f8226499a116c1d323123802087c087017a00d4079810f045a19640a38dbb1ac608bc122ca9b12ed08be1ed91b6845b19640a38dbb053d043e04380bd006a043c079414182263802087c119021e0f6c1d78141126646446b181d3231238040898e5882830f7c056849f045d043e0398659235a043c076814105fa06348f68a81008e15ec63783e2828324cc8c88659235a077413b818d1042111c264804706c104660a3865881ef1c746f240919cde02447b040858e3a153201ac087017a03cc04280f7023200d459e828e806b01b48d6880f25e200d40fe843f23262a5c01f8b1f0d8614c43758227024a0d3a01ac035153601660898058806b050454d803482b71c647b24035a5e237943ac91d902b600d208cc08701e602f408c808482ff1c648b6416987b602b40c0849f0dd2395208cc0f707b60ebc08c40598e3a37ea01acab5005a0f6c0e88e591caa09f43c388390cf21e8c11582fd086e1c1401a83e7099215ec24f877500b1056e1ed81810e3a395208cc119069d05060a0815b0c5a044c2a68a9b149609ec518827882b705041ed83af04f207f46c48a8d109e076c6cb82fd05b60b844868ae3093e1544056916a81ef027c0a38b3d067102fe230824a810b021c05e80f307b603dc05f817f02b6096c04881690e321c740c0808506aa3d72042c25b042e204c04292f1235a10f437491d915ce104c1f484a709523bd4664855682b705fc1ed871d1cde47640ad8181043905fe0bf8147042d05fe5f483db028e215c59e8e7103021c6473a817f1cf1051e97891ad00ee17942a485470af6152c20c40bf81ee051c42588fb042e027c1ed80bf043a060411682398e3a0a82116c02d0bc5087638e8ece817f07fc56580bf04dd085e435884b11f105fe1169188828f03dc04f814702b6096c048816982d205de38e8fde82d300b4089871922da085c0bb834b0571056e0ad871d1d09056e01681131da60a8448285e31d9d046608c8113049d051e97880730d8602b4028849f087a0fac1ed81810e3e14dc3ce82b318b103de1ef815b028e05a48d6807701ed051e425886b167a23e40a341698c5a0504089854d145217320adc09f005a0a1a07bc5e50a92056c2bd83d101ed043e01683df00360d8a05ec02d01e611d41ed808703a203043a886c3021e02f402b80c1015a127c361807307b605a432c919300ae0ebc5678e190ab637ba0b4c0c107be015c056849f030a17f42638acf0c7a15e45fe8262817b00b405e821d00ad03ce079816904721c746b18dbb02fe074c0898ef3048a37e20bfd1a5235214bc0898e8305ee096c2c4823d1de60d2c13b806f031a274c0b28819104205fc20e423981e6021c0b482392286024c1288dbb03a6393c1228f5484a30c84764423981e605a404382392286481c1ee84b10a2a0a4a11cc29504a2096c14c87fb04723d4214cc4b10e324552149c7191ca5094614a914300de00b41ef829307ba12c48e0801b04a2024438c9158852b3b1c38c84b11d990a4e2c584b10175051e38a8e7681e7021c0b4814703a603cc6b1892b07f63be46ff8321048a3a22079c0f302260a4a0e9c8bb2402074a149cd6312560fec7af8e5706420afc1668ed0828f021c0b480f3069e021c0b480f3028d09be21e81ff24221a741f482e10fd1085e2f1915e823307f421f8acb07d2046408f8a22828f051c14784cf07f6044c7bd88a71b5e36ac2eb85d5131e0e1438c843b0872235a0a3c14714221c6438e9169042e4592127c9af0eb1051e016823304de0f7c260824f04b61294089922f028e256403791651cae1c6401291c122d20c6414c80470c8d093e38e8ed082573a2477c8db71bfd03ce09582951b8a481c44a80f307ba093c1498e72849f093c76e82511bb10a5614a80f306710a56127889509621c6477041418e3a0502143c21d0c5909e638e8aa082570f7c14386a502560a54089827922d23d7c2af916717ee2e64052875684f322ec900865925e20f7c089855f22ce2b3c58f919f093e09e214acfdd14323fc213cc11322ce395c14a8ed082570a1c35288bb240200b40798dc5112a25fc255833d086e07dc0958f6f1df23d9c7b68e7301960cd2095c2870d4a024c44a83dd025637fc1d78e8882570a1c35284ab03f207ec0fb897f087210ec21b88bb24020cf404988951b8a0f744999191069a0ebc7328e6318ca318c15f8025031a04ac95a82fd144e128c12c81dd0af609e42b78d7e869b3b6405f8edf1dba0cd6172855b119e19dc6b84287866a24ac1fd84b1050e231219ac4b10e3a00b410e8319149605dc2a689b105c20d2c13d84cf05f6089c20f8341192a395a15fc659235a14f43f04217863205dc4d789b1057d07c6128801a82bf057c935904e82d3021c0b481f1042e00b45744217805a030402b81d107ba085c08789251c1e46fc1284217805a0f7402b8093177a38541d786f883e300b404381f1042e40ec0168cbc842f00b4824826b20b107c60b48087005a19648f392f1012640fc1ee80570ff238541d78e9683531c746514169805a2baa052c27b160a06a49094087810e) (ReplayFast.packedGroup 6 0xbf416f835b0a59031634180c502673e440899074818b1a0c33b867f0d0203e406286830d0203e461881330226425a099c67f0cee1a0c0899099060a4244389877b05ca0b8c52740f997ea4202062cf9d1f2a3e5c5d48f9e817b044c84840a5a35a2d745ce4091822637c202cc71521c1012e38e82751491006e07c805901e6006c025871d1b7602441b6871d014a02f48998ac8817b44744bb40a581221c741b68113014a260c77d40a5809e04ca048c71d1b760f6404883f30e3a044c6b18dda81231c7473981130bfe3bca025c01b01e6013c025809106da1bac56f40918096006c07c805901e6024402783d9017a09ec052822707e6395a05ec04f1ebd0246027892b0ffa00b404886eb047a096c63a8ec704ba3b4a048c04f017a0244011802d0d0203146a08b04818b013c73787ff1ea102f6495884d005a00e45b180a518e9012e02580f2803703e4079801b017a0f641d7871d0226358c6ff40bd81e6006c07c8afd0096358c122404b8e32013c1149168803703cc07c805907b2006c018804b0e3a24ac42680bd06da044c27589b3018a496c4c18fe6818b499c7458b27242102f600d871d017a496c4c181130bfe3f5465c8fd0817b006c38e892b109a00a419e8adf04fa3b6433d8cb908b23154765404b81f20164079801b009624ac3fe884d11f203cc0278ed0809703cc01480f9009e031427589b30282096c05e843100e603b402580d704ee477c0e9414186da013c0168ed31d9e09f46a08ac6818b03cc01480f9009e102c062825b042e02f46b4871903e902f602786850cf61a043ce817102fd006e1ef802d07b2006c286405981f203cc0cb8059048202f40dd814102263bbc5808df4828302f40dd80670466044c6fa818d03fa484c13b81c317d502f61ec83f31b1a1c7400b8113017a00b40e88449065902f6089921304f63be202cc19701f203cc0a0821500b202f410e825b1306496c5828f3d1e720db46678f34843b016405e81131cfd085602c80bd0375050607980f9032e016405e814104b6246c0ddc04f0429050602c80bd0e3a292490081411d7209f40dd89b3199e13ac75841bb9d6a07fc93291aa82830f6456b84f708aa266a05ec22f103602f412d871d24b62c1460c40bd845e206c027871d152a1ca4099405985f2016405e81fd0e3a44cc4758c48817b1c740dd89830281016602c821d009e02f40fe871d11d6484c13d8132817b1c7449587fd0226376c05e8dcc843b294406c8a5103fa1c744758a9481b3044c6fe405980b21c7492d872901b1016627b804f00b21c7436b8b1080b3016492d81bb822637320cbc0f301f20f640cb80230f3606ec027821d22063acc13e898304b6139c0d181d302e207dc87f845903bd08760dd804f0816206c117821d04963d748af90951ae908be00983d90a19065e07980f90376013c0cb86eb045e08dc71e91951e6d08de00b8912843b08cc0ff9173170608ea0cbc0f301f206ec0278197220638f489982158452068a0cbc0f3005203e41288197009e08dc0fe8215226623ac769421583fa013c016824f0b9a08e410a821c846f013c6ea8e591bf608dc72a831b130607dc2278e5b03be1d62128c0f301f200a40cb81ff009e08dc128913324b63b4a128c1ff009e102c062824f809e2e0c114817e846f375472c827d03a506ee11b81bb04830f641f942378376013c11b82412202013c00b824f03fa0944909827b1ebd0946027802d22ba32ac10a89c0849f013c2248e54848308dc02782410e523d7a120d1d9051d08de02781bb1b1a44020ddc23703761a0402782410496096c12790ff1e6e11645328b0503ee139c0ef81a2849f013c40d915c8497013c759881b1d9d0906027840b03fe08ec4fc925b1e6e09040424245809e395a11bc1bb045f013c205822f046e07f411d8a6506163bd211dce6f04f603149094237809e00b471e80911caa09e410a8758845f08dc11d822f24b508ee737822f0e5108de6ea89f91bc908be0fe8237018b031411c40f981f2060c016831c830703e4016805701e62b5c21b81830e3a00b46c285511f0d060e07980f9030600b402b83d90a1a005c5c94183805a06ec02b4181805a412207cc0f3005a013c82440f3806a03cc07c81810306358c6dd811315be09dc6fb8ef100d208b607a8aa8830300d407980f9045a0604894422d806a03cc0c180f883a7096c53e418180f60f746b18dbb0301060e1908ebe830317ec7224119805a15b207cc03501f103ce01a80f30e3a44a2087c71d0c2103e6016903281e700d404380f307ba060c08c80f90962062c13d86a705c2089c28a816881f30f741d780f9017e287c0b48a610e3244f207cc3dd075e12c40b481fd021e0094705806707ba0ebc5d0818d144e16342cc81b702aa03e43238aa905fa09dc0ed893710a60b848d4869905b905a638c8e4882330464258818b0e560a2208cc09f09620a2444a810f8e324492079c035005a12c413440bd84b62b0a048cde523a2375201ac035017a03cc043810f023219641ed81471ac636ec0488245236d02466dd88bb24020cf432c814707b60d1c0c080910266260c5644119821e021c05e803501e604644999191117648041ed8d63067a074c03d83af02d208bc089822c845f0f6c1d78e5923120bf464c416987b60604117816883a70c8412588bb2402))) (q (ReplayFast.packedGroup 6 0x23845538ded113215ec09f418983423c7400389ad039a3dbc0c481d705b60b7c4d881ed032e21640fa857701b6024c6c2855b1bb507d60c18bc5073631820cbc1a11e3a075c16f8007135a0b6c0f68189039a065c6ef41d783420c5478e41cd800e06ec2138bfa8343036c027802d00ae06847a381ff067e12aa0d0c1a1005a015c0eb8f3903fe07320ebc02d00ae2fa47b341a181b6006c02781a11e490736016805703934b7c8e98af88387070c3378b9d0ad20d6c10041c388d219bc5ce87110ad232c41c192df06b62f320ddc0db03523c740d6c01b1e5906a66ac80068343036c016805700363c8c5f48f2a82bb057416f417f83421a1c0bf419781b6212479c88990af609ca0c3c0db06960b7416f82e105fa1cbc3cf8cc0830726b4376831708f62e7c1e782df051a07bc5e2417f88de271a0b9c0db19fd05c618a8353029f0bc416c414586820d140e64131925e424a086c07902620cdc43f820906a2043432584dd028a075c293852500c612c40a7902b09f5043603c887f021a22fc104860b230e018a0a0c01307da12cc2ac40db9b2a036c45b413387ba209a06dc6b509861afc06d411fa49238ba06dd21b1a29030e00c8d12811b023400340878186306c85a404581b6044c022814107be1a0408f86bf010d047e33f811f1ad63ec208fc1410266198c022868104c2036c08f867702fe19843148583030e2e346f94133808a050406d86810cfe19dc3318d6b005a04cc02b806f02bf48ac0a5c9cd02e504ce0e98fa91192012a08fc11f0d0205040e989ef1f45047e08980da82171c6c38b90a281e7044c7cf40db826603cc06d80450d02198c13040f38cc219fc079871903a635ac02280db00ee27cc7178d151ac5036e33f866101b603ce0e9862921a9036e016866101b633b40c186292025036e33b8681008a0f7c33f89ef19ca042c8668c9d1ada4302022c141008a036c33081d30c5242a206dc141008a35ac062c1d319ed022e0e990b0808b050433b866101e601140e986292199011633f80f3138201140a081ff0cfe1a04079808b0cb6031406d811f19ca2e2492d843d2169047e0628661023e057c33a814a82bf1af488d414b91fa226c0ff843d188a0fa434e91490a96142c42381c2823f24ac03a8c9a81b727bc33f8681011605040798045018a1b2c0a581d3087a07fc86a80db24222a1442340db9abe21ec38f82e101b6215c0b840db887a46b49788ae70afa104c43883e90c261424254811f09c5031689481ff0cb610f45c480db03a61af475480c51d8d036e06d80c51a29036e21e81ff0cc233940358aaf1936152c453889b11fa11e434e81c32292142c423404581e60504016867f0cc6015c0af81a9035a0504016867701e6411c02b8681206219840cb80db00e6011435f9012832f40ec67684ba82bf19fc0798141005a413c33b904700ae1a048188e111902224c472849f015a06a4676893281e703cc0a0802d0d0219fc33b86830cc2057c0cb86292039065e016801b0d821d420afc0f3028219fc0af811303a63ec201ac657006a32720afc14102be03cc33f86770cc2065c03a8c9b1345065e0898fea82bf03cc340867f100103ce36586770d0205040af89ef032e03cc85b804b1a72044c4514197805a403c079c6bf01e5057e0a0802d01161a0433b86830b06057c0cb843d136e4c2444e854b2402237c0e181bb07f21d420e1d21103fe0b8434e877913f906ee0af8141005a015c06d89ce832f19dc0af8d6b0d7e48c20afc6770282160c38d81990036044c0bf414b83a613ca0a0c13302261a0c7cc41338d06424a06dc29b1579031621e866100f22f1a045c6810cfe19dc34186630cc2022c06281330282057c06d8feb1fb63f1c0a58dfd04d62a6c7e840db805a065c016854f01b634ec7bf40db8a9e06ec7e780db03a637dc4478fa2837707fc2a78c3282bf00b47f48fcd1fee3f847c5843d0b0626dc3299203114e1afc8ff8bd8828300b4340867f0cee19840a0815f022644b48b7904d03a6434c0358c9b07ee2f248a3415f822645820a0c6770392156c01686810cfe198c0a080570226413c06d83af1c21050608981c2826719dc341867f0d02022c062802d0cc604cc874902321fe441c7db910503fe46840e98847215232044478e3c82671a043f586770cfe1a0c340808b018a283c331802d0b06044c7be8fb91f7e12246fa83af1536223c7778fb5064a3e82062cc310266424c5fa811302bd022e340867f0cee1a0c045802d186203140a08f951f26057e7cb85851f3d0506341808b005a044c84940c5805a04ca045c141018a022c08981bb0ab61a0433f86770d0607d40af9047206210f43a88d8508ea33b20fac6810cfe19dc0e18d6b219a074e35f801a83870b942ad891f15ca44ba0ddc67f022641348b78ed513260c846b590d281171a0433f86770cc2022c7f48fcd1fee3f847c5843d0b0626dc3299203235a1afc35e8bd9238a01e443c408b8d0219fc33b808b1fb6065e7c18fe31f8a07fc3bd843d0d3a083c47e82e1248205c615182da81171a0433f86770a9e022c7bf8d3b1f09022e33f808b0cee05c47438677064205fe6b58fa882e3153c340867f03fe05c46198fce82e307fc3408903087a3a041908d6b1f4505067dd8637018a19dc33f81131d66275481190ff220e0b9448f8a4d0642) (q (ReplayFast.packedGroup 6 0xf7432f800b07b6198c0078165032e071c063826713ae05f411281cf06f605ac129882d0155065e1ec866507b6198c18f87d70eee1bec3798c2f23ad05f600d865f001e099c3f189d682d7059400d865f0016003c0be826713ae073c1bd816a82fb0c7c3eb818f0751059600d83dd027e197c33283330016198c1db819113ae0e941d1831f0eee16940b683dd00160f6c2f3817d02c9064632f866500360ccc1ee813f076e1c9a068c3a101a225140a8878481a30e9c1d091ec81930f6400583db07460324068862b147e17b427e414d87b20f6c0a682ae831703d41f1418389fe42120bdcd4b2119056e0ad907f09a242120adc4d7099e42320abc2a907b20f6c1578f1d07ae41cc5f184ed12b9054e0608ffc81ab0f7400483d9001603544a286230b51042606d8b2a8207036c4f0410181b6484a069c0db126103361bd8108814f0024005839d073e034a00dc01b07ba04fc49783dd027e006c849408787ba0f641ed82af0dde257200dc0db02a6015c332862907ba0f5c1ec83db0036021c0538f271e4a3ca47918a1914963cc2053c6650c52033405380db07ba1994314801b219d029e332862905b6270c06d82fd00360f741ec865f07b6198c86090b30e3a012c49990c30632432c2c18762810f036c00d81530cca18a41ed8087014e431426780cd81b6006c0bd40a781b606b2043c0db0cca18a400d815307ba0f641ed80871e4e3c9429c8f28810f036c0a986650c52006c6b382e102ae015c1ee83d707b2197c1ed8663010e430485390b306521c7452490c3126648048d781b1082633340fb84372196482c35781df06a61e5a043c0db0036199431483dd07b205bc06d815300360334332862907ba0f641ed8087055e257414189c321a1021e06d86650c52006c06683dd0016198c00780870df61bd4080849f17ae056c2e880a71939040606d83dd001222ac62984370ba2327460a80a78fae2c0a043c0db02a61994314801b07ba0f641ed8663010e127c28d8ab318a613f42bd8c9d0faa46ea043c0db07b20f6c0a989a9010e006c332862907ba002c00780a70156040c08080c9057a05b41ac8b030ba2056e4c690ce82af036c00d80570cca18a41ee815702b6062c0d9884b23ce11fc0c1817a8317036c00d86650c520f741eb83d9214a270c854408781b60b8433286290036359c0a9805707ba0f5c12a815702b6021c0bd8d030307036c26781b30942128c423884b240246bc8f388bb070a104c2418c9d0b5a14ec306874b124d05ee1ee83d902df488c85a408781b6006c12a815702b60f741ec81b30c2a021a0adc0db07ba2834794415781b60f741ed8a0d2181054e066814d801608b2066c6650c520f7409f800b07b647cc0a683c9054a0a9c06692cb23e60f7409f86650c520f2415282a7032218c4005817d02ae067c0a983930daa476a0a6d1f30cca18a41ee813f001e053415281ab06a605ec43a8108829b00241eb800b07b6003c16281010586017c053928d0a46182425e413f8cbe198c237804c814b0cc4520814d07660812020c0070fe22c64307800700820c3c0158a8311da02947af40419506036c18a8b190c1e001c01588ed1ab23dbc0528f651bca3d7477a8713088222642d9898b0af63cdc0fb813f01d223640208cca814b029444b80db0b06044c6ed88991ded048638e815a821b036c32c40cb81b624ca052c0071ab2475203ec121133a26443e340058962036c0b7800503063c7400d8f2d00fa032c0528577009e37147a4407d81b6032c052857702de00140c18f1d005a0f7403e8b65021a308c3d6410d911e39d203ec16f1eda01f479d40cb81b63d54065818b02de00140c18f1d00363cb47b686c70219032e06d818b02de00140c18f1d003600b4052857707ba065c7938f570f5a01f40658f34832f062c7b6800502de06fc0c18f1d005a02942bb83dd0806032c79d418b81b605bc00281831e3a006c7b88f5509223cb20c1c8e7000d02960528f5507ba05bc33481bb0f5a3db40c580050ede013c0c18dc51e65060e06d818b03062d94739418b800a1dbc1ee816f0cd206ec3d6804f0306062c0cb87191eea058c73c4183800a0f7444781ba814b06ec1ee816f0cd21eb42904005800a029478e400582de013c00389ad039a19f410880050cda1a8c35486550c1614a423584231eb229d407482f103ca30a2052c0db014a15dc01680571ac637a2052c0db005a015c027816f07ba06ec33487ad0306358c8d286591bc237b46f589230f9602946ef84ab12fe07dc21b849101b60f740b787ad1bd6013c6f08de3099a1b6c4f788e8814b013c6f0877d014a378a0c1c1bb005a015c1408182832f1c647a0418985fa4b7a0c1c7191bd905be0c481831e3a065c258816f0342070c2bb41a181b600b402b8d63117609d46f3416f81b605bc25881831e3a00b402b81890ede3dbc2bb88bb2402468419e8ef682df065c0c18f1d005a015c0c4816f0ede1f620cbc0db03063c740168057003606ec7958eed1ede07fc38a8eea8307062400384d5039a0064339803305e2065c3438183178a0c5c3d187d718c1065e0038189003219cc01982e10796152c0e68f6f009e068418a81968343036c25c8f46832f001c0c480190ce600cc16f89ad03da036c0038189003219cc01983cb11ee152c17081cd1ede15dc45d8f6701b6) (ReplayFast.packedGroup 6 0x174c0508fc0814f18cc38a813b014e3ef409581339b8a3ed2095c13b1f7a07247dc8715015e49844cf83370ba60d2c60e82cb1a7a3f0207ac0f51fa9029e0538fec81eb07cc0be8efb001a3a2a053c08d005a020c38a8197086e05ac0fb8031014e03be7e984ad03e604aa053c08d005a020c38a8197087205ac0fd81f9016247342aa80af24c2267c19b85d30696029c07a80ef0f7a1efc3e987d119fa2232018c08d005a020c0188715047d00c6018808d005a05b4041403184b21c64046802d010607f4018813b039207440a08fb91f7e2cfc7e08ab502661e1c4398679045609343d14141811a00b4041843f011a24d465b413b811a00b4041813902763fcc38a80b12402050470081fd152205ea0a0c13b02723fcc38a804f015e48a47e581c91fce0f74009855905d6127c77d815702823f5211fc16d011904ee046813b002600b40418139011a37fc131816c827704e404683dd005a04ec1758230828308fc0a0413b9bfe0234016808304c204ec335813907de19e42d783dd04ba362c09b42638e2a3fba12ec1fd0506369c920818b1fa504ee046866b009e02bc491813b04ba04cc0b68e051bee36846ed425d811a1b1c0b6825d1bb509860e48fe484bb04e40278df71c0620546fc400b80d6002a12cc25d009e1c6412c425d8e3a1c647f182291f89096650f8fce83930234016808303fe072212bca8f073633642a4423d871e266210ec5110ace3702046c21d011a22c418a88c304790236046821d925e095a100c201256908561ad89ef043a206410a84f5058d095e849804f210635ac84e8257213e04e456d908b25be0bf412c825d096241f212ecc4f0e32250212ccadb2116049c7118adb211637145f2871907ba287c4478ea284af078456d908b04a7205478e425183e6422a127c00d1d45092e38c81c6848b1c5408690772106464c71142418ac61d1c2e08544847f177c3a28970806b14bc01a42238446171a0bfc17f000d0106002804083371c5c0cd423d86921f0a11dc697198625e2113c22720c508e6818802d210101fe03f80b0846f1c84058422f8556207410580e8845b0f241e0827110b5089e09c909e84430114568421d80520f641f184310a5634b210bc11324c637c210ac06f09d1070601682fa827b07041ac813d07a9083e00c83ed0cf219cc17883cb0356159410f81cb059e472c0db85e10e4905861bc83710c9104e62b4816105e6151433781390c8617043e387408413422c0e990b28273058417785690a8e1dbc1da8155041204e416f420982c215a42a2854708d20bcc4dc871105ae2f320b0c5690a8e19bc3a488d305b904e60b08138840b05b47144201a40202c20faccdf000d07b68a98bcb077e1ab20c8c54f032107962a7871701a1045621e811483af027c84540db81b60cf2025c0db0095075606d8216839f036c434403781b600da0e6c0db105505e606d8178838f036c31d41c381b61ffa0dfc0db23f106f606d84528377036c12b41ad81b648fa0d0c0db1045067e06d8bc28337036c23b419981b616220cbc0db12fd065606d8ce88327036c2ff419181b647f20c7c0db23d5062e06d8a768307036c6c2417d81b62d920bdc0db061905b606d8d6282d7036c255416581b628120adc0db1b91055e06d8c1a82a3036c577414d81b63c7a0a2c0db14f104fe06d81bc8237036c8cc411781b64a1a08ac0db0ca503d606d888081df036c3f240d581b60662068c0db159d033606d8ab28193036c49540b181b622ea057c0db234902ae06d8482814f036c3db40a581b61b6a051c0db047d026e06d823c80130024447409981b60ffa049c51320d9021e06d8c7880bb002428a405b81b629a202ac71900a7036c049401b8b2a046a006c009075d002e007800d0013003c03d80310cbe0f5c00483dd027e006c0d3802d001608840a28843032a20ec02d8099013615d4618834312a2253c4b7895712ea17dc2dd81170149002e32f866500360ccc01683dd027e0f5c005800f0062021c02a81c7018e099c4eb817d015e08940e7835d076e0dec3c885751862028c4af896512b625d402983870562066c4a74055831e021c1ee83d901a202ac02e801b005a0f7409f8087014e3c7432f8665066600241eb83d907b6198c0078311128a335c8f68c0d039601542d4809b0c7215c416f81910df6055c0ad896712da0f844b940ab810e029c4c483111289017600d802d07ba04fc04380a71e3a0f64005866507b6198c02e8945073a0e841ca80ab055e1bcc28f84fd0c3a05b2055c3d90cca0f6c33186fb015501760438009001e02c40a885bf00b902c64c4801b005a0f7409f8f1d07b2002c33283db0cc616a430d816d032230bc055c15b12ba25340588954814f03d40c980a7128a03542e191ec810f0024005808701ea02ac3af80af8036197c007826713ae03340e740ab810e062c0a683db07b2021c0c5886d099203d4057865f0cca006c199802d07ba04fc1eb800f00f609dc06480ab014e0e941cb89450b1e0754283851b0a3e36dc36c8225103209542e980ef022a059421e907317ba418a0b2d07f17ba419208ad08917ba41aa077c969129625ac4b189530582186407740ab8cbe199400d833307ba04fc08a40878cbe199400d8333005a0f7409f83d907b63c7405582af0552056c043895d02f6270c0c140ab8036)))) (q (q (ReplayFast.packedGroup 6 0x382c099802d0ce235645fd8d65079e0bd4845831105ba090409d815702a21d0c51a860506ee1cdc0db81ab17f600b40278a5d0e6a152467d857b026a099400280cd210505460998d6509620bd416e8671048204e45fd83111c16013c0a841579272166451341518cee0f5452e8bfb0ce21944111813d035616e416786ad08d6147431e889f0ded04ee01681391ab241da099c543027604cc0a2c13920ed04ce09c85430276051404e84b103a6429c858871903e604cc0024145813a013c85281d320e104ee2a1804f027605140e99082828b02740278209096242fc80790650e3205b40be8e2b00ba3a9a09dc09d0276431409d809d096204cc00281f302831c64871413b8a8612c40e9908b03a6150c099800521421c640f9413382720f74972829703e104ae04e804f211608240e992432021041e0e988951d41036e764825b218902ae0279082813b023405580db013a2be496f82e105fa07840028083109a490408340ab8156023406d804f15f24b7c17082fd149a44c2055c4b10312023406d8af905c231fc6b5802d009e0784002823102560024055412b82d2123c7234107836628040ee40f5a5be0b8417e81b31402034a077d2410315036e046802d009e023e6b5808e813b2b6c04e40a7819646bc3c18b710bca132424f841718ee034204ec08d005a40fc04e808d005a0784118409d811a027405380c9109a036c06588ff01de12c48a780f5000a36846b5914c81eb01c41ad80f481df029c06588ff011a04e404e83dd0cd21eb425880ef21f243f46d081e1000903be053808d013a05ac0cb81f7086e03ba07ac2dd0c620b84179826d1952016a077c9ef06b62be496f863105c20bcc02d80cf84aa07b2055c2d306b601d457c92df174216d417983110bc248b458181b70252041a053c4b102720274046871921fa2fa4903914f1ca60024169835b00ea2be496f8ba10b6a0bcc18885e1245a2c0c0db8129043102960068004813b18a40278d6080ff01fc0464083899e229c45e8385175e02aa040c2db17a607a203fc0b1162a032a03ec71500fd01465c28e3c8063044c00dc01b1fa60d6c04e808d03a21a541568a46805319e4184878b0f45006e01881c9011a00b40418475003600a47ed8fdf1fc61c640288fc5099a1a5c13b82831dea20840c68235019d014633d80511f6e08fc6fd8023001601f2028c08d103605b46fd4029805202340e4801b00a200b404180811b461c7411f80a19f663f1c5d68df680530144046802d0106072400d803108161764046871d015e48a4381808100523bbc77b816d246900a6046871d010211d401489ef18aa0284667844f02da37d2050cfb9139a0852040c08d0e3a02bc91485d90e0605340408eff1d1e00340b68e04810302bc91485d9029a1c0c6be808101423a047438ccf1b99028603588a5001a37fa040c08d015e4984165834b016248040bd803905fa2a72028c08d005a020c38e81c91fce01447e58ccf02da3802028c01b1fea11d4018840b17de3bec0388a191f7a0f5c0af401b8062023400d8fdf02ee01447de82291f96032c4e181931df63a2c0d2800d1c0101460e4801b1fce01442428fca80a3006c046802d010600c40bb8fdf00a238040a889c3019605ec13b8efb235e4932028c1c900363f9c0188bad1fbd006e00d8da3003613340468031039200b40418fdb0cf201447f080811f6e02846fd80ef086e077c4fb81f70dfa029c0a288471096480477a88ff23ce02c400680a51d0a1ea40a640ef8062006c2668413235e0d3c06540a7811a00b40418679006206c41708c6908ce12ba050c1fd157220a444e854b240230fa040c031011a00b4041801b03923f6c33c80511fc213340e887e71bf618940fe843708262274453920124822d8c50081d880a3023438a80cb00ea01447db866b032a3bd49158dfb031205ea028c715019646bc2668ab9095a37ec0048e848037023401881c9005a020c028871500363f6c7e2867902da37ec40d802300163edc03ec1c31d09006e046802d0106014438a80af245207242ec870300fa006c7788081175a05b46fb40818bb23ecc0c880811d0200346fb401b8cf2023401680830e2a02c48e68ccf003602046fa8ddb0d9e00a469540818e2a05b200dc679006219ac2278c550002006a03ec715015e48a42ec870300f9014602880311fb901460e4871d0bb202bc914870300a201f67e385a71ded01467e485d90e3a02bc91487030522169c7b740319fda013c7e480a100a2029c0e480311fa23f5c4548fd88063023401880a1014e04ec0e484cd0c52198432e8ff11fca3fbc3c3894710e618fc3d1857b09be0bf421b81b8806302840538031027607247dc8df51f7e2cfc7e0894710e619e43c385630ace18fc2cb81b708ca077c4fb807d0f460204189837b10c90286028803102760234027802d01061c6405080ef02663eca077c719009e03bc6fb8fc302fa002474040ef8e3202340b581f7032e10dc07740a1809e3f2c7de80f51c01014602880a701420234016812b0bc63fda095c6c707ba20e47f840a18392287c7f54051933e174c028804f1f96343c4bc40518ba6028429781c91fda01e4363808d0e32043402880af24c208ec3d984c9081a1fb462786cd093e0bfc2f880d0814301e436380a702760f740e48fb91f7a3efc43f8839066e) (q (ReplayFast.packedGroup 6 0x62a030c03b013a014c719405f83a600ec04e92071449017604e81d30256429a019c0a51d59003e01d807b002e000c00780e7018241dc845805d020d003e04e80070076005c17e83dd03a61b24007801f006620e40c8819502c6017c002800d02fd017e68280828067074c04e81a4803f02741ee8841107206c2007c017013a074c01d810d235a003c21b8196801f00cc04e803b05fa005c0e9810303ee007c02f8061001e42ac75590c517ca437a02fc06305fa034c1ee8129025e15142a4873b05ba347c13b80b7007500ce003809d00761b24031879505fa040c0fb80d304ee1ac401982d50252007c02f80b782ae001414181f322a1018e01d82fd002e040c0fb810d235a02dc50f8017000e0c1c35480eb0d620184031800f19d603ec07e870e816f10dc30584150af62d02019c1590d61005e01d800301820bf4003809d0272005c0e984b1060e20dc354816d020607dc01986c9163602dc231801f17020b5435840b7813a38ca019c139013a005c0e984b1106e032c18386a905fa001c335803b072205d451d4017827201ec84f87150076000c060809d07ba3e641008093002e0adc8e1908b03e60012001c0070cda000c09c801907da0f2c07080330aca0bc418881ab041e087c35481cb059e1ac422d8123036d000e003866d0006005401982f106220b42001c07b000603a40168007211619b404e909d01ce41dc67d80c7044a02dc008825513be3c7400e883501d704bc3f940e9805a422c52e8d6520ee031e84e803b19f636047114003800e19b406382f505ba000c09e40e7813a41b2001c2f505ba0f540018a5d06e608742f286b30a9204d40b340c781ce0e442f280c70a0a1522073c00719a6087c03b86510bca06ac8c182ba818f001c336804f0d5e1aac396860b0a5202dc23540bb83ea0bb40f7403b807601ee4ec80068077027402790b903a602aa003c04f000e44dc027807b0176001c002803b2262013c541913b03521c6489c80b1140e23840c340bb827e01ee01d81d3000e02aa01dc007009e027485c4007826605a40998145035204cc0a2800700f600ec073809d07ba031c33980bb08ea1b2433380eb026e020c3fe8c5b13d20d2c12a82df03ce03a2075c4cd0c6a1db435c91ad0ba6127c2a483b91511031e002827f09ae03aa05dc133028a001c339807b007602741ee815b000a26b415b827f0d9202ec0de8667061e079c063415b8266051404e8007003219cc11683cb0ac21fc40aa802b062a33e40ae8246828b04cc09fc02702ed04ce073813320ee05143398019026604fc01983cb05c2152c84d8165143e42820a2c0e7007601ec09f8133028a030404e815b0126273483b415b80f604cc0ad908b099a00ec073813f028a030483b909b03c6498c711415b827e04cc060809d0e2a056c0b5c09304023e620adc0e702660adc83b414581823c7438a809d015e46a44f4809320ee0adc128413f81ce04cc0a2909e8267074c01d407b807601ec0e9909c80f704fc0ad8673003202741ee813300f600cc178816b16ee08bc6308cca826704fc0ad8673003204cc01983cb05c2152c0d08edb1a4e0adc7b481f32299068654181390342349c15b800503e6455c0b2915883433b940b28ee282b704fc099803b018206d405880af240246a40dc8edc827f039c8874133943e04fc09c8719026504fe0738719222d04ce38a917e8077039c04e813f007606fc099802d03421c540ad41a18272027454181a10e2643820d0c09d21c504ce04e8133027e00ec0df81a1003200b486f906d1e5a344c86288f503bd0686016809d20da027486f84d70342077e3f88e32837f027407390aa827f039c099809d027e06fc54181df0e26438a0efc0e7013a04cc09f81bf21be2a0c05888e1013a438c3bd81870d9a2ebc4bc41bf837e027487041bf813a04e4855413f813a04fc0ad81bf039e287c0d841bf813a04e4870415b813a089a09fc09d20da07fc04e807d1f5504ce04e90d681cf04fc04e80e7005a077c0998ea1213a41b452e815b213e001400682851c4504ce1ee8a83037e00140998ee11d1207846ac8ede83c310f408d92f10d1d06fe541809d037e26840ad91ad1d56438c08d8a5d21c106fe5418edd22f629740f0917882b7268426b827f1142056c8d4892318b61eac0df41df81ce00b409f809d07ba435c8b88ed9213604cc5418005165245d2073c13f013a039c0ef90d71db2074c036909b1506164c8ba824b1cbd077e21e887681cf030409f809d01ce3aac86f90d7218a2fa48368007001a4912073c17b03a6422c84e80e7213504fe0ef817b03be2a0c04e81e921ae45d48b8813f1652200c002809f229507a66ac8a830d4a05ca0f0c71302e5077e0ef909d013a41b450f90a116521c640be81d70009077e04e802d03a603045f490d683bb0ba42ae880510f9076604e8255012602dc80241c9a14227648ba41c3849e389a0dcc49d123206620dacd27000d065e0cb87ef082506c638c90b0834b287c41b41958e3243920c8c7192195062e38c8e38831304e40e0417f8e323aba0bdc1b5000d05de0b586a1062a32340c6918f1362084a0b5c35918f505a6124817e81bb02740278e2b1f4642f40fe807c8003000c00080dc82bf1c4c0294157800613ba0a8c715213d04ee145829d035504ce0138bf08137096c04d40cd8962) (ReplayFast.packedGroup 6 0x74c86a4035803e009c23a80290ea20394076800115b6013c029843d006a3e7c0e1906f0aa20fa497881d4806b074c01a80871f61014e84381d3217d013e001804f03a632740e7404f8006424c08a8bf48077160c06a400195b600cc001803b03a641c400090748077000c56d90a5000242a2019c08b20f9000638d85830192043492091ad16f246cc20b82770992063400040298152000c01680911c41009e0018073009a009c6898247002200a46fd8e5d1c8638f40f08d591cb500a6001804d0022069c64580070e3604348d689b71709007e00f8adb00063ea408990cc803f074c1b18003003e02f47cb401f800601340088bb31bf9005e00a8366802721ac4258985093a066404d832b06be0e1c103400782263812002d2f123ce0fac29a814c8007001c04e804f0006074c85c400380260014003801f0006027401480330272005c85580cd17d202e486b4033800e02740e990e08053000c04e8815002e3484862401783a6001e0038029213e12c400380172116004c78e804f210606ec8504029802e033400140178962001c00b80030cee1b0c3ca909f0052013c841907721421c4c0534029800e013c019908b0052420a019c00319de005a014c0070272427c0098252802f00cc00b800720ee04e484f8715000e004c78e804f21060274836801f000603240f9908b043600a403680928067005c00f800700263c74001809d009e41b484190772136428409c909f0e26032405888df040600a471181f301260cec8454029803e21343fe81b31232028a00bc0170962001c03d4017802e001c0b9909a803f000c0098057005a001c00f8d212115007e00f80070026015c0168f1d03e600cc001801300ae00b4003802921161b0c1ee867f24ba0542019c0070026015c01680030052422c36181c50026015c0168007182d00a6003801300ae00b40018475019a054200fc01300ae00b400bc0070155004e00b802d013a004c0e990168027004c001809d003e3aac01490ab013e4314066805902f900a600f809d002e04e4870871502da0444719401f83a6005e00f8017000e4014009809d20da00a408390768053001c09c909f0e2a001c09c909f013a004c00b816b2009007e00381d6802f1a2c00b80190d75005e0038003002e422c2f28184802f004c0038003013a013c23a80cd213e41b48418e231d4241dc21f8803031e046c2e98a132141004e00b8013001a000c04e80cd020a273401481d3003e00cc8578e37106e014a019c003019a074c00f809d202e42ac7198d5d1f5500a64e68017000603340068013000e427c05590a11c46057c83b401f813a013c06e900e802f0094001818510a222fc03380bf015a32bc2788013001a001c663809701ae09dc2c68a8105fa005c84f80030d86001c0278244802f02740e9883701a5004e00681ea800f150c001c00700060b7c16d80130cfa02ea009c01700060b7c01d8007013a0f7412b86c9002600a40598b07075a29ac2bd80c100b6074c02e801f16c2017c42040298026027400b86c900060b6c01d802902720bd4060803303a6018c02f8e28806700ec01481390026428483b80551c4500a60098017007600a4019908b213e427485090771c4613340d64033807602740e9801f00c220dc6e240298026000c16d803b013a00a417680c10066074c41b816d1c6500ce01d80172116305c6e2909c8053001c3358013002e000c4d882db0076062417d908b182e00641e581f311ee1dcc78e4013813a005c364800313620b6c003802902720eb42ac846300260fb401982fb01fe1602019c3c9171e0202014c09d002e1b2400182df13620b6c00383dd006600a40598a6b05f5018604e90c480b700ec00b908b213e1c545b0909c806700cc84e803300b6018403dc7192141018601d80172116133400182df069642843e5848d0f723c742e98bb680b7039c019c04f000626c48d182df04ae005c01d809d03a600cc02d800505520abc14184d70f3200ec04e81f32189016e01981d3013a00b400690ab0076027402d819102c605fa02dc03b0182000c16d82e1013a016c06d8be51d5500ce0e9809d0076431c856819502fa07cc019401780060b7c003803b013a005c0e98061027202cc03d90ad032a051c086407b802e0184003800305be02cc04f80050076135c14181d3013a1a5c8714063805a074c04e8139000e000c16f80b30076030490381b102d9018600b8a1f00c200ec0e9801f005a030404e800305be0d2c41b90e702da032c4bc8e3711fe174c6d08a9b04be0012030c03b03a6007c016809d0e2a032c47f806121c6368404f800480c3000c4d882db000e00a417d401f813a437a00bd09d00060b7c00380170e2a1c6484f80b32141005e073800305be0d2c5038f1d002e28ac83b40179e3a01cc01d81c701ce000c16f834b000e388c00681d9022d003e01388ec8007287c00b809d0006007c17e80d3001e01ec030809f17c5018601d801f021a051c007401f813a000c0e98140800701ec073803b00f6007c00180c1001e001c3468a1f03922a6c38c83211d41007e03d8e230076007c007843f10ed007e00b807b20ed003e00b807b003e41dc03d801f2116003c01d909d024e388a00fc00f002e00ec00180c1000e02740e986c900be007c102405f83a600ec003809d07ba018402f92071072))) (q (ReplayFast.packedGroup 6 0x6bc0ed85b7064e1c8c1b281dc801f023400e8015001e10fc01283e70bde032c42380390e4607f40a4803f101e202c42b889d1aee076c20a838d06461d6c2d586130041003e264843f011a005400e802507ce127c3f685ef0a1207f48d7880d2322105405a803f007a35dc0ed857b0b56184c0a182b505fa009c0ce84a5001d009e00191f1199100960fe843f1126226c97891af101a4644426810d082a00fc0ed8039035e1c8c2d58613024a0c9c3ad83650b0e220c174401d802a10fc046801d0bea07f40c18b1f1222224c309880d232200fc6bb81db0b620c9c1c6875b0043161c181880711b500760018015002f06040464015887e00540c18015087e14ec98440158a6e10fc299810880270f1c106820b005e1a2400c8b59047a27b41c54011862a053a006d21b004d00260018130800f08a4002c00903a6000c002804d01f1001600280111d02000c00880df000b000c009800d000a005c003911b094a1fc472181cd003a449a003c00d02263f0c00b80050226010c6ac8fcc800b000c01680f9002a001400e8003000e106c3f880f1093e2a2452285c50bf211c200ac003001a241a008c0032252044c0018a5d002e2a0c4688011135a1e4400a8fb31f8e3f347e7857506d21dec0cf89751bee00841974015802e00541eb85a2802f000c01680f88023000c00a802d00220d9c8404011805a005c5fa400d8022044c006802d1ab23e4a008c003001a00b4008400d800644a40168bf5022601dc014802500663ecc00680131bee067c7e3403382263f3403b81130052153c7d940298056091a012c02d17ea0076015831511d9004e001810f000600b438e80119ab24202004c003001205ba006c00300120034001801d000603e2006c1d302dd0026046802d011e02340088009001a012c7e34009801a023400480110e3a0f7c34680131f8605b4050401380220234004800d0e3a01e40b689f31bed0046089800d8006023400481d1047200340fe8d6f1c850036001808d03a208e40048fc507ae003402286c500fa0b9c896400d80062c3c046912b0006074411c912f0e32090c7a2816d008d002600191290e3a00340049251011a003408c806b00fe1b14018400d800a001c61b8adb0e3a064c2074007800644a2002c003110900060018007011a011c008804d0002421c70f90651ffa1c6c00683211d3900060018011009a001c02380010e364282000c00300260014008804d0002001c8458047004a070c08692f1188a498c83e4025a4c6000c026803b16f1004e00180070022013400280471c4e004c08a8e1c8027000c0038011009a085c0234011800a011c0038001027e422c00980111aca042c84f810d25e20094931808d0e9a00ca012cd65213e2ea408992631f21004e0008007027e422c0238e1f001a498c0144005804a00d401292630002001c8458005004a003402380290092070c009907c8093359402740299d3a41c4009cd650086427a002c003004a00340238007011a0134002908720ca3a740148ffc800b009493180030002001c026908b011a011c024906f201635346a481c320fa12940028012809f427c0cd8b788093000c02680470002001c8458a1920ed00960018047000e00940268090804b011c0038001191a422c70f801180223874012806f048d0046713819b213e00441ea40478006001c0008047191a3882023c003001a023493180352132422c8348e9f20ea1294023830504b6075440992f101120fac08e8f94808f000c83a8d65213e1c4c61880d0806b000c00ec7f10099001e0e98007003a009e00190ce803b001c0008003003a009c71e800307ae052a013c00300e248ac880401d801e007400189c0803f000c3ac401d800602bc914835b003a18a43328e57111e3b4200ec93f0299003e0019142800f001c089835b1066006a003c1d324350006000800f000e074c00e81d315b6487200ec0030f5d001e00180072132011c72e4007803a02a4003401d80060134079400f803e000400e8027006a003c0898003009a160c38d80730092427c08d81e5235a487c24f84171b3a132465f40498006013405c81531be202bc8d4808d001a3e3c7cd8e7b03322464510400f804e003c1b18011822600446f8400f8b060124473800f05fa044c6278e00806b000c02780351c41013e00180ed0022013484940278006009c8408e43008f239c02640278006009c70f8035809a0c540074027800603b4008804d17e900760e9801d004e2b6c911402780062b6c85a401d8006074c0138adb1c5e3274076810d235a00d400180ed003a1324278841721a215ec34b84bf031a09dc0ab402795b61c6c013810d01da160c38d91ad082e132401ac18d10420f8c13b804701a60bf48f6402783a6492200fc00300e6007c0e9802724562b6c08f4027803e074c013800315b642a2013cadb0189007e001801f011a009c072800d01da00440268ffb20ea418c74d80298e360c82013c00300a2388c0018028803f000c00f80271c82389c014c0c30099009e00180e501da41f4008804c803f074c02780e515b642c2000c01f004e00a400080351c4e074c027cadb1c7100d623a87511c46074c0ff804f000600d456d8e2e809f2b6c71540358e3604348d685830202325c20b40018006007c013847500521d4407280ed15b6000402780352132) (q (ReplayFast.packedGroup 5 0x8b401583150856148c0aa800788e233e4344801300220daa002c00300560c5402680190ce620249518573078a1722000c015062a000400b800f002a1fc4003802b041a001400d8590800b001c1088bfb0fe2150c002401b8d1205c41b54007898a000c003804513b5001e3f88bfb130200160018005150601043528007087a10fc06c8036800f000c002810d235a060c20a84130a66135c7ef817922d500060078015062a00040018a8317f618b2000c007002a003c18a89ad00021d5413b813b05e20b641a580e2800300540078017062a2a0c001800517f6000421f855f0305005e0018d08802b003c00a800f005a24ba00ac003005a424a007c00315d100360e98006801708cc003c00d1ad6000c0058007220200c4006400b801a002c0188d6b0019002e006800b1ad6000c4f78bcb08fa023456d802d088a2be496f82e105fa003c63f8e591c96007c01089af1bc9003e00192df15f20b841ad863113de0234016844500362f2c23e800f05e6005422789ef016208dc90081f7019e06ca00ac003005a05b42458236801f000c016844508fa074421981c107861c3c6d983ab02da000c245807d1cb5002e006800b003a005c1eb866f002a00c4046802d00ae0f5c337801515b62be496f82e105fa008c00192df05fa023457c82e1149a00948a0915f0042003a012c00325be0bf457c82e1011a003c49b871903ee00943fd802122d900961ad831313ea495c38082c922a5008e001808d005a015c5268f5d001e31fc09087e701ed005e001800d000e005c58781a2802f0034046802d0016005a00ec00d00160234016823080170014006800b011a00b431486c50502030200ac0030441003e04680c901a6213413b89e30365002e00e800c800f0034003800b011a00b40478003011a00b402b809500621112005cadb001e005400280251ad627bc1ad80750046002c04681d115f20584916806525be04d440f40258006008c0058214802b2b6c2058015003b2c3c0004015802a000c38e808d03a201d41ad8d6b15f24b7c31882e102c20bf4526893703ee00940428121003a3d72012c00325be0bf46b5808d004a4504010915e804b000c38a871925be0bf41ad86311ad602340129147003a4522012c00322ca008614180ef241d00764fa9257077e454a007c00f0e3a003c587801e801f000c046802d001e0054708401780ae00560589201011a03d457c400f9ad600c2003c00d0c521b140188003011a005400389c102d9001e0078006802b000c00b400f80060234016800f002a4122007c01d002a10fc04681fd001e2a2c55c80990f42227445385ef10164804920803f0072) (ReplayFast.packedGroup 2 0xd001205ec0d38001001e00b4002892f000600b484980058006013420d8003009a006400283d7142d00160348003009a1fc40058003062a013400c867300560d9c11680051512291421585f9107e001a002c003009a004409685f90c060012008c00b0006013400c83670ce6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40896 : (runProg 6 (evenMask 217) (s40896,get4 s40896 0) p40896).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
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
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [15] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 53] [15] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 53] [63] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6213 := (m.poolC false [9, 53] [15] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 58] [63] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6635 := (m.poolC false [40, 53] [63] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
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
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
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
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h9 h50 h51 h54 h61 h74 h75 h77 h89 h118 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u11 := (R u75 Z512 75)
  have u13 := (R u77 Z618 77)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u61 Z3105 61)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s40896 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3333,Z7494,(R u65 Z19 65)⟩,⟨Z999,Z4952,Z999,Z999⟩,⟨Z1759,Z5846,Z1759,Z1759⟩,⟨(R u112 Z2378 112),(R Z6760 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨Z263,Z3579,Z7598,Z263⟩,⟨Z1165,Z5334,Z1165,Z1165⟩,⟨(R (R Z1896 u5 5) u33 33),Z6054,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u113 Z2613 113),(R Z6908 u74 74),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z391,Z3821,(R (R Z7749 u54 54) u118 118),Z391⟩,⟨Z1378,Z5508,Z1378,Z1378⟩,⟨Z2027,(R (R (R Z6216 u54 54) u74 74) u118 118),Z2027,Z2027⟩,⟨(R Z2864 u54 54),Z7082,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨(R Z723 u74 74),Z4736,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1560 96),Z5707,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2201,(R (R Z6550 u54 54) u118 118),Z2201,Z2201⟩,⟨Z3075,(R Z7207 u74 74),Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3397,Z7523,(R u65 Z117 65)⟩,⟨Z1029,Z5063,Z1029,Z1029⟩,⟨Z1800,Z5866,Z1800,Z1800⟩,⟨(R u112 Z2431 112),Z6811,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z292,Z3645,(R (R Z7625 u54 54) u118 118),Z292⟩,⟨Z1193,Z5375,Z1193,Z1193⟩,⟨Z1925,Z6089,Z1925,Z1925⟩,⟨Z2668,(R (R Z6966 u54 54) u118 118),Z2668,Z2668⟩⟩,⟨⟨Z471,Z3852,Z7772,Z471⟩,⟨(R u75 Z1406 75),Z5558,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u112 Z2065 112),(R (R Z6384 u54 54) u118 118),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2947,Z7105,Z2947,Z2947⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4775,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1605 96),Z5747,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2232,(R (R Z6612 u54 54) u118 118),Z2232,Z2232⟩,⟨(R u61 Z3111 61),(R Z7228 u74 74),(R u61 Z3111 61),(R u61 Z3111 61)⟩⟩⟩,⟨⟨⟨Z173,Z3464,Z7542,Z173⟩,⟨(R (R Z1068 u5 5) u17 17),Z5164,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1828,(R Z5964 u74 74),Z1828,Z1828⟩,⟨(R u112 Z2476 112),Z6846,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z330,Z3675,Z7660,Z330⟩,⟨(R u32 Z1221 32),Z5405,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z1973 u118 118),Z6138,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u49 Z2700 49),Z7005,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z3874,Z7797,(R u75 (R Z564 u73 73) 75)⟩,⟨(R u96 Z1451 96),Z5582,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2110,(R (R Z6432 u54 54) u118 118),Z2110,Z2110⟩,⟨(R Z2993 u121 121),Z7135,(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z926,Z4817,Z926,Z926⟩,⟨(R u96 Z1648 96),Z5779,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2274 112),(R (R Z6676 u54 54) u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3184 u54 54),(R Z7255 u74 74),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩⟩,⟨⟨⟨Z191,Z3514,Z7564,Z191⟩,⟨Z1122,Z5270,Z1122,Z1122⟩,⟨Z1859,Z6008,Z1859,Z1859⟩,⟨(R u113 Z2511 113),(R (R Z6874 u54 54) u118 118),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z354,Z3760,(R (R Z7679 u54 54) u118 118),Z354⟩,⟨Z1307,Z5429,Z1307,Z1307⟩,⟨Z2009,Z6164,Z2009,Z2009⟩,⟨(R Z2813 u51 51),(R (R Z7029 u54 54) u118 118),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨(R u77 Z660 77),Z4512,Z7820,(R u77 Z660 77)⟩,⟨(R u32 Z1521 32),Z5668,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2164,Z6468,Z2164,Z2164⟩,⟨(R Z3021 u51 51),Z7154,(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨Z968,Z4868,Z968,Z968⟩,⟨Z1723,Z5814,Z1723,Z1723⟩,⟨(R u77 Z2334 77),Z6739,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3262,(R Z7275 u74 74),Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3341,Z7498,(R u65 Z27 65)⟩,⟨Z1015,Z4981,Z1015,Z1015⟩,⟨Z1763,Z5851,Z1763,Z1763⟩,⟨(R u112 Z2389 112),Z6794,(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z3617,Z7606,(R (R Z272 u2 2) u5 5)⟩,⟨Z1178,Z5342,Z1178,Z1178⟩,⟨Z1901,Z6064,Z1901,Z1901⟩,⟨(R u113 Z2617 113),(R (R (R Z6912 u54 54) u74 74) u118 118),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z400,Z3825,(R (R Z7754 u54 54) u118 118),Z400⟩,⟨(R u89 Z1390 89),Z5524,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u48 Z2032 48),(R Z6228 u74 74),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2873,Z7087,Z2873,Z2873⟩⟩,⟨⟨(R (R Z747 u11 11) u13 13),Z4745,(R (R Z747 u11 11) u13 13),(R (R Z747 u11 11) u13 13)⟩,⟨(R u32 Z1575 32),Z5720,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2217,Z6570,Z2217,Z2217⟩,⟨Z3086,(R Z7211 u74 74),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3434,Z7527,(R u65 Z127 65)⟩,⟨Z1035,Z5078,Z1035,Z1035⟩,⟨Z1810,Z5871,Z1810,Z1810⟩,⟨(R u112 Z2435 112),Z6819,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z297,Z3652,Z7645,Z297⟩,⟨Z1197,Z5379,Z1197,Z1197⟩,⟨Z1942,(R Z6104 u74 74),Z1942,Z1942⟩,⟨Z2675,Z6975,Z2675,Z2675⟩⟩,⟨⟨(R u75 Z544 75),Z3857,(R (R Z7777 u54 54) u118 118),(R u75 Z544 75)⟩,⟨(R u32 Z1420 32),Z5562,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2073 112),Z6402,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2962,Z7111,Z2962,Z2962⟩⟩,⟨⟨Z894,Z4785,Z894,Z894⟩,⟨Z1624,Z5751,Z1624,Z1624⟩,⟨Z2236,Z6632,Z2236,Z2236⟩,⟨(R u61 Z3117 61),(R Z7232 u74 74),(R u61 Z3117 61),(R u61 Z3117 61)⟩⟩⟩,⟨⟨⟨Z179,Z3491,(R (R Z7547 u54 54) u118 118),Z179⟩,⟨Z1076,Z5193,Z1076,Z1076⟩,⟨Z1844,Z5980,Z1844,Z1844⟩,⟨(R u112 Z2480 112),Z6854,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z335,Z3699,Z7664,Z335⟩,⟨(R u96 Z1236 96),Z5411,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1977,Z6143,Z1977,Z1977⟩,⟨(R (R Z2731 u118 118) u125 125),(R (R Z7011 u54 54) u118 118),(R (R Z2731 u118 118) u125 125),(R (R Z2731 u118 118) u125 125)⟩⟩,⟨⟨(R Z588 u11 11),Z3881,Z7801,(R Z588 u11 11)⟩,⟨(R u96 Z1458 96),Z5586,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R (R Z2135 u73 73) u121 121),Z6441,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨(R Z2997 u121 121),(R (R Z7140 u54 54) u118 118),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨(R Z931 u81 81),Z4821,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1652 96),Z5783,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2281 112),Z6696,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3211,(R (R (R Z7260 u54 54) u74 74) u118 118),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z3521,Z7571,(R u77 (R u65 Z225 65) 77)⟩,⟨Z1138,Z5284,Z1138,Z1138⟩,⟨Z1865,Z6014,Z1865,Z1865⟩,⟨(R u113 Z2550 113),Z6889,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z360,Z3764,Z7734,Z360⟩,⟨(R Z1330 u25 25),Z5464,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2015,(R Z6184 u74 74),Z2015,Z2015⟩,⟨Z2823,(R Z7039 u74 74),Z2823,Z2823⟩⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z4576,(R (R Z7825 u54 54) u118 118),(R u77 (R Z667 u73 73) 77)⟩,⟨(R u32 Z1532 32),Z5679,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2170,(R (R Z6474 u54 54) u118 118),Z2170,Z2170⟩,⟨Z3035,Z7159,Z3035,Z3035⟩⟩,⟨⟨Z972,Z4878,Z972,Z972⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5825,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2350 48),(R (R Z6743 u54 54) u118 118),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7280 u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3359,Z7504,(R u65 Z64 65)⟩,⟨Z1019,Z5017,Z1019,Z1019⟩,⟨(R (R Z1787 u3 3) u33 33),Z5857,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2405 48),Z6799,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z283,Z3632,Z7612,Z283⟩,⟨Z1185,Z5362,Z1185,Z1185⟩,⟨Z1912,Z6073,Z1912,Z1912⟩,⟨Z2646,Z6947,Z2646,Z2646⟩⟩,⟨⟨Z405,Z3829,(R (R Z7760 u54 54) u118 118),Z405⟩,⟨(R u89 (R u75 Z1398 75) 89),Z5534,(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨(R u48 Z2044 48),Z6366,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2892 u118 118),Z7091,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R u77 Z765 77),Z4758,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u32 Z1580 32),Z5730,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u75 Z2224 75),(R (R Z6584 u54 54) u118 118),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3100,(R Z7217 u74 74),Z3100,Z3100⟩⟩⟩,⟨⟨⟨Z141,Z3451,Z7532,Z141⟩,⟨Z1041,Z5105,Z1041,Z1041⟩,⟨Z1814,Z5930,Z1814,Z1814⟩,⟨(R u48 Z2457 48),Z6823,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z308,Z3660,Z7650,Z308⟩,⟨(R u32 Z1203 32),Z5388,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1954,Z6120,Z1954,Z1954⟩,⟨Z2679,Z6993,Z2679,Z2679⟩⟩,⟨⟨(R u75 Z555 75),Z3862,(R (R Z7782 u54 54) u118 118),(R u75 Z555 75)⟩,⟨(R u32 Z1430 32),Z5573,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2086,Z6416,Z2086,Z2086⟩,⟨(R Z2970 u50 50),Z7116,(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4803,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1632 32),Z5765,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2249 48),(R (R Z6636 u54 54) u118 118),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u61 Z3124 61),(R Z7236 u74 74),(R u61 Z3124 61),(R u61 Z3124 61)⟩⟩⟩,⟨⟨⟨Z183,Z3500,(R (R Z7552 u54 54) u118 118),Z183⟩,⟨(R Z1093 u81 81),Z5225,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1848,Z5991,Z1848,Z1848⟩,⟨(R u112 Z2484 112),Z6859,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z346,Z3710,Z7669,Z346⟩,⟨(R u96 Z1244 96),Z5415,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1993,(R (R Z6150 u54 54) u118 118),Z1993,Z1993⟩,⟨Z2791,(R (R Z7017 u54 54) u118 118),Z2791,Z2791⟩⟩,⟨⟨(R u75 Z600 75),Z4164,(R (R Z7808 u54 54) u118 118),(R u75 Z600 75)⟩,⟨(R u89 Z1497 89),Z5621,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2145,Z6454,Z2145,Z2145⟩,⟨Z3003,Z7145,Z3003,Z3003⟩⟩,⟨⟨Z936,Z4839,Z936,Z936⟩,⟨(R u96 Z1656 96),Z5787,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2292,Z6721,Z2292,Z2292⟩,⟨(R u61 Z3225 61),(R Z7266 u74 74),(R u61 Z3225 61),(R u61 Z3225 61)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3528,Z7588,(R u65 Z232 65)⟩,⟨(R Z1145 u118 118),Z5309,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z1869,Z6030,Z1869,Z1869⟩,⟨(R u113 Z2557 113),Z6895,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z378,Z3771,Z7739,Z378⟩,⟨(R u89 Z1338 89),Z5484,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2019,(R Z6194 u74 74),Z2019,Z2019⟩,⟨Z2834,(R Z7044 u74 74),Z2834,Z2834⟩⟩,⟨⟨(R Z692 u13 13),Z4620,(R (R Z7833 u54 54) u118 118),(R Z692 u13 13)⟩,⟨(R u96 Z1546 96),Z5686,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2184 u74 74),Z6484,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R Z3047 u121 121),(R (R Z7165 u54 54) u118 118),(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨(R Z985 u81 81),Z4902,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1751,Z5832,Z1751,Z1751⟩,⟨(R u48 Z2360 48),(R Z6751 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R (R Z7285 u54 54) u74 74) u118 118),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3388,Z7508,(R u65 Z71 65)⟩,⟨Z1024,Z5030,Z1024,Z1024⟩,⟨Z1796,Z5861,Z1796,Z1796⟩,⟨(R u48 Z2411 48),Z6803,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z287,Z3639,Z7616,Z287⟩,⟨Z1189,Z5370,Z1189,Z1189⟩,⟨Z1920,Z6080,Z1920,Z1920⟩,⟨(R (R Z2650 u50 50) u51 51),Z6955,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨(R u9 Z463 9),Z3842,Z7766,(R u9 Z463 9)⟩,⟨(R u89 (R u75 Z1402 75) 89),Z5547,(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,⟨(R u48 Z2050 48),Z6374,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u61 (R u49 Z2904 49) 61),Z7099,(R u61 (R u49 Z2904 49) 61),(R u61 (R u49 Z2904 49) 61)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4768,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1601 96),Z5741,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u75 Z2228 75),Z6604,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R u61 Z3106 61),(R (R (R Z7222 u54 54) u74 74) u118 118),(R u61 Z3106 61),(R u61 Z3106 61)⟩⟩⟩,⟨⟨⟨Z161,Z3456,Z7537,Z161⟩,⟨(R (R Z1063 u5 5) u17 17),Z5117,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1819,Z5958,Z1819,Z1819⟩,⟨(R u112 Z2472 112),Z6827,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3666,(R (R Z7655 u54 54) u118 118),(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1215 32),Z5394,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1963,Z6132,Z1963,Z1963⟩,⟨(R u49 Z2693 49),Z6997,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z3869,(R (R Z7788 u54 54) u118 118),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u96 Z1444 96),Z5577,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u9 Z2096 9),Z6424,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨Z2987,Z7131,Z2987,Z2987⟩⟩,⟨⟨Z922,Z4812,Z922,Z922⟩,⟨(R u96 Z1644 96),Z5775,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2259 48),Z6658,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u61 Z3131 61),(R Z7251 u74 74),(R u61 Z3131 61),(R u61 Z3131 61)⟩⟩⟩,⟨⟨⟨Z187,Z3506,(R (R Z7558 u54 54) u118 118),Z187⟩,⟨Z1100,Z5237,Z1100,Z1100⟩,⟨Z1854,Z5998,Z1854,Z1854⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z6865,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩⟩,⟨⟨Z350,Z3722,Z7674,Z350⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5423,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2001,Z6156,Z2001,Z2001⟩,⟨Z2807,(R (R Z7022 u54 54) u118 118),Z2807,Z2807⟩⟩,⟨⟨(R u77 Z653 77),Z4336,Z7813,(R u77 Z653 77)⟩,⟨(R u89 (R u77 Z1504 77) 89),Z5637,(R u89 (R u77 Z1504 77) 89),(R u89 (R u77 Z1504 77) 89)⟩,⟨Z2153,Z6462,Z2153,Z2153⟩,⟨Z3011,Z7149,Z3011,Z3011⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4860,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5809,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u61 Z2312 61),(R (R Z6726 u54 54) u118 118),(R u61 Z2312 61),(R u61 Z2312 61)⟩,⟨(R Z3258 u125 125),(R Z7270 u74 74),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3566,Z7593,(R u65 Z239 65)⟩,⟨Z1159,Z5322,Z1159,Z1159⟩,⟨Z1874,Z6046,Z1874,Z1874⟩,⟨(R u113 Z2603 113),Z6899,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z383,Z3794,Z7744,Z383⟩,⟨Z1351,Z5502,Z1351,Z1351⟩,⟨Z2023,(R Z6208 u74 74),Z2023,Z2023⟩,⟨Z2838,(R (R (R Z7048 u54 54) u74 74) u118 118),Z2838,Z2838⟩⟩,⟨⟨Z697,Z4720,(R (R Z7843 u54 54) u118 118),Z697⟩,⟨(R u96 Z1556 96),Z5702,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2188 u74 74),Z6536,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3052,(R Z7202 u74 74),Z3052,Z3052⟩⟩,⟨⟨Z990,Z4931,Z990,Z990⟩,⟨Z1755,Z5836,Z1755,Z1755⟩,⟨(R u48 Z2364 48),(R Z6756 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3322,Z7489,Z3322,Z3322⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3335,Z7495,(R u65 Z20 65)⟩,⟨Z1005,Z4966,Z1005,Z1005⟩,⟨Z1760,Z5847,Z1760,Z1760⟩,⟨(R u112 Z2385 112),(R Z6761 u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨Z267,Z3613,(R (R Z7600 u54 54) u118 118),Z267⟩,⟨Z1167,Z5336,Z1167,Z1167⟩,⟨(R (R Z1897 u5 5) u33 33),Z6061,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u113 Z2614 113),(R Z6909 u74 74),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z392,Z3822,Z7750,Z392⟩,⟨(R (R Z1383 u11 11) u25 25),Z5511,(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,⟨Z2028,(R Z6220 u74 74),Z2028,Z2028⟩,⟨Z2865,Z7083,Z2865,Z2865⟩⟩,⟨⟨Z724,Z4737,Z724,Z724⟩,⟨(R u96 Z1561 96),Z5711,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2203,(R (R Z6552 u54 54) u118 118),Z2203,Z2203⟩,⟨Z3077,(R Z7208 u74 74),Z3077,Z3077⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3399,Z7524,(R u65 Z118 65)⟩,⟨Z1030,Z5065,Z1030,Z1030⟩,⟨Z1801,Z5867,Z1801,Z1801⟩,⟨(R u112 Z2432 112),(R (R Z6813 u54 54) u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z294,Z3647,Z7630,Z294⟩,⟨Z1194,Z5376,Z1194,Z1194⟩,⟨Z1929,Z6090,Z1929,Z1929⟩,⟨Z2669,Z6969,Z2669,Z2669⟩⟩,⟨⟨Z472,Z3854,Z7773,Z472⟩,⟨(R u32 Z1414 32),Z5559,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2067 112),Z6388,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2956,Z7108,Z2956,Z2956⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4778,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1606 96),Z5748,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u75 Z2233 75),Z6614,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R u61 Z3112 61),(R Z7229 u74 74),(R u61 Z3112 61),(R u61 Z3112 61)⟩⟩⟩,⟨⟨⟨Z174,Z3465,Z7543,Z174⟩,⟨Z1070,Z5177,Z1070,Z1070⟩,⟨Z1832,Z5974,Z1832,Z1832⟩,⟨(R u112 Z2477 112),Z6849,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z332,Z3677,Z7661,Z332⟩,⟨(R u96 Z1229 96),Z5407,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z1974 u118 118),Z6139,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u113 Z2719 113),Z7006,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z565,Z3875,(R (R Z7798 u54 54) u118 118),Z565⟩,⟨(R u96 Z1452 96),Z5583,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2130 u121 121),Z6434,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R Z2994 u121 121),Z7137,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨Z927,Z4818,Z927,Z927⟩,⟨(R u96 Z1649 96),Z5780,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2275 112),(R (R Z6680 u54 54) u118 118),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R (R Z3206 u118 118) u125 125),(R Z7257 u74 74),(R (R Z3206 u118 118) u125 125),(R (R Z3206 u118 118) u125 125)⟩⟩⟩,⟨⟨⟨Z192,Z3515,Z7568,Z192⟩,⟨Z1126,Z5274,Z1126,Z1126⟩,⟨Z1860,(R (R Z6009 u54 54) u118 118),Z1860,Z1860⟩,⟨(R u113 Z2513 113),(R (R Z6875 u54 54) u118 118),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z356,Z3761,(R (R Z7680 u54 54) u118 118),Z356⟩,⟨Z1322,Z5430,Z1322,Z1322⟩,⟨Z2010,(R Z6178 u74 74),Z2010,Z2010⟩,⟨Z2815,Z7031,Z2815,Z2815⟩⟩,⟨⟨(R u77 Z664 77),Z4516,Z7821,(R u77 Z664 77)⟩,⟨(R u32 Z1523 32),Z5669,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2165,Z6470,Z2165,Z2165⟩,⟨(R Z3023 u51 51),Z7155,(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨Z969,Z4870,Z969,Z969⟩,⟨(R (R Z1733 u33 33) u50 50),Z5815,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u77 Z2336 77),Z6740,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3264,(R Z7276 u74 74),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3351,Z7499,(R u65 Z30 65)⟩,⟨Z1016,Z5001,Z1016,Z1016⟩,⟨Z1765,Z5852,Z1765,Z1765⟩,⟨(R u112 Z2390 112),Z6796,(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨Z276,Z3618,(R (R Z7607 u54 54) u118 118),Z276⟩,⟨Z1180,Z5353,Z1180,Z1180⟩,⟨Z1905,Z6066,Z1905,Z1905⟩,⟨Z2626,(R Z6913 u74 74),Z2626,Z2626⟩⟩,⟨⟨Z401,Z3826,Z7755,Z401⟩,⟨(R u75 Z1394 75),Z5526,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u48 Z2038 48),Z6350,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2876,Z7088,Z2876,Z2876⟩⟩,⟨⟨(R Z749 u11 11),Z4751,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u32 Z1576 32),Z5723,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2218,Z6572,Z2218,Z2218⟩,⟨Z3087,(R Z7212 u74 74),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3436,Z7528,(R u75 (R u65 Z128 65) 75)⟩,⟨Z1036,Z5088,Z1036,Z1036⟩,⟨Z1811,Z5872,Z1811,Z1811⟩,⟨(R u112 Z2436 112),Z6820,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z298,Z3654,(R (R Z7647 u54 54) u118 118),Z298⟩,⟨Z1198,Z5380,Z1198,Z1198⟩,⟨(R Z1948 u54 54),Z6114,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2676,(R (R Z6977 u54 54) u118 118),Z2676,Z2676⟩⟩,⟨⟨(R u75 Z545 75),Z3859,Z7778,(R u75 Z545 75)⟩,⟨(R u32 Z1424 32),Z5563,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2074 112),Z6404,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2965,Z7112,Z2965,Z2965⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4790,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u32 Z1627 32),Z5760,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2243 48),(R (R Z6633 u54 54) u118 118),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u61 Z3118 61),(R (R (R Z7233 u54 54) u74 74) u118 118),(R u61 Z3118 61),(R u61 Z3118 61)⟩⟩⟩,⟨⟨⟨Z180,Z3495,Z7548,Z180⟩,⟨Z1077,Z5198,Z1077,Z1077⟩,⟨Z1845,Z5982,Z1845,Z1845⟩,⟨(R u112 Z2481 112),Z6856,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z336,Z3703,Z7665,Z336⟩,⟨(R u96 Z1238 96),Z5412,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1988,Z6144,Z1988,Z1988⟩,⟨Z2787,Z7012,Z2787,Z2787⟩⟩,⟨⟨(R Z590 u11 11),Z4012,(R (R Z7803 u54 54) u118 118),(R Z590 u11 11)⟩,⟨Z1466,Z5597,Z1466,Z1466⟩,⟨Z2136,Z6442,Z2136,Z2136⟩,⟨Z2999,Z7141,Z2999,Z2999⟩⟩,⟨⟨(R Z932 u81 81),Z4824,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u96 Z1653 96),Z5784,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2285 112),Z6704,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u61 Z3222 61),(R Z7261 u74 74),(R u61 Z3222 61),(R u61 Z3222 61)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3524,Z7572,(R u65 Z226 65)⟩,⟨Z1142,Z5287,Z1142,Z1142⟩,⟨Z1866,Z6016,Z1866,Z1866⟩,⟨(R u113 Z2551 113),Z6891,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z374,Z3765,(R (R Z7736 u54 54) u118 118),Z374⟩,⟨Z1333,Z5477,Z1333,Z1333⟩,⟨Z2016,(R Z6185 u74 74),Z2016,Z2016⟩,⟨Z2827,(R Z7040 u74 74),Z2827,Z2827⟩⟩,⟨⟨(R u77 (R Z669 u73 73) 77),Z4588,Z7827,(R u77 (R Z669 u73 73) 77)⟩,⟨(R u32 Z1533 32),Z5681,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2176,(R (R Z6476 u54 54) u118 118),Z2176,Z2176⟩,⟨Z3044,Z7161,Z3044,Z3044⟩⟩,⟨⟨Z980,Z4880,Z980,Z980⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5827,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2351 48),Z6744,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7281 u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3378,Z7505,(R u65 Z65 65)⟩,⟨Z1021,Z5019,Z1021,Z1021⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5858,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2406 48),Z6800,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z284,Z3633,(R (R Z7613 u54 54) u118 118),Z284⟩,⟨Z1186,Z5363,Z1186,Z1186⟩,⟨Z1913,Z6074,Z1913,Z1913⟩,⟨Z2647,Z6950,Z2647,Z2647⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z3830,(R (R Z7761 u54 54) u118 118),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u89 Z1399 89),Z5538,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u48 Z2045 48),Z6368,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u49 Z2895 49),Z7092,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u75 Z767 75),Z4760,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u32 Z1582 32),Z5731,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u75 Z2225 75),Z6586,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3101,(R Z7218 u74 74),Z3101,Z3101⟩⟩⟩,⟨⟨⟨Z158,Z3452,(R (R Z7534 u54 54) u118 118),Z158⟩,⟨Z1042,Z5106,Z1042,Z1042⟩,⟨Z1815,(R (R Z5934 u54 54) u118 118),Z1815,Z1815⟩,⟨(R u48 Z2461 48),(R (R Z6824 u54 54) u118 118),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z309,Z3661,Z7652,Z309⟩,⟨(R u32 Z1206 32),Z5389,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1955,Z6122,Z1955,Z1955⟩,⟨Z2680,Z6994,Z2680,Z2680⟩⟩,⟨⟨(R u75 Z556 75),Z3863,Z7783,(R u75 Z556 75)⟩,⟨(R u32 Z1431 32),Z5574,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u9 Z2087 9),Z6418,(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨(R Z2971 u50 50),Z7128,(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4804,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1633 32),Z5766,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2253 48),Z6640,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u61 Z3126 61),(R Z7248 u74 74),(R u61 Z3126 61),(R u61 Z3126 61)⟩⟩⟩,⟨⟨⟨Z184,Z3501,Z7553,Z184⟩,⟨(R Z1094 u81 81),Z5229,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1850,Z5992,Z1850,Z1850⟩,⟨(R u112 Z2485 112),Z6861,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z347,Z3713,Z7670,Z347⟩,⟨(R u96 Z1245 96),Z5416,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1994,(R (R Z6151 u54 54) u118 118),Z1994,Z1994⟩,⟨Z2795,Z7018,Z2795,Z2795⟩⟩,⟨⟨Z611,Z4216,(R (R Z7809 u54 54) u118 118),Z611⟩,⟨(R u89 (R u77 Z1498 77) 89),Z5624,(R u89 (R u77 Z1498 77) 89),(R u89 (R u77 Z1498 77) 89)⟩,⟨Z2146,Z6456,Z2146,Z2146⟩,⟨Z3005,Z7146,Z3005,Z3005⟩⟩,⟨⟨Z941,Z4848,Z941,Z941⟩,⟨(R u96 Z1657 96),Z5788,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2295,Z6722,Z2295,Z2295⟩,⟨(R u61 Z3226 61),(R (R (R Z7267 u54 54) u74 74) u118 118),(R u61 Z3226 61),(R u61 Z3226 61)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3531,Z7589,(R u65 Z233 65)⟩,⟨(R Z1146 u118 118),Z5312,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1870,Z6032,Z1870,Z1870⟩,⟨(R u113 Z2558 113),(R (R Z6896 u54 54) u118 118),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z379,Z3773,Z7741,Z379⟩,⟨(R u89 Z1340 89),Z5486,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2020,(R Z6196 u74 74),Z2020,Z2020⟩,⟨Z2835,(R Z7045 u74 74),Z2835,Z2835⟩⟩,⟨⟨(R Z693 u13 13),Z4624,(R (R Z7834 u54 54) u118 118),(R Z693 u13 13)⟩,⟨(R u96 Z1547 96),Z5692,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2185 u74 74),Z6486,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z3048 u121 121),Z7167,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R Z986 u81 81),Z4903,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1752,Z5833,Z1752,Z1752⟩,⟨(R u48 Z2361 48),(R Z6752 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7287 u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3393,Z7509,(R Z87 u74 74)⟩,⟨Z1025,Z5053,Z1025,Z1025⟩,⟨Z1797,Z5862,Z1797,Z1797⟩,⟨(R u112 Z2428 112),Z6804,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z289,Z3641,(R (R Z7618 u54 54) u118 118),Z289⟩,⟨Z1190,Z5371,Z1190,Z1190⟩,⟨Z1922,(R (R Z6082 u54 54) u118 118),Z1922,Z1922⟩,⟨(R (R Z2651 u50 50) u51 51),Z6961,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R u9 Z465 9),Z3847,Z7769,(R u9 Z465 9)⟩,⟨(R u75 Z1403 75),Z5548,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u112 Z2058 112),Z6376,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u49 Z2907 49),Z7100,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4769,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1602 96),Z5742,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2229,Z6606,Z2229,Z2229⟩,⟨(R u61 Z3107 61),(R Z7223 u74 74),(R u61 Z3107 61),(R u61 Z3107 61)⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3460,Z7539,(R (R Z163 u2 2) u3 3)⟩,⟨(R Z1064 u17 17),Z5137,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z1820,Z5960,Z1820,Z1820⟩,⟨(R u112 Z2473 112),Z6839,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3668,Z7656,(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1216 32),Z5396,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1968,Z6134,Z1968,Z1968⟩,⟨(R u49 Z2694 49),Z6999,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z3870,(R (R Z7789 u54 54) u118 118),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u96 Z1445 96),Z5579,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u9 Z2099 9),Z6426,(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨Z2988,(R (R Z7132 u54 54) u118 118),Z2988,Z2988⟩⟩,⟨⟨Z923,Z4814,Z923,Z923⟩,⟨(R u96 Z1645 96),Z5776,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2261 48),Z6660,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3158,(R (R (R Z7252 u54 54) u74 74) u118 118),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z188,Z3509,(R (R Z7559 u54 54) u118 118),Z188⟩,⟨Z1101,Z5248,Z1101,Z1101⟩,⟨Z1856,Z6000,Z1856,Z1856⟩,⟨(R u113 Z2506 113),Z6866,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z351,Z3724,Z7675,Z351⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5424,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2004,Z6158,Z2004,Z2004⟩,⟨(R Z2808 u51 51),Z7023,(R Z2808 u51 51),(R Z2808 u51 51)⟩⟩,⟨⟨(R u77 Z654 77),Z4344,Z7815,(R u77 Z654 77)⟩,⟨(R u89 (R u77 Z1509 77) 89),Z5648,(R u89 (R u77 Z1509 77) 89),(R u89 (R u77 Z1509 77) 89)⟩,⟨Z2156,Z6465,Z2156,Z2156⟩,⟨Z3015,Z7150,Z3015,Z3015⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4861,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5811,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2326,(R Z6731 u74 74),Z2326,Z2326⟩,⟨(R Z3259 u125 125),(R Z7272 u74 74),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩⟩,⟨⟨⟨Z247,Z3568,Z7594,Z247⟩,⟨Z1160,Z5330,Z1160,Z1160⟩,⟨(R Z1892 u33 33),Z6048,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u113 Z2604 113),(R Z6904 u74 74),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z385,Z3799,Z7745,Z385⟩,⟨(R Z1359 u74 74),Z5505,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2024,(R Z6212 u74 74),Z2024,Z2024⟩,⟨Z2839,(R Z7049 u74 74),Z2839,Z2839⟩⟩,⟨⟨(R u77 Z705 77),Z4724,(R (R Z7844 u54 54) u118 118),(R u77 Z705 77)⟩,⟨(R u96 Z1557 96),Z5703,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2189,Z6544,Z2189,Z2189⟩,⟨Z3054,(R Z7203 u74 74),Z3054,Z3054⟩⟩,⟨⟨Z991,Z4937,Z991,Z991⟩,⟨Z1756,Z5837,Z1756,Z1756⟩,⟨(R u112 Z2375 112),(R Z6757 u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3326,Z7491,Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3337,(R (R Z7496 u54 54) u118 118),(R u65 Z23 65)⟩,⟨Z1010,Z4969,Z1010,Z1010⟩,⟨Z1761,Z5848,Z1761,Z1761⟩,⟨(R u112 Z2386 112),(R Z6762 u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨(R (R Z268 u2 2) u5 5),Z3615,Z7601,(R (R Z268 u2 2) u5 5)⟩,⟨Z1175,Z5337,Z1175,Z1175⟩,⟨Z1899,Z6062,Z1899,Z1899⟩,⟨(R u113 Z2615 113),(R Z6910 u74 74),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z395,Z3823,Z7751,Z395⟩,⟨(R u89 Z1388 89),Z5513,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2029,(R Z6224 u74 74),Z2029,Z2029⟩,⟨(R Z2866 u54 54),Z7085,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R (R Z745 u11 11) u13 13),Z4741,(R (R Z745 u11 11) u13 13),(R (R Z745 u11 11) u13 13)⟩,⟨(R u32 Z1573 32),Z5713,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2206,Z6556,Z2206,Z2206⟩,⟨Z3078,(R Z7209 u74 74),Z3078,Z3078⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3403,Z7525,(R u75 (R u65 Z125 65) 75)⟩,⟨Z1031,Z5073,Z1031,Z1031⟩,⟨Z1808,Z5869,Z1808,Z1808⟩,⟨(R u112 Z2433 112),Z6814,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z295,Z3649,Z7643,Z295⟩,⟨Z1195,Z5377,Z1195,Z1195⟩,⟨Z1931,Z6092,Z1931,Z1931⟩,⟨Z2670,Z6972,Z2670,Z2670⟩⟩,⟨⟨Z475,Z3855,Z7774,Z475⟩,⟨(R u32 Z1418 32),Z5560,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2070 112),Z6392,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2958,Z7109,Z2958,Z2958⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4779,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1607 96),Z5749,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u75 Z2234 75),Z6616,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨(R u61 Z3114 61),(R Z7230 u74 74),(R u61 Z3114 61),(R u61 Z3114 61)⟩⟩⟩,⟨⟨⟨Z177,Z3488,Z7544,Z177⟩,⟨Z1071,Z5189,Z1071,Z1071⟩,⟨Z1834,Z5976,Z1834,Z1834⟩,⟨(R u112 Z2478 112),(R (R Z6851 u54 54) u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z333,Z3684,(R (R Z7662 u54 54) u118 118),Z333⟩,⟨(R u96 Z1232 96),Z5409,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z1975 u118 118),Z6140,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u113 Z2720 113),Z7007,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z579,Z3877,Z7799,Z579⟩,⟨(R u96 Z1456 96),Z5584,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6436,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R Z2995 u121 121),Z7138,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z929,Z4819,Z929,Z929⟩,⟨(R u96 Z1650 96),Z5781,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2279 112),(R (R Z6684 u54 54) u118 118),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3207 u125 125),(R Z7258 u74 74),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩⟩,⟨⟨⟨Z193,Z3517,Z7569,Z193⟩,⟨Z1127,Z5275,Z1127,Z1127⟩,⟨Z1863,(R (R Z6011 u54 54) u118 118),Z1863,Z1863⟩,⟨(R u113 Z2516 113),(R (R Z6876 u54 54) u118 118),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z357,Z3762,Z7683,Z357⟩,⟨Z1327,Z5433,Z1327,Z1327⟩,⟨Z2013,(R Z6180 u74 74),Z2013,Z2013⟩,⟨Z2816,Z7032,Z2816,Z2816⟩⟩,⟨⟨(R u77 (R Z665 u73 73) 77),Z4528,(R (R Z7823 u54 54) u118 118),(R u77 (R Z665 u73 73) 77)⟩,⟨(R u32 Z1530 32),Z5671,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2167,Z6472,Z2167,Z2167⟩,⟨(R Z3025 u51 51),Z7156,(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨Z970,Z4875,Z970,Z970⟩,⟨(R (R Z1734 u2 2) u33 33),Z5816,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u77 Z2339 77),Z6741,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7278 u54 54) u74 74) u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3352,Z7502,(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z1017,Z5013,Z1017,Z1017⟩,⟨Z1770,Z5855,Z1770,Z1770⟩,⟨(R u48 Z2402 48),Z6797,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z277,Z3619,Z7608,Z277⟩,⟨Z1181,Z5359,Z1181,Z1181⟩,⟨Z1906,Z6068,Z1906,Z1906⟩,⟨Z2628,(R Z6914 u74 74),Z2628,Z2628⟩⟩,⟨⟨Z403,Z3827,Z7757,Z403⟩,⟨Z1395,Z5529,Z1395,Z1395⟩,⟨(R u48 Z2039 48),Z6354,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2885,Z7089,Z2885,Z2885⟩⟩,⟨⟨(R u77 (R u75 Z761 75) 77),Z4752,(R u77 (R u75 Z761 75) 77),(R u77 (R u75 Z761 75) 77)⟩,⟨(R u32 Z1577 32),Z5724,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u75 Z2219 75),Z6578,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3092,(R Z7213 u74 74),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3437,Z7529,(R u75 (R u65 Z129 65) 75)⟩,⟨Z1037,Z5092,Z1037,Z1037⟩,⟨Z1812,(R Z5887 u74 74),Z1812,Z1812⟩,⟨(R u112 Z2437 112),Z6821,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z299,Z3656,Z7648,Z299⟩,⟨Z1199,Z5381,Z1199,Z1199⟩,⟨(R Z1950 u54 54),Z6116,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2677,Z6978,Z2677,Z2677⟩⟩,⟨⟨(R u75 Z547 75),Z3860,Z7779,(R u75 Z547 75)⟩,⟨(R u32 Z1425 32),Z5564,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2076 112),Z6410,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2967 u50 50),(R (R Z7113 u54 54) u118 118),(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4794,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u32 Z1628 32),Z5762,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2247 48),(R (R Z6634 u54 54) u118 118),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u61 Z3120 61),(R Z7234 u74 74),(R u61 Z3120 61),(R u61 Z3120 61)⟩⟩⟩,⟨⟨⟨Z181,Z3496,Z7549,Z181⟩,⟨(R Z1089 u81 81),Z5208,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1846,Z5989,Z1846,Z1846⟩,⟨(R u112 Z2482 112),Z6857,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z342,Z3704,Z7667,Z342⟩,⟨(R u96 Z1241 96),Z5413,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1989,Z6148,Z1989,Z1989⟩,⟨Z2789,Z7014,Z2789,Z2789⟩⟩,⟨⟨Z591,Z4020,Z7804,Z591⟩,⟨(R u61 Z1475 61),Z5610,(R u61 Z1475 61),(R u61 Z1475 61)⟩,⟨Z2138,Z6443,Z2138,Z2138⟩,⟨Z3000,Z7142,Z3000,Z3000⟩⟩,⟨⟨(R Z933 u81 81),Z4825,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u96 Z1654 96),Z5785,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2286 112),(R Z6714 u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u61 Z3223 61),(R Z7262 u74 74),(R u61 Z3223 61),(R u61 Z3223 61)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3525,(R (R Z7573 u54 54) u118 118),(R u65 Z227 65)⟩,⟨(R Z1143 u118 118),Z5289,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z1867,Z6020,Z1867,Z1867⟩,⟨(R u113 Z2552 113),Z6893,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z375,Z3767,Z7737,Z375⟩,⟨(R u89 Z1335 89),Z5479,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2017,(R Z6186 u74 74),Z2017,Z2017⟩,⟨Z2829,(R Z7041 u74 74),Z2829,Z2829⟩⟩,⟨⟨(R u77 (R Z670 u73 73) 77),Z4592,Z7828,(R u77 (R Z670 u73 73) 77)⟩,⟨(R u32 Z1534 32),Z5682,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2179,Z6478,Z2179,Z2179⟩,⟨Z3045,(R (R Z7163 u54 54) u118 118),Z3045,Z3045⟩⟩,⟨⟨(R Z983 u81 81),Z4882,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1749,Z5830,Z1749,Z1749⟩,⟨(R u48 Z2352 48),Z6746,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R Z7283 u54 54) u74 74) u118 118),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3384,Z7506,(R u65 Z67 65)⟩,⟨Z1022,Z5020,Z1022,Z1022⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5859,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2408 48),(R (R Z6801 u54 54) u118 118),(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z285,Z3635,Z7614,Z285⟩,⟨Z1187,Z5368,Z1187,Z1187⟩,⟨Z1918,Z6075,Z1918,Z1918⟩,⟨Z2648,Z6952,Z2648,Z2648⟩⟩,⟨⟨(R (R (R (R u9 Z429 9) u11 11) u13 13) u25 25),Z3831,Z7763,(R (R (R (R u9 Z429 9) u11 11) u13 13) u25 25)⟩,⟨(R u89 (R u75 Z1400 75) 89),Z5541,(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨(R u48 Z2047 48),Z6370,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u61 (R u49 Z2898 49) 61),Z7093,(R u61 (R u49 Z2898 49) 61),(R u61 (R u49 Z2898 49) 61)⟩⟩,⟨⟨Z777,Z4762,Z777,Z777⟩,⟨(R u96 Z1599 96),Z5738,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2226,Z6588,Z2226,Z2226⟩,⟨Z3103,(R Z7220 u74 74),Z3103,Z3103⟩⟩⟩,⟨⟨⟨Z159,Z3454,Z7535,Z159⟩,⟨Z1044,Z5107,Z1044,Z1044⟩,⟨Z1817,Z5954,Z1817,Z1817⟩,⟨(R u48 Z2465 48),Z6825,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z310,Z3663,Z7653,Z310⟩,⟨(R u32 Z1209 32),Z5391,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1957,Z6124,Z1957,Z1957⟩,⟨Z2681,Z6995,Z2681,Z2681⟩⟩,⟨⟨(R u75 Z557 75),Z3866,Z7785,(R u75 Z557 75)⟩,⟨(R u32 Z1432 32),Z5575,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u9 Z2090 9),Z6420,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨Z2984,Z7129,Z2984,Z2984⟩⟩,⟨⟨Z920,Z4805,Z920,Z920⟩,⟨(R u32 Z1642 32),Z5767,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2254 48),Z6648,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u61 Z3127 61),(R Z7249 u74 74),(R u61 Z3127 61),(R u61 Z3127 61)⟩⟩⟩,⟨⟨⟨Z185,Z3503,Z7555,Z185⟩,⟨Z1095,Z5230,Z1095,Z1095⟩,⟨Z1851,Z5994,Z1851,Z1851⟩,⟨(R u112 Z2487 112),Z6863,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z348,Z3715,Z7671,Z348⟩,⟨(R u96 Z1247 96),Z5417,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1995,(R (R Z6152 u54 54) u118 118),Z1995,Z1995⟩,⟨Z2796,Z7019,Z2796,Z2796⟩⟩,⟨⟨(R Z617 u74 74),Z4224,(R (R Z7810 u54 54) u118 118),(R Z617 u74 74)⟩,⟨(R u77 Z1500 77),Z5634,(R u77 Z1500 77),(R u77 Z1500 77)⟩,⟨Z2150,Z6458,Z2150,Z2150⟩,⟨Z3006,(R (R Z7147 u54 54) u118 118),Z3006,Z3006⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4857,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u96 Z1658 96),Z5797,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u61 Z2303 61),Z6724,(R u61 Z2303 61),(R u61 Z2303 61)⟩,⟨Z3254,(R Z7268 u74 74),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z3533,Z7590,(R u77 (R u65 Z237 65) 77)⟩,⟨(R Z1147 u118 118),Z5313,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1871,(R Z6034 u74 74),Z1871,Z1871⟩,⟨(R Z2574 u118 118),Z6897,(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨Z380,Z3774,Z7742,Z380⟩,⟨(R u89 Z1342 89),Z5487,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2021,(R Z6200 u74 74),Z2021,Z2021⟩,⟨Z2836,(R Z7046 u74 74),Z2836,Z2836⟩⟩,⟨⟨(R Z694 u13 13),Z4664,(R (R Z7835 u54 54) u118 118),(R Z694 u13 13)⟩,⟨(R u96 Z1548 96),Z5697,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2186 u74 74),Z6488,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R Z3049 u121 121),Z7168,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R Z988 u81 81),Z4911,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1753,Z5834,Z1753,Z1753⟩,⟨(R u48 Z2362 48),(R Z6754 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3318,(R Z7288 u74 74),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3394,Z7510,(R u65 Z115 65)⟩,⟨Z1027,Z5056,Z1027,Z1027⟩,⟨Z1798,Z5864,Z1798,Z1798⟩,⟨(R u112 Z2429 112),Z6808,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z290,Z3642,(R (R Z7623 u54 54) u118 118),Z290⟩,⟨Z1191,Z5372,Z1191,Z1191⟩,⟨Z1923,(R (R Z6084 u54 54) u118 118),Z1923,Z1923⟩,⟨(R (R Z2652 u50 50) u51 51),Z6962,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R u9 Z466 9),Z3848,Z7770,(R u9 Z466 9)⟩,⟨Z1404,Z5550,Z1404,Z1404⟩,⟨(R u112 Z2061 112),Z6378,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u61 (R u49 Z2910 49) 61),(R (R Z7102 u54 54) u118 118),(R u61 (R u49 Z2910 49) 61),(R u61 (R u49 Z2910 49) 61)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4770,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1603 96),Z5743,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u75 Z2230 75),Z6608,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R u61 Z3108 61),(R Z7224 u74 74),(R u61 Z3108 61),(R u61 Z3108 61)⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3462,Z7540,(R (R Z164 u2 2) u3 3)⟩,⟨(R (R Z1065 u5 5) u17 17),Z5148,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1821,(R Z5961 u74 74),Z1821,Z1821⟩,⟨(R u112 Z2474 112),Z6841,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3670,Z7657,(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1218 32),Z5400,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z1971 u118 118),Z6136,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u61 (R u49 Z2698 49) 61),Z7002,(R u61 (R u49 Z2698 49) 61),(R u61 (R u49 Z2698 49) 61)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z3871,Z7792,(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1446 96),Z5580,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u9 Z2102 9),Z6428,(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨Z2991,Z7133,Z2991,Z2991⟩⟩,⟨⟨Z924,Z4815,Z924,Z924⟩,⟨(R u96 Z1646 96),Z5777,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2269 112),Z6664,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u61 Z3164 61),(R Z7253 u74 74),(R u61 Z3164 61),(R u61 Z3164 61)⟩⟩⟩,⟨⟨⟨Z189,Z3510,Z7561,Z189⟩,⟨Z1116,Z5257,Z1116,Z1116⟩,⟨Z1857,Z6002,Z1857,Z1857⟩,⟨(R u113 Z2507 113),Z6867,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z352,Z3756,Z7676,Z352⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5425,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2006,Z6160,Z2006,Z2006⟩,⟨(R Z2809 u51 51),(R (R Z7027 u54 54) u118 118),(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨(R u77 Z658 77),Z4392,(R (R Z7818 u54 54) u118 118),(R u77 Z658 77)⟩,⟨Z1519,Z5649,Z1519,Z1519⟩,⟨Z2159,Z6466,Z2159,Z2159⟩,⟨Z3018,Z7152,Z3018,Z3018⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4862,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5812,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u77 Z2328 77),Z6734,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨(R Z3260 u125 125),(R (R (R Z7273 u54 54) u74 74) u118 118),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩⟩,⟨⟨⟨Z261,Z3569,Z7595,Z261⟩,⟨Z1161,Z5332,Z1161,Z1161⟩,⟨(R (R Z1893 u5 5) u33 33),Z6050,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u113 Z2605 113),(R Z6905 u74 74),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z386,Z3800,Z7746,Z386⟩,⟨Z1360,Z5506,Z1360,Z1360⟩,⟨Z2025,(R (R (R Z6213 u54 54) u74 74) u118 118),Z2025,Z2025⟩,⟨Z2840,(R Z7050 u74 74),Z2840,Z2840⟩⟩,⟨⟨(R u77 Z706 77),Z4732,(R (R Z7846 u54 54) u118 118),(R u77 Z706 77)⟩,⟨(R u96 Z1558 96),Z5704,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2197,Z6546,Z2197,Z2197⟩,⟨Z3073,(R Z7205 u74 74),Z3073,Z3073⟩⟩,⟨⟨Z992,Z4938,Z992,Z992⟩,⟨Z1757,Z5844,Z1757,Z1757⟩,⟨(R u112 Z2376 112),(R Z6758 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3328,Z7492,Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3339,Z7497,(R u65 Z24 65)⟩,⟨Z1014,Z4971,Z1014,Z1014⟩,⟨Z1762,Z5849,Z1762,Z1762⟩,⟨(R u112 Z2387 112),Z6793,(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z3616,Z7603,(R (R Z270 u2 2) u5 5)⟩,⟨Z1177,Z5339,Z1177,Z1177⟩,⟨Z1900,Z6063,Z1900,Z1900⟩,⟨(R u113 Z2616 113),(R Z6911 u74 74),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z398,Z3824,Z7752,Z398⟩,⟨(R u89 (R u75 Z1389 75) 89),Z5522,(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨Z2030,(R Z6226 u74 74),Z2030,Z2030⟩,⟨Z2872,Z7086,Z2872,Z2872⟩⟩,⟨⟨(R (R Z746 u11 11) u13 13),Z4743,(R (R Z746 u11 11) u13 13),(R (R Z746 u11 11) u13 13)⟩,⟨(R u32 Z1574 32),Z5714,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2212 u11 11),Z6564,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3080,(R (R (R Z7210 u54 54) u74 74) u118 118),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3433,(R (R Z7526 u54 54) u118 118),(R u65 Z126 65)⟩,⟨Z1034,Z5074,Z1034,Z1034⟩,⟨Z1809,Z5870,Z1809,Z1809⟩,⟨(R u112 Z2434 112),Z6816,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z296,Z3651,Z7644,Z296⟩,⟨Z1196,Z5378,Z1196,Z1196⟩,⟨Z1937,(R Z6102 u74 74),Z1937,Z1937⟩,⟨Z2673,Z6973,Z2673,Z2673⟩⟩,⟨⟨Z478,Z3856,Z7776,Z478⟩,⟨(R u32 Z1419 32),Z5561,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2071 112),Z6396,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2959,Z7110,Z2959,Z2959⟩⟩,⟨⟨Z883,Z4784,Z883,Z883⟩,⟨(R u96 Z1608 96),Z5750,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u75 Z2235 75),Z6624,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R u61 Z3115 61),(R Z7231 u74 74),(R u61 Z3115 61),(R u61 Z3115 61)⟩⟩⟩,⟨⟨⟨Z178,Z3489,Z7546,Z178⟩,⟨Z1072,Z5192,Z1072,Z1072⟩,⟨Z1843,Z5978,Z1843,Z1843⟩,⟨(R u112 Z2479 112),Z6852,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z334,Z3688,Z7663,Z334⟩,⟨(R u96 Z1235 96),Z5410,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z1976 u118 118),Z6142,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u113 Z2726 113),Z7009,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z585,Z3878,Z7800,Z585⟩,⟨(R u96 Z1457 96),Z5585,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R (R Z2134 u73 73) u121 121),Z6440,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R Z2996 u121 121),Z7139,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨(R Z930 u81 81),Z4820,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u96 Z1651 96),Z5782,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2280 112),Z6692,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R (R Z3208 u118 118) u125 125),(R Z7259 u74 74),(R (R Z3208 u118 118) u125 125),(R (R Z3208 u118 118) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3519,Z7570,(R u65 Z221 65)⟩,⟨Z1133,Z5277,Z1133,Z1133⟩,⟨Z1864,(R (R Z6012 u54 54) u118 118),Z1864,Z1864⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),(R Z6884 u74 74),(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩⟩,⟨⟨Z359,Z3763,Z7685,Z359⟩,⟨(R Z1329 u25 25),Z5453,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2014,(R Z6182 u74 74),Z2014,Z2014⟩,⟨Z2817,Z7034,Z2817,Z2817⟩⟩,⟨⟨(R u77 (R Z666 u73 73) 77),Z4560,(R (R Z7824 u54 54) u118 118),(R u77 (R Z666 u73 73) 77)⟩,⟨(R u32 Z1531 32),Z5678,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2168,(R (R Z6473 u54 54) u118 118),Z2168,Z2168⟩,⟨Z3031,(R (R Z7158 u54 54) u118 118),Z3031,Z3031⟩⟩,⟨⟨Z971,Z4877,Z971,Z971⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5824,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R Z2342 u125 125),Z6742,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7279 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3357,Z7503,(R u65 Z62 65)⟩,⟨Z1018,Z5014,Z1018,Z1018⟩,⟨(R (R Z1786 u33 33) u51 51),Z5856,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2403 48),Z6798,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z282,Z3620,Z7610,Z282⟩,⟨Z1184,Z5360,Z1184,Z1184⟩,⟨Z1911,Z6070,Z1911,Z1911⟩,⟨Z2645,(R Z6915 u74 74),Z2645,Z2645⟩⟩,⟨⟨Z404,Z3828,(R (R Z7759 u54 54) u118 118),Z404⟩,⟨(R u89 Z1397 89),Z5531,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u48 Z2041 48),Z6362,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2890 u118 118),(R (R Z7090 u54 54) u118 118),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R u77 (R u75 Z762 75) 77),Z4754,(R u77 (R u75 Z762 75) 77),(R u77 (R u75 Z762 75) 77)⟩,⟨(R u32 Z1578 32),Z5727,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2223,Z6580,Z2223,Z2223⟩,⟨Z3093,(R Z7215 u74 74),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3439,Z7531,(R u65 Z130 65)⟩,⟨Z1040,Z5101,Z1040,Z1040⟩,⟨Z1813,Z5907,Z1813,Z1813⟩,⟨(R u48 Z2456 48),Z6822,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z300,Z3658,Z7649,Z300⟩,⟨Z1200,Z5386,Z1200,Z1200⟩,⟨Z1951,Z6118,Z1951,Z1951⟩,⟨Z2678,Z6980,Z2678,Z2678⟩⟩,⟨⟨(R u75 Z548 75),Z3861,Z7780,(R u75 Z548 75)⟩,⟨(R u32 Z1426 32),Z5565,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2083,Z6414,Z2083,Z2083⟩,⟨(R Z2968 u50 50),Z7114,(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4799,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1629 32),Z5764,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2248 48),(R (R Z6635 u54 54) u118 118),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u61 Z3121 61),(R Z7235 u74 74),(R u61 Z3121 61),(R u61 Z3121 61)⟩⟩⟩,⟨⟨⟨Z182,Z3498,Z7550,Z182⟩,⟨(R Z1091 u81 81),Z5223,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1847,Z5990,Z1847,Z1847⟩,⟨(R u112 Z2483 112),(R (R Z6858 u54 54) u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z345,Z3708,(R (R Z7668 u54 54) u118 118),Z345⟩,⟨(R u96 Z1242 96),Z5414,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1990,(R (R Z6149 u54 54) u118 118),Z1990,Z1990⟩,⟨Z2790,Z7016,Z2790,Z2790⟩⟩,⟨⟨(R u75 Z599 75),Z4096,Z7806,(R u75 Z599 75)⟩,⟨(R u61 Z1481 61),Z5613,(R u61 Z1481 61),(R u61 Z1481 61)⟩,⟨Z2144,Z6444,Z2144,Z2144⟩,⟨Z3002,Z7143,Z3002,Z3002⟩⟩,⟨⟨(R Z934 u81 81),Z4828,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u96 Z1655 96),Z5786,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2287 112),Z6719,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u61 Z3224 61),(R Z7263 u74 74),(R u61 Z3224 61),(R u61 Z3224 61)⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z3527,Z7576,(R u77 (R u65 Z231 65) 77)⟩,⟨(R Z1144 u118 118),Z5291,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z1868,Z6024,Z1868,Z1868⟩,⟨(R u113 Z2556 113),Z6894,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z377,Z3769,Z7738,Z377⟩,⟨(R u89 Z1337 89),Z5480,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2018,(R Z6188 u74 74),Z2018,Z2018⟩,⟨Z2832,(R Z7043 u74 74),Z2832,Z2832⟩⟩,⟨⟨Z671,Z4596,Z7830,Z671⟩,⟨(R u32 Z1535 32),Z5685,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2183,Z6480,Z2183,Z2183⟩,⟨(R Z3046 u121 121),(R (R Z7164 u54 54) u118 118),(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R Z984 u81 81),Z4900,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1750,Z5831,Z1750,Z1750⟩,⟨(R u48 Z2359 48),(R Z6750 u74 74),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R Z7284 u54 54) u74 74) u118 118),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3385,(R (R Z7507 u54 54) u118 118),(R u65 Z68 65)⟩,⟨Z1023,Z5028,Z1023,Z1023⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5860,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2410 48),Z6802,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z286,Z3637,Z7615,Z286⟩,⟨Z1188,Z5369,Z1188,Z1188⟩,⟨Z1919,Z6076,Z1919,Z1919⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z6954 u54 54) u118 118),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨(R u9 Z460 9),Z3832,Z7764,(R u9 Z460 9)⟩,⟨(R u89 Z1401 89),Z5543,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u48 Z2048 48),Z6372,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u49 Z2901 49),Z7097,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4767,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1600 96),Z5740,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2227,Z6596,Z2227,Z2227⟩,⟨Z3104,(R Z7221 u74 74),Z3104,Z3104⟩⟩⟩,⟨⟨⟨Z160,Z3455,Z7536,Z160⟩,⟨Z1046,Z5109,Z1046,Z1046⟩,⟨Z1818,Z5956,Z1818,Z1818⟩,⟨(R u48 Z2471 48),Z6826,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z320,Z3665,Z7654,Z320⟩,⟨(R u32 Z1210 32),Z5393,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1959,Z6130,Z1959,Z1959⟩,⟨(R u61 (R u49 Z2692 49) 61),(R (R Z6996 u54 54) u118 118),(R u61 (R u49 Z2692 49) 61),(R u61 (R u49 Z2692 49) 61)⟩⟩,⟨⟨(R u75 Z558 75),Z3868,(R (R Z7787 u54 54) u118 118),(R u75 Z558 75)⟩,⟨(R u96 Z1440 96),Z5576,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u9 Z2093 9),Z6422,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨Z2986,Z7130,Z2986,Z2986⟩⟩,⟨⟨Z921,Z4807,Z921,Z921⟩,⟨(R u96 Z1643 96),Z5773,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2255 48),(R (R Z6656 u54 54) u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u61 Z3130 61),(R Z7250 u74 74),(R u61 Z3130 61),(R u61 Z3130 61)⟩⟩⟩,⟨⟨⟨Z186,Z3505,(R (R Z7557 u54 54) u118 118),Z186⟩,⟨Z1096,Z5234,Z1096,Z1096⟩,⟨Z1852,Z5996,Z1852,Z1852⟩,⟨(R u49 Z2499 49),(R (R Z6864 u54 54) u118 118),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z349,Z3719,(R (R Z7673 u54 54) u118 118),Z349⟩,⟨(R u89 Z1281 89),Z5422,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z1996,Z6154,Z1996,Z1996⟩,⟨Z2797,Z7020,Z2797,Z2797⟩⟩,⟨⟨(R u77 Z647 77),Z4288,Z7812,(R u77 Z647 77)⟩,⟨(R u89 Z1503 89),Z5636,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2151,Z6460,Z2151,Z2151⟩,⟨Z3009,Z7148,Z3009,Z3009⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4859,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5801,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u61 Z2309 61),Z6725,(R u61 Z2309 61),(R u61 Z2309 61)⟩,⟨Z3255,(R Z7269 u74 74),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z3564,(R (R Z7592 u54 54) u118 118),(R u77 (R u65 Z238 65) 77)⟩,⟨Z1148,Z5318,Z1148,Z1148⟩,⟨Z1873,(R Z6036 u74 74),Z1873,Z1873⟩,⟨(R u113 Z2602 113),Z6898,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z382,Z3793,(R (R Z7743 u54 54) u118 118),Z382⟩,⟨Z1348,Z5493,Z1348,Z1348⟩,⟨Z2022,(R Z6206 u74 74),Z2022,Z2022⟩,⟨Z2837,(R Z7047 u74 74),Z2837,Z2837⟩⟩,⟨⟨(R Z695 u13 13),Z4716,Z7838,(R Z695 u13 13)⟩,⟨(R u96 Z1549 96),Z5701,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2187 u74 74),Z6534,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R Z3051 u121 121),Z7170,(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨Z989,Z4927,Z989,Z989⟩,⟨Z1754,Z5835,Z1754,Z1754⟩,⟨(R u48 Z2363 48),(R Z6755 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3320,(R Z7290 u74 74),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3395,Z7522,(R u75 (R u65 Z116 65) 75)⟩,⟨Z1028,Z5058,Z1028,Z1028⟩,⟨Z1799,Z5865,Z1799,Z1799⟩,⟨(R u112 Z2430 112),Z6809,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z291,Z3644,(R (R Z7624 u54 54) u118 118),Z291⟩,⟨Z1192,Z5374,Z1192,Z1192⟩,⟨Z1924,Z6086,Z1924,Z1924⟩,⟨Z2664,Z6964,Z2664,Z2664⟩⟩,⟨⟨(R u9 Z469 9),Z3849,(R (R Z7771 u54 54) u118 118),(R u9 Z469 9)⟩,⟨(R u75 Z1405 75),Z5557,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u112 Z2064 112),Z6380,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2946,Z7104,Z2946,Z2946⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4774,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1604 96),Z5744,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u75 Z2231 75),(R (R Z6610 u54 54) u118 118),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨(R u61 Z3109 61),(R Z7225 u74 74),(R u61 Z3109 61),(R u61 Z3109 61)⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3463,(R (R Z7541 u54 54) u118 118),(R (R Z165 u2 2) u3 3)⟩,⟨(R (R Z1067 u5 5) u17 17),Z5150,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1822,(R Z5962 u74 74),Z1822,Z1822⟩,⟨(R u112 Z2475 112),(R (R Z6843 u54 54) u118 118),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z329,Z3672,Z7658,Z329⟩,⟨(R u32 Z1219 32),Z5404,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1972,Z6137,Z1972,Z1972⟩,⟨(R u61 (R u49 Z2699 49) 61),(R (R Z7004 u54 54) u118 118),(R u61 (R u49 Z2699 49) 61),(R u61 (R u49 Z2699 49) 61)⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z3872,Z7794,(R u75 (R Z562 u73 73) 75)⟩,⟨(R u96 Z1450 96),Z5581,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2104 u33 33),(R (R Z6430 u54 54) u118 118),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2992,Z7134,Z2992,Z2992⟩⟩,⟨⟨Z925,Z4816,Z925,Z925⟩,⟨(R u96 Z1647 96),Z5778,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2273 112),Z6668,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u61 Z3165 61),(R Z7254 u74 74),(R u61 Z3165 61),(R u61 Z3165 61)⟩⟩⟩,⟨⟨⟨Z190,Z3512,Z7562,Z190⟩,⟨(R Z1121 u54 54),Z5269,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1858,Z6006,Z1858,Z1858⟩,⟨(R u113 Z2509 113),(R (R Z6869 u54 54) u118 118),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z353,Z3759,(R (R Z7678 u54 54) u118 118),Z353⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5427,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2007,Z6162,Z2007,Z2007⟩,⟨(R Z2810 u51 51),(R (R Z7028 u54 54) u118 118),(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨(R u77 Z659 77),Z4396,Z7819,(R u77 Z659 77)⟩,⟨(R u32 Z1520 32),Z5652,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2162,Z6467,Z2162,Z2162⟩,⟨(R Z3020 u51 51),(R (R Z7153 u54 54) u118 118),(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨Z967,Z4867,Z967,Z967⟩,⟨Z1712,Z5813,Z1712,Z1712⟩,⟨Z2332,Z6738,Z2332,Z2332⟩,⟨(R Z3261 u125 125),(R Z7274 u74 74),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨Z262,Z3578,Z7597,Z262⟩,⟨Z1164,Z5333,Z1164,Z1164⟩,⟨(R (R Z1894 u5 5) u33 33),Z6052,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u113 Z2612 113),(R Z6907 u74 74),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z389,Z3820,Z7748,Z389⟩,⟨Z1369,Z5507,Z1369,Z1369⟩,⟨Z2026,(R (R (R Z6214 u54 54) u74 74) u118 118),Z2026,Z2026⟩,⟨(R Z2862 u54 54),(R Z7051 u74 74),(R Z2862 u54 54),(R Z2862 u54 54)⟩⟩,⟨⟨(R u77 Z707 77),Z4735,Z7849,(R u77 Z707 77)⟩,⟨(R u96 Z1559 96),Z5706,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2200,Z6548,Z2200,Z2200⟩,⟨Z3074,(R Z7206 u74 74),Z3074,Z3074⟩⟩,⟨⟨Z993,Z4942,Z993,Z993⟩,⟨Z1758,Z5845,Z1758,Z1758⟩,⟨(R u112 Z2377 112),(R (R (R Z6759 u54 54) u74 74) u118 118),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3331,Z7493,Z3331,Z3331⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40896 ok40896)
