import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
private def s27133 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 981896882039767116) (lf 1138823) (lf 1138823)) (node (lf 1044928033423917192) (lf 7527172394363048755240) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 51132995624981) (lf 7748542315054057996300) (lf 51132995624981) (lf 51132995624981)) (node (lf 136354878636214) (lf 1062960569982206020) (lf 136354878636214) (lf 136354878636214))) (node (node (lf 112710479093899) (lf 7822239221555506102288) (lf 112710479093899) (lf 112710479093899)) (node (lf 12282405011) (lf 9371900847131911159852) (lf 12282405011) (lf 12282405011)) (node (lf 121510733439131) (lf 9224047658170929299476) (lf 121510733439131) (lf 121510733439131)) (lf 3440913)) (node (node (lf 954862087519248530) (lf 7895990173451506008088) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1728707) (lf 9371864833728054919240) (lf 1728707) (lf 1728707)) (node (lf 1827037) (lf 6272631657866327261206) (lf 1827037) (lf 1827037)) (lf 3293509)) (node (node (lf 85837127663781805736280076) (lf 8043708243428550230044) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1062963875027697804) (lf 7453223270889304653832) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 139104127639757) (lf 9224137738959569895460) (lf 139104127639757) (lf 139104127639757)) (lf 3473789))) (node (node (node (lf 565285) (lf 7822104113566684741648) (lf 565285) (lf 565285)) (node (lf 59926403964965) (lf 7896161319033439420456) (lf 59926403964965) (lf 59926403964965)) (node (lf 48934106488855) (lf 6124994650483552600078) (lf 48934106488855) (lf 48934106488855)) (node (lf 139105067032763) (lf 8707809069770579001418) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 96217938911367) (lf 9371927853336512643088) (lf 96217938911367) (lf 96217938911367)) (node (lf 12148056213) (lf 7896107279136445759534) (lf 12148056213) (lf 12148056213)) (node (lf 9224371956933029609626) (lf 7453223277486374420500) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3375389)) (node (node (lf 118208171532423) (lf 7600959361861928157208) (lf 118208171532423) (lf 118208171532423)) (node (lf 8486466154191170060422) (lf 76974471544844) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241445) (lf 1062931982679834646) (lf 15638241445) (lf 15638241445)) (lf 3490125)) (node (node (lf 999886538786652302) (lf 7379472335485979164702) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 131405666967751) (lf 6051171644292049518604) (lf 131405666967751) (lf 131405666967751)) (node (lf 1648386740299874350) (lf 8707773020082839044132) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 981891930814890000))) (node (node (node (lf 4899282953) (lf 6641584550441164013584) (lf 4899282953) (lf 4899282953)) (node (lf 1062944631225090188) (lf 7822230229749414133804) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430036119) (lf 8560027918612425900046) (lf 14430036119) (lf 14430036119)) (lf 16980484317)) (node (node (lf 14026940559) (lf 7822131139562495524888) (lf 14026940559) (lf 14026940559)) (node (lf 3825541145) (lf 8043618184630142189620) (lf 3825541145) (lf 3825541145)) (node (lf 14832853149) (lf 7748398204264028389396) (lf 14832853149) (lf 14832853149)) (lf 3162411)) (node (node (lf 972861642219094152) (lf 7600815248872875294748) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1044953874296258696) (lf 108856349327393) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1621361844068098120) (lf 8781388854094412939290) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3375457)) (node (node (lf 1026919682631073957) (lf 7896107270340352737310) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 8781650092566125265038) (lf 6051207673089068548108) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194345) (lf 891803990382641190) (lf 16175194345) (lf 16175194345)) (lf 878294296917508126))) (node (node (node (lf 11476770955) (lf 9371720687753653223440) (lf 11476770955) (lf 11476770955)) (node (lf 96218744414351) (lf 7600959372857044434988) (lf 96218744414351) (lf 96218744414351)) (node (lf 16711885013) (lf 1062927584633323534) (lf 16711885013) (lf 16711885013)) (lf 3219847)) (node (node (lf 29139004497941) (lf 7895963151853741735960) (lf 29139004497941) (lf 29139004497941)) (node (lf 8389107765) (lf 8043735278220454035508) (lf 8389107765) (lf 8389107765)) (node (lf 14967070935) (lf 8560199058696801173524) (lf 14967070935) (lf 14967070935)) (lf 3359031)) (node (node (lf 102815008776339) (lf 7527082315773431414812) (lf 102815008776339) (lf 102815008776339)) (node (lf 8634058124478159274122) (lf 6124985639985762959368) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726059) (lf 6272640672762163413028) (lf 15906726059) (lf 15906726059)) (lf 3309935)) (node (node (lf 1035927981531652230) (lf 7527055300772736909352) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14027432081) (lf 9224110704167666089996) (lf 14027432081) (lf 14027432081)) (node (lf 138555109966004) (lf 1044928579018194986) (lf 138555109966004) (lf 138555109966004)) (lf 981891932693938220)))) (node (node (node (node (lf 1597579) (lf 1135024766928781398) (lf 1597579) (lf 1597579)) (node (lf 163830319906859) (lf 8043681228427855724584) (lf 163830319906859) (lf 163830319906859)) (node (lf 12544200349672429617172) (lf 6051198666989325418510) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 13872528070709319761976) (lf 1062964968028782660) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 918820095555379338) (lf 7600896307069098344464) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 12215287954) (lf 7379508373079091216430) (lf 12215287954) (lf 12215287954)) (node (lf 138003676356819) (lf 693635711039127572) (lf 138003676356819) (lf 138003676356819)) (lf 3277079)) (node (node (lf 47832447000599) (lf 9297942723055982067736) (lf 47832447000599) (lf 47832447000599)) (node (lf 5704884293) (lf 9371909869724328706120) (lf 5704884293) (lf 5704884293)) (node (lf 1810641) (lf 7748371183765775745046) (lf 1810641) (lf 1810641)) (lf 3260743)) (node (node (lf 120956816408724) (lf 8043735265026314502172) (lf 120956816408724) (lf 120956816408724)) (node (lf 44535523139655) (lf 9224110701968642834440) (lf 44535523139655) (lf 44535523139655)) (node (lf 9298240007368016167084) (lf 1044925280483311652) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3408255))) (node (node (node (lf 13355786375) (lf 6346382602065745772560) (lf 13355786375) (lf 13355786375)) (node (lf 11068316684945203691532) (lf 9371927866530652176424) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 119311441748167) (lf 7453160223793056235534) (lf 119311441748167) (lf 119311441748167)) (lf 1144052860663447770)) (node (node (lf 7600842263877932630150) (lf 6715317487938654404632) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1396149973103861798) (lf 7822338317239982850094) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 6241869909) (lf 8781388850795878055956) (lf 6241869909) (lf 6241869909)) (lf 3490077)) (node (node (lf 7896026205551489900690) (lf 7896134288639582126104) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 40136939708425) (lf 81372518055956) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 7748524306153106620438) (lf 16040927463) (lf 16040927463)) (lf 3277139)) (node (node (lf 270367) (lf 7600842271570151194654) (lf 270367) (lf 270367)) (node (lf 131405532717255) (lf 5534689831825006821388) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203773485263) (lf 8707809048879858073636) (lf 140203773485263) (lf 140203773485263)) (lf 878297595049787416))) (node (node (node (lf 40134926082057) (lf 7822176171160722800656) (lf 40134926082057) (lf 40134926082057)) (node (lf 34637770743823) (lf 6863008545114027376684) (lf 34637770743823) (lf 34637770743823)) (node (lf 5973401673) (lf 747675608032788494) (lf 5973401673) (lf 5973401673)) (lf 14093889002893577404510)) (node (node (lf 10134659219) (lf 9150296712871999160344) (lf 10134659219) (lf 10134659219)) (node (lf 11585104751533025091626) (lf 7822320306140008218676) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 16980353229) (lf 891794094777991188) (lf 16980353229) (lf 16980353229)) (lf 3309867)) (node (node (lf 1269787) (lf 6862963500321660567580) (lf 1269787) (lf 1269787)) (node (lf 50033081294923) (lf 130850541649988) (lf 50033081294923) (lf 50033081294923)) (node (lf 136904835899593) (lf 8560054946807259938842) (lf 136904835899593) (lf 136904835899593)) (lf 3490145)) (node (node (lf 1368103) (lf 9298122870339612098590) (lf 1368103) (lf 1368103)) (node (lf 5436465169) (lf 693631312992616460) (lf 5436465169) (lf 5436465169)) (node (lf 1007699) (lf 1062940778772856870) (lf 1007699) (lf 1007699)) (lf 878300894658461736))) (node (node (node (lf 13624270987) (lf 7527055287578597376016) (lf 13624270987) (lf 13624270987)) (node (lf 1071952929991475342) (lf 7600977387255553949740) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16711884953) (lf 9224263827654508593166) (lf 16711884953) (lf 16711884953)) (lf 3416479)) (node (node (lf 46732801187861) (lf 9297915701458217795608) (lf 46732801187861) (lf 46732801187861)) (node (lf 8523341883) (lf 9371927873127721943092) (lf 8523341883) (lf 8523341883)) (node (lf 14967038159) (lf 8560235087493820203028) (lf 14967038159) (lf 14967038159)) (lf 3391803)) (node (node (lf 8043492070650799079562) (lf 7896026204447548293148) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 44535388872717) (lf 7748299118475156291592) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846250187) (lf 7748380198661611896868) (lf 16846250187) (lf 16846250187)) (lf 3506545)) (node (node (lf 57727112241189) (lf 6715425583125804515368) (lf 57727112241189) (lf 57727112241189)) (node (lf 50033618231379) (lf 9224119711366920847372) (lf 50033618231379) (lf 50033618231379)) (node (lf 17114800359) (lf 7453376411968333201450) (lf 17114800359) (lf 17114800359)) (lf 927848737299611694)))) (node (node (node (node (lf 172041) (lf 6198790635077291409424) (lf 172041) (lf 172041)) (node (lf 102816082649227) (lf 7822338313941447966760) (lf 102816082649227) (lf 102816082649227)) (node (lf 121510330785941) (lf 7305577264003856629774) (lf 121510330785941) (lf 121510330785941)) (node (lf 8523849851) (lf 1071984262045827140) (lf 8523849851) (lf 8523849851))) (node (node (lf 1171471) (lf 7896107262643771342864) (lf 1171471) (lf 1171471)) (node (lf 33538661720085) (lf 9371756733043346669614) (lf 33538661720085) (lf 33538661720085)) (node (lf 138003676356763) (lf 8559982885914686996500) (lf 138003676356763) (lf 138003676356763)) (lf 3408153)) (node (node (lf 1252047979033067543) (lf 7379517368183718068248) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1468220762757857351) (lf 9371900865823608832078) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1925349) (lf 9224110709665224228886) (lf 1925349) (lf 1925349)) (lf 3162443)) (node (node (lf 17044242358287) (lf 9372080982320913285148) (lf 17044242358287) (lf 17044242358287)) (node (lf 43435743043599) (lf 765686708007419912) (lf 43435743043599) (lf 43435743043599)) (node (lf 9298240007367613317292) (lf 7453376408669798318116) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3539327))) (node (node (node (lf 11208417415) (lf 7600761199080276983824) (lf 11208417415) (lf 11208417415)) (node (lf 11611234445) (lf 7527055302971760164908) (lf 11611234445) (lf 11611234445)) (node (lf 14564384919) (lf 693632412504244238) (lf 14564384919) (lf 14564384919)) (lf 1144052309766652090)) (node (node (lf 1187857) (lf 6346391613663047041048) (lf 1187857) (lf 1187857)) (node (lf 1499303) (lf 9371900848231422787630) (lf 1499303) (lf 1499303)) (node (lf 8389369941) (lf 7305658332095684329492) (lf 8389369941) (lf 8389369941)) (lf 3195173)) (node (node (lf 1253401) (lf 9372062965723380514840) (lf 1253401) (lf 1253401)) (node (lf 114912455614601) (lf 90164517175329) (lf 114912455614601) (lf 114912455614601)) (node (lf 1958119) (lf 6125057707475405668378) (lf 1958119) (lf 1958119)) (lf 3391829)) (node (node (lf 1351717) (lf 7527082316872943042590) (lf 1351717) (lf 1351717)) (node (lf 131405532717199) (lf 666609715228344332) (lf 131405532717199) (lf 131405532717199)) (node (lf 8855513644349823500462) (lf 8781695104366632828964) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 878294296783290396))) (node (node (node (lf 110512261177481) (lf 6420241635954756255760) (lf 110512261177481) (lf 110512261177481)) (node (lf 11142112669538808283150) (lf 7822239236948668891180) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 5973385241) (lf 8560036925811680657422) (lf 5973385241) (lf 5973385241)) (lf 17114816751)) (node (node (lf 10403111059) (lf 6420223625954293252120) (lf 10403111059) (lf 10403111059)) (node (lf 16845856939) (lf 7822338320538517733428) (lf 16845856939) (lf 16845856939)) (node (lf 6376087639) (lf 1062930883168206868) (lf 6376087639) (lf 6376087639)) (lf 3440941)) (node (node (lf 1270064576834273307) (lf 7895981168451274506268) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 181425459019851) (lf 6124949611188743929864) (lf 181425459019851) (lf 181425459019851)) (node (lf 136904835670185) (lf 945840589646626842) (lf 136904835670185) (lf 136904835670185)) (lf 3211625)) (node (node (lf 161631833489447) (lf 7527046293573482151976) (lf 161631833489447) (lf 161631833489447)) (node (lf 5436416017) (lf 6272631652368769122316) (lf 5436416017) (lf 5436416017)) (node (lf 16980582581) (lf 8560181054193896308774) (lf 16980582581) (lf 16980582581)) (lf 954870334661230632))) (node (node (node (lf 7453250302387237781643) (lf 7379508356586416799760) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1974447) (lf 8855355984270085161004) (lf 1974447) (lf 1974447)) (node (lf 50033349713947) (lf 6272568606372032331796) (lf 50033349713947) (lf 50033349713947)) (lf 3547567)) (node (node (lf 99516339626131) (lf 7379472332187444281368) (lf 99516339626131) (lf 99516339626131)) (node (lf 8523341855) (lf 7822338321638029361206) (lf 8523341855) (lf 8523341855)) (node (lf 14966972575) (lf 9224416953340374351892) (lf 14966972575) (lf 14966972575)) (lf 3408193)) (node (node (lf 8043618172539877081226) (lf 8043618171436002656284) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 130306155323595) (lf 675614715459846152) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129722466349) (lf 9224119724561060380708) (lf 62129722466349) (lf 62129722466349)) (lf 3424633)) (node (node (lf 11342766245) (lf 7896017203845363302440) (lf 11342766245) (lf 11342766245)) (node (lf 1522266157846528083) (lf 9224137725765430362124) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16711999671) (lf 909835981346619460) (lf 16711999671) (lf 16711999671)) (lf 981891933230809140)))) (node (node (node (node (lf 303117) (lf 6715299469142098378768) (lf 303117) (lf 303117)) (node (lf 1053944579064422538) (lf 7822347321140702724136) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 990910679573217428) (lf 8707529813608332689422) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 69827243499579) (lf 1126030756914511940) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 43433863667727) (lf 7822347307946563190800) (lf 43433863667727) (lf 43433863667727)) (node (lf 11363464596172608667668) (lf 8043618181331607306286) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 138003407790235) (lf 6125057704176870785044) (lf 138003407790235) (lf 138003407790235)) (lf 3244315)) (node (node (lf 100615582834823) (lf 7896026202248525037592) (lf 100615582834823) (lf 100615582834823)) (node (lf 118211393167559) (lf 9371927890719907987540) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925315) (lf 891795194289618966) (lf 1925315) (lf 1925315)) (lf 3293515)) (node (node (lf 86441664369572614550765582) (lf 7600815249972386922526) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 100949364644900102929465414) (lf 1044909887320522760) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826438094895) (lf 8781541981979301953572) (lf 69826438094895) (lf 69826438094895)) (lf 900827137522073616))) (node (node (node (lf 1122313) (lf 9371648630159615164432) (lf 1122313) (lf 1122313)) (node (lf 130303739125901) (lf 6715425585324827770924) (lf 130303739125901) (lf 130303739125901)) (node (lf 14430134471) (lf 738668408778031118) (lf 14430134471) (lf 14430134471)) (lf 114852675792889672121417788)) (node (node (lf 10035389081661512712200) (lf 6862900447727854010392) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 3825655833) (lf 7896026217641687826484) (lf 3825655833) (lf 3825655833)) (node (lf 8389369885) (lf 9224119715764967358484) (lf 8389369885) (lf 8389369885)) (lf 3260711)) (node (node (lf 84122774184073) (lf 9297870667660967264284) (lf 84122774184073) (lf 84122774184073)) (node (lf 128107668906121) (lf 1044925280483049505) (lf 128107668906121) (lf 128107668906121)) (node (lf 1892519) (lf 7453223280784909303834) (lf 1892519) (lf 1892519)) (lf 3359063)) (node (node (lf 99517413531813) (lf 9297978755151535980574) (lf 99517413531813) (lf 99517413531813)) (node (lf 8781650092566125297862) (lf 8559955859918876213260) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13577380161132323209296) (lf 9224443983734231646244) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 954870333855924252))) (node (node (node (lf 900812294652502150) (lf 7527046280379342618640) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 16040452267) (lf 7822257251347178405932) (lf 16040452267) (lf 16040452267)) (node (lf 14564384969) (lf 891790796243107854) (lf 14564384969) (lf 14564384969)) (lf 1056893)) (node (node (lf 14161240211) (lf 7379454317788934766616) (lf 14161240211) (lf 14161240211)) (node (lf 4094124077) (lf 7822347327737772490804) (lf 4094124077) (lf 4094124077)) (node (lf 8523604055) (lf 7748524305053594992660) (lf 8523604055) (lf 8523604055)) (lf 3457327)) (node (node (lf 102815008792731) (lf 7527055294175667142684) (lf 102815008792731) (lf 102815008792731)) (node (lf 8634058124478226456770) (lf 6051171642093026263048) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 9150634525732254580904) (lf 1125984577425801242) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3309933)) (node (node (lf 819750800968704134) (lf 8043555127638289121320) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 16174948559) (lf 7748371178268217606156) (lf 16174948559) (lf 16174948559)) (node (lf 16980418741) (lf 8781596026274342125606) (lf 16980418741) (lf 16980418741)) (lf 900827139401121836))) (node (node (node (lf 24740957921293) (lf 8043591143241168617488) (lf 24740957921293) (lf 24740957921293)) (node (lf 1384593) (lf 8043708252224643252268) (lf 1384593) (lf 1384593)) (node (lf 104576584825608357357961242) (lf 7748308132271480815636) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3293455)) (node (node (lf 117110136348821) (lf 7379481339386699038744) (lf 117110136348821) (lf 117110136348821)) (node (lf 1056825) (lf 7822338323837052616762) (lf 1056825) (lf 1056825)) (node (lf 1056861) (lf 6051225692985136201750) (lf 1056861) (lf 1056861)) (lf 3547567)) (node (node (lf 33537050976269) (lf 7896125283639350624284) (lf 33537050976269) (lf 33537050976269)) (node (lf 130305886871693) (lf 6125057697579801018376) (lf 130305886871693) (lf 130305886871693)) (node (lf 1639371844329504812) (lf 7748398213060121411620) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3375485)) (node (node (lf 15637749927) (lf 7896026211044618059816) (lf 15637749927) (lf 15637749927)) (node (lf 981901281160872082) (lf 1044912086343778316) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 15503909047) (lf 1071965570347876420) (lf 15503909047) (lf 15503909047)) (lf 963880284506996808))))) (node (node (node (node (node (lf 1204359) (lf 981897981551394894) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 7600959370658021179432) (lf 1400875) (lf 1400875)) (node (lf 46734814781461) (lf 8707773006888699510796) (lf 46734814781461) (lf 46734814781461)) (node (lf 139653413519542) (lf 1071967769371164740) (lf 139653413519542) (lf 139653413519542))) (node (node (lf 112711552835723) (lf 9297978747454954586128) (lf 112711552835723) (lf 112711552835723)) (node (lf 12550840467) (lf 9298122878036193493036) (lf 12550840467) (lf 12550840467)) (node (lf 138003542139083) (lf 6051225691885624573972) (lf 138003542139083) (lf 138003542139083)) (lf 3457297)) (node (node (lf 1237015) (lf 8043564126041450856472) (lf 1237015) (lf 1237015)) (node (lf 46734412161093) (lf 7896161336625625464904) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827033) (lf 738672806824542230) (lf 1827033) (lf 1827033)) (lf 3162439)) (node (node (lf 85837127663781805736230924) (lf 9298086840443081441308) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1062970472097464460) (lf 7748371176069194350600) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104396091597) (lf 891802890871013412) (lf 139104396091597) (lf 139104396091597)) (lf 3506557))) (node (node (node (lf 9597689991) (lf 7895891089861657165840) (lf 9597689991) (lf 9597689991)) (node (lf 59926403964941) (lf 8043735271623384268840) (lf 59926403964941) (lf 59926403964941)) (node (lf 52232641470487) (lf 6272568603073497448462) (lf 52232641470487) (lf 52232641470487)) (lf 140204578791643)) (node (node (lf 113810124955783) (lf 9372080975723843518480) (lf 113810124955783) (lf 113810124955783)) (node (lf 1499191) (lf 8043681231726390607918) (lf 1499191) (lf 1499191)) (node (lf 9224362949183415074970) (lf 7748371182666264117268) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3391773)) (node (node (lf 118209782210711) (lf 7822320290746845429784) (lf 118209782210711) (lf 118209782210711)) (node (lf 8486466157489704943750) (lf 1062926485121409036) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941733) (lf 1071939182068793366) (lf 1941733) (lf 1941733)) (lf 3539279)) (node (node (lf 122056462254230) (lf 7822194193255813709854) (lf 122056462254230) (lf 122056462254230)) (node (lf 114912858267791) (lf 6124958620587021942796) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203907735787) (lf 8781559996377811468324) (lf 140203907735787) (lf 140203907735787)) (lf 1135014318145765392))) (node (node (node (lf 22541666230281) (lf 7379454313390888255504) (lf 22541666230281) (lf 22541666230281)) (node (lf 1433647) (lf 7896017206044386557996) (lf 1433647) (lf 1433647)) (node (lf 8191327264458147414166) (lf 8707601871202370748430) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 139105000063196)) (node (node (lf 9731940489) (lf 7895918115857467949080) (lf 9731940489) (lf 9731940489)) (node (lf 8120639513) (lf 9371783757939645825076) (lf 8120639513) (lf 8120639513)) (node (lf 14832804045) (lf 8560054943508725055508) (lf 14832804045) (lf 14832804045)) (lf 3195179)) (node (node (lf 118757524684948) (lf 8043537106642709839900) (lf 118757524684948) (lf 118757524684948)) (node (lf 8560262142083443769480) (lf 108860308766788) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1621357445551554600) (lf 9224110711864247484442) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3408225)) (node (node (lf 125355869667493) (lf 9150485867354883948574) (lf 125355869667493) (lf 125355869667493)) (node (lf 8781650092016033906830) (lf 675616914483101708) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194321) (lf 909818389160558630) (lf 16175194321) (lf 16175194321)) (lf 878300893987373086))) (node (node (node (lf 13624254603) (lf 6641611572038928285712) (lf 13624254603) (lf 13624254603)) (node (lf 131403384971431) (lf 7822320301741961707564) (lf 131403384971431) (lf 131403384971431)) (node (lf 14564368537) (lf 1071934784022282254) (lf 14564368537) (lf 14564368537)) (lf 3252619)) (node (node (lf 46731190542357) (lf 8043537104443686584344) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094009373) (lf 9371900851529957670964) (lf 4094009373) (lf 4094009373)) (node (lf 14967070927) (lf 8707773011286746021908) (lf 14967070927) (lf 14967070927)) (lf 3424567)) (node (node (lf 102815008776331) (lf 7600869292068403839004) (lf 102815008776331) (lf 102815008776331)) (node (lf 1679437) (lf 666607516205088776) (lf 1679437) (lf 1679437)) (node (lf 16846282987) (lf 747687702660694052) (lf 16846282987) (lf 16846282987)) (lf 3342703)) (node (node (lf 1384489) (lf 7822203205952626606120) (lf 1384489) (lf 1384489)) (node (lf 16174948553) (lf 747674508521160716) (lf 16174948553) (lf 16174948553)) (node (lf 138555109834932) (lf 1062942977796112426) (lf 138555109834932) (lf 138555109834932)) (lf 1135014320024813612)))) (node (node (node (node (lf 1597587) (lf 1080983770423492698) (lf 1597587) (lf 1597587)) (node (lf 163831125213227) (lf 9150485872852442087464) (lf 163831125213227) (lf 163831125213227)) (node (lf 14564368595) (lf 6124985643284297842702) (lf 14564368595) (lf 14564368595)) (node (lf 2040041) (lf 1071972167417741380) (lf 2040041) (lf 2040041))) (node (node (lf 918828891648401546) (lf 8043618164838932889616) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12483723410) (lf 7527082325669036064814) (lf 12483723410) (lf 12483723410)) (node (lf 122610245066907) (lf 7305604288900155785236) (lf 122610245066907) (lf 122610245066907)) (lf 3293463)) (node (node (lf 47832447049751) (lf 9371729699350954491928) (lf 47832447049751) (lf 47832447049751)) (node (lf 1459212463857270853) (lf 8043735291414593568844) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1777873) (lf 8560027923010472411158) (lf 1777873) (lf 1777873)) (lf 3293511)) (node (node (lf 120956816408716) (lf 9298122869240100470812) (lf 120956816408716) (lf 120956816408716)) (node (lf 61028331806795) (lf 747672309497905160) (lf 61028331806795) (lf 61028331806795)) (node (lf 8855504637150434525356) (lf 1062939679261229092) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3441023))) (node (node (node (lf 10134610055) (lf 6641530507245635469328) (lf 10134610055) (lf 10134610055)) (node (lf 11068532865973856059428) (lf 6641611587432091074604) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 14564384979) (lf 7748308128972945932302) (lf 14564384979) (lf 14564384979)) (lf 1144052860663447738)) (node (node (lf 7600842271574581174410) (lf 7379400274593406222360) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1396149973103861782) (lf 9371864819434403758126) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 6241869901) (lf 9224110708565712601108) (lf 6241869901) (lf 6241869901)) (lf 3522845)) (node (node (lf 7896026202252887867526) (lf 7896161310237346398232) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 57729259986953) (lf 747687700647411745) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908967) (lf 8781541974282720559126) (lf 1908967) (lf 1908967)) (lf 3293523)) (node (node (lf 270365) (lf 7822203200455068467230) (lf 270365) (lf 270365)) (node (lf 113813078204559) (lf 6051198665889813790732) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203773255855) (lf 8781596025174830497828) (lf 140203773255855) (lf 140203773255855)) (lf 900827138058944536))) (node (node (node (lf 84122371432583) (lf 7895963147455695224848) (lf 84122371432583) (lf 84122371432583)) (node (lf 61026049810447) (lf 7379517379178834346028) (lf 61026049810447) (lf 61026049810447)) (node (lf 8120901719) (lf 7305658328797149446158) (lf 8120901719) (lf 8120901719)) (lf 14093889002893577273406)) (node (node (lf 10403094675) (lf 9297870665461944008728) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751533025091610) (lf 7896107282434980642868) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14832738461) (lf 909808493555908628) (lf 14832738461) (lf 14832738461)) (lf 3326251)) (node (node (lf 50031738724379) (lf 7527046286976412385308) (lf 50031738724379) (lf 50031738724379)) (node (lf 1486237360290627659) (lf 945866981079924810) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 128108474212521) (lf 8707628899397204787226) (lf 128108474212521) (lf 128108474212521)) (lf 3514795)) (node (node (lf 30239724216359) (lf 6715389554328785485864) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436448841) (lf 7305604284502109274124) (lf 5436448841) (lf 5436448841)) (node (lf 24831279186) (lf 1071947978161815590) (lf 24831279186) (lf 24831279186)) (lf 878301994170105896))) (node (node (node (lf 11476885643) (lf 7822203192758487072784) (lf 11476885643) (lf 11476885643)) (node (lf 1433773) (lf 7822338316140471222316) (lf 1433773) (lf 1433773)) (node (lf 1794139) (lf 5682272796012252938260) (lf 1794139) (lf 1794139)) (lf 3449251)) (node (node (lf 5704687637) (lf 9371702677753190219800) (lf 5704687637) (lf 5704687637)) (node (lf 4228309039) (lf 7527172402059630149686) (lf 4228309039) (lf 4228309039)) (node (lf 17114587351) (lf 8707809040083765051412) (lf 17114587351) (lf 17114587351)) (lf 3473723)) (node (node (lf 8043618172539944263826) (lf 9297978754052024352796) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 100344237589254090412032012) (lf 8559955857719852957704) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846250155) (lf 8560036937906308562980) (lf 16846250155) (lf 16846250155)) (lf 3359091)) (node (node (lf 57727112241161) (lf 7379508369780556333096) (lf 57727112241161) (lf 57727112241161)) (node (lf 5839167571) (lf 765688907030675468) (lf 5839167571) (lf 5839167571)) (node (lf 17114800343) (lf 7748524317148222898218) (lf 17114800343) (lf 17114800343)) (lf 900827139937992756)))) (node (node (node (node (lf 303113) (lf 6346364587667236257808) (lf 303113) (lf 303113)) (node (lf 837765199746654346) (lf 7896125290236420390952) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14295916693) (lf 7453151216593801478158) (lf 14295916693) (lf 14295916693)) (node (lf 69827377979483) (lf 1126027458379579460) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 25840603766799) (lf 9371846788543219826704) (lf 25840603766799) (lf 25840603766799)) (node (lf 11363464596172608667668) (lf 7379517380278345973806) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 138003407855819) (lf 8707556838504631844884) (lf 138003407855819) (lf 138003407855819)) (lf 3424537)) (node (node (lf 1252047979033116695) (lf 7527091320773662916632) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 179225630408775) (lf 9371927887421373104206) (lf 179225630408775) (lf 179225630408775)) (node (lf 1876163) (lf 747680006079299606) (lf 1876163) (lf 1876163)) (lf 3195211)) (node (node (lf 34636696870927) (lf 6420223629252828135454) (lf 34636696870927) (lf 34636696870927)) (node (lf 61029271330891) (lf 891787497708224520) (lf 61029271330891) (lf 61029271330891)) (node (lf 1957999) (lf 7748524313849688014884) (lf 1957999) (lf 1957999)) (lf 878285499884830736))) (node (node (node (lf 13355901063) (lf 7822122127965194256400) (lf 13355901063) (lf 13355901063)) (node (lf 15906218155) (lf 7600842279266732589100) (lf 15906218155) (lf 15906218155)) (node (lf 122609976631495) (lf 7305604285601620901902) (lf 122609976631495) (lf 122609976631495)) (lf 2072701)) (node (node (lf 44531361898505) (lf 6420178589958019465240) (lf 44531361898505) (lf 44531361898505)) (node (lf 1499287) (lf 7379517383576880857140) (lf 1499287) (lf 1499287)) (node (lf 6241820701) (lf 7453232284685629177876) (lf 6241820701) (lf 6241820701)) (lf 3162407)) (node (node (lf 13745439023113) (lf 6715326497336932417564) (lf 13745439023113) (lf 13745439023113)) (node (lf 119310502125705) (lf 90168611078180) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040911047) (lf 6272631660065350516762) (lf 16040911047) (lf 16040911047)) (lf 3424597)) (node (node (lf 29140078370853) (lf 7379517371482252951582) (lf 29140078370853) (lf 29140078370853)) (node (lf 131406606491847) (lf 7305577262904345001996) (lf 131406606491847) (lf 131406606491847)) (node (lf 9372022478413690945710) (lf 9224416962136467374116) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 878296495806578716))) (node (node (node (lf 756688309946753158) (lf 6715389541134645952528) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 11142328850567594819598) (lf 9297978762848117375020) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5973286937) (lf 8707610878401625505806) (lf 5973286937) (lf 5973286937)) (lf 17114816735)) (node (node (lf 1237139) (lf 6641584554839210524696) (lf 1237139) (lf 1237139)) (node (lf 16845856923) (lf 7896125296833490157620) (lf 16845856923) (lf 16845856923)) (node (lf 6376087631) (lf 1071938082557165588) (lf 6376087631) (lf 6376087631)) (lf 3457325)) (node (node (lf 1270064576834289691) (lf 8043555121041219354652) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 120410416455883) (lf 630578719186059272) (lf 120410416455883) (lf 120410416455883)) (node (lf 9150666052579048063176) (lf 1044919782925172762) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3309929)) (node (node (lf 161631833538599) (lf 7600833269868454576168) (lf 161631833538599) (lf 161631833538599)) (node (lf 7583965201) (lf 738667309266403340) (lf 7583965201) (lf 7583965201)) (node (lf 16711983317) (lf 8707755006783841157158) (lf 16711983317) (lf 16711983317)) (lf 1135014319756378152))) (node (node (node (lf 1155085) (lf 7527082309176361648144) (lf 1155085) (lf 1155085)) (node (lf 1417385) (lf 9371864818334892130348) (lf 1417385) (lf 1417385)) (node (lf 67626072694811) (lf 675621312529612820) (lf 67626072694811) (lf 67626072694811)) (lf 3383707)) (node (node (lf 99516339658901) (lf 7895981166252251250712) (lf 99516339658901) (lf 99516339658901)) (node (lf 516157) (lf 9371864823832450269238) (lf 516157) (lf 516157)) (node (lf 17114587295) (lf 8781713109969049321492) (lf 17114587295) (lf 17114587295)) (lf 3440961)) (node (node (lf 1286173) (lf 7822320292945868685340) (lf 1286173) (lf 1286173)) (node (lf 114912724082829) (lf 6051225685288554807304) (lf 114912724082829) (lf 114912724082829)) (node (lf 68726792233005) (lf 765702101170208804) (lf 68726792233005) (lf 68726792233005)) (lf 3449251)) (node (node (lf 92919941079177) (lf 7379517376979811090472) (lf 92919941079177) (lf 92919941079177)) (node (lf 120410953392339) (lf 891789696731480076) (lf 120410953392339) (lf 120410953392339)) (node (lf 16711868599) (lf 945864778902454340) (lf 16711868599) (lf 16711868599)) (lf 1144021519816441908)))) (node (node (node (node (lf 565261) (lf 7379382255796850196496) (lf 565261) (lf 565261)) (node (lf 1417261) (lf 7896134297435675148328) (lf 1417261) (lf 1417261)) (node (lf 1761367) (lf 8781316789903305113614) (lf 1761367) (lf 1761367)) (node (lf 8255135803) (lf 7748542346939895201862) (lf 8255135803) (lf 8255135803))) (node (node (lf 1215997190170869775) (lf 8043708236831480463376) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 12148056213) (lf 7527172397661583638574) (lf 12148056213) (lf 12148056213)) (node (lf 9224371956933029675210) (lf 6272631656766815633428) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3277083)) (node (node (lf 118209782161559) (lf 9297978751853001097240) (lf 118209782161559) (lf 118209782161559)) (node (lf 113812943986823) (lf 738665108095639560) (lf 113812943986823) (lf 113812943986823)) (node (lf 128658297356482) (lf 909809593067536406) (lf 128658297356482) (lf 128658297356482)) (lf 3342667)) (node (node (lf 87421577519247) (lf 7895963155152276619294) (lf 87421577519247) (lf 87421577519247)) (node (lf 114912858300615) (lf 1062924286098440200) (lf 114912858300615) (lf 114912858300615)) (node (lf 1648386740367253582) (lf 9224263839749136498724) (lf 1648386740367253582) (lf 1648386740367253582)) (lf 918841536031588368))) (node (node (node (lf 1677860873) (lf 6198817656675055681552) (lf 1677860873) (lf 1677860873)) (node (lf 11611185293) (lf 6862999537914772619308) (lf 11611185293) (lf 11611185293)) (node (lf 118211661586583) (lf 7305649321597894688782) (lf 118211661586583) (lf 118211661586583)) (lf 14020102025498287898684)) (node (node (lf 79724190736521) (lf 7379409281792660979736) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825639465) (lf 9371765743541136310324) (lf 3825639465) (lf 3825639465)) (node (lf 14832853205) (lf 765693305077186580) (lf 14832853205) (lf 14832853205)) (lf 3309863)) (node (node (lf 119307280507017) (lf 6346436651858344083484) (lf 119307280507017) (lf 119307280507017)) (node (lf 1044953874766045382) (lf 1062939679260966945) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 15503777959) (lf 7748371185964799000602) (lf 15503777959) (lf 15503777959)) (lf 3359067)) (node (node (lf 125905692598437) (lf 7527172388865490616350) (lf 125905692598437) (lf 125905692598437)) (node (lf 8191291231262545068174) (lf 8707529812508821061644) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577380161132188991568) (lf 765703200681836582) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 963877533110681628))) (node (node (node (lf 900812294652559497) (lf 7600833256674315042832) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11745419407) (lf 7896044227642150830124) (lf 11745419407) (lf 11745419407)) (node (lf 16711885015) (lf 909805195021025294) (lf 16711885015) (lf 16711885015)) (lf 1056889)) (node (node (lf 1728659) (lf 7527028270378879615000) (lf 1728659) (lf 1728659)) (node (lf 4094124061) (lf 7896134304032744914996) (lf 4094124061) (lf 4094124061)) (node (lf 6376054815) (lf 8781541973183208931348) (lf 6376054815) (lf 6376054815)) (lf 3391797)) (node (node (lf 120407060603027) (lf 7895990175650529263644) (lf 120407060603027) (lf 120407060603027)) (node (lf 8043708269824413548682) (lf 639585918440816648) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040960235) (lf 7453376403172240179226) (lf 16040960235) (lf 16040960235)) (lf 3211631)) (node (node (lf 1035927981531660455) (lf 9371720700947792756776) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 14027448465) (lf 8560027917512914272268) (lf 14027448465) (lf 14027448465)) (node (lf 16980287669) (lf 891806189405896746) (lf 16980287669) (lf 16980287669)) (lf 918841537910636588))) (node (node (node (lf 42333143965709) (lf 9371756716550672252944) (lf 42333143965709) (lf 42333143965709)) (node (lf 1974441) (lf 9371873825534146887724) (lf 1974441) (lf 1974441)) (node (lf 104576584825608357357895706) (lf 8559964871516177481748) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3326223)) (node (node (lf 810733705035423890) (lf 7527055291976643887128) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 11806492702015303909408) (lf 7822347331036307374138) (lf 11806492702015303909408) (lf 11806492702015303909408)) (node (lf 729169) (lf 693636810550755350) (lf 729169) (lf 729169)) (lf 3178821)) (node (node (lf 85835946946058649289785356) (lf 8043699236229295472668) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 130306155323533) (lf 6272631650169745866760) (lf 130306155323533) (lf 130306155323533)) (node (lf 13429788193594314162220) (lf 8560054952304818077732) (lf 13429788193594314162220) (lf 13429788193594314162220)) (lf 3391869)) (node (node (lf 11342749833) (lf 9371765736944066543656) (lf 11342749833) (lf 11342749833)) (node (lf 981902380672499858) (lf 1062926485121695756) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 139654621610198) (lf 1126008766681628740) (lf 139654621610198) (lf 139654621610198)) (lf 1135017070347386952))))) (node (node (node (node (node (lf 1597575) (lf 1135020368882270286) (lf 1597575) (lf 1597575)) (node (lf 32438747504683) (lf 7822320299542938452008) (lf 32438747504683) (lf 32438747504683)) (node (lf 102762089264516544363790356) (lf 8781596011980690964492) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2039929) (lf 1126010965704917060) (lf 2039929) (lf 2039929))) (node (node (lf 112711552966797) (lf 9371765723749927010320) (lf 112711552966797) (lf 112711552966797)) (node (lf 12550856851) (lf 9371909854331165917228) (lf 12550856851) (lf 12550856851)) (node (lf 121510733373595) (lf 6125012668180596998164) (lf 121510733373595) (lf 121510733373595)) (lf 3490065)) (node (node (lf 30238650343447) (lf 8855220865286147522584) (lf 30238650343447) (lf 30238650343447)) (node (lf 5167980613) (lf 9371900862525073948744) (lf 5167980613) (lf 5167980613)) (node (lf 1827025) (lf 7305649325995941199894) (lf 1827025) (lf 1827025)) (lf 3211591)) (node (node (lf 86322065875085) (lf 9371873816738053865500) (lf 86322065875085) (lf 86322065875085)) (node (lf 1062970472298815628) (lf 8560027915313891016712) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 139104127590605) (lf 909817289648930852) (lf 139104127590605) (lf 139104127590605)) (lf 3359103))) (node (node (node (lf 10134560903) (lf 5829873768000938803216) (lf 10134560903) (lf 10134560903)) (node (lf 33538124849165) (lf 9371900844932887904296) (lf 33538124849165) (lf 33538124849165)) (node (lf 47834326425623) (lf 675618013994729486) (lf 47834326425623) (lf 47834326425623)) (lf 140204578791611)) (node (node (lf 6420178585566483398790) (lf 5829873772398985314328) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 31339772698647) (lf 9150485876150976970798) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956382669815962) (lf 8560027921910960783380) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3440925)) (node (node (lf 6715326495144419672198) (lf 7896107267041817853976) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1646665) (lf 78073983172622) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 1125982378402545686) (lf 15906676901) (lf 15906676901)) (lf 3195219)) (node (node (lf 122056462254222) (lf 9297933719155262193694) (lf 122056462254222) (lf 122056462254222)) (node (lf 131405666967695) (lf 639588117464072204) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192090831) (lf 9224281854147646013476) (lf 132507192090831) (lf 132507192090831)) (lf 878288798956634136))) (node (node (node (lf 40133852274697) (lf 7527028265980833103888) (lf 40133852274697) (lf 40133852274697)) (node (lf 25841409253391) (lf 8043591158634331406380) (lf 25841409253391) (lf 25841409253391)) (node (lf 1777753) (lf 8781388847497343172622) (lf 1777753) (lf 1777753)) (lf 2089087)) (node (node (lf 114908697043081) (lf 8043492068447412797464) (lf 114908697043081) (lf 114908697043081)) (node (lf 1531963) (lf 7527172400960118521908) (lf 1531963) (lf 1531963)) (node (lf 16980353237) (lf 8781415872393642328084) (lf 16980353237) (lf 16980353237)) (lf 3244331)) (node (node (lf 118757524684936) (lf 6420241642551826022428) (lf 118757524684936) (lf 118757524684936)) (node (lf 1044953874766045320) (lf 127552006717508) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1621361843598065704) (lf 747682205102555162) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3440993)) (node (node (lf 125356406538405) (lf 7600977379558972555294) (lf 125356406538405) (lf 125356406538405)) (node (lf 5436465229) (lf 6051225687487578062860) (lf 5436465229) (lf 5436465229)) (node (lf 16175177961) (lf 945847186716393510) (lf 16175177961) (lf 16175177961)) (lf 981891931754414110))) (node (node (node (lf 10403045515) (lf 6715398548333900709904) (lf 10403045515) (lf 10403045515)) (node (lf 131403384971407) (lf 7896107278036934131756) (lf 131403384971407) (lf 131403384971407)) (node (lf 16711885001) (lf 1125977980356034574) (lf 16711885001) (lf 16711885001)) (lf 3285391)) (node (node (lf 5704458261) (lf 8855193843688383250456) (lf 5704458261) (lf 5704458261)) (node (lf 8389107757) (lf 8043744285419708792884) (lf 8389107757) (lf 8389107757)) (node (lf 17114587355) (lf 8781559987581718446100) (lf 17114587355) (lf 17114587355)) (lf 3506487)) (node (node (lf 120409073901723) (lf 8043591149838238384156) (lf 120409073901723) (lf 120409073901723)) (node (lf 59928551710789) (lf 7305577260705321746440) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943819) (lf 7305658340891777351716) (lf 16040943819) (lf 16040943819)) (lf 3457393)) (node (node (lf 31338833174565) (lf 8043564134837543878696) (lf 31338833174565) (lf 31338833174565)) (node (lf 14027399313) (lf 7305658327697637818380) (lf 14027399313) (lf 14027399313)) (node (lf 136354744402100) (lf 1071950177185071146) (lf 136354744402100) (lf 136354744402100)) (lf 1144021519279570988)))) (node (node (node (node (lf 106662426919046) (lf 1117012567442522202) (lf 106662426919046) (lf 106662426919046)) (node (lf 163831125229611) (lf 9371846801737359360040) (lf 163831125229611) (lf 163831125229611)) (node (lf 119311307530389) (lf 6272559595874242691086) (lf 119311307530389) (lf 119311307530389)) (node (lf 2040025) (lf 1126015363751493700) (lf 2040025) (lf 2040025))) (node (node (lf 918828892453707914) (lf 7527172381168909221904) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12483739794) (lf 7822230230848925761582) (lf 12483739794) (lf 12483739794)) (node (lf 138003676356811) (lf 7453178241490100633620) (lf 138003676356811) (lf 138003676356811)) (lf 3326231)) (node (node (lf 1252030385236410391) (lf 6715425574329711493144) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 1630279) (lf 9371900864724097204300) (lf 1630279) (lf 1630279)) (node (lf 122060556402896) (lf 8707601875600417259542) (lf 122060556402896) (lf 122060556402896)) (lf 3342663)) (node (node (lf 120956816359564) (lf 9371909845535072895004) (lf 120956816359564) (lf 120956816359564)) (node (lf 52232104534087) (lf 7305658325498614562824) (lf 52232104534087) (lf 52232104534087)) (node (lf 9298240007368015970476) (lf 1071946878650187812) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3473791))) (node (node (node (lf 11208351879) (lf 6862891436130552741904) (lf 11208351879) (lf 11208351879)) (node (lf 11068532865973856010252) (lf 6862972516317008347180) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 119311441748119) (lf 8781325797102559870990) (lf 119311441748119) (lf 119311441748119)) (lf 1144052860663316666)) (node (node (lf 7600842271574581174406) (lf 7895909108658213191704) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11437260579666835849238) (lf 7822347324439237607470) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 6241869853) (lf 6272640663966070390804) (lf 6241869853) (lf 6241869853)) (lf 3522847)) (node (node (lf 7896026205551489900678) (lf 9298122867041077215256) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 57729259970569) (lf 747687706754334756) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 8560235088593331830806) (lf 15638257863) (lf 15638257863)) (lf 3342675)) (node (node (lf 270361) (lf 8855220868584682405918) (lf 270361) (lf 270361)) (node (lf 131406606491851) (lf 6124985642184786214924) (lf 131406606491851) (lf 131406606491851)) (node (lf 9372026984762366017742) (lf 9224317882944665042980) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 954870333587488792))) (node (node (node (lf 110511187370119) (lf 8043537100045640073232) (lf 110511187370119) (lf 110511187370119)) (node (lf 34637770711055) (lf 7527091331768779194412) (lf 34637770711055) (lf 34637770711055)) (node (lf 5973401625) (lf 7453232281387094294542) (lf 5973401625) (lf 5973401625)) (lf 115457138711704186097745982)) (node (node (lf 1220755) (lf 9371657641756916432920) (lf 1220755) (lf 1220755)) (node (lf 94905178124558541550600218) (lf 9371846808334429126708) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980353181) (lf 945837291111743508) (lf 16980353181) (lf 16980353181)) (lf 3375405)) (node (node (lf 1270046982769180699) (lf 7600833263271384809500) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 181424653697099) (lf 5460866824533992112136) (lf 181424653697099) (lf 181424653697099)) (node (lf 136905372803273) (lf 891797393312874522) (lf 136905372803273) (lf 136905372803273)) (lf 3539297)) (node (node (lf 1324087980348211239) (lf 6862963506918730334248) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 5436448785) (lf 8707556834106585333772) (lf 5436448785) (lf 5436448785)) (node (lf 16980582629) (lf 1125991174495567910) (lf 16980582629) (lf 16980582629)) (lf 900827139132686376))) (node (node (node (lf 13624369291) (lf 9371729694952907980816) (lf 13624369291) (lf 13624369291)) (node (lf 1433769) (lf 7896125292435443646508) (lf 1433769) (lf 1433769)) (node (lf 52232909905995) (lf 6051207677487115059220) (lf 52232909905995) (lf 52232909905995)) (lf 3482023)) (node (node (lf 86321931657363) (lf 6420241640352802766872) (lf 86321931657363) (lf 86321931657363)) (node (lf 8523341879) (lf 7822320307239519846454) (lf 8523341879) (lf 8523341879)) (node (lf 14967038111) (lf 8781596016378737475604) (lf 14967038111) (lf 14967038111)) (lf 3350935)) (node (node (lf 8043618172539944263818) (lf 7527109337371195686940) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 100344827939109294114947084) (lf 9224038644374604775432) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15772246187) (lf 8707610890496253411364) (lf 15772246187) (lf 15772246187)) (lf 3252619)) (node (node (lf 57727112224777) (lf 7527082322370501181480) (lf 57727112224777) (lf 57727112224777)) (node (lf 6107603027) (lf 7453250294686092181516) (lf 6107603027) (lf 6107603027)) (node (lf 17114800311) (lf 8707755008982864412714) (lf 17114800311) (lf 17114800311)) (lf 918841538447507508)))) (node (node (node (node (lf 565257) (lf 6420151563962208682000) (lf 565257) (lf 565257)) (node (lf 1053937981860438154) (lf 8043699242826365239336) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14564368533) (lf 7748299121773691174926) (lf 14564368533) (lf 14564368533)) (node (lf 8523833435) (lf 1071986461069115460) (lf 8523833435) (lf 8523833435))) (node (node (lf 43432789811215) (lf 8043699229632225706000) (lf 43432789811215) (lf 43432789811215)) (node (lf 1387141674337476644) (lf 7527091332868290822190) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 120410684874907) (lf 8781343814799604269076) (lf 120410684874907) (lf 120410684874907)) (lf 3473689)) (node (node (lf 100615582834835) (lf 7600878297068635340824) (lf 100615582834835) (lf 100615582834835)) (node (lf 179226167279687) (lf 9298122900026426048596) (lf 179226167279687) (lf 179226167279687)) (node (lf 1925351) (lf 765694404588814358) (lf 1925351) (lf 1925351)) (lf 3244363)) (node (node (lf 34636696838159) (lf 6715371534432717832222) (lf 34636696838159) (lf 34636696838159)) (node (lf 61028197556239) (lf 909801896486141960) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826572574799) (lf 8560181053094384680996) (lf 69826572574799) (lf 69826572574799)) (lf 878288798419763216))) (node (node (node (lf 13356032135) (lf 7895909104260166680592) (lf 13356032135) (lf 13356032135)) (node (lf 95119232770189) (lf 7822203208151649861676) (lf 95119232770189) (lf 95119232770189)) (node (lf 14967038163) (lf 6125057700878335901710) (lf 14967038163) (lf 14967038163)) (lf 14020102025499227553884)) (node (node (lf 10035389081661512728588) (lf 6641539518842936737816) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 3825655861) (lf 7527091336166825705524) (lf 3825655861) (lf 3825655861)) (node (lf 8389369933) (lf 7748380189865518874644) (lf 8389369933) (lf 8389369933)) (lf 3211559)) (node (node (lf 84628054252200188107210760) (lf 7379409283991684235292) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 128106595147913) (lf 891802890870751265) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911015) (lf 738675005847797786) (lf 16040911015) (lf 16040911015)) (lf 3490133)) (node (node (lf 3020234789) (lf 7600878300367170224158) (lf 3020234789) (lf 3020234789)) (node (lf 122609439662223) (lf 7453151215494289850380) (lf 122609439662223) (lf 122609439662223)) (node (lf 1974385) (lf 8781713118765142343716) (lf 1974385) (lf 1974385)) (lf 878300893853155356))) (node (node (node (lf 900803498022609030) (lf 6862963493724590800912) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11745452199) (lf 9371765739143089799212) (lf 11745452199) (lf 11745452199)) (node (lf 8120901657) (lf 8781397854696597929998) (lf 8120901657) (lf 8120901657)) (lf 140204511707358)) (node (node (lf 14161207443) (lf 6715371531134182948888) (lf 14161207443) (lf 14161207443)) (node (lf 137451504222362) (lf 8043699249423435006004) (lf 137451504222362) (lf 137451504222362)) (node (lf 8523604059) (lf 1125981278890917908) (lf 8523604059) (lf 8523604059)) (lf 3506477)) (node (node (lf 87421711769747) (lf 9371720694350722990108) (lf 87421711769747) (lf 87421711769747)) (node (lf 129207314784459) (lf 7305541231908302716936) (lf 129207314784459) (lf 129207314784459)) (node (lf 9150666052579048063144) (lf 1062934181703090202) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3178861)) (node (node (lf 100616656707719) (lf 7822194198753371848744) (lf 100616656707719) (lf 100616656707719)) (node (lf 14027448525) (lf 7305649320498383061004) (lf 14027448525) (lf 14027448525)) (node (lf 16711983285) (lf 8781541983078813581350) (lf 16711983285) (lf 16711983285)) (lf 1144021519011135528))) (node (node (node (lf 3020038157) (lf 7600869285471334072336) (lf 3020038157) (lf 3020038157)) (node (lf 1417361) (lf 7822347323339725979692) (lf 1417361) (lf 1417361)) (node (lf 67626072629275) (lf 7305586274501646270484) (lf 67626072629275) (lf 67626072629275)) (lf 3211535)) (node (node (lf 117108525703317) (lf 6641611576436974796824) (lf 117108525703317) (lf 117108525703317)) (node (lf 516153) (lf 9371900852629469298742) (lf 516153) (lf 516153)) (node (lf 778333) (lf 9224434967738883866644) (lf 778333) (lf 778333)) (lf 3506497)) (node (node (lf 15944730714125) (lf 7600977378459460927516) (lf 15944730714125) (lf 15944730714125)) (node (lf 130306960629963) (lf 693629113969360904) (lf 130306960629963) (lf 130306960629963)) (node (lf 1639378441600868428) (lf 7305676355290286866468) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3187075)) (node (node (lf 128104447402149) (lf 7527091329569755938856) (lf 128104447402149) (lf 128104447402149)) (node (lf 981902380739748034) (lf 909804095509397516) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 17114652855) (lf 1044943972181000260) (lf 17114652855) (lf 17114652855)) (lf 918844288233209928)))) (node (node (node (node (lf 303125) (lf 7526956208386795044880) (lf 303125) (lf 303125)) (node (lf 33538124898341) (lf 8043708250025619996712) (lf 33538124898341) (lf 33538124898341)) (node (lf 48934106587207) (lf 9224038647673139658766) (lf 48934106587207) (lf 48934106587207)) (node (lf 139105067163867) (lf 9224281872839343685702) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 1216014783430656015) (lf 9371900831738748370960) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 1482917) (lf 7600959373956556062766) (lf 1482917) (lf 1482917)) (node (lf 8191345281055680184474) (lf 738671707312914452) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3293467)) (node (node (lf 118208171532435) (lf 9371765728147973521432) (lf 118208171532435) (lf 118208171532435)) (node (lf 8486466157489772093634) (lf 74775448289288) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15906709733) (lf 945838390623371286) (lf 15906709733) (lf 15906709733)) (lf 3391821)) (node (node (lf 122606218076311) (lf 8043537107742221467678) (lf 122606218076311) (lf 122606218076311)) (node (lf 131405666967755) (lf 1071931485487398920) (lf 131405666967755) (lf 131405666967755)) (node (lf 1648386740367253550) (lf 7748542328248197529636) (lf 1648386740367253550) (lf 1648386740367253550)) (lf 954870333050617872))) (node (node (node (lf 2751602697) (lf 7822131135164449013776) (lf 2751602697) (lf 2751602697)) (node (lf 15906218125) (lf 7527082324569524437036) (lf 15906218125) (lf 15906218125)) (node (lf 14430134423) (lf 7453223274187839537166) (lf 14430134423) (lf 14430134423)) (lf 16980599021)) (node (node (lf 9731956877) (lf 7526983234382605828120) (lf 9731956877) (lf 9731956877)) (node (lf 3825639449) (lf 7527109350565335220276) (lf 3825639449) (lf 3825639449)) (node (lf 14832853197) (lf 7305676346494193844244) (lf 14832853197) (lf 14832853197)) (lf 3326247)) (node (node (lf 119307280490633) (lf 7379454319987958022172) (lf 119307280490633) (lf 119307280490633)) (node (lf 972891882211819656) (lf 91264028819489) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1908841) (lf 8560027925209495666714) (lf 1908841) (lf 1908841)) (lf 3391835)) (node (node (lf 125906229502117) (lf 7600959365160463040542) (lf 125906229502117) (lf 125906229502117)) (node (lf 8781587041621250719886) (lf 9224038646573628030988) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507192107241) (lf 7305676356389798494246) (lf 132507192107241) (lf 132507192107241)) (lf 981891931620196380))) (node (node (node (lf 9597722763) (lf 7822194185559232315408) (lf 9597722763) (lf 9597722763)) (node (lf 16040452263) (lf 8043618180232095678508) (lf 16040452263) (lf 16040452263)) (node (lf 14564384921) (lf 945833992576860174) (lf 14564384921) (lf 14564384921)) (lf 1056881)) (node (node (lf 1220629) (lf 7600815246673852039192) (lf 1220629) (lf 1220629)) (node (lf 4094074925) (lf 8043708256622689763380) (lf 4094074925) (lf 4094074925)) (node (lf 8523604047) (lf 9224263830953043476500) (lf 8523604047) (lf 8523604047)) (lf 3424565)) (node (node (lf 120407060603019) (lf 9297942725255005323292) (lf 120407060603019) (lf 120407060603019)) (node (lf 8634004080183119200394) (lf 5682263782215928414216) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846266603) (lf 7748524308352129875994) (lf 16846266603) (lf 16846266603)) (lf 3244399)) (node (node (lf 1035923583082487942) (lf 6715398561528040243240) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14027432137) (lf 8707601870102859120652) (lf 14027432137) (lf 14027432137)) (node (lf 15369674933) (lf 909820588183814186) (lf 15369674933) (lf 15369674933)) (lf 954870334929666092))) (node (node (node (lf 42334217707533) (lf 7379517363785671557136) (lf 42334217707533) (lf 42334217707533)) (node (lf 1974417) (lf 7896161321232462676012) (lf 1974417) (lf 1974417)) (node (lf 121510733439179) (lf 8707538824106122330132) (lf 121510733439179) (lf 121510733439179)) (lf 3375377)) (node (node (lf 954848893111279762) (lf 7600842268271616311320) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1630403) (lf 8043735281518988918842) (lf 1630403) (lf 1630403)) (node (lf 1056857) (lf 7748326147769501958166) (lf 1056857) (lf 1056857)) (lf 3195205)) (node (node (lf 85837127537679366701088780) (lf 9371864809538799108124) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1062970472298815690) (lf 738665110243147784) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1639378441399271468) (lf 8707628904894762926116) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3416479)) (node (node (lf 128104447385737) (lf 7527109343968265453608) (lf 128104447385737) (lf 128104447385737)) (node (lf 1744981) (lf 1071933684510654476) (lf 1744981) (lf 1744981)) (node (lf 139654621610166) (lf 945866977925742660) (lf 139654621610166) (lf 139654621610166)) (lf 1144024269602144328))))) (node (node (node (node (node (lf 1204363) (lf 981902379597906006) (lf 1204363) (lf 1204363)) (node (lf 1342104577880981547) (lf 7896107275837910876200) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 12544200349672429731860) (lf 9224317869750525509644) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1693423836756377656) (lf 1044950569250865220) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 774704907479523466) (lf 7527109330774125920272) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12483739828) (lf 9371927868729675431980) (lf 12483739828) (lf 12483739828)) (node (lf 122610245066955) (lf 6272586620770541846548) (lf 122610245066955) (lf 122610245066955)) (lf 3211543)) (node (node (lf 47830836387863) (lf 9150368770466037219352) (lf 47830836387863) (lf 47830836387863)) (node (lf 5704851525) (lf 9298122893429356281928) (lf 5704851525) (lf 5704851525)) (node (lf 1810649) (lf 7453223278585886048278) (lf 1810649) (lf 1810649)) (lf 3227975)) (node (node (lf 121506572181645) (lf 7896161312436369653788) (lf 121506572181645) (lf 121506572181645)) (node (lf 1695823) (lf 8781388844198808289288) (lf 1695823) (lf 1695823)) (node (lf 9298240007368016167116) (lf 945846087204765732) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3383707))) (node (node (node (lf 11208302727) (lf 6198808649475800924176) (lf 11208302727) (lf 11208302727)) (node (lf 59926403915789) (lf 9371909852132142661672) (lf 59926403915789) (lf 59926403915789)) (node (lf 12617996333166656897094) (lf 7305586271203111387150) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 140204578660539)) (node (node (lf 7600770206283894702214) (lf 6198808653873847435288) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 34638307581975) (lf 9371846805035894243374) (lf 34638307581975) (lf 34638307581975)) (node (lf 1810525) (lf 8707601874500905631764) (lf 1810525) (lf 1810525)) (lf 3473693)) (node (node (lf 7895918115861830975622) (lf 9371846792941266337816) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 57729259987013) (lf 81368424128532) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876133) (lf 7453376400973216923670) (lf 1876133) (lf 1876133)) (lf 3227987)) (node (node (lf 122056462221454) (lf 7379481342685233922078) (lf 122056462221454) (lf 122056462221454)) (node (lf 122609439695047) (lf 8781289767206029213708) (lf 122609439695047) (lf 122609439695047)) (node (lf 140203907735759) (lf 8560235096289913225252) (lf 140203907735759) (lf 140203907735759)) (lf 878294296514854936))) (node (node (node (lf 40134926016521) (lf 7600815242275805528080) (lf 40134926016521) (lf 40134926016521)) (node (lf 61026049810471) (lf 9371756731943835041836) (lf 61026049810471) (lf 61026049810471)) (node (lf 5973401685) (lf 9224110705267177717774) (lf 5973401685) (lf 5973401685)) (lf 69827243663423)) (node (node (lf 14026940553) (lf 8855148807692109463576) (lf 14026940553) (lf 14026940553)) (node (lf 67623924883483) (lf 7600959377255090946100) (lf 67623924883483) (lf 67623924883483)) (node (lf 14832803997) (lf 9224137730163476873236) (lf 14832803997) (lf 14832803997)) (lf 3260715)) (node (node (lf 118757524668552) (lf 6641602571436743295004) (lf 118757524668552) (lf 118757524668552)) (node (lf 1663051) (lf 130849266237473) (lf 1663051) (lf 1663051)) (node (lf 136905372803303) (lf 765696603612069914) (lf 136905372803303) (lf 136905372803303)) (lf 3473761)) (node (node (lf 125356406571173) (lf 7822347315643144585246) (lf 125356406571173) (lf 125356406571173)) (node (lf 5436465225) (lf 6272586616372495335436) (lf 5436465225) (lf 5436465225)) (node (lf 1085498367919587536) (lf 1044926379994939430) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 878296496611885096))) (node (node (node (lf 11476787339) (lf 7379481334988652527632) (lf 11476787339) (lf 11476787339)) (node (lf 131403384938639) (lf 9371846803936382615596) (lf 131403384938639) (lf 131403384938639)) (node (lf 14564270233) (lf 7748524301755060109326) (lf 14564270233) (lf 14564270233)) (lf 3350935)) (node (node (lf 46732801155093) (lf 9150341748868272947224) (lf 46732801155093) (lf 46732801155093)) (node (lf 8389107741) (lf 9371909858729212428340) (lf 8389107741) (lf 8389107741)) (node (lf 14967070879) (lf 9224281845351552991252) (lf 14967070879) (lf 14967070879)) (lf 3359035)) (node (node (lf 6862900449933387776138) (lf 9371756723147742019612) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 59928551710733) (lf 7453151213295266594824) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943787) (lf 7453232293481722200100) (lf 16040943787) (lf 16040943787)) (lf 3482023)) (node (node (lf 22542605918217) (lf 9371729708147047514152) (lf 22542605918217) (lf 22542605918217)) (node (lf 1728595) (lf 7748380185467472363532) (lf 1728595) (lf 1728595)) (node (lf 138553767657652) (lf 1125993373518823466) (lf 138553767657652) (lf 138553767657652)) (lf 900827139535339566)))) (node (node (node (node (lf 106505) (lf 5829855753602429288464) (lf 106505) (lf 106505)) (node (lf 102815948431499) (lf 7600977385056530694184) (lf 102815948431499) (lf 102815948431499)) (node (lf 14832804051) (lf 666610814739972110) (lf 14832804051) (lf 14832804051)) (node (lf 2056315) (lf 1062977062656868420) (lf 2056315) (lf 2056315))) (node (node (lf 918828892453732493) (lf 7822320286348798918672) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1482805) (lf 8043591159733843034158) (lf 1482805) (lf 1482805)) (node (lf 122610245001371) (lf 7748326146669990330388) (lf 122610245001371) (lf 122610245001371)) (lf 3375385)) (node (node (lf 1252047977422454807) (lf 7379508360984463310872) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 47834058006599) (lf 8043735292514105196622) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892581) (lf 8781388851895389683734) (lf 1892581) (lf 1892581)) (lf 3375433)) (node (node (lf 1302559) (lf 9371927859933582409756) (lf 1302559) (lf 1302559)) (node (lf 61028197556295) (lf 8560036922513145774088) (lf 61028197556295) (lf 61028197556295)) (node (lf 9298226494919463764140) (lf 1125990074983940132) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3506559))) (node (node (node (lf 13355835527) (lf 7526974222785304559632) (lf 13355835527) (lf 13355835527)) (node (lf 11611234469) (lf 7379481350381815316524) (lf 11611234469) (lf 11611234469)) (node (lf 14564384967) (lf 6051225688587089690638) (lf 14564384967) (lf 14564384967)) (lf 1135045110511911098)) (node (node (lf 7600842271574514024582) (lf 6198817661073102192664) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12282290327) (lf 7896161322331974303790) (lf 12282290327) (lf 12282290327)) (node (lf 6241820749) (lf 747678906567671828) (lf 6241820749) (lf 6241820749)) (lf 3178789)) (node (node (lf 7896026205551422750854) (lf 9371909843336049639448) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 99135754527527676485861384) (lf 765702099425329185) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257831) (lf 8781596017478249103382) (lf 15638257831) (lf 15638257831)) (lf 3375445)) (node (node (lf 270353) (lf 7379508364282998194206) (lf 270353) (lf 270353)) (node (lf 122609439694991) (lf 6272559594774731063308) (lf 122609439694991) (lf 122609439694991)) (node (lf 9372026984762366017710) (lf 8707908128071660404772) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 981891931351760920))) (node (node (node (lf 110511187435657) (lf 9371702673355143708688) (lf 110511187435657) (lf 110511187435657)) (node (lf 61026049777679) (lf 7600878308063751618604) (lf 61026049777679) (lf 61026049777679)) (node (lf 5973385289) (lf 7748380186566983991310) (lf 5973385289) (lf 5973385289)) (lf 14093889002892771967038)) (node (node (lf 14161191059) (lf 6346436649659320827928) (lf 14161191059) (lf 14161191059)) (node (lf 12550758555) (lf 7600977391653600460852) (lf 12550758555) (lf 12550758555)) (node (lf 1826911) (lf 1044916484390289428) (lf 1826911) (lf 1826911)) (lf 3391789)) (node (node (lf 1270064574955225115) (lf 7822194192156302082076) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 181425459003467) (lf 6051162634893771505672) (lf 181425459003467) (lf 181425459003467)) (node (lf 136905372803241) (lf 909811792090791962) (lf 136905372803241) (lf 136905372803241)) (lf 3178857)) (node (node (lf 161631296618535) (lf 7379472340983537303592) (lf 161631296618535) (lf 161631296618535)) (node (lf 7583965257) (lf 6125057699778824273932) (lf 7583965257) (lf 7583965257)) (node (lf 16980582613) (lf 7453376409769309945894) (lf 16980582613) (lf 16980582613)) (lf 918841537642201128))) (node (node (node (lf 13624500363) (lf 6715425569931664982032) (lf 13624500363) (lf 13624500363)) (node (lf 1433745) (lf 8043699245025388494892) (lf 1433745) (lf 1433745)) (node (lf 67626072694859) (lf 6124994653782087483412) (lf 67626072694859) (lf 67626072694859)) (lf 3514795)) (node (node (lf 99516071190675) (lf 6715389545532692463640) (lf 99516071190675) (lf 99516071190675)) (node (lf 8523341871) (lf 9371846809433940754486) (lf 8523341871) (lf 8523341871)) (node (lf 17114587343) (lf 9224317874148572020756) (lf 17114587343) (lf 17114587343)) (lf 3375425)) (node (node (lf 8043618171440365453450) (lf 7600896313666168111132) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 100344827939109294114897932) (lf 6051207670890045292552) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941613) (lf 8781397866791225835556) (lf 1941613) (lf 1941613)) (lf 3408249)) (node (node (lf 10920724715757726105608) (lf 7822230227550390878248) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 6107619411) (lf 7748398199865981878284) (lf 6107619411) (lf 6107619411)) (node (lf 16711999703) (lf 9224263843047671382058) (lf 16711999703) (lf 16711999703)) (lf 954870335466537012)))) (node (node (node (node (lf 172045) (lf 6641512492847125954576) (lf 172045) (lf 172045)) (node (lf 1053944578930204810) (lf 9371864816135868874792) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 14832803989) (lf 8559955861018387841038) (lf 14832803989) (lf 14832803989)) (node (lf 8523833403) (lf 1126029657402867780) (lf 8523833403) (lf 8523833403))) (node (node (lf 43433863553039) (lf 9371864802941729341456) (lf 43433863553039) (lf 43433863553039)) (node (lf 1387141674337476628) (lf 7822239238048180518958) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 138003407855771) (lf 9224065672569438814228) (lf 138003407855771) (lf 138003407855771)) (lf 3195163)) (node (node (lf 100615985504407) (lf 7822239225953552613400) (lf 100615985504407) (lf 100615985504407)) (node (lf 179226167328839) (lf 9371909876321398472788) (lf 179226167328839) (lf 179226167328839)) (node (lf 1892547) (lf 7748398205363540017174) (lf 1892547) (lf 1892547)) (lf 3260747)) (node (node (lf 52228882882575) (lf 7379454321087469649950) (lf 52228882882575) (lf 52228882882575)) (node (lf 61028197523471) (lf 945830694041976840) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826572574767) (lf 8707755005684329529380) (lf 69826572574767) (lf 69826572574767)) (lf 878294295977984016))) (node (node (node (lf 7305658333200028598407) (lf 8043483056850111528976) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130303739125925) (lf 9371729710346070769708) (lf 130303739125925) (lf 130303739125925)) (node (lf 122609976631447) (lf 6272631653468280750094) (lf 122609976631447) (lf 122609976631447)) (lf 14020102025499227422780)) (node (node (lf 10035389081661512728584) (lf 6715326495137909162008) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 3825655849) (lf 7822239241346715402292) (lf 3825655849) (lf 3825655849)) (node (lf 6241755165) (lf 8560036929110215540756) (lf 6241755165) (lf 6241755165)) (lf 3227943)) (node (node (lf 84628054252200188107194376) (lf 7895918118056491204636) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 128107132035209) (lf 909817293339967524) (lf 128107132035209) (lf 128107132035209)) (node (lf 1892551) (lf 7305649328194964455450) (lf 1892551) (lf 1892551)) (lf 3539285)) (node (node (lf 1315079681447624741) (lf 7822239229252087496734) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 131405532684431) (lf 7748299120674179547148) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856946281) (lf 9224434976534976888868) (lf 62129856946281) (lf 62129856946281)) (lf 900827138327379996))) (node (node (node (lf 900812294115631238) (lf 7379472327789397770256) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 11745452175) (lf 7600896322462261133356) (lf 11745452175) (lf 11745452175)) (node (lf 14564384981) (lf 765690006542303246) (lf 14564384981) (lf 14564384981)) (lf 1056895)) (node (node (lf 1269907) (lf 6862945483724127797272) (lf 1269907) (lf 1269907)) (node (lf 4094124085) (lf 9371864822732938641460) (lf 4094124085) (lf 4094124085)) (node (lf 6376054863) (lf 7453376399873705295892) (lf 6376054863) (lf 6376054863)) (lf 3359023)) (node (node (lf 87421711769739) (lf 6715398554930970476572) (lf 87421711769739) (lf 87421711769739)) (node (lf 120410416439435) (lf 7748263089678137262088) (lf 120410416439435) (lf 120410416439435)) (node (lf 8855486620552901755048) (lf 1071941381092048922) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3195245)) (node (node (lf 100617059360903) (lf 7895981175048344272936) (lf 100617059360903) (lf 100617059360903)) (node (lf 14027448521) (lf 7453223273088327909388) (lf 14027448521) (lf 14027448521)) (node (lf 16711852213) (lf 8781559997477323096102) (lf 16711852213) (lf 16711852213)) (lf 878300894926897196))) (node (node (node (lf 5167521805) (lf 7822230214356251344912) (lf 5167521805) (lf 5167521805)) (node (lf 1974445) (lf 7896134299634698403884) (lf 1974445) (lf 1974445)) (node (lf 104576584825608357357961290) (lf 7453160227091591118868) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3244303)) (node (node (lf 117110136316053) (lf 6715398552731947221016) (lf 117110136316053) (lf 117110136316053)) (node (lf 1056829) (lf 7600977394952135344186) (lf 1056829) (lf 1056829)) (node (lf 1056863) (lf 9224443974938138624020) (lf 1056863) (lf 1056863)) (lf 3522881)) (node (node (lf 51129237069845) (lf 7822338307344378200092) (lf 51129237069845) (lf 51129237069845)) (node (lf 121509793849485) (lf 7305604282303086018568) (lf 121509793849485) (lf 121509793849485)) (node (lf 1639378441600868396) (lf 7453250307880231714852) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3219847)) (node (node (lf 11342766217) (lf 7822239234749645635624) (lf 11342766217) (lf 11342766217)) (node (lf 963886882651390098) (lf 945832893065232396) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 17114521783) (lf 1062958370958917700) (lf 17114521783) (lf 17114521783)) (lf 954873085252239432)))) (node (node (node (node (lf 565269) (lf 7600743184681767469072) (lf 565269) (lf 565269)) (node (lf 24741897609229) (lf 9371873823335123632168) (lf 24741897609229) (lf 24741897609229)) (node (lf 48934106587159) (lf 6051207674188580175886) (lf 48934106587159) (lf 48934106587159)) (node (lf 139105067163835) (lf 9224317901636362715206) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 1216014783430770703) (lf 9298122862643030704144) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1482901) (lf 7822320302841473335342) (lf 1482901) (lf 1482901)) (node (lf 9224371956933029675162) (lf 7305649324896429572116) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326235)) (node (node (lf 100615985488007) (lf 7527172385566955733016) (lf 100615985488007) (lf 100615985488007)) (node (lf 8486430125394151096454) (lf 738667307118895116) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908965) (lf 1044917583901917206) (lf 1908965) (lf 1908965)) (lf 3457357)) (node (node (lf 87421510402190) (lf 6420241643651337650206) (lf 87421510402190) (lf 87421510402190)) (node (lf 114912858300559) (lf 1125974681821151240) (lf 114912858300559) (lf 114912858300559)) (node (lf 1648379043718479918) (lf 8560199067492894195748) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 963877532305375248))) (node (node (node (lf 4899086345) (lf 6420223621556246741008) (lf 4899086345) (lf 4899086345)) (node (lf 130303739076749) (lf 7600869300864496861228) (lf 130303739076749) (lf 130303739076749)) (node (lf 14967038151) (lf 7748371179367729233934) (lf 14967038151) (lf 14967038151)) (lf 16980599005)) (node (node (lf 9731956873) (lf 7600770210677578252312) (lf 9731956873) (lf 9731956873)) (node (lf 8120639541) (lf 7600896326860307644468) (lf 8120639541) (lf 8120639541)) (node (lf 16980353243) (lf 7453250299084138692628) (lf 16980353243) (lf 16980353243)) (lf 3424553)) (node (node (lf 84122707067016) (lf 7527028272577902870556) (lf 84122707067016) (lf 84122707067016)) (node (lf 1044949476249747592) (lf 91268122705958) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 62129453998121) (lf 8707601877799440515098) (lf 62129453998121) (lf 62129453998121)) (lf 3318163)) (node (node (lf 98967590600869) (lf 7822320294045380313118) (lf 98967590600869) (lf 98967590600869)) (node (lf 8781650092566125297806) (lf 5682272791614206427148) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194349) (lf 7748398214159633039398) (lf 16175194349) (lf 16175194349)) (lf 1135014318951071772))) (node (node (node (lf 10403029131) (lf 8043555114444149587984) (lf 10403029131) (lf 10403029131)) (node (lf 16040452239) (lf 7527172396562072010796) (lf 16040452239) (lf 16040452239)) (node (lf 14564368585) (lf 1044913185855406094) (lf 14564368585) (lf 14564368585)) (lf 3187075)) (node (node (lf 1946361877) (lf 7822176175558769311768) (lf 1946361877) (lf 1946361877)) (node (lf 4094074909) (lf 9371873829932193398836) (lf 4094074909) (lf 4094074909)) (node (lf 8523603999) (lf 7748542319452104507412) (lf 8523603999) (lf 8523603999)) (lf 3506485)) (node (node (lf 120409073885339) (lf 9371729701549977747484) (lf 120409073885339) (lf 120409073885339)) (node (lf 8634058123378647646346) (lf 6051198663690790535176) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15906726091) (lf 9224263834251578359834) (lf 15906726091) (lf 15906726091)) (lf 3285391)) (node (node (lf 1035927981128999046) (lf 7379481348182792060968) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 16174948557) (lf 8781388846397831544844) (lf 16174948557) (lf 16174948557)) (node (lf 138555109966036) (lf 945849385739649066) (lf 138555109966036) (lf 138555109966036)) (lf 963877534184423468))) (node (node (node (lf 42334217805837) (lf 7527091316375616405520) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550856885) (lf 8043735273822407524396) (lf 12550856885) (lf 12550856885)) (node (lf 138003542139091) (lf 8781325800401094754324) (lf 138003542139091) (lf 138003542139091)) (lf 3408145)) (node (node (lf 954862087250813074) (lf 7822203197156533583896) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1663171) (lf 7822338331533634011208) (lf 1663171) (lf 1663171)) (node (lf 106390194915959185433296928) (lf 6125057705276382412822) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3227973)) (node (node (lf 85837127663781805736280084) (lf 7896134290838605381660) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 990906280989769868) (lf 7305649318299359805448) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 139104396091627) (lf 8781415881189735350308) (lf 139104396091627) (lf 139104396091627)) (lf 3441021)) (node (node (lf 15637749897) (lf 7600896320263237877800) (lf 15637749897) (lf 15637749897)) (node (lf 48933972369429) (lf 1125976880844406796) (lf 48933972369429) (lf 48933972369429)) (node (lf 139654621479094) (lf 1044946171204288580) (lf 139654621479094) (lf 139654621479094)) (lf 954875284275494988))))))
set_option maxRecDepth 524288 in
private def p27133 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bc1458bb505362f5a153c00f002a2ffc5f582a70486109a153c191054e00f433142a7807600f40088015001e004c1c38097039a0a8c164836b000e01bc5d782a717a10dae1528bea85932ed45eb80cd054f0a6c14442a585fe15b41b0424d807606441cc8173007e02cc0d780b101220a94121824f049a025c153836b059205cc00880131d560d4416287130cc21a1c08682a31d750b2601d81af05920d42211c423083e13fa164c011001e1c4c38b86610cca1a1c34d82c886d7004400a846b08e211d41b580070012018465d8ddf08ef104c1fc436b8392040c01f80b10022004c01c808701120d8c23b836b0af70c4c38286610e260d3227bc6510a62180a23bc23509f2109c6d68355860200341aa8036884f15ac213436b802200546ed8cbb1bbe0bf4066835588720fea17bc0cf00190a9e12181730292004400a801305ee0a9c3078eaf010e08c46b98cbb019a0a6c16a828a854f05cc00a801308ee0c4c757836b010e022427b82350af60d54153821889ef376c29b8ddd06aa0d4c6f38de50ca216ca23bc011001e1c1438486610cca1a5c34482c982a6043416d82c91d161e1c37342f788d607240b9810300220054009803905ee11cc757808708ee0c3401b84f7046a13e400682ff1b0913e606d80cd194513de27b82ff1bb913de757800d01b6377a23bc08708ee08d46c182fd1b0a15b427c44779bb60bf46ee8de509ee15941b042f7895a11ac0b98011002a003c009836b06261c34333868d021e04342688425084211dc17b873b0f0e3a2a1b5ceaf010e0dac11a857b0ada360c17e84f989f20d822bdcda31b4a159c213c2d104310dae7578ddb05fa3774213836a89fb158c28d44f98752363227bcddd084f0ea46f242a5807a06443318e5d007a00ec0c881cd05460e640b980b1002a004c1528eb1072a0e4423a81cf0d721994344810f0836109c03084f91bb5109e04384f7046a08e46cb8db51b6e14dc21344f789ee13e629b8de7084e379227bcd75047e37b2152c03d0b960a92153c2d11b1d0a9615282e705ee3974009800f002206bc1cc803d007606440e68eb3054e0d242be44278ca2180a153c4ad0026003c00881af007a00ec0e68eb302e6073c1c3803b016606bc0588015001e1ae43328689021e106c75482a71d4d0dae1b085691bcd0a9e000800900c2018c6f4853706450a9672e84ad0026003c00881af073200f401d8191039a3acc15382a502e63adc74581830ce61a8c35387390cd219b4378871f1d4200f40c886630cba13f427b803d0076064405980b1002a003c009836b09f2197c3aa857b1d62109c391810e884f0e44238842686d70d241b54663813e19dc33186b7039d3ac6757808701123ac411a82391b15397601e81911d7a0b6c72e431d85fa0c7275fc5630b593af61cc803d032239740078011035e00f401d81cd1d1619cc37382a7054605cc0588013058a3aec164464f8cae13743274ebb8b920a3400380db019a021c66082351945397672e81529d73195c3274e8b8d421bbc7454eb78cb212e417d81830de23ad63be86a29d670b8c11486cf0da619a433686f10d4e3a2e7458ea09d63378c11f83791aed3abe03080631bb93ab611f81c69d57054c34d86650e2e0d42210c425084211dc27f873b0f0e1d02753cea701113aa626b8391084213fc3a186690e3a0dac2be4e5d9cba1a5a753c3630af93a960308235010d3a8e08686890cca1ae40e84ea1854a0a9c17d4e9f853a0a7c5d54e9d8a4e146a74dc0cd00193a663608e978eea1d5274ace57069d3a4e162828c87330e6401e8e8f848a1dae72e86b58d8608221ccc03d0076064412281cd054e0a940b981af0162004400a800f0026086c171839903061a8c35386690cda1bc436982fb045a196432e8b21011e0d8c2ba85cb8eaa197c27cc6b3039d13d615081c68733064401d803d048a073415182a5054e3a3c08782e30026003c0d7821b016602c427a84f9095a0bec37786f10ce619a43b587850d9e08b40e786b50d6e198433186970e2619dc3ae8153013e0b14163864b073210942e54e9181b603345db4399895a106c0b98011001e0e642ce85b71d220a340668bb31772182c29b86009d23021c003828c9d1f091401e87238d12199435c81ce873313d427c84b705f60d3c37b83990ce21c8a746c6db0dba19a433586f10d4a0bec745c4f9030507360e6810d1d131ae4743c75f0d113a161808e8381b60032736ce6d06251c2e39f870a9d0309141064e7f8d5e1aca73ec70d041a1b2e33386ca9cf70d4472b820c9cf30d4472483129cef199c35e4e758d7a0c5c739c6670e1939c60c88153013e1a5c737c7770ce939b6385873f0d751c563b687149cd71abc3604e69804a0032395c73f0e551ca63af87289ccf091c1044e65849e074a731c32706251abe3ba86ae9cc302ec0118e5f80ba02a272ece29039d396e02e8e529cb31c641a84e578d921c6639f87189cab0d941a74e53805e0032728ce450519393e1c78e4d86a2392e18b8e499c661c4a37dc7750df5391e06d828c9c8b0a8c0e94e4381a63906015800c9c7f146471ec05d1c77008c0064e3980ba003271bc1d31c56083271ac6610d6a074a719c7770e091b163b686c49c6310ec1fd4e2f9c4a38b60e98e2b8d8638a63bb86b49c4f0e3c18b4e25848e0832711c3190675) (q (ReplayFast.packedGroup 6 0x5244ddc091033d267628e851a933305142338273132d1d56292837c8dcf157428d46b587220c4a332c1530b96082a0ddc5630e0906e64d384d31165020e0b980b100220054009808300c2021c11a81b9019a32720dcc011002a004c64e8d8f05a21ce2041c1bd02e602c404181b90006001c00580cd010e02240dd80cd002200540098c9c83770d8c0c8803b03760d3c38987170cc21994343869b021a054c103c2a3058a1b1a0ddc21b0322004400a8013037632ec10382c50d8e0a8c08686870cc21ad2363c29d050d081e0a982070b971a6c3af86c68373020c0b98191007602440dc86e70292040c01d803d01622664151810d0d0e19843898755033e172a4ccc149007a02c414682c5033e054c34d86650e2e172c3aa46e7812e1b9a4c9c71306a11d56047842186c60d3a0dcc015002606e421080631b091ce614f828a8b9709ac1398992884306e404181bd02e606440a48103007600f40588091002a004c0438089043635cc6c28d6305fe00342e58209012e10840ea819f133a0d4c4cc45cb8d861b1c33086650d0e1a6c0868153054f0a8c74941b982e606e403181030022005401c82a6837302c411d8086810706f40b980b100220054009814b0106025c0dc8003000e002c06d80cd010e022410d8363037611c433a8cc0837732741218ccb19763354657824b0ad2334c29a851b037607720dcc1b908e2020c04b8243029611ac0de817303220524081803b0122004400a801300721ce400080090b9635cc64e8d631b0e092c1fc8d8d081a14d40f08145033e03ec13f88b88b9706440b9814b0106025c0dc8103007602c40088015002600e43aa82a3021a1a1c33086c30e26172c105834d04360d8c0474755832205cc0de846b0296020c04b81b908e21ce40048001020600ec0588011002a004c01c828904760a6c04783630b96090c125834d0e261984343810f08360fec65a8ced0a6a078239cc1030162004400a80130072021c044821b06c6172c33ac34d1cae082a0dcc1730206004400a8013007206e40318d85054f0a9c66541b98106052c0de8173032200ec05880150026021c10d81b908420a8c08686870cc21b0c1058d728843090c6b98d630496363429a827303b506e60b980b1010e086c0a581910292040c01f803b007a02440088015002600e40dc82a3021a1a1c33086c30416172a0dcc289033e06e44cb84d3115d020e0a581730162004400a8083000e002c06d80cd010e086c21084711999108623581910022005465d8ccb19aa081c2b486c306c219841c38675013d020e0a581730322040c01d8011002a004c01c80830546043434386610d8608342e54083884211c43aa80090002052c23581bd02e606440a48103007602c40488011002a004c01c819f0106023c1b1899f0b96083439c86c3070e0e541c886610d0e043c20d83fb1ad236ac6c985350645267e14e8288810700fc01d8011002a004c01c821b0106267c1a4809f0cea198436182070b95267e45e89bb09a7119c0a244218eaa018c0a58191084200ec151810d0d0e19843618015041a3772210c75500c6002400084ad029606f40c8803b016606bc008801500260a244cf8d671aee2cdc10686c30cc219d4343809f021e0e1c269841b0842364429d8322933f0a6c6654755895a052c0de81730322040c01d80b3035e02c400880150026021c10d8755040e1b0c33086750d0e027c087810d0546267c17e82ff06022ebc2388c05872237ca5d7c23b1b09267e20d84d3070e11ac0068baf133e11c41c883fb047635a401a8d92975f0d842b4828919aa0a6c6c7499f8476359c59b8035084236423aac011002a004c01c85ca8e73027c1a6865f8cea1ddc38945cb9ae60a9c65d43998a2e14e429b80370019093604f820f85921c1a0e6c5630ced06f6126803d007606441cc81730206004400a800f002600e410785cb0cbe1ce40e681bd012e01bc3738bf48e73004400785c91d211c8e7148712837b00e4009800f0022040c0b98399007a00ec0c8824d0cbe083c0e48091002a073404b86e70cce00340de80368e0b14cc28d41bd801e005433382430076004c29b8bf50ada146c10c8215058a054c34b86610d0e04341518289037a2f4a373c3511d561c4c1628661051a1a1c151810c839b004c0078011039a1ae61518e9f0511199e17f8bf48b9709340c8839902e6040c0088015001e004c01c865f0b96001c3338bfe8d13159c33bc5310a35199e01e803b05a20a341518ea28b97004400a800f0b96198e0668bb08b97040c008800f002600e42e58bbd054e2f822e5c03d0076172a32fcbaf17a20334153c29b0423040407d84630289083e126803d03220e640818011002a003c235820f08e611d47488beb042201bc5fa421183920244007803904220bfc152800d070e00dc1d482a7049e198a1b5c09f06ab1adc164c76d0ced0a9e1aa8c0484230d54600420f88d6093401e803b03220e640e48149020606bc0488011002a003c01c82a7068e11c474882c906d60024107824f17fe3a442b582d10c620a342fb865107f63012107c1030022003c00981cd05463acc1468211041e067c4cf436b801e0044748803d00760724081803906d6172e1688427051a090c15181cc86d70d5460342c980e20d545f742a780220054007801317d62ffc16882a7000e) (ReplayFast.packedGroup 6 0xafc32d8607080a12bc5518a9b06a623f40c2837e91fb0fdc24e424982060514234813f01e6134c4d789c3057e196c12447318a4207122a8c097012a22ca0abc1550106040c01f803b007a02cc0d78011001e00e40ab855111b2265c49e8145032e11142318469140a282c259865b0e6115460ab81550106040c01d803d0162004400a800f002600e426988af0126025446888dd0aa22ec400a8011191209ac211455187ae040c26985511792032c07e845f17a60d1429088e784d6070a2a8c10309a61544065805f11ce03f2453c3190679154608184d3114e1542473c45f07ae05ec19e455181f6001c13585508e9b22ec049826d11f1184e271850c82db184c46b415782ae1d340588011002a003c139816c8e9309140e78e2b1d0105b62118bb082d705b4003816a82af055c3a68015001e004c05889c104e6108a0abc15701ae1d32309c097012a06e20abc6130e9a004400a800f11ce055c058874891d30f740bd84e306a60eea473c0cb01f5235e45f809311f91d360418011002a1d3464448b78de20bea3a6c0cd0106004445b874d00260a7464148b78e9a020c00a8013114f0a8469a474d8c26020c00880150e991e062db859e8e9b03ec64446db848a073a36ac8b7012623da309c03902060514231813f02aa020c01f80b1002a003c30980cb020209cc2118015001e004c4e04613828a119c05880910c26051422e84670a16140c1398bc9010e0004004806307760efc29983208c2709b42cac595012e02544d34595937a024c54e4551810e2f2218dc9bb05f505ee17e831b0019055e02f8bb082ab1b54081803f007600f405981af0122004400a8039033e069c281850509ce13b427884f302f605540ab81590516154446c88eb11c6238446e88d70cae1864202809711be234407c827111ca1654669833d19aa14cc75f45518206024413686db02fa0e661cc85fa82fb15441a2417b820602440d384f309da139c26786d5010600ec01e80b3035e004400a800f02f6184c45388eb11c6238432b84ad080a05f446f86a30cd21d0c27f844b0bae239a309c013001e0044081817b016202440cf82731d3e108e02f808682f7040c04881a709e613b427384cf0daa020c01d803d016606bc0088015001e108c3a6861311a6229c47388e311c20b7c0bd4613820602440cf80d70c251d3632b865b126105ee256817b08961c8239dc6710e99184e0078015002202c436a80910206067c0d3878109ce24d2211c1030122069c27984ed09ce133c0d789bf11a6229c47588e311c20b7c0bd8657095a1a8435184050ce619a446f873b0e86108c23c86130b9e23a24dfc091034e139c0cf80b10f02035c49ac16f00be26fa3c0c16102c61d261398087137d1b5604880390da91cc60be872189fe1a8c3be87428dbb27ec17789dc8dab040c0a28503034d101625484048da71df436746cd894e130426388c51182101626884048cc7132c042818a8ae315c445e4405888e0fa427f84050cc31d0c25ac77d0e6108a6337874909fd020e0c8803b0072004c0078015002206bc059803d007e052404186630dba229445782290312132c2668273117a232c45882e5096908a614f82288ae312bc2b886608d0f0f5c040800d06360b840fc833e85c30c6c01b42298072004c0078015002206bc059803d007600fc0a481910106198c36e88af114a22d411482e08ae7397464e42e18312132c2668273117a232c45882e1096b12d42b98661845a0dbc36a874b0e4108a60d7803b0322020c01c8013001e0054008803d007e052433186dd116a229445d88af020602c4139827b04da22c446381b905ba197404b88bf0452061c0c584a70996133445e88cb0ae608b431d86d30ece1e020c3c187126908a632e82dd001e004c26784e309de231446682ef0b2e32b408686870cc21a5c0a682050c3208a432689990d9932b615a8b3785f63ae44ddc6ef13331e1c3c2493587ae22d4286844508ca117c46480ff11820afc00380cf0c0e022c25488c512430d4c24e476f8d2e1d563bb86868dbb052408189ba8db723e404b89208da336b42388da48d331df436d46638206024409f81450a06119c23481a1132e270c49a865b01e626bc15f824885330a6417d86db0efa1bc2303c65b08121cc4334876f0c0d0926139826d134206e416e82990db61b74334866b0de21b4417d82490451020e0c88103007e00f405981af002200540078039166e26640418bb1053e05cc65641bd8eda1a62041c03902062cdc0c8803f001e005400881af016600f40418999037a00ec59b803d115e05cc0588011002a004c3aa86630c1e05cc0a48273010e018416a88b9058e35ca331c8af02e63a9414d86628eab00ec01f88bb007a22bc0588011002a004c01c8755195a32723aac2730ea932b606680fa8eab023c04381c707ba018c29087550a0e0d12331c60f02920b5445c81f1058e32b2041c083037a040c01f803b007a02cc0d78011002a003c0098039166e198a749c53b0a353a2e2ae858e9bdb14e428d46638322198c6f64e5d8a4e071a6f6c173133222bc4df89c1175607c45d649c185362f4a4dfc0fb17612666081814513321114231846708d211744d089c1137e270c17184b30cb6060c35186a50cd219ac3a18733084610126f4c18305321a94603c7730db92ebe2b5851a966f))) (q (q (ReplayFast.packedGroup 6 0xd7617f835c87ef0c041fb43f586020fd2190c2fd06410c7e17e831e87f30c041fc43fb86020fea1acc2ff06b10d8617f836086bf0bfc1af473b80c223d2078c4c101e10a9603782a48ae700942b946bf8ee61afa37bc2fb09fe1cec37b46ef8dde0bea485c3b70b6524260cd80a6920f14cc1db802f0101241602e80bb01150f0e068819b02f50ef61e185050779240e2b6863a8f0f06444d446d78f0e1b5a47fc2ff0c7523f603582cf0431229e01888a691eb158411c821691db39241a848e983d206da366c2ff0d99239603380ae91c70c9c18548d18a3e146a464c2a308361e1233dc6ed0cf50dae1b581d28cf31cfc33c48c7892a0d82462c1eb13bd230e18b88bd9c661b0a45cc3170b3e22d63ae87068edb39b40e9475d8eda1d72458c47506a11ea601587a8914f0abc0974133826623623d4c0d1033604ba3adc7770eb51e961c383508f0b39d40e9477b88360c5a3b8c36704461d923b4c1f303851d9674a820a8e9b167c1a683418e321d8219fc33f0a160d023a5c3dd097a14322dcc65d0b711d060978129004a051a39ac0db07f518e617386388e431164274854f87ae14322a6c54d0a9e015a1b7c30307960dba380c02b0149058e28081630196068a0b1c5010346069c0b18e3a830706ac1718079030511de18080cf08ed0d6e031835a8de705540e846f180c20032269c0e30966134a370c7690d0b1d2c34246cf80be0b8231dc51f0d0513d629384f48b5712e42d586cf0c7519a602f86688dab12e4173863b02fe1b3e3c186a98e961aa2366c56d0a351af617e86868d5b0bf406a8e308ce319c435646a3858e082a349c693107201fc430469380f601f44aa46878a6e146a341c52b0a3519ce01186728d0301bc006467380ce0032269c1ad09a519be068866d80be0032335c7730d2519a6065800c8cc71bcc17d4661835a04dc05c865b8d261dcc34046098cde1cd2303c7870dc116ee39081808b570b9c0c145978a4616222cac66d0d0507560ea873289a704dc26981828b230a7c2c6c0cd0b0b0ac414445738272032409545718a4e0712290c1ab1bd1134e351877d0d211016336876487331644288858c86af034c734432380da0032170c0d700190afe1e985ba84931df43bd41d78e7e1c020eac7730efd056e169815a82f701940b8416d8a6216b20aec2d302cd055e299808082ab1af4739831481eb0364076c0650019020e0b181a481030bf4191403d8e42060a01dc15702aa020c01f803b007a02cc0d780b10122004400a800f002600e404080ed115e2364049809511a2237407a87a7020605b40ea88df02f6140c283845911c2042c20288d511c603c4135824902ba00340eb82e0849323f40c5835706a6022a0eac3d708be03e41358345193a14840e1417b91be0f5c04288a711c61014470416d8cba09c447240f584d606fc69a8573030a2f4a076c103035e024409f814509a603cc07a80ed088a140c283850b08d211744cb87cd13d628145058a070126025432d82bf080a277c5018607141212bc5008353077e23f42d5815d073102060ab8155007e00ec0598011002a003c0098039049202043a6415b81ae0a32040c0390026003c00a8011016600ec01f815502ae0924081808102b60754281850708b2119422f826d0126040c0d7809102da1ea4480890711fe042c32d86d5080a240c078817a83ab09b40ea428181ae05c20eac093020606bc048816d0f52229c480810b0daa075414088fe889713fc330840885030f5c0428903080a196432d89090ba2241a0adc26d02b505f627f817d0c95061e27f8eb902fb26643a0415b835e02c4048816d02fa140c283845908ca117c46188c91182196c202815b118905ee0bd815d06ae23f20adc0f111821e94139827b1162231c0ad815f02ba22e447482d90ae1056e0c588fd00c61a1c04540f181e2056c0c4417d87ae1e9445388c302fa061c464865b03aa230420280851189075626380f90312063402f828102f705ec00681d5006d061e1eb85d7010a174446088c511961964202417d914e230c0be8594810300e4009800f002a0044059803b007e05540ab82490106061c1368080832f002c14541958602110a042c4c10c2502060498103035e02440b688f507ae0654222850708b2119422f8901120e23fc32d82bf080a181c48184b1095e242447d835306fe0df404080850b0a23a40e3815b1a6906561eb8093032e06540d7817d120e196c45389010b2e112c28645978982131c481840511fd112e22582bf0cb613bc485827304f623b448282dd05f61bbc37886f30ce619a433587850d9e1dc475c822d0b6e18220c3c0390026003c00a8011016600ec01f815502ae0924136818683730c6c3274187916a040c0d780b1012205b40dc81870b2e1114283845908ca117c46188c91182196c15f84050c0e23140c484af02b6057447488bc82fb0f5c0be45959192196c36683d71261061e45a859511920afc2cb84450a06141c22f80ff1182032c0c58607030e12bc33188bc8b2f22d42ca88c90cb60f5c45388c30b2e1b342864597899e13bc46682ef057e196c139827b1162231c16e8597166d229e1eb88a69263143427785fe8b2b0f5c232817c8493040c0d7813f028a134c07980f501da111428185070a1611a422e8249012609b40d78595153e2a843f38a89154a) (ReplayFast.packedGroup 6 0xa742f34fcd8cd6198a7e5c1810d4e02d27e4c52b0a3e182c2ac40ad8c4a1952055c0ab000202b27e3c06503360f0c0688167098206327e2c33500520c7a7e1cc090322320a7e0c51d1d9d398e1cb8e628cb70014004827904da02a22dcc26d04e23d3a2d3c3d30b71115617e82ff0b4e0f641dc42c38586115409a865b016d3efe17e85070a120cea7dec2fd0a0a140c19d4fbb89e6069a7dcc025025d3ede06d8fb5833e069421b84e707f53b8677081e09f67117c22b83209f63140428483be9f5f01a41d5835c91eb00b429a88f49f5b15941d8835c9e573cac3b04fab897e190a7d4c2150002077428781c29e3308d478c4fa78a562eba78ccf1904293e962d68fa384e216ca7d0c31f01023e162708f849f3f13b40d24f1984da3c627cec21504da070a7cdc56704293e662b6826d04293e5e263818c8d3f1a7c38d4f6f806a3dba7cac02d0a6a099c0f04f9385da1bda7c8c03501010e0e037835c87030e0c28483809f1f13bc32a4f8d8c8a18c2771c53b1dc53e2e3a985449f1313a41fd4f8789260fea7c2c4590e953e0e1ca83509eff14ec01a8f7e9f0312f41bf4f7f9ef607727bec2391e693dee13982148247048c27681a69ef30e5432fc3510cbe027a7bbc4f109e616ca7bac243072a027a791c56d1e4504b629b812c9ee709c41ec83b9077a09f427880a49ee30c4c3a9c70b0ea53dbe29d831e9edb0f8c2e341a189da0682346c113062e1a343864f6b88ae3da6274850c9ecf14c432885fa9ecb189c1464f6389260d7a7b0c36506993d7e273816503453d7602e80bb031202227adc5631eb314a44684f5781aa10f41fb4f55815a02a4276812300ca068a7a9c469028d3d46234845d0bfd0bc62348142825b00cc178408389da020a094c129000604b27a7c5170a2615527a6c2631e053d2e25e84c307f13d262b2806306ee0d727a3ce6f0eaa027c4988112933b15744ce413b805604ec7a04233846608527a2c363070e0d727a1c54313ba15e2499c1f303bd0bc6220808082fb137c178817c915b24dc08288ac915324cc08388a88c9b26643264f4181760152353c5950d4d3cfe163820c9e7b11d44764f3b871e15ea79cc06512110a0603582809e6f11d41638e7a9e6b01840454f33806a077a798c05f030a0232797c185019604023b7c19102a61dbc08940f5804603d2796c24711713cae33c809e9e53009c0064f2783223c961068de9013d3c8e03782169e43018c0064f1f80de0862330c0450cc13c761c8857a9e3700d41904f19846a070a78bc03308820c82325c2f10c953c56176864a8b7701ec2dd4f1383560b8c03f85ba9e2307a40e74f0f870e1e12656ccad06993c362b0851a9e17064404f4f0983d20742783c24f039d3c162b08efe9e07158411c806104293c062ae8eff8a46146a77ec719069d03b606b80ec9df7017c77cc0290019092612486f49def39643644ef580423aa2779c9991d713bc60f98eec9ddf157c031837906b93bb601381dc9dd7149428d467f8e3a19fa774c55b0b593b9e25d84a09dcb01a40064ee3806a0782770c26d03bd3b7e22f845706393b7624b80d907f13b6e19285569c5f0a2c14482c5054638ba76cc38f06993b5e27783b89dab033465a4ed3849222da768c41b07fa0fda767c5290a35277610d89dc8f4b1e941054ecd870e16ca07ac30101e93b1e299831e8a5f14bc7634ecb8d86082a764c2a303a13b1e0fa81dc86370c6c3264ec58e2a0d3a761c0d31a4526ee10d89ba9d8309f40544ebf864a106c1904cad995a1c6a75ec6050bbd3aee00a8b789d6f1b2c3b14eb3864e3ac600f8ca49d5f090c1064ea99d5200540088c9c9d532df400f8b5e9d4f036c145442188d61082752c6330c8a18a2751c0cf08220fe23bbc3250eed3a86235841b07f53a5623f84890a193a3600e8cae9ce737141228c5c9cd702f40434e5d8e160c5a725c2d30ecd38c62db85429c5b0b143b34de98cf21b22656c6cb04112cde125820886230e3c1884aa588d60d42551c24503a52a867168208953b39ac1044a0b82720162504c02100262e2a501c6450c5527ee122820893bf18cc2ba49dd83c6070a4e1c3911c960d322bec6330af927060cd8700937f11a407f49bd899a06324ddc2c5041526be5b780151a05265e14f87748eef1ddc18f493d96621bda49ac2a302b524c620d838701011d3e162874e91eb099c0ee48d78c7e18ba463c2af02b51e9610d81c68efb0a743ba4777870e0d323bac2d30ee7035c145476780be032c0c2816e8cdf0bf4337475f86ce0d323a8c5b308d61e923a7c28f051519be019866e8e8f0e4418b473f85da32b201ec1ab007916ae0d585aa8a430b7c29046f983563a32269c45109a51b560d586d48aa3154446b46ed80da231a1b7c4af06dd18e632c8638830306ac0c0417f835605fa325c6570c95193632b864c8c93195c32440b9835e02e205ac1af016904de0d68136826b06b409a46378cb218da31ac6590c691aae37c86aa8d3f1bb434f468d8dda1a3234ec73f0d391a2e39f868a8e3f1d9c38f46d98ece1b62399c7730e651b8e3b986e28e7b1df439e471d8efa1c72374c77d0dd11a6e3af869a8e8b1ddc3a847438eea1d3a27fc74709fd1cd63a284fe8deb1d0c27f42fb8dea0bea05bc1af016d06660d481988cbb0c0439a435b85fe0d6a15fc65d057d)) (q (ReplayFast.packedGroup 6 0x419c66a50b7803a363a85ac2a30d1942ce28f8cce89a7149c26950b18176014a499c2b1126542be05d80869d6703340698c6c89a7033406980212102147c06680d3061a166c06b8021012201cc2128eb1064e41bc38387091d6606f4743840319063fc400a810f02260ae41f6814f02a60b6c26950ad8a22143c7d250ab8546044a854c1e91c613b260f48ec8a14b0c9c5c25099802600745b45079819a3aa22cdc0cd01a6035c83c859b2132429475480cd2141429e0108d1aa14b420c28085050a063d7484d833b0a3a0df284dc0032135428e0098021172d427e1948312842f0b4410b50998a46427c2cd80d701a6033484c90a1802600740108b62a13f166c06b80d3019a148c75490998006001c05d9099213a029284cd09907aa0df412f8508a13b13c40d1509b82863d0284cc26b1209142628085090771425e09f8052a12700848464ea58006001c849459b8b363a9401080cd01b6423600e8ccca037167c80d8f108b373a94066859b211a425600e8cc8a12702ec84184e7014d42360108ea48b373a942cd908ca1230074639508d8b92001c288802106c2035c06980cd211a1234841908f802600745b150838006001c841508d819a41ee00e8cd49f47007466749df8a22143c3288fa31fb1166e2e485230a3e035c06980cd000e0e1c1d88021003a333c6398cd319a2335484587030e0e004c74b875d16c641ec2db859b0c8a14441af862906c6277a845c425062d3a9606d8ea5211313e4842c01f1b0d3a960668ea520ff327c00f8d82a0f70d4c2418f5c9d4b148c28f80d701a6033400180070a22172483f8d891a06362c64e8d8f20f6109438187070e123a5c3ae8e870e523a9423583f1210a3aa407280bb021e063c053508784ae109a842c48301ae03341a98f5d1d513a96288836106be0e1c1d883631b1a16dc2cd8ea50ae941fe291851f01a6033483f9081803e31b20f0c2430562078283fc0d701a6033400180070a22109483f87030e0e3acc3a1875d080632946538cab064e42041b0848d002a2d7c841c0bb20f942060668003000e143c1c383b119521e04718824303c6109c0ee8c9b048e326283fc4250006001c837831706520c9c1c38b851b660d8405d848d20fb068c0534eb3800e144438187090df61ca41f8846b06be0d8c759830aa0f7340c2128003000e41bc18b832b070e2df41b080bb014e139c0d14ec59d8a1bfa83cc0cd20ef41b483ac02120e700746075067800e419a838c26b042d41be2128314a0db302400f8c38a0d7098c0f0413f827e050c2338056a0d3115c20c50678a2241861689060a0cb021c045906389960622830c231042d417e2718ee6a0bb061407e505b80c64094286839b06b9416613b827d0115415e25e849e874f0e9c812505580060cd402c4f4d86f23d34777505382e605420edc2b103b5414620d8600a08f143c823504f8566056a078c0f1011941360af8188a04b0dcc812504b8a1e10a47d983f69ed30d847f18f68a09319443144f4d89c63d347be83db0781161606d8584a08f19442fe504588e20d3a821c3a906c23f9c1ae45498a921802820c0d7051140fe1238f10a07b036c144503b858e389281cc2d10e7540de25d84c306bd0d2e1b2834aa06b0c9c18a503380c60e741b9835ca06310b41fb502f85a23a9a7b1c4931ec63d2e7a58360a05b12ec286502b8c0a3d9a814c029066a0c823b9c2cf0ee5409e06786f0a04b0ddc28650239f0a0d82810c45d06393f361188259042938be1238e2e8e7f195c39f46c78a4e1b1a25ac45109693e660d78fcc82fb06a40be4f13896e3c4a226c2b7089915c629385708b5701bc7cc42e785ce16aa36ac6590da93ffe2958ffe8aab14ac2aa4fed805a3fb27e7c5271f9d3f662b18fd89ec715a47b14281859e0a02376c3010dd918e625c8638a033034c80c4fe980ce3fa222ac4ef08a93f162968fc49d5b14947564f1b8a763c6a80fc0db07ed3c7e2b68f1e8f4b133432146c7853a1b1c16287a4898b13143214e9385fa3a4a252c397049e1e12251c4a50a02128a041c007000204e42b98083024940761278e650b42406e3ae86b6a0330acc144444d85de113408481cb202f04d415686070d1d40563138f9189ca1952348c5371f2112d60718137826e102425a8690a02717a428d50118ab63bfa807c06306bd217e42f807b12a540362ad85bd0a5216ba7ebc55b1fad402e21c83fa9f83156c7e0500987623f7a803c55b0ced40161588e46a007157c031837906bd400606d83f89ff319447fc46a78d4e02e27e6c2c11f993ffe28f860b0aa5155628f860b0aa93ff61ca824b19593fee2b4863a9ff3158c3184ff78ad2146a7e6c0431f9a04da7fac0db051a17dc32e4ff38c0e0aaa12ec2b10a6a3fcc144800304b93fce15885630ca214d42fe85d50a36001412ec25d03c1235e25e88d69fe33f0c6364fef81ee118c0a34fed84c207727f5c24b0b3d13b627681a2870715b41c14fe98ace099410c4fe782ae3e14763465f872a093c32f4fe586420f5c0404fe386be0f541b04fe18aba18f43174f23859e3c8a7b5c0d9092a0fea2b8c1c704e615c279ec38f1e7a389a7a5c3d51e960fec7b583f89fbf15941b04fdd80de109c1688fdb84d63c8a0aec0d702b93f66328816c9faf148c33b4fd5853a15c27e9c43906393f4630585e09f9f) (ReplayFast.packedGroup 6 0x13e489780ef002a44d2077c1fd066a03bc3b4905481df07f439880ef20a91da617885588c673bc413587688a5f182c2fd41f58a5e07d447341618c663af208ec11d02c11d660c88f2a8eaf15a486a4213800e08d40e3828304ae084a308c5652085150e10c800b0a350c6629b80db003e0c6410c800b0a36159489983190432002c28d85690d9a036c00f85b709f2323c0668cef19820b1c14e8fd5038e078c10d820b0d861b043a28e970a860c142bc4319803e43ac06d84f90a6e033410c800b0a360c6489985630ace436c1b28c8f002a040c29e800316d23304677893308ea0b1c00d8ed50d3e3a440c890e686330d9410c80030eae16dc8a0842f087e436c64780150292040c0018b6912663b5413390e7063218423abc5b7054213d40e2821b03c615e43ab87590e8a1c643bb8e30a2830d9410c8003064202041928387069a1c4c38887451d2e3d0a89fc2471c4a3adc2cf513d8a6e2eba635c0cd18e9239606980cd01ae31aa10cc0210432007c2938eb2823b000c1db8265120e0474472513b8a3e35aa89cc01b17b1099e0c8839504cd44de0668cd8a25f03346744e91991e052400180cd1d2233a45b49131225e420c8998387048e16dc3a6421981b6086289ac0cd16d144ce0668ceca1cf033460a4f6f8a0a0df274cce990af108660108219019a007c873416182c23dba308c01b003e3a422bbc6110aed426e1108208876b086c88343198632426a1d1c3b507461432898c43f076a020234fc34f0d3e054a18cc31921053e8621f83b3010108662938219003e00842918f95819a329a7bac2b104b63b8a10cc01f04313afe2ec862a94070c2c75f83f091eb14442878003000e3e82133c24f1e550866293810309a6144447a8f9506ca008489480cd01ae320c82287130e221c6c3ad8e970d9600545af82191936026c60482671932006c2e48bab195644bc5018ca884cf035c0668003000e099c65485b70af2086c1118bab0176419204dc365019a035c64190450e361b2c38b869b0e2639bc238819102a6006c1638bab1956026c64c82b104ba3b8c7ba8ca88433033406b8c83208a1c5c34d8471000e086460485c9210e32aa10cc0cd01ae320c28880070322054c16290710431280e2db82471c4a15d42ce82c50c66280a897c907076e10fc841409b800e06444fd82450136053a896c62b0c7e1272895c3950e9944a60668c9e997b033465e4c8b81ae03346454f95819a3e52893c0bb01113e56288850f0006001c7ca80211942006c77a8bab0b9232ac89290d5874e1234241905a9e573cac3c04f9589a6008464f4f5581ae320a47ac0cd004243522bec21b0af9099e48383b704ce3e5447a82791ea905860018fe904ca0edc0b088e4874f0d841d3835ea24b10bc19983209f433ebc1d58fa0a247092c1064f6f8006001c1db890704ca13b4057435386a63dbc7c286909f433e841b05061885e4182861c0db218544860698d20a23f03340698c72a1db036c876511983d6073a875c0db019a337a72ac4711ca9134e29384d2a1cb036c87550db81b64392269d0db019a034c2698c6d003e435a269c0db21b6134c87490db2176134e86d80cd09a644641868471084a39342cd911ba236447600f90f0a2372eac00d8c9ca233035c06690db1906007c87944d3a1b6134c06691179942007c6c2511584fa09ec02b50dba1b60084888c0cd01a6424286dc021219a00840669111061a109488a84711c9a166c00c90daa22b035c06690ca91db23b48454e4d87223932889c5b72035323606680d719194446269910f80424436066910b803a332a884c41b0e8d441e1b18904a20b148c66851038a463552880c10b013d43fe2da8fd8a1fb3eec31850fb8a4e147c69e50f9864e41ba399c733080d43de28f8d7aa1eb008400d8bd6a1e7149c69a50f1a1ba2f4a877c5231b15436600d90d8a1db033466650eb81a63422874c5271b0d439e2938ca2a1cb034c0668c7897f7148c5fd50e38a4638223bdc3870ef5438628f8e06991f033464750df81a6435e2938d0289a7149c86b80cd09a6437600c80171939134e066852721ae134c5e990db803a2ec286bc0cd21ad436600f8baaa1af006c86b4ba981a62ea286bc527003e134c0108baa98f7034c63d50d58a3e3292869cbd1003635ca5ddcbbb0036005c6684bbb97f6007c5dd50d1a1a2006c00b8cd4a1a32ffc00f8bbca19f149c2918bdc991f035c64750cd81b6361c066908ca19734d400e8c889d4b093418940b1800e3a941b0409b813602c40b9821b010d43261c3868ca18f0084862c01f1931430e0698d1ca183149c06d80cd217f42fc01090bb803e13e2269c527019a036c26990bb217f42346c350bb8a4e033406d84d3004222f2793c39704963c9a85bc1911a11419e24c8360a0c3143c30685fa917b007c65144d3a0c2134c18685270a3e148c06680d30b3622f483390bb003a340c6c48d8d216e35ca85ec24b072e22e285dccbb199e334c63990b78b6e092c1cb8425117122f6293830d0b36033429190610b92134c45e90679b16007466848bd81ae034c06688bd216e419c00e8d031ae606444ef825d070e358c8458245049942e611089faa0cf007469a48bd9976327466a8c730442277c12e8387195e422c45e89faa0c317242698511000e149c8339061216d419e2e484d3019a)))) (q (q (ReplayFast.packedGroup 6 0x8449981f30432002c0e68c951c4e1c1c38686c50e2a39dc76c83651926321c4ee80ef1bda15747ca416183e615a400f90d1040e322c01089330432002c0e686831bda325411a80ef21f21c1c38686c51cee05844ee8c8682c3007c8688207191607cc2b483470042080c06b816109e908d60668e90842715a4833420783e6086410985690036008400f8207084a08d43c88307061241bc7249044846b1da40668bb2840f005400f8021003607cc109855d0ac615a42b5851521a2086411a912919b608e47ca8e550e261c6c71486cb040e100c31980cd16c9100e8a68be4840f091c712820703a508e60668cd6846b434400f8cbc842708d40a48213060e0c2483787070e2a41140b0c30720de1c0c74b87430612008400d840303e6086400581cd0d0605843b48b671772239c0668bb5047e338a0b0c00b043207cc341830720de1c1c36287031d2e1d0c18480210036146c20183fd047215f40b0829d0d8e17c42f24161819a002c10c81cd0042006c6478bab02c236847ca457d819a2e9c39442398042086411c857d1f9e18f47ca41618b6e05842a04c978322093c7524bb9819a3382109c219001637b41094729819a3292109c235084a1e44010872904251e4623883f10e4a1c9c7198715062a0c14822472980160864341801f0036109400380cd0f222e9c19390f90e061c2437d872906160fc41b1846b06be2ece8a68bb4974f45345dc4791819a002c10c81f30d06073400f801b084a001c3b48c97194a323c5d58da1064e43e41238f950e0616dc37d88b91e8a0c2a109c219001607cc0e6801f0036008411a84250292001c27a847122a623b41c883f116ba323c5d3872704261c5472a44f5801608640f98683003e006c2128007019a08e43c8832721f21c0c38486fb0e520c2c1f8836308d60d7c27a8f1917691e460038bb3197d08e6066800b04321a0c0e6801f0036001c3b48791194a323c5d58239084e421c7ca824318123f0c1cb8f2a997f03346614bb3994a3c645dc44f5803e32fa11ac219001637b411a90d1019a007c658423583e6434410c800b0036008400f9129046a32f40e68cdb048e13d48a68bb299b7033466d4235a252001c0668217046a2eca6d0c3790c7a161c13b858e99cf091c0e7853f0b3d331e1238e448dcf1b9c6be856d1b411b9e2b0855f1aed04360d481ad021919c630585de83fb3d3480141f38dce172406690d522a210940fe801f064e331c83787070d8a008400a867116da3f5436381f303c60a8c3798cb883fb1724066801f19e2008400a867103fa2db2501c5650ced1b9e2e48a030b92033410c800b21aa1b9c8a8801f0d1233dc8a98ce70d9a453c29c8cf119720c9c83787030e8638c485481e31faa19c28a9c471071e23b2373c5c9019a0864010801f0dce19c28a8c5c9019a434400f8cdca1ab007c86a46e78dce33d20fec1fd1fa9453e29586cc9c3b11cc70e4bbb8c7a161a109c6e7019a084c5dd4c9381ae03343738c92a28b15848a250d18a6e453c10c800b0a36157406685c90042007c868823f0ce1453e04d8f95819a0864010801f17763e548a6c29d229708ec0e351498be617927aac47106a108fe11f8f5481e3400c1bc823f01e23ab28a3c3e5068931f606980cd18f93b6e0f18eda847308e439d900306f218842c7514584720de42c551438b6a167a8a0c63d0bcd3d1e0c88f469f4306440a946e78ac21b9a7cec5371f411b9e00382371f3915d600586e682c305842ba5135848e426a7c7c4eb0ca93dd600584fc98f7033463d4f4381a603346384cbf819a32fa609c0cd18253a4606b8c908137008404d476b863e1dac0404ce59f1e17ea662c60b19673ffc13d8558813714dc04d4c97819a3262642c0d3019a31ba5b3c0cd19c92d760668cc48eef034c0668c7e81df033406b8c848137007c3bb809b01de08647484777803e03bc04d877716ba086400585c90a3615a40668cb896bb086400586330a3615a400f85c9019a00545b64a03803e325a04dc0ef0eee026c10c801f16ce280c31980cd01ae32cc00a8b5c94070d9410c80cd01ae280c6424cb386ca08645014b67803e08646598633019a00545b34cb3819a32ca473c5b71e851e460668c9a8137026c00f8eb28a8717246a1409b8a86007c3bb80ef0ed21e440668c090136326a3c8c0cd1eea32622a1c01f01de150c2b586718b92239a0ccceb9033219c43c850d58b92034c86a4c0d981a032461150d5819a32025d3cf19174d325606680d71929408e30585e48ed70eac8118fae89eb0a843b584f4a0ab03346635043803e23927aac29d038d280e2388e550e221c5c37d8e970e52280c1fe857c9407000c5014ef181a6033463b4c97819a035c64b4c87819a035c64347779de21dda2bec29d1f9e15f40e3476b838a086c0f1876a9de3086477849dd848e08244ee81ce9de33f5414e8ed584e6071a75ec235038d1dde10c80ef003e1ddc748c00b0b9203347fb8caa8eef1ddc00f80ef0432323c00585c90a36158c4734c8f819a32a23bbc01f1d66007c3bb8933819a3d523bbc01f0ed2007c0778219001617243bb8baf11cf0334655477781de39543898e290036040c00f8003019a326c7548bab224a091c04d81cf1812078c05d814300a51da60668ca08e6317246dc43198b923692077c537003e036c18c821901a6) (q (ReplayFast.packedGroup 6 0x242225cc5130a2e09b42ab4249835612e41248638896f113c181844a844f089c5e28d33044634fa05bc093016d12b625684b712ee12a44bd44b7895612bc4c444ad896612dc2568b0a933711a40a24115822a3d8a179c2f31f95265626183dd0a1922be457899511c2042c46a4995820a041c4fc48af933622bc08489948cc30f4c05b42bd81ce0f4415e8660a2df06cc6dfc8b7191b1b4c1164c4f989e32346df4ee98b7a3ba28b6c38f048e39ea8b5c01500362d3a2a7c4650a9d10fe21f8080a2d3066c09245e787e6179a8b3c1e917160c9c5c650a583d22d825b6cb7f214a2df25b4cb690b922db28b2c2db05c60b7c51d5163836614828b0ca21095e284a1d0c3a10a19352e241835e979b1b245e3c69d02a11cd65e9836517ad0b360c082cd0446087c6db42278e6a089c10f8d4a8e6b2f341108bc68e6713441f484470e661cd2348c49702b6048c3ba46138a761a447f28612824f00ac0cd8126a2bf3b6c21e90dd02ca19728aec4d30a35456e0e98e89022545662b585670ca9455e167828ca2ab032409c8126a0bf0fdc82f83faa2a30c044ce514f866a00a402b5143819a0a32898c2451e4944a62b481f2a24b39d40e750fd87ae0f8c7ec47f58fea146a877c8b50906143273cc3271cf140b6287808109c63f941fb904b20594376159828ca01301a480446638cae0bb433150d58a6e12ec20c84391fca184c040422f84ea08ba868c0d305663ee284ec8ad12d10156000805491630e3c458506f8872055a835c51d0abe0bfc34150678836197282dc413053e179a824c29f03153d9675982b11ec907d629181f49f5b01a47d6470585fa159c3824f0d8a3a3c32821c0e1124540ce2b58c8b85fa322a814c5371e094086168828ca007104c80f4ff78cae1bda0aac15503a53fbe1ca8f549fdb14a427e49c58126025c4e24fd585460b147234fc39f863a027e8c1e3064a1bca7e6c3630ec927ee4fd8fc39c562a8a787c2431e1d06ee17e81ba9def3bdc1044f9580922082776c2ff00463b920e2c1c50a1e077c00182889d230c942ac41db8a72076a711c5390df30ac477042938df20a4a70fc29d0b0938761cb85a083ef07dc12d8eec9abf3eac7ca864288bb117423183f681ef118c07b4d5d88b2388a62acc4d18aa0e3c6254d5b9d22068c0d2802b02552cee01281248db31b646ad8e1d1c351b6636c8e1f08ea357236cc47108de357a191c2ff0645094e12986d90f1a3ae2591c26d00a52c7e58f8b3b043e2c8a58fc22104462c7a7d4c52721dd08be1378214838708bc0fd81c282d7018c1ab412384fe036c32e900101f205ac0b7806502453e5620783f89ec704640064f57848e073a10bc21704d6109a74cce9904113d3628f84132045062e07d80ff098e062a08ec067023a00327a5c4bb09ca1432063c0c703fe0cdc02d40f781ee050a7a0cf411e8b3d1423884731c093d1670684751bf93d066ac8d5108de353a368c6d11a8634ec2378d388da31b4423a84731b393c6621a83fa997f40dc65f4f1780de15b410a4edb81b63b6a77cc4410a6e0acc3014edb9eae10f415990191f723fbc0944ce399c6128a759c2b10a72180a375c0d3114d101620286ea9d23035c06981a299c7127c25e838283e307c46714e8b814a42740544e4585ae391272dc4cd0315338e1178ce30a22070a722c2bb0ddd36860c88cfe831303cc0c442e180d60b82671c22f04aa3ea2670c29d0ae1331628a8cc39e960d7a65fc4571ed132f62b19048937f26fc2f24c9587c6161a649c18502d1323e6f2824f1b753236122824b1bb1322e29688d0990f018c0368bc498fb028c0b84c6b80da01bc6994bb980ce421a39fc4d90e7d0e9e02f83a6847f147c11f44b5896612d20bec65702f92ed617f8ff6976715a47b142e78cb20b9a11cc06704712ea628f8fd08ce3147c3384ba786022eba5b2c02f2261277629b91248a6b14d483549338036437210bc56b042d241e0308fcc91cf008c7a0421380da084a45ac56520651e4629690288ed714dc78b47698176008c02b4485a1fa05c21d3c485091e0e9a394c46720411bfe0c28166890b0e9c242905a8d030bfc34046fd85fa396a276c0290176017448383b7014f13b405346c780c61842314c009175d13d631e8628847314e411c41578752055a201c56911a10c260308f18860f0bf477c4261828a141c0c5423f8a560cd466242399fda09847bd4207802a2e220f9c069075600bc3b540ef83e603bc8214161a28605820fac63d1d1507ce00f81f30612158c1038307047208fc077821900063bc43bb83651caa0e3c389871b1c521b2c363857b13ba0c9c64281f518f50c2600f8307047208fc07781f30432002c77883651caa073434187130e221ddc63d87451d2e1b1c19388e6840f007c0778f43040e100a11cc01f03e615a411f80ef21a208640058007047207346f686830eee321463d832700360c241038f43048e13d42be838706ba0d8c37e830b07d60c5438187431d2e239a37ec6fd0dfe38a436289dc8afb1e0445a8312840f03bc10c81f3000e081c363423f803e15f4077821918fa006c11f830881e3001c07846c7803e13d22bec01f01de13d60108eb28807006c184c0cd17510c1e86880ef003e08e60698c6a840f15ac78c41619c6638a41898edb039d03be00f820702c232348688c8b084a) (ReplayFast.packedGroup 6 0x1f450b418185720bb4155417f93aa28844fb8a2511be281442489ef021206b415c845305ba19ac331414b8a6218f42e34105820a3e544474105808e010c491407b913a20f4410888105de04140cc403d807a173431e81cd0b8d00f62e885cd0b9e09ec28d827704e209f42bf85810382171c3d28fab0b26168c3448a030b4a023c1028657007a01ec5188a3d1296274453482ef03560b7c15d81b880f7195c256818109aa01ec16a814901ae0a242f9814b12b225dc417897512f20bbc0d7817e829706ac1718253029621145088079050d094e32b8a8b15a62b444398acf05de05fe22383c9030d052e17181ab0cae0aec0d982950dbe1a6435488b702fe0bbc0748aa880f701ec0a54181895a25ec56a8a151616255444a407b80f606020a5cabd13fa2be44b68955110d01ee32b82e90c32193c3c489991d6a1ba40a5893f00f625820c0ca0f12ea2b3c57b82bb05d20b6a01ec08f095a07040c0803d04a60bcc1a4829311122afc57d896f05ea27fa149c34909aa195c17486191d721e244cc8eb50dd2052c149807b12c5052e16c814b05990bce179807f00fa20b441588270c3206cc6d24253878a094c17482ef1531094e32b864f0f12094c75a897115822bf444580e903050f1644d898115ba287458782f580fa2282129c78d0b2a26641e282f500f6250c426825313c90bd61e2896510f22a3c129c07f012e02d203dc1b31c8a2c7c597403d8cae00f44a98a5d148a276453c81ab05d213747798e44807b135401e85f304a60bd403d425390aa295c52489cd145a025c17681cb04a501ee26a82e90c323ae43c4878b0e7a1b8c23d8349147e274c5198a4f0576072c154403d89aa195c01e82e90c320bd475c87890e7a11ec23c834914ee0fa453a403d94b6215451d894914b2111c1e6916500f603a401e42f589aa18640a58947127620a40d7864c8303023c25681c105aa052406b9001051217cc17a84d10b7613540c0894f12a225341f483491801060632b81ab030228ac51f8a4314820bbc1e28447030d060616f8181050e1a8451a899905de3ae22ddc95314fe291416f828689a316ec42f834909a116ee4a6807b10b5134600c86151b490bd617a807f00fa20cc41a88371056209c41883e903660d246ce42f58cae0bcc14b82f509a225945708ae510f206ac171844709b216ea268c65709aa0d244b18adb15b221d40d582e3088e16ea17ac2dd03660a4c1438a230692286214bcbe10b922f62149c94306922502143c0e903021a843528999180e0a5c17a82bb1d72193c26c8a1a840b023c25682870be60fd426882930409134650b897d112e2b5a102c693040a1ccc5234205840a0bcc4c28349131e2c644508a2885e70bcc5f6420595862ba45488adf040a469a149c4ad05aa05241498a4715ae2ba45718ae710f6259c56f844707d213440d782e306922d2c2dd4293811e12b41498a1712fa225e44b8a73161a255615d81b301d2148603c852085271a4c5f787330526279c15d895e8e6721844aa8a87150a2a0453d81af079a03a41f4834916961cca149c29305e60d244c2c9851622287c450c0e90576458a179cc0304422f5a149c2dd1626263c58c8a2911420f1407482bb0366025c179829297df2fc42e48bee850f0a1c82082d4a34f0d245f6495f946e257c55881b301d21482326c65705d2193472251a5a34a12ac2578a22a34b28542548a108b0313242c08642a34718847d54f639ec607328a0c5232281468629b9128a33f0c047eb45ff9c8e18042ff8531202932ce30585110a2a32ca27ac55d09e9462601991889dd314a47744f8f8c023e3c2fe40fb830a03ea8cec0691765179e31085e6a3370ac40ad413788a204da21fc537087d0d0e341851b0a6e0d0a8ccc50f0c021754144519788ba409259dc1391675465622c901e8767134c00643a187660e828c9c4c30a19464614f9018a31f0a7c144518d853e462e1458289058a0a8c7e151898882055a8c3d187053e3bd28c3c58d1de9128627084a08afb0e5c2be4e6b80ba39aa77acce11de9461602f8170a307460c00f801b002a2d328c1d18316c6003c5d85183802e00445a95181802233328bfc18f083604ba7f2c0271c45396e29b843907f60fdc31bc0811fca138c25d8fb30a1902b629b80810c0613bc2d480ac880f0b7417d415f82be396a0eac63703aa101a119c56104651d5e03187568b770f342dd517d89c60f54286514584da15ac7bd503180c62eca297c52b0a5d076612d81d894e314c4538416b85fe05aa781cf0304e245127edc3f907ee11f4215850c9e6710348184f1f9fb63c7a29dc53b1e6545ee32891798ac63e92505c02514150f96012813907c945de0378bb287cb016402983e5067545d60d381689e3b0d9478e5173831e05a28b8c49522e20fea816d02d07f545c6288849500da32fc1fc4c05980a317275fc51104fe3afa7b1cf6305113f2e15990191ec717548234edb8cba32fc8004e4181a6457c7db8eda9a9701ac10b431b822e069a16dc4d50cae06ac16d831a8d4f060c03c86a694e319442b185ae93f315a46a54989823e069a484c159033d0ab615b81cb05591b861e880b6879f0f441e7885904fa29c218dc6190635066626f80990b320662330c0c91c81114e02282b908a604d2070c07b01c22d322d3c5a70dc219822abc0050012))) (q (q (ReplayFast.packedGroup 6 0x17440cb41ef85fa1f740d487d081c3001402c87b90fee1eb43ff87ef0fa21e7402480e083830eb47d241b98b060df20d4c1b3031902d6306850c807b02d401e418d830e2db419683291b29061e5be8d8903d6358a073c2bb01ce23c440d88ab036603a4259852081cf0aec02180e71126219c42b865705de0b740d98298830306cc5af818112e6039c455418181d2410a0bccb6b214a2d7a0a5c1af035a205c409881b03662ce458d832b03d62cd478d8b2a80fb01f425783cb057a0dbc475871d0cae136437a410593ae23844f88205109503ae0d688dd11be236c4708303061e2d0205bc65705de136437b40b58a1e18142da85e90bde14c429c85370be2171c13b827104fa09ec2b78583029617440e0860d0b9e190419d850d099e041405a80b7030203ac4e789eb140a28344f98a0710860ad416e84af0cae111c0d781b881d7060405b84cf079603ac4ea8a2113ee28944f1884913de112432b81af056a0b7437b873f234a16642718a1881d70c0c0bc818701d506060c086dc830f195c59f8b43168a2d244ed89e7109e093c195807d164a2c744828b2083030bb417589e682f306a40d78b47107620fc427859909e2211a075c4af0796133c25b80dd05e2051c0128056816f133c5008a11108a27b44f08a1713ea284c4e8844f035e0f4415a82dd05d6195c37b873f234a16642718a0e816b133c28781c1016e03ac15b80b50302195c176817914be216453683cf1462113c0d781cb030e12a453784e709c602ac4e28a69061e312a0c3c2290dca0aa20bcc2ed0cae133c257817910ae299451781af079a111c0c382290b321b9453082ad09e2042c4d04179895e0adc22783cb060607bc25b822902fe1bdc06e81790dca01cc178818d02060ab44a241ef835e2cf40e5885083030adc5428a3714ce29cc4308a47088e0bac0e583cb060612bc0d78287167e112c14886f6816b133c0c080b516022aac0f78ad6816b0adc1128303045606cc548887b05d6072c59f80b484570c0c1e5828716662cc40e5817f00fa21b2112c4af056e224c5668b09154e06bc1e682dd0366111c17581cb165a1bda0c0c2b7099e195c1768181045612bc112886710e222440e582dd0366111c6b18b2b0dee22dc1b48c8c844b12bc15b844f07960c0c116886303960a1c59e817f044a1bda116c2dd036624f2115c88d10e621a40f7c1b303960a1a0c0c2ed0cae0adc26781af016a06041e8804703de2a2c0e5828704560b8c11282d9043a258405c8abd0cfa1b5c3038251055a02440498103121226c2115c3d1089e06bc26782fb0dee1a1425486e115aa139c4d841ef835e0adc16e81b30cc6301c14a4181856e2b1454d82dd0366072c3318d630d7e00540f740b5835e12bc1e6807d02fe02d42238acb05ba45ba05ac07d079a06bc27f82290b2a1c7c20380b506da2a240488097068e0ef4563417f895e113c0bf40eb81d621bc55d8a39156a2ae455981af0cae12bc1e5807d088e05fe27f871f06dd03ae0bf8a4d1496295442984af0796195c0d780eb096d05fe15d82dd0366060432b817f152a2a4c43284af07960c0c22781af0dee36343238d8e830322145778af307a2011c03e836f0cfe02e20bfc65705de05fc43e887f089e12bc1e58303127905fe1778657035e1bbc45b89990da63ae4115822d048e01f41438aea816f02dc57a8a5115e22a5c4408ab70cae0b740d9807d05de06bc15d8dbe816f143c0e082b702fe02dc5208ad115c62a3443b83cb00fa0bb40e58047017219f430382a8816f05fc15b84cf030229f45408a6b146a2174224865705da0f2c0e581af008e094c14982d70552296437286850452015c05b84ab004a268c7af8a7e85270bb432b84cf0dee1cfc255859914fe138c53a418185ba06cc14381cb1562060443542879ac635ac1938d6483030bb432b82b7035e011c33188b70d7e1b4c0f7822d039601f4554417f856e298c5828aff111e2b2416e865705da01f40d7916e820b016c0bf8181020a0a4c129828712450a4e5288aed156e06cc5b6428784a62c14581844d153d094e5b69167171e072c51a81b3151906060c08253050e010c1498b6d22ce2e3c5cc81cb060628c40d98a8a8527010c2288293151228bc55380e705ba195c1768f9885270b0417581cb202e2e2c5c78b8d021215043a99034850f0b040d6828710ae219c438889311220b7417581090cc61b8c156428780922db48b38b8f1732072c181886884a7094c429886f10fa06cc0248b6c84a7114402182531566292c5498aef01ce0b7417786571f31094e5b6916717320c0c55a81b3149906060c088f7121a244c40c88ef1232244448e82ef057612bc1e581af05ba111c7fb41818302204c40b8815103620740d981cb0606358a0c0c2b7035e060448788f9124a249c478891f05d6111c32b82dd095e06e61e686f68303011c5b69167171e2e640e5830311f505fe0bf8181119e23ac46a88d311c2236c46c881105ba195c17682b5088e12bc1e581af0ded060622881b90302272c4fa89e913e6081603e82bc837311440d68841108a213c42180e7095e0f2c18186570895060615c8451035a06e41e881810212289c4eb916113e2195c17682dd0ded06e615c8451035a273c4f58a01141a0b7425783cd0cae3e4a0c0c3d1008a114c34786950c0e165405c818113b6) (ReplayFast.packedGroup 6 0x1ec0d683ff0802038c0cc86590c6a1de43bf8783133219ac114807d104a192c41c407d81660f2409a82c1128101ee03d807d138e024c556407d812a025c4d5407b913201ec43540798aa2207c4078099102901266148c2d1842309c8b68c228087010c1ff840100f2038c024892f125a24a4411865700f901260248657020e042c0be881907922452083c80f119622fc03ec3c9049101e684e88a902160424452404f81560f7c28684cf0c1e072c021804f213a109420f8c9f0042060a027c3df0c1e12cc03e84fb088e113c228804f11e6208c022c07905cd010e02180451182042c48b407d915e0cec1bf805b020e01cc0bc82e700fa3fc44e441cb98fe31c46378c7522da31da0ccc983132224e44ae896b05da06620c1c183055212cc2588939021625aa0c1c4090e5e1cdc30489990d561e0c31a81cb040a0aac0c189911e2a25aa155c8a31e2a220a102ca53021626920e5ca83113e060c4c541898a4618f42ef855d0a46404a094c55d0a46146c2ae85230c7a177c09485e90c5504a68a0829f025105de2f484f48253450416285230c7a177c2ae85890a8e0aac20d81f507be16d4302860f031211ac25e8627209a407c13f828305a60b442df827b04e209f415c820502520aec05582b5039631e46978d2d1a2e33f4615912304961b0c36487450eb61a742a08feb0b3a054c0a88449078e05dc0be41cb883622bc0858109116637b40e542b58836081480f846b0a4618f42ef855d0ade183c15b88a9057a1434267848d1bda14dc15a82cd0092245c40c89151236195c1e4844704910b360718044857b11142328106857712f4271892085733d4c23482f11f72139c28642b7a03e08140558129185631e46978d17049623dc54b80e312ad041e083810b021222fc45d88a5056e232a083c8a90572136c08380491222245448d8657078e092215cc9b5136626e415bc4d7078e196412442ab83ea1574291863d0b120f7c2ef91410ade0aac0c4846b097a0ab48be8e950a1a139427384e1091a18ac8268f011bda073413d85370be209c413e80ab058a183c14182d10e82050c02182b5056e038c4c6895b12fe25a449b82ef115a066215bc901123223840e5c1cb189d0ad665a8cc119da33648b68cde855b148c31e860d0bbd010e58a8043162e29f45108aaf1256261c32c82e505820bbc769863883131574291901309e9013e5838a83125a0d0c0c4804f0072262c353889e85570a7c8a042a9896612c44c542998ca613d214ac187173207a45c5429389c6120c1cd850c852314dc7e94253856610f411dd03d0cba407c2eb85fe8457194416a40ad80d60b3c83888fc806700cc17e82b321ba14dc056851a83b30abc01880650336076412d82790149089624b8edd0eea0b4c2ed8ff50c5908162738d5a83f70a7c20980fe83df15a4249835883bf01a4017861083bb1a8c1638bcc837f08ec0fd81be8383344c670802119fd06e68638e8d1ac506ce1678f1e835f0994033821504ea02a20d5c565038106a6011805d01763a2a0cbc3271c61063613b855483030614211414b9e0e38ac59b41059eae03ae7158e6681d30e5c783824f0d6e1d742cf40e78c7a165a070c6c30eb602de30a85a080ab04e402a408d8602401a03fc24b166e3adc3c0407d83ce07b465b4049923a042c4664045820e04244db4043835e06ac419403d8c1a00f417f81b90a26174413b81c7000a002c17e8009067609ec2e7827d00ae022c05b80e701fe26f4070804300fa001428b81df00921f243cb87cb0f4e1ec415a8045096901f603f8501011a00f42e885cf04fa0bf419d800b0012001413b864304f6015c07380ff05fe06e404589bd01c2010c22780b70ade144c0e385170bda17cc13881dd0b7e3dcc02487c90f9e1f1c075879700fa0412024c2fd031a01248b38b988093011c0248792816f001402b85cf016e039e80c899a816f0024045800500ae144c0e3800b05fa03fc4de80e100860814115830316da011c3cd4043801603fc00280570a26071c3f587d90f9a1e640c080430f55023603f84cf007a173c13d82fd0676065c17f81b90a26174413b81c7000a146428b860f0ca6188431e82710b8e3e940ee8f7704fa164c2748057011a02dc0f787f6816f001402b851703ba144c28c814b01ce1f643fa87cd0fce1e643fe87f905ba0aec0d783cd088e02da073c44f01d2039c1e583d10f35052e25784a9100103a617e87d503521f92073c6570c9205f43c78795035e08a2046c7eb0fde1fb43f987c3089e0f2c257817c80ff143431f803d001209dc17f81b90a1a133404685cf0016174408084bf04f60bf419d814b01ce1f343e887cf0f8e08143d880e900fe2ec20a5c009011a0c0417f87eb0fde1fb43eb87b50fe2113c1e5830300fe3d14590866717ee11b478940e7807a0c042e7800b0ba214342668101097e0bf419d82ff037209dc07387dd0fb208943f087b301d2332c666846f19a9039e01e800904ee0bfc0dc850d099a023418085cf0ba2144c0e381b301ce1ffc3dc807f052d039e28684cd007a002c18085130ba209dc0e381b305fa0cec2e7810104f6001428b827103ba09f402b90190512051c0c684430bda052c073818084a3361c116c5c91b1d06e626481b88457081411281b30fde0c0c3f642258fba0c0c3ed42058fa20c0c3e74197807a)) (q (ReplayFast.packedGroup 6 0x2442cd809486df0864293836918710c3e00c8ba48607086418742ef819a014410c8191003a0dbc1a382eb070e149c177809506060b1439d82f11e56362a1b7c527019a014400e8191043236142388f7906dd0dfe10c84d306d20dd62938d8286df0dbc1b8c2190a4e0c0e001800706050dbe06d80d70432000c1a385c90a4e36346c782d105f50db606d821921d10da6066801d00a10d262938d8480ff088403f4343876e277a137c21909a609ba196c0d31a310b360698d1484df036c6f940518432134c00180071992447c06b8c8900a2332c175861111ea0e1c6698c0f032209bc65782b11dc6090c04f86790ec242cc771824319a61e04882426f849e027c16486790d6e1d8485987811e2233442928c9c80a3086487681290432001c02882171975014610c80d7068e036c2698cc900060144657826f19a60bec162821901ae3224876847101a6001c85985230a4e334464e877103d208840098bb11d1e2d8c16b81a9181d09be85985230a4e334464e825ba07e38ac89a405180a20a8c10c80d7191243b4238911f09a6332412e8ee319a6090c12d8c0f03223de2028c21901ae034c2698cc90a1e000c0038343070e0c7c040843f085e09bc12e82b10a76334c2a58395181e41f4028914684df000c10c84d31992143c1a183870102106c10180d7191243b4238834701b6447c5938b29195e09bc17d8cd3065a013c1c9838b0d760b3438c872b208a0fc42578451089509be001821909a633242878081083610fc06b8c8901a6447c00382c503461dbc60780af04de41f21a1c2030432035c64490ed08e20d1c06d911f09a63324288850f00063d5438987171c521a6c1a18349195e0cb432882fb058a39ec7d082431216303a1a4c21901ae322488f84d31992143c0018ee304863d1c12d8c0e8687086406d80d709a6332400182b1050a32bc17d832d809e074a17dc51105f50c3e61c88f51b090bc628f82f0860736343088d8485e308640668ccf003a0bc217dcf9d0ca244b47fc42f5819a333a178c5271b110a4e293829285db31743ac8e088527086469a8d7305e20bcc00380030432134c6c1861111ea0bac1c38d8d1872092c17682c71b1e033414981771d510bc610c80070006134c6c186111b1a23d461c824b05d60e1c1788d8f058e0bb417942f1800e086400184d31b06184447a82eb070e08646c68c390496144417a82ed05e20b147c642f584320bce0698d0285e308646c68c390496064404f86790ec21682177c21911ea0bac1c382ed1ae630e486680d71a6a39c42398fdd1b1d0bb610c8c391e4a064406b8d3485d7143c001831f0a22143c001800701020d847c2835c85cf3714172c5c91b99029e0018007014e0202022c2e5008a3122172cc8f048a092c6e542e388fa143216fcf910a5d0b7629982fd20210b6e127912a85b300d437c42d784d609bc83242cd82223a240e942b589763ecc15a42c18c16147c29585550ab20f8c19e42bd864e238c7688314857710544df41af8ace06ba15cc53122f50476017811c856f149c8a6403381a600ca15ac0350c250ab624690ee812b037404a40fb819603ea155c513076507ee06781fa8553137c32542a1819e3cca14cc0d322bd0a0e010916a8493035c8ab412781a2049a114c00b22b90816012915483ab0a842b841cb85fe280a0d6c3d71ab9066628f9022831303648b8418388be26520bec0d321b905e629b8b6482ef00a44ee41358ace241a094c5c919a9042e2e48c648213172460e41078b9235c2071c5c919e102d62e48caa81670334669409989d213ac2d940978b6a3ffa04ac01d2239024e27484eb0b5901f61ec85b280f713a4286842f077101160228c62809f334c1238cba808b091c62b4043808609dc02240498c5e139431540458c7a157429185870bbe1834022837106ea14342468298808b148c31e85df0aba012402290130c550116291855d0092146c291863d0bbe15742c385ef05a6010c11e80490a4618f42ef855d203e146c02281768093450402185230c7a177c2ae82fd000a0124027823d04e609d402b829f230501e6283850b06fd013e03c83dd1929011e13b8586808b12f424e850506fd010e291863d0bbe15740fa858907be010c17f8301009e024c279804511ae02d2022c04f03ea010c17f8301012613cc2ae85230c7a162422a807d0bbe0f7c17e807b000a002c004856f0c1e189c2e2827b04e209f403c80a900ae18342f681a50a1a04ac0a48159094e3d4c06e8045008e1ef43dc87b30f7e1edc1f4844f05ca0752023c6d50ff620143f187d30f460f2402386a6808b1f7c404879f008a1eea049c55d0c7a18ac27a84bd09ce059424e407d809e157431e807d0c563d7c27a407d809e010c00280090aba148c31e858908aa3eec1388ec0809f148c31e85df03ea15742c483df008601ec002800b2282024c03e804e8127157431e812f00fb17b413f862a80f7116c03d84bd09c2143203dc5eb09e901e6232833a809f010c00280090aba148c31e85892282177c14f815b05e209ec13e906500a6460a024c63d0ce1010e31e867103ea062427a84bd08d6450431e855d0c560b1409485230b120f7c2ef856f0c1e3c04156917d0a1a37b40e6827b0a6e17c42f784cf0922139c246827104fa02ac14f8fcf05060b4482682b90e82013c021804900f2) (ReplayFast.packedGroup 6 0x112e205839e88930cac7369118888f330400e8d78888b0ac48cd803104ba2dd45b88b9d1c46000c01a802d051a2e4c5ad82c505a23c9c5c84031856214e40188ee08887167c1a08f54886f17245cf442fa31e326a0a0c45d02810e7e7ed848707f107de1cf81f686bf117c8ca41a38aca0d741af839d029902ae0158f38815302a4055802b034510261ee833a852b036414a44078a1a40dc7ed43a980a2146a1d3c2730b550e161108e8e84b309642e185b086df0b1c79f85cb1f410d662868e95086e0fea1a9ced91c92389a15ac539201610e415a83f6863b109472642e39cee1b2c153429580da125466241ed8aca18ea0c3c5c91bcd055e0c3829481fb110c1d485330aca0bfc0ab86c7005203f41d38edf0e524174171831c830f061c21781ed1b8d0c768478e9d1d510b8e2218533075215941d38edf0e52417436380291de903f61d4815700c63f7c7a480fd07ce111a0abc0fd0a6611140ab856505fe3a742e48bff0032363a152c5c91ab1088e00b8019001e2d7a0abc44501fa172400d802119c22f8207ec0fd00da00040ab806f08860ea429985651f4a17dc115828c83bf008489c410f8aca23fa07ec5650a6603f4087861100520bfc74e843c82eb140c2708345063903f608780fc829b121c17140fd81fa462468e40fd81fa0bfc7eb40fd81fa043e1d48565021e0d74000906e821f110c1d485330872055c18e800107ba3f7c24381831fb503f62228443075214cc0ef8e0906b20d4c1528fdf0002018c036831f02ae0f7420d8d5118ba38346ef838517ee064416384cb0986088c10586c30d921d5434e810f029a04c40ba80fd19990d4e1d483591fce00a41a984430aca077c17f8c5d1b8a2e5c1b78ddf080e0b146ef8e73172e0a2c147840905364602203ce810d8638a4203863b1c0d0dbe1ac8449091e12f417f836f0d1111261ac84bd088f1114299849f035713940d543599c1211141d4856503be0e0c1ae835900c601b42358d5118ba38346ef8bf703220b1c1118664888b0ea4299856505fe277c28d4443800e000c308443f887e00640078b7c887f2f4c0098b52887b008400a8b82885f079c0c344099b8a377c5cb8d871c12079c204441f844608845e9440984422a741f14407848a4462200c191048a456a1ffc5c917fd0fd606d919c86df0dbc7ee849e87cb095c1f243e9822e02921f2c02300ce02fc74543e3844206da15ac0350569098e1f98eb31eca0b541319014879f03e47cb43cd80a23bb2119c06704650f2e0378eda84f304e4012805504f201621e4c3c917f50dfe014805106fd0f2601090ce878f0fdc1fd852b0602147c31d852f05be182c20585a31e960cdc2a943c589ca14ba1dbc2211e1238ac10542a79d020a9c55142638562098c34480050a69098e13185110562076c29a80011ef50ece1cb88c322450e6e20d846b1c990d561aa8f0a87270644212811287170a841f2437186e206da1bfc43920590dd60c78b3a86e31d3c105436f8a2202b210fc21f04150db600f8021194d0da6291834981b60a7c23b9003082640f414591a30be6178a057c02b015d065617e81948097012c0a2430388b2110a178c06f20120ec47f482651ebe3e6c13a80aa85df017c37f42ed85fe3c82175c0870112086c7e642d9872a092c73d42939cbe02ac01581a302b20222142c50f05b1086632881cd0baa17f20dec1bd0a5636220fbc3af0a1906f629581bc83c304c447341bd81de036c6d3414f881610ac1fa40e58b9236ca06fc2791d15029e84d8de91e15014606d80a706fe0334028801d03c20dc2053c0cd00a20864269801d06ea0334028801d01ae086487980cd00a200741a380a706de035c86081e10432143c0018471060617240c881f701be053c17d8651058a0a143018fa108361a5c1f8875501ca043a0a7c5271b1d037e23880030e4a1c9c3aa81bd0e2a037c4988f5481bf064408780df029d09be2e48d2483c3029c1b782190a22001c0f0826f2186035c06d90e121c635440c882eb05260bba175c0a706de035c0f0821901b635448708523218609bc1758dc5049e0bb2177c2ef1e5509be0f0826e85d70784053836f0432143c0018387072a020417584391bf90bbe1c3839505d637f2149c24304963dfc6ef41e185de0784178837f014e0dbc10c8511000e035c14990f3220601fc6a382551efd0a4e0f0837f014e0dbc10c8387072a0bac6a741e185e2029c1b7814905de0dfc10c8511000e0da406981e105d60e1c7d490d703223cac121829283c30da417780a706de086428780031f520d240f0836c85273dfc149436d872a3fbc1a0878085df0334177852703710bbe17880a706de0db412780cd00a2035c069837f0b26086428780030a7a00747d490d70ade16dc177819104d23cac1c3831f01023db40d089ac86db033402880d70432007487940a78a4e029c1b4907883ef149c6c640a7814e143c0fb40a786d2029c10c85271ac5029e1b681b1014e0864866436d86da029e1b482191f52029c10c80d721e5029e05383038432437a053c2f1014e033402840a78a7a040c0a483030432134c28780170a4e360c5e985c91b1e05e45dc80a71ae60e1c1db8f551b1a1c4c2db82470eb6167a053c003063e0204053908308b2451a181c38b019a01440488527003a0c0a1c5c21909a60dd406680510362))))) (q (q (q (ReplayFast.packedGroup 6 0xedc6a383eb1aae14ec34443eb83d216dc1c7801901d22f246188e3d16ea0cac7b890a8876f0edc69a43c59e0a40446a380e11aad0d161488d5085bf354416f8d550602116406d8253078a35341a2860b0a3e18ec3448d5700920e3c20d84350856389c22f87070e1a0a8c38a8e7703a2074c732875f03c6090c6188bc903520b021a2c34521950b7e1a08d4706023f046ab851d08b2036c25382df1a990c8626e84ab008e0c8401084591a7a0a4406d8d3f1a6e11a4617830107d611b45b944ab89561372019c2b308821dac2a4803289570c8402384b3004234fc2758d3708b20d94180853d21f61a246a084ab009112ce01084b2878b10e432e901f078a3b9a259c0db068a12ca190c32109a21372264c2fd205112a61598f8e8643011c0108320894f091c0b0838f0d861c4c1a8820d08d60b1432e88c905190d1616a873885bf10e416f900a864311646a18d3b1a660c841488d3707f203840468d40852310e406d865d203e417c773863705223b7c282802906890c8622c83011a863f046a0832101c234da190c43900930b7c32e40478642129c02380490ad6353411482d10991012602383e705fa2ebc0288048893f006425443b7a1960d0e8c78739044f0a8c16283b681030d0c0dd4047808e35541138d470442006400990cb17922dd4066829f231a463c80c8c3105462a8412181a8808f089c0238d4705a21cec29a40478aba089c24f8d4d04520f9c78080470012001400c801321962f245ba918d047a030c61880e704e23a2a024c2fd175e15ac16890210516085c2ec8ebf0002019c31780490bee194424e8fb10101136622082b3233200ca023c63d0086148c2ae901905660a7c2eb860120d2130c02381f4894f0c84010822685b711ac65e4161848e0e3c0b0422788b234d426c8d3d0a2234fc1b280ef044e34dc193830a844f0fe469f836505fa07342538d411a6616dc12382db1d3230bc37e82268a23006c5e28511207234ca288c01b178a00545b9801f190603bc2ae918d053e30bc80c823d035209c407344d98a7a136469990fb096d1366077801f1906005400d8b73178a182c14f918d0962406461788d10b7206a2259c01f190512c614f87390c3e2ea2190c4df0642116425884b309b2144429dc369219514d600c8bc88a4307a4123838f207e449435d841b0e322a9432e451188b20c8401084b089ff0c048178ebf092d13661808ba709fa146c2ae80211aaa35346a98d5709b2351a259c459064212c4259843900a20fdc80585dd0ba617ec313828a89670c045d384fd0a3615740108d551a8e354c12d8d5681d703ac81f44b19a6a34f42588d3f06ca13fc69b8327096513fe21c809b07ee0fec31b802909c113ee030845489e7091473d44eb88721e44270c01516e50c8619084df9aa213760108d3a89b7147c1808683082611dc30e86708643116418091510a3e2e9c27e84db06420e8c26e80211a8e355c6a68247071e426c0b086c289bb0db46aa41618eb60582190c60b1a6a34fc6a08d3706ca0c84151905106a5136e28f83010d0610e429786230cb913662db838f048e406a26bc2471eae38ac84d44b9848612e426ac32502a9134e151918e86830c0478640e1848e0e3c07086170c3616841a0835081c30e3c123916d01c20832268c3011e09133e0308356899b11ac83344c98e72432a25fcc3316ee38f45e544b78c52085a190c51f1eb62ebc6a08d33071e3d841238e350e250c7e017831f064112d62ae80430bae171407382731e9d12ce1808f3b07f213f46a044b186023c02256c3250ed112ae20d835289531bc45e444a787f22eba24fc2fd1e01125e8108051175d04ae0928f9f0255120e14f80fe8467095c119447b872e093c8924465818607fc029442d833213145d442638562098c72340c781b610b41ac8139018d116622c8ce11a71117e72385fd0c4a456416a43a3853e3d3218fc3a3063d11660108d4e8613149c18443f980a2144c2328d3908be34dc1f58b7308f635041fc8d3b0b92350c12e8f631fba11643288d311d7e34cc011918b185d11ee879801b21f60fac5b990f308ca34e422f8d37064e148c69f80510a262f146438e3d1e5230bc6988473849e15f2232c4651a6e11cc23cc3eb16e50fe61fc847d090e43cc028801b178a22d4286840b1fb50fe687980510a220fec1fc8cbf0036321a22cd0f300a211cc22c8d3888e743ec87985231a7e01442898469185e11b671e845488cb11946a0846d1a7611cc2e48c2f0686350a239c4651a8211b469d83eb16e600a41a380510a2617246a18fe50ca23d8c17d8d311d7e0b448c58d3288db0fac1bf8b72866300a428683a106623b1a234c3271e3911962918d3f21e60d9487d80510a2616dc23484651a660d343a683eb0e22092c5b98e97185e15e471e822688cb43ec2918d3f21e6014428984651a6e0c9c00a8f1d16e619cc61744658a4634fc87d85b721e60d942328c2f05b6114c6984465a1e601442324469a1e601441ca838f185e34dc232c6fd08a9117e1f58b73005243cc028845985da115600d8bc488a70fac7f28b7288a3106c3028f8b20690fb60778d3487d7005469a43159906007c69a430b87da0c541f583ef1d8a0c2a1f6c7030e0e1bec38a830b07da0d3a214c3d523250fce1f99068874710a41d1444f88ce1432226ce7503a1) (q (ReplayFast.packedGroup 6 0x3767ee80dd091a013c61c83c90af3013c6b9448d809e43c2241c0cd09062a8a06ec1df009e0a9c07e804f091a0374077801b17a22f7c74f8e2e8ae316fc073454197aa005c64f448d809e4362153c01b17a9053e35d82a6809f15042b883af009e124c0a7404f8a8215c4027802100262e5c17f84d11c790ebe0318569075e0d741b0848d20490ebe03183af03ee40944fc45719fba15c406685410752013c0e490310042004c2bc8e0718ba377c73981e90db61aec35b86790d8a3c2c84d83871dde38222bcd0311a3a05ac5cb45718ae2013c26845718a82013c01090312119151e1228321072e151633c8f0a82af40ac2a2414b9c7a2d8a027cfdd009d04f600e8cba809f1504027813d0296018c17f80cd0a760084009854307d62e720a5c06305fe14ec0108546827b013c2a081570752052c010857105fe033409e8e770af2317c81f8f090906318a2bcc6cb1cee19ec1228f0b1e22426c1c38eef1c1d15c6010842505fe315c6f080cd03d211ec6f281cb13be0e1c226848385463d8a0a5c3a90a82013c06e84830042004c88f82ed0a82018c0ab830d0392052c68f803703d2309436d86b701861b142b88379047a022a0a5c54105fe05ac80c82b3029608645ce45599f960732241c54100c60bfc2ac413d83920c34081806305fe3a6c01b80cd084a15a4386872d21160e1c1ae836106ee0dcc235848d0a1a0fc409e83fd090515c669090b91849156601080131a2a0d5c5c8404f803a013a058c2ff016238f2027c3a90ab21504031815705fe008465d8ccf03d215c4212801316c6008c15581cd009e334c89284d7070e3bbc66845719c8631ca2acc1570752156400e84250042303c65d8ccf048a07a4892847b070e0ae46694559803a150403182ff004231cc1ab908e854f1b241534553803200740108bb08aa3004c5ab43218d921aec12383211c49150600c83cd00d20bfc010801d087e2ec429dc0cd1c7508662988218879b3f741e643ef819e45da1e6c3cd061f008418743cd8882008400c801d17620f26066918c875714c41f740838566020c0be43a985fe3fea199c1770ead055e7ee83a9039215a41e487570042004c1998177079a0eac7d7837902ae2e4426b8b9a879b03f45ce43ab87520f243ab802100260ccc0bb8547029707240ab8b5b09ae052c5cd821b06f207d20f9c53703e50cce296854082770eac28184ab066604ea1e4c3a90a7644a42208021003215041e68ba507922ed22a3c013172114ee29b83a889bf00841e6c01917f10ea67ee80130032008426f853b079a2e4c2b482ff075238f21e6cb55079a2ed229dc01300422e4c26f80210a7615042a3854b9bb631646fa8df703d20e122a3c06305fe0d5c2a34549a31a33222a3ceef1bb631646fa8d19070e09141aa8f108a870ec415c454185fe100a29dc02100322fca26fc021003a33247ee8ddb09be13ae06683ea89bf14c46fc44d18042433209dc13b210512ce71e80cd1eb912ae01482ec879307a400c838507911106010801917d50fb601282ec854b0fb411a825d00420a9212ec235052209721f6c29109bd0c5629b81f8846b07e411a83150a6200846ab43158a62350211ac1f9046a0c5426843c58566463a18ac539088108d622c81f9095613ac14884df062a0f1400e80ef000e0e3c11a88e503d210948928243048e109c6a343c587da00741e243ed8a2a0b44810817d0bea085c318806108d6393c2128019177d0f161c783ed004207a46a38247207e44941e286ba87db32446a483eb8e72463c12382c5054638da18ac29109be0fb418a845903f212ac14884eb09be34f42c9830d071e1ce48c782d10bea0fac2598d348a4300846a844eb83f213ac29b8d368a23018410b4291852207e4288850f093e432a26ec0290de10d660308f28852307e426e83590a2e008410b80db00020a4227dc413008513d673b81d086b3085c27d8d3481ab03541ac44dd89ba12ac0fc845909ea14e429885111aa6351c6a285211aad144601084dc89eb13740fc84eb8a6e00846a644dd83f2116429b8d370a62350415a831489a314e469844b389ea11ac73c44ab8a5607e2250c0611cd1127e82d84771f56416c23b90030c82128215ac477056a400a24bd01f056a4002229c02108bd097612e8d42888b0d8c2bd42b5883611ac727425d8b9234ea0fcc1f908a60a94229825d008d0a161428e928523127c69a425d9a6a004c7f2844484771be40028dec83f3137c02381f91a6a388c013845e83f308ec0fc8301008e116415882911c46391c01682d51e0a008469f8d3d1a6e11a461741f984ba011c12a81f903b5097611d804705620b54723423b808e114c18082b104ba036c71184970476391c6ab82b5005a351c20d82c51a9a0ecc6184453808e008422944a79c4e3a841a8447f85624082236c47f1d45117e0098b74808f011c6988441804235121f7ce291c6619442b181d1039e0a8c12184f70ef616ca1f5cd3d1a6e34fc6998d410b6e091c1c7859f11721d841e2c3ef1cb10ede266874682c30e3c0b08992868b034c26c42df80c20c1a023c04705be0d14152412d8c1604b41db4345808e0d1416f412d991604b422085a90a5d0ede096844119c90d16010854286430b14728422b845617f216fc321008e34d416f83451a9a354c22c8d591aa20c0406d83c51aaa) (ReplayFast.packedGroup 6 0x64c0f2c0211bfe380c6ee825b1c01064e01081e482e3006401081710172064c70a83bb1bca0efe10b806117f90eee2388013004209141108ef7070e37e47e28b9c82e30064010804f075238040b88ddd0763085c0308bf482e300846f88013003200847018bf5172a135c0f18170875f1c647aa41e581da37c20c9c11f1bf102e6238801300323fbc12783950cbe1c4c0c881931cde38a43ad809d1e0e39942cf83d303ca02e47f9867c8753047c6f8403d8546074c1218a710b660f6401e83bb09c632f2178c2f1066717047ec42f18042318a156c55d0ae105c67e28791229e13a406283be82d704e40128464823f0bf421740ed85fa01ce29b8f00809f01cc02780dd892615a40318eda80eb01b4643801b1a69013e0398493009e11dc88d407380ea013c03980dd01da34ea03ac04f00e601d408f8d3a809f05ac076816b07ea013c039852082d70f34031816b0ad2124c76d416b809e01cc08f8520816303b408f407380e603b408f8073880201cc69a840100e605c417f80b101de38f423c40b1880201cc0588d37185e34d4077816b19f210947ee8d33048a0ea469e8327003e05542698c8282d701cc2008d3502e203bc1f684e08163100403981711a6a03bc25584e080e710040b8816b00e600841d78569055a0bc46a3845f19f6109401180bb01620e1c1d8908b1aae1c1c123875d224a1e142d081e3054619147a8805285e300841f2845e855b10040b8816b0042018c17f8661219501ce0b584010ad201cc0f98d4c80e705c40b5809100e610042b482ff01de07cc00984be82d705c420082ff0042432c2298c3102d633ec17884251fba351c12283331aae0ab435b86c52136440c0e642ad855a2a8a199c4a507660a8c162914285e30ccc6a642ad85460ab2109c8b903c616d42aa4171842603b40b84213823e05c60b8840108aa34d20b8c17101da116a0d7c2f1005606ba076c0d70932084c03482ff05a631f407644b3872e39740a7448383fe282a0b8c45b023f01b424c82130ad205c403680d1023d05c606b82d302e213bc318417185a6069c0b8445b8802008429a411f89320bfc0ad82d3001a047c0b8442f8a5a2672200c3e701b906be1d881ae86ef0e5c1d9917f22610dd61cb824f0eda3a941518374855b018c2b482ff039a13dc823845b055a403c1bb8f688553107461c41bd9b16006c5ee40dd809e0aa46c382a901ba01d4027856905fe052420083af0a0e14fc21780cd01a606f464e8d03084a00445be84b301620de41c383b11b1636342db8f2c885f01d4154840105fe38f4027853f1d520fac2174401855201d40278401090513e61118b4f00222eaa241ceed087d10be2a18d8c8803033487842a980ea013c17f82a9080200545c190bb1c79100615481de87fb0c846bc42a980ea013c17f80ef05520ebc71e83fd002a3aa42bc8b87053e1ce41d890090576189c85643fd85fe38f47ee832f802a2dea154c0ef00ea04ee776828281bb01d406e8069009e0bfc0a482a9075e360c017813b1d363aa2154d1a1009e2f5415480cd0a810aa60278eed001e2dfa06ec04f029203741d782a91b2604ec21e42a9809e0bfc0778e3d0dfa04c210cce3d026300545bf40dd809e15a40f982a680eb013c03a80dd0752086461f8c39009e3104031856905fe03bc7ee8c37002a2d641ab8c1f20da109487c87030e121c2c37d8e870642463c14f8c450546044409880ff07fa105447182ad06c6403a10cc3a901ba01d4027832f1b0e013c17f8fdd1ae609142bf82a901a6340c212819104320e5c85e858108f50aa67ee804f1ae60bfc10c8245009e183c1cb82a90a8e0c84224870b0626340c18683ed16d90cbe1d480dd00ea013c1978fdd1af242ec122804f065e369c193806305fe0f446d5843d06ae34240c88ea5070e277c0e6432f809e0bfc0778fdd065e0054217840107da15645c34401809e03bc7ee832f002a10bc12282ff0906109420082a3051a0a24162857d1cfa43e2241c04f01de3f74197801f231a31b2217c3d10a8e342c1f68b84865f03bc03182ff1af6007c00a8b7b06ae3404212819121f21c242178e872155037603a804f01ba30ec61f8c39009e03bc255801516b1037603a804f01ba364c6c3843d003e13e425540dd809e0cbc2418d8301ba03f40278d8d095638bc14f8ea88907013c077801f002a120c07e84ab1dea0fac5c34483848a018c02782ff193e2dfc1ab8d050af2366424186bb0cf23c2c2c1c387057115e607783ea81bb014406e432f809e0cbc2bc453f9fba35ca197c0ef002a3f741768b7b005235d206ecbb50a6e360a03ac04f065e361c197804f1872037419783a90af2013c2bf807505fe086610c82a30566340c212840080eb01d45e94105831e434203ac397048a052400b80750d761d841908ce7019a034c7f88ea480eb0e5c122870b0cf20c4c04e8075020a399c29f86c30eb63faa2c0c53f1d4915fe0278d88843336340e6821900a20a222bec2191b6115e67ee8578891b10940c890c8865f077c1d480dd009e0bfc7ee832f083b006c5d0432f865e03bc00d8bdb07a22f7c00f848d0e1643e420e448d81de1aec35c8aa2883b15645e043d19cc61c2c190432f80362f42154c245072e0c843858679062e0c4c04e809f083a00fc1e8832f0e1e266415485a105c61d8a0dec1bd0451))) (q (q (ReplayFast.packedGroup 6 0x6401080b903d2074435986af11d2086c10283e302b60a8c0e886bb0e320b4c174873904f23342174cb9517ea06d466542059a96004c00e802108822e4465d81b58186060205cc04f006608d401080b9040a0ba4009801d0042137c5cc8ccf00be0c1c7258df508d606d2174cd4b1bc108160278033046a0814174815b05460b4c12282fb003a008439c8cd085d3013c019823505a6352c009801d004211045c882e9197502e60ad82a31a96004c00e8019004237fc05c81d3048a380417dc2211541074e0108ddc8173352c6ee82450ade056c15182d30c1e0ea428e81d30d761adc33c86c50eba02e47018fed0cce2e5466582e99c9605ac1778491034d0b2e2b185310ca21d447fc42bf8aba07d407383630b6a1d3213ccfe1084207d210ec5b51fd50816019804f046a1dd42ae84b50c75047e295811e81730e5c8918b371fd602742d082e9043a0afc20282ca80ab091c0e940338066036c02a8033009e443c10280510016007405c90e706aa11c413c84251c9e073417d4279844e001c15087131c523c4481f8243084e09e205cc01d00a2002c05c90db225e07a419881cd226502e600e847101720c741134205840a0074010803300aa01441aa81e906fe0e6c0dd82fa87370dfc028853706ae15d462b84d7019a30621bfc0cd18210d560668c16840b0074027803300aa443c0288205225e436c0f48331226606ec89b4331872a093c1aa8f06840b00740278033221e014400580b9040a07a419881cd0a6e0d5c2ba8b5d070a0334679435780a2002c89e433180a2002c0e68cda840b013c019910f01720084102427981a6308a102c03300a2002c0e680551c2105862998f7480ab00cc06d8033009e015410282790042317400e847100a2002c0b08fed05f50586028800b1c9e10942958baf02c2303217dc0cd18350a861c78f5484f3081400e8c12844f014400581cd0eed0816028800b01a603347f68021003a0814876801d08e202e418e8c7e840b2d9c8758ef1072e0bea02ac05500660084066907283cb0e541a640558066013c02a802100a2002c0668fed003a433405c8cd280ab443400580ef1c36026c296899d1c4100ce019819500aa41d20cac47720060da439c829f0bcd064e23b839b2005035618082b51eb62e7202ac05501aa0084009843f231a14445c840d580aa428203ec5630ca214c403e8a70818b106c80140a78052396a02ac055006640bc14f8055042e01842a94055818a00cc0a48fb7032a008402a839101aa0e8c0f281491f6e0c34180804f039234540c880a706d20732053c3bd04d201144d44055804200cc02780551bba09146ff8f110d6e1b1485c84fb1c010156180814900aa377468d82450a8e380c7e08e010326029a0f2c30d060208141ab8b3b0716106c13c82a31fa106560628033009e00740108ccb197603560da814f08d61c2c88483fa818f1c2c35a40c58066008400c80c5018e15ac15040c7842e01845f940c5818e013c019822708da03140a480d5032a00840e4804503ca0cc478886bb0cf2463468a8de5072a3c2a198cde11c22347c1ca8545029d079623680c501da0792063c01d004200cc02780c7199213ec2a540c782923edc18081c9018e376c68c824503220cc42948fc11bee029c1c3917a866337c41de82691bf20e544d440c7818e3322150c30106fe1a1a113c029201610e40bb90d507ed031601480c4834b10e480140d58d5a035424481a4818b03140dd40d588760812062d04b205a10cc198405588da0c041ab82a100e2035419b80c500a9031e23680c70409065621c8790806700840198c5d0066004c0108b5b0066007400c8021009e089c0ca851117490d0e724834e85e30e3c1d7832085bf1c641904195974a303c0ca8c5f18ae05241a1829f18c238bc021863d18c6194420b8cbd0a6245e4271849c832b316c238816b184a10947278c630a3e3d6c14f82bb0ca214bc17884e90329089e01980190042089c62c82df1749089e019801d00420e8462c8c5f18ae303c0768739231e089c63043a198b2303c199c2fd096218ea08fc60b0a5e23242fe4033803200cc08f80210a222fda08fc033003a00846ef918d199900ce027811f006506d61c8824503690bee12782db9e16083c845411f8032008408f821705a201845fa8471063a05f45e141b59dee0d440da87131c521b6a08fc01d0042047c1c8847102e232ec18e83c51a2905c672c814e823f00846ee801d00424634665403382e214c4328803305a2408425b8ebf051500ce0b8804f0066047c23886510a62007401082db05fa06ec7b1906122f23afc1c383a1051618fc1628cbd0976130408084f319750b6e00e80210a92376a08fc013004219440a4804f1bfe37c45ca8ddd03d206ec77c802902ee09140e78d1b05f63e7435d82c506621a7431f82db1f4100ce298801900420524019821705a212dc000806105f62fca019c0210032004c01984710ac6047c64580211bee376c12282211dee064e1c38332823f1944009801d003200840a4811f1f8240347748ddb17e62e4c6648243070e05ac77b8d19033e07fc0da81910f8100ce29881491be22fd45ca81bb00660c1c0148fc505f6346c0308387058a06448988ddc82e30064010804f02e2064c05c83bf009e064c05c80211bca0074010918d19a5064e00c80210762) (ReplayFast.packedGroup 6 0x654180814b17610216039802100262e5c059803300e6008400e8ccd010a381c05d810d0eea056c0c0828f0546086c4748e7f1e11043601980b300e6008400e8ccd1772377c081829f1c5e0efc70540b380e60cc2048c07307ea0244059801d0042065463940b384a60246039809100423472048c09100e600cc05980190042004c00e8bf7172e0e8466640d58042377a059c073009e00846fe409180e60fd40ae40738122013c20b810d00e60354048801d084a11c472780b2821b024408680910226007409b80b381de014400581cd016504de0778051042614dc2ba80cd1976096c66841138122021400e80ef05e901ce0398091021b001c843803280e703540488085009e01cc0868417003a3d0c161822680e70244042810d01de002c166832d02223b0c12d8073224104460288160821b007463d40d5858202460198bb9012200cc1cd81e905d2008400c801d0026035421283330eea056c169828f05463c2422686f30d761acc1c683890d161c6439586af0222044c08681b7031e086c0bd820508d60f8c1a783f1095e05fc17c81368667024417480d5084a0e6c009801d003200840f481030066013c11a84711c9e0ccc1aa8371211e2e7414f873907560b1434b905304210dc602e81e901760dc439c918f058a0a8c1758f0902e62f1c35d4371a0ca334c10d83ab0d621b0c1b8435597fa158c32883ab0a621c4c7aa825f1d990cce009802108822e441df8de481ab007400c8021006603541aa89970066008400983330032007406a810307621bf41dd43b1803200845f9829f010238bc5fe42e981220e6c0f48033009e0ec421280130042006400e8ddd172a2fd41e2815b05d20a8c13984ad0de50f160278021003a332c00c8bf500262e540818033053e38bc1df8e02876300cc027802100320ec21cdc085080a0e6c010801d0026137c6f08b99199e265c0198103010a013c11a82f1077e38421cdc0850066008426f86fd1be902460198bb901210b0e81f8723054102460ae80330842006400e8013012200846398d1516e2265c5e1804f046a0bc41df8d228123413c0108091078a423a048c04f046a05742108019073600cc2008021003a07a41f3808501220bc4161805d01760e84669906502fa0eac10d82c51d950e8605d8e3d00ba00ac09c88e700a60c94139865b01160e1c22242c3976204e482440918056004c00e809108820e8471e80bb0272239c0298fbd1f7e09ec24e865b0f5e1e84405854f07a60b0c406439b87ce02140198091009e008400e801309be378468f8ccf1732413c0158401073604e405d823511ce014c1788fbd1f7e09ec24e87a10b4e202a210c15d009e006420290a703d20214019804f0056008400e801317ea332c5ca8e3d017604e44738053064a196c1c381ad062615cc38682a309e91016042804f004237fa0aec019004200cc0ae84d90dfa2f0a0aec0330042006400e815d01a90ec61d88df0880311ac238823505a60f0a0aec3c51a310216042815d09a10fd600e90da82bb0214028800b1f4e0572109c0cd19910576202808500163d6c07783f5009e10042128421003a02cc123838f04260572210c0ef1bca035c8a98234880b02140778405003a004c066823f16c5105e06b8234880b033484a440181de44421fdc02122150fd6042804f07ea007487543f5810a0b06077804f22190786322811e82bb091c1c791248173078c16040858172089401980b907ea007400c8021211e33345d880d502b602140ae82a318e6078c0e884250d761bcc345832503c204421fbc23d1cd50fd64cb80b8879b0bf472943af88360a8c18f433980ca0614893431f871e091c3c2418d898610620aec02302b903561d78cc8810b008c032819b01aa19b405d808504da02920aec66d010b02ec169802300ca1da484b8339066e066c1e18557010a057206ac2d31f8d02e601983cd009e063405c83010ce6004c00e80190042035418f40b9802600640108bf701722e5a1e6c04f006606341e68013003a0064010831f07ea035684780d517290fd6010801d0032013c019818d079a0c0471e819517610c7e18083331c7a2fcc5d8852d066a11b418f43cd8026007400c802117ee33345cb8dfd1bbe1bf46f9816b077e06a4705826b220e0b7e16f8ed887530e3c190870b0e32129a1cdc05d0cc10dfe0f184ac86ab00846ed86fd08810cce21f86fd172502e61f28355017106361cd8333031a004c00c8021009e08d401983cd05e20ea41bf43d984be3a2a1d4c25f0b8229c21bfcbfd173a008c1d4837f1a450f36009801900422e545fa802307520dfc68d4333831a00cc1998013003200845f98b9300460ea41ddc3bb077f097c0d443bb80420fac6fc43b18dfa2fd20c6c01d00320084019908f1762017405d818c875f1bf45d843a9827207fc05f8052831b41940ff818c873700cc010801d074200845dc83a906660e6c0098021088234545c8837f884a017429d851700460aac05d918f05460dfc0d443a99772004c010844102d62e421d0cbb919750e6e5dc8dda86ff090c25c81550a9a09ec748435580ce00ac09c80bb228a014a05cc067017608c48324033809e00cc11a80d701710cc601082fb80322fda13cc46b22e502e600e8021009e00cc11a82d301721ce460740b9809e00cc11a877502b60a8c1478013003a)) (q (ReplayFast.packedGroup 6 0xbda099cd931b3a369c6d580d7026630fc1cb824f1b0e0c9c731876d0e1a0a8c17182491af104ce6c3843d1b0e0bfc06b80230cda44e2026c189009a36446cf8da31b3a116406d8133187a0e5c12784491702361419384411a0e007c1ba8ca0826736446cf8d850276080419f813304a6341a099cb8103d60c9c0a08103170204cc6504141832a08ea09dc30101b604c671e90f4809b06240268d930276360c0988d991a6e30ec6c18e411a0a006c5ea824f20fe05041e48d748283036c17683a702f210fc21c8487070e0d7c81283828277036c17f8d830432036c09d404d831201346d38dab1a76361c1938141187e0e5c1278441089243946848b83003e0dd46514141887a01a417f853b117901360c4804d01b60a540a08d8d05da0e2e00d8bde8283050469e8c4107163904685438b849e0e5c06d8420832f0dd4655414181b605041768433088601bc0cb8e410731065e06d819707a20e2c1a043d1983e0f44680444381b60bb417f82f68867036c17682ff02060e6419382f7086630bc1e88c6a859b1c2c0a7414188f239041cc82cd064e0504031843388820aa2166cc1f059a2dba0a0c2ff1d0504ce0a08132852b0bfc02680db1dc9013606d8295086601345c28d3d1b6231040128397049e342c210c43f0a8e35ea026c4331f6e10845c38d8d188a350401283271a1e064400d83c517be013422983a70885013602681fa88a7311421c84439afe09a412289a68873000406d84388843108401284430733036c69a8d031872151c1cb824f087e35ca0cbc32701b6013c0f183a704f609cc16a828b051a0a8c0e886f30d761acc20d870b03ae1d0c80f82bd1cc6065c2ed83630732310a221c443084111166238d4308823442221c02506e2007c1938397049e1db475282a302ba3fc221cc179018608c4243843888830e5c64b443f9e3e05e4162846b1ce10dc61b8843b82ba0a7c801841306d2452221cc05b232e022a219c0390843390401b42cd872e093c22442bb84ae08c478b42958056008c11bc39b038f036c14f836903f60aec0a241899ace35bc0e380b11ae206242e48d688313035c03682ff1ad6359414a849503121b3432e8edb1ac2106c2af8d6d0b6e42f461a800d00460b320e3c1c7046e008c17c4237838e08dc6b48d6305fe01a4077800c846f01a474241c79a6235bc6b28c35072e071c11b8d691aca0be40dc802519fe05742128191216908de0018001186a2ecc6b88d65072e0a1c6b183130e0e1b1400f8421193235841b4900302ba17e436641c7846e35a46b180ef038d08de06d81c79ac60bb4217407780ee00cc6d340718a4a3ab40e3823700e110be010801b179d0bde17b83408283036c0a04421858e448a20bcd8f080b006c5f04035806a358a200c49500da3b6a1fec01517010fe60c482950d9900d600d803505da2f3a1fad0f517ea00646c241a5989a00cc61e40a7814e06941f9cce107350fc60c884750cbd0eee1638cd486670ccc1dd40a781b6029a1f1cd8d002a2e1a1e9cbad001e2d82111c4f90446004c00e8b4c879732bc00b8be2877f0efc0109080878b363400f8ca8877f424468143bb827a35ca1d8cd6300322f8a1d0cef517160044657439ba1423aa21c6cd8f0713004c5cf437180420dae00f8c0886ab0e1c79b42e985d22e2c0078be2868324cc04a81b717610cce010832d803e326a187cb91002635ca17cca0905990bd661a802118910aa618782a885df0bbc5ac802116b50bbe009801518710ba600a801b230e2d4201ac03500520b3675d8d62858711d41b742c18e463992063c0db0916031a149ce77016d0a3e23b8fab02c10a0e2098f2e816f0e5438d8763016e3e0a133c24b1ef1098e2b380ac82eb138c0ba42598ace096212dc05d052502ce28080b284770da424f422781b6098a109c50f09fd037e13680de840b1104869412d8a5a04b20f2c5390475065606d8194837714ac1a041b7804243620d3c4bb07e505fe29383f882f70a0c21f41798ada0f2a08cc0cb05dd012e08c804a82cf032459d40e78aba039a0b0c36920b50576066918e826f033439c4033836200ca063c2cf0ee603e40d381668167036c2409001098e45d203bc033026e36ac0ae8c3f072a093c06382fd0122013c26c80b31a1235e40a786790e32027478581e5007608d403b8b831df62f620aec033018e024437e81df1b0d05265c1800f17b104de01981491af2031c048813702970bf40ef84dd0879047617e811c8293031c0488033026e077c00f86fd1946463461f4137818e06ec01990e8818f00cc6c98d87064e02440638dab071e0c4c38581df1e760d946d4903907f9031e0198d931b0e0c9c04881df003e10f465180c70a2235e2063c033018e0e84089c997077d031e61f80c7029d043612f85bf14e102ce019804f177240846a58c3f05460acc11a824f216e0daa048c0330122013c6ce80ef1b09024606680330122439407782f28123014405980910376013c20b8033021a044c0a480ef0206014401983570a6e15d488d8d731b16091c2db8267187205e484183870885044e0198ea881670334019809101de0bcc04880b3009e105c019847100a2002c0e684251c9e04360778d8c816700cc83f409180664222042ce29207d01ce028800b039900ce019807309a100ce0488033010a008400c801d0026) (ReplayFast.packedGroup 6 0x36747f28d69003e3bb465183c9187d00c6018803b008235cc6808055068e17246c09153046a0b4c09b832c80ab35dc7f281311ac10106020809d068e0e3c7f28155084a172484583531c9e1c3400f801b22a60d8c2358e77054a049c0ad823b0546015464c4127857a105c19c812682ab33fc1788cf90b9234441698137077d0276020809d084a0c347f2804d003e05546b383eb194105562e4853d1dda14ac093804f22762ed2093c2db1ae102766838fe519fe013c21940419a0610940208d850b92393c7138d8f08e21c3469a8e7702b60a8c02a8fe51ac5010668184251fca358c259822a807f1c4c76c4031807600fc6bc8d87006235a40208d9d071e0c8416f870b060a0c4a020c3ed03bd00fe01f9191066500fe01f8347007600c402082a5054211c438b82b302fa1a6c16282f102a6063c0b381b8808300ec01f8031004a05541078139071e0c3404e8041024e1c1c20d8311064a120c14341558062055482785c90579027609c819b024e0ebc0b3403f80760c3401f8d850062013400f83f502d6328201fc30d0062013429582ff08060a3201dc3e3053200ec01f809d05ee461c0ec42f7802a2e0c8c3831e813b0e3c6c38d03084a422c7278353073605ec383846b08e20d8c3628d351e6226ec3b3403f807600fc04e803103b30d1c152801517060bc45bc409d807e00ec04e81d9002a2d6417b8b7884771dd47258e9e83b3231c00a840c813b0e3c0ec80410e0e1adc713909f08362de466387a880831b1438a835108d60f0c16282d3041a091c6b4846f1ae100fe01d838f068e361c5be803f054a0a843898e331c520c4c0208f5706b500fe5be803b013a30e4018803f1ac5027604e81559ac6361c827817d1b1e0b14237916c813b066c03283d11c9e11ac1cd8c9302f500ee0aa837100760ff421e823b002a26bc177809d16e508ee21c8015047500ee6c28d870076358c202c04f045900ee6c3843900750dc61918371087a0dc400a8031047708ec5bc437184a2013c1adc0311ac505560aa832387fa36120aac40502aa0d6c186803b230e00dc191403b96fa30e401d8d0282ab02c417f830d0842361c5c18329087235a4026824702aa106c19ec63b0a5e32cc32a85050a060cf20aac52b02aa0a8c1b84439805a388a210c0b10842005409944338b923442210c0b104591016058830d00621012206c13317051016146804c87a3106c45343cf88e20c721bbcc3501c2311a1bac38f06a21c4c714916d1faa0152107c2b302fa413c162820f22da0ddc2378c46863f2dbc5bc85c9084a0c7c49a8b8885b712cc623420f986a35c423782d8813b0e5c12582da80770e5c125803b2116083c04e403f872e091c171814f0e1a19e4189803f01390dc63058f8e851b14ac30584a882ff0ac416a828c809b01340bf8d911aca013c6cd83710b92364a1b8c1cb01b6075c1b4854086bb2f5471e8b7e82ff01340bf8d6706ba36746c285c91b4a007c650813702ba0b441598d770792005461e83f502262e021aed11704530c047eb8348840f007c650417f840e05fc11480ef1ac508a6103817f05fe17246b881cb01623f2c7b185431a6233fc15182b9091a30d2103c17f009e159417f85c90a6208a46c7835d188e01a471d820686bb17240278d8f067e360409a8404867f0f2415ec01f1955075e2b28063116a330c225814c82ff05fc6d381cb06d23ac46c4417f82fe35a46b180db0aca10bc0dc8063116a06ae76d814d032f10341cf417f832e0cfc0bf8d87009e065c29881d7187e40247d681ab20ad075e0c48d79026a44e20bfc0db02fe075c115c2ff187201a471e853b21e1075e06d8eed06e105fe06d8565079e0dd40a7918b0e16075c0bf8327057a0c4c1b1838706ba018c00f801b1d3d05fe06d918b009e05fc6c782c71f8614c40e582a30baa08ac72343cf83960da409a834086eb072c1b4833282ff05fc0e5433f867e0d6e21e8d86867f072c1b4839a85ef0f241cd4299865e35ca0cbc5650802361c2b2840101ae0bfc0568d79087a062461f8e3d03bd06261e488bc809b062402680e51b46065c6c280ef1c5e007c14c41979aee36140cb831885330a7c6504197842e018487a4105802e2f5a072c04d0312013c0728189009e01343988189009e01341668189020a013414c85c9009e0bfc6c780ef032e38f42024197864e311c00f8197088904160c4804d020a013c0724105809e1cc40278105059b17246cd4105820a035c7768299809e1724100c2071b1d041606b81b3009e09a405982470402013c10c8247072e12cc171814f0836109438686791cc6027c0828d028403080419f81330656231211dc04f026508662e48c46826717245c44131809e02ce2e48d80809b06240268133016636446cf8da3043230f46c280d9060200540988b80843303641cb824f1b0a0c9c731876d0e1a0b8c15182491aed02ce0268189026608646ca8d990166360c00a80f516fd02ce06c849502f235d4123806d1db6157c6cb8f190532400432e8457187602cc8ba82e3231614343b183cf06e61e041c3835a8433125432e841b00da3b6c0bc80d9043208ec6d88c41096635ea11dc295047636346bf82cd206908ee259823a852b0dc461c423b986e35cc373832708e5086603684951db6157c0278219051e0e6a10cc06d01b20c0409dc0231c7a)))) (q (q (q (ReplayFast.packedGroup 6 0x4c609385930172040c1cd82fd02aa05ac077813082d708fc6c44155812204c671e911a824f164c05c839b037200a4711409f872a091c0a781710cf211ac238809f054a063c16991848247064413341218206013c0dc85930172040c2b48284823715b40f94103818e03de8428ca281b30d1468040c78b9232ac00f8d8e818b0bb41a040b9807e41fa03ac06b014e01d204ec3791ef900fe0138d8d0062010404e803f01720d1c00d8bdf02820c0481382cf04921dcc09181190916262205cc03f004e00c4020830d1b4601bc0aa80270062036c18080b8813b00c401f809d0282010401f82cf026d027601880411e3e05e41198120807f0f14013c0310082009c10b80610139009e0138347018a00c402080c701b203dc148803f056a06e483b83f1077d00fe1c78c471ae2363c01f8d1081ef031c24b806b04921dcc08d8249054602b428a8773037241dc25285d7083617ec32e84e522b1031e24b834701b60c0407b8103018e0a4479e841b044e1972063c0db060201ac1678f29073605ec06387668207105c1ac820081ef0d1c06d8301055e049c1248fb502060a42013c0c5006201041868027009a03dc6c2801f07463282093c417099e0802013c0db0602009c6c2806f02f23c7c794839b02f607f4090d1a302c1031601880db0602010433980c5008200c418080db0ce60c8c15d817a8237031c09141038dd6106c79e40f780620c04481804081cb11842fd40d984a600c201fc24f088200fc7854027a30e009c378868121e901d62b68074818b0ad41cd407581b212543768fe31f120f02018c041018a00c46d5801b17be018403a40b99e520f8a03ac2170e6100c6062803100ea010407280f71a1236741c780c5017236b408182a509461b4479e88b108361c4c0ef843d1c663f941898d69064e0fc46d38c3f0a5638f4401860b19c9040e05c8dad015a092415182b11ad200545c181df1c7e30fc07cc24f0526399207bc07501ca03140208d9d017236b41598249054a3cf420d801f087a15cc65140b9842e01840ef407581ca031402080f7042e352c05c8061054a109403a90f481ef03dc07280c501f20a942e48d1122a6369207cc041015a09242b082a301f217246888da51b6e1094845868d0e0e063c38a828108d60d2a07cc38f063103de0628041020602e4159801f0b92057465540e580823f742b6834705fe0c3402c81e5056214e414485d51f1d03166c6804101ee001c6c382f3084a035c69a80751b0a031461c839721161c1c1648f0b0b92090c2138d8e818b010406280e481ef01046c380f71b0a03e461c811b0b920f3c6c78d4b1a69046e05c822c81f32ee411640f79b0e01047ee822c81cb01042b6834705fe0c3431d80e4818b15b411c40b99fba352c152902105462ee423f82b31a0e307c67f82c10541016631d804c8083000406d800100b20004020803100a2002c6c382f301ae109469a80751b0a013c2b48ded1ac501d62388e4e8083000406d804080b336340778daa80830004128803181de42ea000c0011afe00c402c8c45008201d46d183911fca35bc03bc2e302e21c341db4075861a0d1c7f280e507460f1202cc0310002363418080411c7a0e2a020c00107c500b60ae9003023607ea000c031005a00040209031040900b60008031005a01066bb82b5066500ee20d83c6805b0004018803b186e0e5c186834700823584072802d049e14ac30583c7023e17dc7c740418b0a0ac429c8f8f0bae400424a817e807700c40008d730602006c5e88e3d065d00b6295860b1f1e0a8c6b08d7300620c041868b7b067a0ca420d842b01721bca000c031061a01041a3838f005a0ef401d8001044a0a447db83a900ee092c02c82690f0e33fa02cc031008200b401d800100ee092c1c78347044a0a441d480751f6e125c18683bd018a3c9c0c89187058a3a944d480271d4e0c9413680f700b103160ca83be80ef065483b40759a06358c61c80771e4d00fe7378305007d0006016803b008200c424b800106ee01d420981b880eb0dd426684b28003031403a824b092e0e3c1a38d031b1e0b0c1488fe51c4616141588b7d0002391c00882c5193a0b6479280f904f1031661c80759fca461a016c041006201d4016409d832a0d0203ac3011c7a01d2016c30107520be40168e3902f501d615a8340808300c4180804100ea005400f83f51702328471e8c3d1fca0f246b3407580760104018801b024e02748188f87176601d41548bc1083606441cb824b049a0c5a04ec30d024e04c400f830102d6092c0ec809d018a048420d865d203e11ac1b78c83044e0552090c3b3058e0482062c4171a86018c2a38f291ae102761df80c501390766180806d092a3ca432e841b09660ecc2178e2d037105ae180830d20ee0aa40318f2902ab0e8c026413182f6461c01b82ec824f3bb411b412189663f94698409d983e12cc7f28cfe80ef0b148024055892a018c1808669030a05a40908f6a808300c46c2803b046e3bb461c8fe51ac60e64259849520cd00ee1298031807600c46bf8d8d1b5601046878425078a006c5ef85c902ba0a7c09b8db905461dd42c682c51ade3f0c0618c45004601740d480df0486135402b4041806246441e24031807600c46bc8d8700823f946b481df01c236b403b82df06c60d946d4855d0a3a08f42e2858a8083) (ReplayFast.packedGroup 6 0x38cc189837f039d074602e90ae82a711c40a941c38a4e070a035c2cf01ae01ac0b74187830e377a0e3c5c91c09062e2b28527031506fe2b28ece837b37ec6f88d19058635320d3c05d1c85063600d8017199101960118065014a066c84b40e58c7a062c2988cbd0ca212ec0d380e5083101e603c818c835715940c541a5819e06aa0c5c3010ced06261c883951bf105fe0bf818a822b0a6c02882890a26061402f80fb022a06fc108417f84c20842095c42508f503260648139025505de10e8cac82af0c9c298865102ae0a8c27b84510bf9055e0e886f30d66106c3a1815682eb019c1e6416d8a6205b478785ae805b00b40e341498a0a05d2098c1310291034626f81e480ab034402a417180ba449a0a5c17f082d044612a82f4820f15745dd40f7885e0ec206cc691051d031e01190b0812300fc6cc403b84aa35a201ac03500760a5461f408f86ca0d0c81a403d8aca011a01dc03518720dac01d8155006a41dc01a8255186a00ec02781a5007a30ec01f899723220ae46178c1f070e11c4476403d806a30e41b5803b006a30dc61c80ef04aa30d402781a5026e0a7c07682c505a6310c617836508e239543b887650e2e2e8410d869b1c5e0bbc0a88c45005205dc061817305723e740808429011d00ee10c8035807600d407b80350076361c01e8d9304aa35a406683c9029635e201ac255012200d48628d62806b031c01e82550122359406c8d671ac603bc01a40d99ac60d1c6b280ed026e35b416282d306ca0a9423883451b421a7a063c255020e024601e809120fe00f404882cd079205546ba4091818e044404880c701b20556168813681b3013c07680cd026e057414f82c505a60a8c11a80d91c5e05ac6bb40d99afe368c6c68db51d02395c72a4091818e036404880cd0b9205520b5ce650e463fba0aac2fd0402137420b40d9818e0364088c027078903662e483c91b01031e06380d905a2085c09b80612235036606382fd0e0a014406c80290de2040a06cc13502f5031e07e80c71aee05546c240c7818e0bf429985630a36044406c8171048a19447b18ebf05720a2c1c382c502d639ea0b8c32d1ae5036607e80c705ba04dc16282d3046a11c41e48d731afa395438b869b1f420362063c0fd0632031c0b882d5026d05c607e853305fa404409b829f058a016420b8205037a11bc74087710d921cd477e4059819619bc02f8185060e084201ec03b04aa00f46b48d8700b206246bc4059807e04d40ef403d84aa00f402c817103720d1c09b815d05a60acc11a83cf19fd05c602c803f007a0c3412a8d6705fe3d6c0264059807a095408340479eb2013201ec25500760164023803f007a05ae1a3846b08e23fe41698234807b1944298856307220d1c18683511c9a1c4c20d8e291ece13dc297803c808f011c2e48d81067e363a08fc46f02e1011e01f85670a620d1c2e4822d015a011c36883cf1c9a007c1008d11083632ac159857280b300fc186825500b2013c0b58d77048a01343288583023d05ae01f830d009a147c29484b682ab0f241034059807e0c3412a804d0a3e072c18c403b814e00ec0b581551aea09542b6834700b105ae053803b02aa35d40b58d83042e018415341939e3245d20b5c03b014e366c6c882551aca05546ba83e71c82099c0b5828f04f105ae05383010ac202b469b83f11fae366201dc15504aa00ec0b5804f1ac20fbc0dc416b807600fc0aa816b1ae619441808213039905ae114816b007e006c09a8bd682d700ec01f83010a62158c0b588d10326007c1b68469194908a60aa8d7703260cca01dc03b045101661808058845300fc0aa8d730452327409a8094807700fc01d856506020d1c053825500b100ee0b58155007600fc1148135223500ee6be8d7708d23c741b280db1af60ca44e1803b16f505ae1808fd7007d0556053825502d600fc0aa83c91ac909e6053907e82d7029c0b582551aca0f2483f416b84aa05ac18085310ac6029c13c8077050109e618085310ac6029c13c828191a2013213cd19f1ada358c29885630602029c78e88d1050d05ae12a8279233e029c026830102d607b46c2416b8a6205ac147820684f3467c05380db00ee358c6b68f1d06ca0a1c19489c300762de20b5c56502d501de1c880db00ed099e68480a71a0909567f2859107350946010830e8253007409441db80de15b412a8f7b03b509360948ccc847f31a42e48c668477172462e42399bf617246f942378c16357c2ef42338602409a115c0151ae5089e2918f02843b0e1c87f8e98841f148c2ae839504960afc10d8b371ffa1b0c1b1875b043a2eea0fec4c306f907ce18085391e0107966c4801b17b507660109094832b009c654417f804200645ff416b860223420aac0271b3104c600c8550806300c46ba4127804e36aa090c0271b190416883834e813f006400e8bbc81231cc4013c091014e164c013907e812303dc2c980b9013e031c8198d4b02620a940938bb905fa0554014809108e2048461c80ef0de21072048c593017200a404f80c70262049c17e8ca11b3e0244378810482ab027c0638511044504c604f8fdd018d048632f81912236133c1df41038b92105a04fc0f70666040c0908127222e04c40aa809f20ed05562c980b90262049c08181210736445c61c816b0122055204fc0ef013e06da0aac09f2235)) (q (ReplayFast.packedGroup 6 0x29c04080d8811b00040318ce10b92363c040803480c7338400080a700c6049c2758daa80c7000467080350a66029c17e8d87202236a404d86fd19c2077a01ecf2f05a900b601a801500360d72000c03d000200b40108ce11b26018c8c8907e80c733842e48d9b01de00d400d8bd500ba338401a907f002a0a7c5bf8e2f01ea0242016c00100420c040008ce1006a036c031805d017a00b2031c03d19c22f5405a818c80ab018c24a818500aa064a01ec00100423384046834705fe072401e803e81a306140618088816b04dc14f80cd02c2104c23b815f0201028e14f82830281023600080210002028c670803f006a0434046820319c200fc8cf8137006a02d4062c01b052d02d610082d4811b338401f855b011a010c29180e4811b338405a852319c2023401f40a399c200fc01a8001014603440628da90b9236dc2b186510a6203840ae9191132e0a8c6868235084a11c412f816d0b6617041c38e791b5d0386670836c818b028c06280d199c200fc0e48d9d009a17242948da50ac61944305852f0bfa106c15185c102d9031600080a3018a057409b82a3058a38dc121829f06ca0054670803f006a464429880e10ac6194453885b304f617041c3857b064a0c9c5b6876901a1038601a80d901c204cc21e40e18352398419c8f2f074a07f206cc21903bd0316062836519c200fc01a801f073606dc1098ca300ba02ec0be830b041212b2062cce1016b007c05a8ca28147000467080350602036c1a4802d836e38f477a4001800200b406c80a319c200d41e490948147000401680d901460314670803500660f240949092818b157c670803508020f248358fa3006633840f4801d21960eec3a440a385fe338401a803301c20f2405181ed018a385c2e48e08818b00cc67080c502524332051c3c9014503861228ce1006a036c171876301c2043c0628e15072e078470e40c58026053c33c822113f600741e4824519c203145b18cd3004a0e5c2599101077d038606d814f0cf20914670803501c2038c7078e111c8208841cb84b31a3e44044fd40e383d200741c283c919a1038606d8ce10aca100407081e903ae0342070c033070a1d2470b82c71aa9036667080350066319411d80d901b6338429181ab18c638bc14f907681b3338401a8c6101b600cc06c8c5f0a3e08dc209907681b3338401a822101b60aa407581d718c5028e0518033003a33d42e48cea814700cc1c281e9003a038c674402d99c2000401a8033005a036c06b80d3019a3d04849810b048a06f401985c91c0a0c74692402d805a316c6708035003a0f246654077847a06d2016cce1006a028c1e4909500ee00cc00e83c9212600b466a40a38146317467080350066042a051cc5919c241dc0a08ce1014631842918ce1006a00cc63280e1011a318a051d0770ade0362039c109182900b61c8811e800300040168073019a424c06680330251026600e8cd680e700040168ce1019a02e46708d8700e608b2034c2eb02e605440ee869b04361c5c0824001805a000401982390132028c17f80691c7a04ee01985c9071101a603482ff1c7605ea051c33105fe38f48514099813200cc0e380990066028c10e8ce10b9238640e7838c8147026401982030a62087409d82b302fa00ac0bb814700ba028a09dc0330b9204ec09b907a827700cc6928425045241ec05d82c50066080c14f815d0546090470981991752131411e813a848307a4784844d0d6e0e1c3628eaf1cc108a60198ce1071908760198ce1043317240a540999bfa0cc40198e0d0132038470540a38176086204cc099026e424a04cd0a30132028c2de81ff0aa9028e05d8023058a017401982031c0e028c10d81d1120a04ec831815904be029209dc18105a9028e10586c3212638a4764815c81330b140198e090442082c3618e29003a333414f815d05463c242168e0680fb08f40fa400199c200b46c38099080a017467082030002360c6c2813b056605f401580a30176086427b843104be29c403e85c10676445210cc2d504be2702051cce11b0a080c0008d83014605f401582b319c2080c000853102ee051e8c881471ea610c4300413b99c2361c09d85c91b1e084e08980bb0046017484b81e307561c4c104825f0595082616981e584e6419209dcce10b92363c051c6510ac62df402e853104be29c42d985c120b20e1c6c48363065615ea04ccce1040600040168d8717a6028c0bd80990276005c8c88c9c82ef45a416a413b99c217246c78009068203d60118997017e0f6204ccce11b0e080c00080990b9215646c7409982f6338410180011b06361c5e98d850046340c2e48d8f039a19442b184250a623ea47eb8f63083e0d9c1c08241054605dc536816d04860264181911481473384101800103920bfc05140bd860202f2051c347007900b606d802d00d20c0405180bd88260a7c1b481fb0a76094c4cd85e4814700b40348ce1060204ec1f940a1860238e40348495030a19743b38f1902d210ac05e80a10146409412d402d805a0c0406d8e3d040e03d40a0402d83ca080c67080db000200b4850417b99c205ea103cce1068100060008d8283cb0c047eb81e4840306141fb41e583ca0c0410080db1c7908061a483f283cb0c047eb8ce106920d02096c0a7025a34720e7c38f048e073c361871304120ed41a641cf9c52) (ReplayFast.packedGroup 6 0xc0408982ff1e82128c212880703421f140c88c5b1c9e03646314091822600040554087811601940008057010e024401a8113015502460058289000a002406f80c7035209ac0a7408780160a2400280090a32030c1189065010e08540798b22811705f4032800100ae0c0404580911af200cc16a409180ae022c032800106020bf40488093809a00c2048c06500020242045c0050012146415980c30462419410a82570191019617f8141014a00d404582ff0a2e015c0fc8065014a00d40a081110126051c16282fd08e200846e0839103723aac0c782b302cd024e08882ff05fa0c040e0814301160f3c04940a580ca015c00282fd0012054413f80a5018e1da40a6846704d60b5c482813901c61022052c0bb000a002c00481e501be09b4139865b0272029448284f111ce060c07f415180ca02ec02b800500160024144815104e6079406f865b03fe053c2b981ad11cd054605d82ff000a0bf400480c70ed2053c13582770462398405282d509e20f5c53883b8829f02ec0e880f320c9053605d800500120fa40d44147860205040a1c0211b89024e0108dc080cb050409b81b880af015c01a806505fe0504045830102821464056805700ca044401a800b05fa00240498dc51b7637041c881431b9208840a383510e361b2c10582c502fa0c74689414788d611bc6e682d3209e12120a1c14100ca01dc0dc413f85a63f82055c3010109019602b811300ca024e02b811e80cb000428c80ad0602061a02bc0570a3202b40a0800505fa002417f80bb1cc202941c384f100ca0b140ac81711cd60d8c1ea821b0772013404986751b76008408040939ace022e0108dc280cb001402b80090176029473084f102820bf417f8093030a0194139808b07aa0ee428c80ad05fa01340dc40938016002417f816f02e239ac25e83d5047a0df202bc519015a050400280090a2e09b413880c304d6014c02b808b0302108c09f846707ba132c286819d015609a404990d081570f74286819d01561c8486841418a26145c319825482770ac414481c500a23b52088cc49003e302c0ea81108267338421d90768263338408f4129846602d2093c0130069047e0108034811f023c70f8254811f023c08980cf1816007c624408f814e044c625811f189a04a409384fb08ee400c26d8c5308d6106c0478c508253044c62441278226007c605411f822640c45d1801b1891044e6708033006903d607a8dbc821f00e400883d28217008400e8e9b19a9016e0378edb090e0e9c085850b03461d2c1f0805b1c8203540a1410b80de3b6c117814d074e036c1af845d00b50426028800b0ced013e670804e820b37640778dca8207009c6b7410184aa3582036c3ad00da123c7ef40fd99c2360c0198dfa805b008401640f599c235d40198dee81cb033c1cf81970822039428640eb86e6065c81280e5829a3c62071c27101be155204dc0d900c7018c09a81cb19c2026a070c39f0816101a06ac06f0ace14c40d2839d04b1026e1a083690661018e670813507e901360268001012201a4026800100c6074c0e5805103ae0352034c04d00d2026c06cc1350439026e0268069012f04d46708331016a0d02034c04d000201a4048c3e7011b00cc042c021030d01a6000804d00c603541a38ce101460cca031c001010101360008ce1039200d40318085009a01a41328067084e06bc18c40699aee0bfc034408580c60004042808d026a338401a808d0a62025c6b980910ca2182c2fe82b302260cb204bcce10531024667080b2811b0d1c67080350a620204131856704ca019c7f4825d058a02341c38f550e2e1a6c0a9818f02f6008c05f80a4811b17042d8408580c6000404281350002018c0428ce11af635d40468b7b03d617246c081571ae502360008ce11af600d402e853100460aac05984fd1ae6055c0f18769018e3efc87e8fbd089d0216670803501020994033842719c2040a040cce10409018e000806280d314f46bb90f7037d018e0348063026a3384115406980c600e46708131001e338412980db00722f4413180111d3e05fc111406380c6338403481351af101a601a830101b638f409a8b7a80c7338403180690036361a034cce1006a0c0406d801b16fa19cc6b94063806a2f445ec8b4f00ce008c742400180c60084000402f8176017423a82c700d100060318001005e020409d80330b92021463283c920f5021617e805d0a7641ea040c063005e006401983fe805f0004031802f0066029c17e808d0052020436780851c1a382c6a88e07058e3f1419a8387012e44fa042c02905fa0204367802f0066029c7068e0b1aa240ec04286c2811b000403180a7214500be017808101fa00cc05382fd19c2072401486cf062a02340488e0d1bfa381c73983551f890246040808d19c203f401482fd0d9e0c5401980a703d2383462e82c70e91023601482fd0d9e069c276402f8a66029c17e802f172e31740f38385011900be04080a705fa00bc02e8e9b213102368088e088103029c17d40638002018c040808d01de338401a86fd011a03bc048829f19c2006c7178bde812333840db408d99c200d401782fd011a017474d8120811b14dc2e4809105fa3c04046409199c2363a046cce1011a05746c68d8b0546091c20f8aa0811b3384090408180c6000404680ef19c200d437e8ce1006a))) (q (q (ReplayFast.packedGroup 6 0x1c2e4800319c2424c0ca4007801233840ca803300423352001cce1032a00840128007001233840ca8033199e2d8c85980030092102c20784350a1a0cdc7e4827b1ffd00ae037825703ee02a2012cce100260652003c00919c20654019802119aa00941038017001233840ca802103d241dc6698f07049e39dc05b800919c206540038025002e00ac12780a70042009c01783bf07f60e5c03a843f191100ae0108c0e804b33848508194800f00246708195002600cc012800700c202245b44025801233840ca801300662da40048ce1032a00cc00b8073001233840ca802b004a07a4019804319ee33bc66e812b1901010e670819500421724666400799c2065400c8033000d00ae00c800900660034003c007176d0036030800c802f338403283408013005c0f88008802f0954004400f85f2019407b4009802e080c67082f9010603dc004802b001d005e00b8dc5002e338402c402b804200aa00bcce1002e021c0dc402b85f201ec01a4017802e076c01581b8807715b40d7805a8057070c2b6802b0612076c00b81b88057076c0218017802e02d400b8231015e03941c183db1e69005e01581db00be15b401581db196a005c5f383090075005e01581db002e017c65a4003800601a2006c003001902be00180ea8157000c070402d800600b2052c00302e9028e001899e8143000c6af409f80061172048c0030df90226001830680fb000c34040658006019203dc0030ce500ae0ed806f00f5003e007802b1a8901ee10b80778b9201c66e68ce10155015e02b8c5480a3094414c402f83b241fa013c0030121003e6dd800f014e01ec6e2400f9b76029c6e2800f00c2085c172400f8796000c5f182fd004e003c5c58673060e0b8403c80f71b920a6c038402780520ba200fc2551ac9002e6708d92800f172404f400399c2036c06690bf010a035c07780031a8a007c0058007000603bc04283570055002e2e480030016033404280070206007465c40078b92007c0288085000e0a7475e8003019a009c65c4007803e001c10b400b805e007a001c0ef19c2033400f800b00a21a2409080330006001c2e4810a805f159c084401f810a007a013c01717d1007e017801f01de009c06b807d1a8900be013801f01de00bc5f180cd002e32ba017c01f01de009c06d8051001600bc08281cd05c900be06b801f01de009c6a28dbb01a6344c03b8dc90142022c238808900a202940178dcd0aba1af2050c0cd01e206e203bc01f01de009c06b8dbb1a8a01dc15b8d628113009c06683a0803f009c06d80cd010a32d400f8dc48077007401d408584aa0a7409d4027819a036c6708001088e009c01980010b92007482a40278002338406680db00a2002c0138d791afe0734059408381ee00c40dc4005800a3514076802a80fb3384015cd63005603dc03d8dbb00ee37241bc807d05c901ee2e48fdd1b99015603b8dc8805737046b1808b005604441e7801d141203dc0dc8d13190a0094041800c805717246e6802b177236ea015c08b1b82358c0428dcb05420e3c38987170e3638cc34d86cb2116344c069802b056605f41628153043e08340c78be3048604bc092805d08620154380850907b601ea042c5c91b9a358c03b810d1b9101e62b78ce101ee06e41a48dc500f236ec0aa82e480f3358c0dc80770062351203bc1b100ee344c8c881b880ef01dc11081b101ee06e417c8065026e057408882c50546064410586c30d921d5434e839302a63704255808a80ef06c406681b880db17c42f0406b80423592008c05d017a036c0328010808b00ec0538d6480870f4c087806a800b265c291855d044a02c409f863d000a011413b810700f2010a022c58f0b120f7c7c04005847a157435e82ad05a6056c11e877d04aa352c05880b90066157431e81f501ce18ac036837b04e209f476b8eff000a397c022406d8bea18aa035c01716a101a60dd8236802332c40088b8c80bf37140ea8059804200ea02ac065015e0512018c03101460154018c03100d608c4791403180ee01a4058805f00020a7c044805900da0214018405f830a017c06580a102d2123c044c0cb05da061402f829f1e5e02ec20a90250111028609b8165014102ee0658f2f01f60a24231804a8143032c02f818502d20284776819b053e0842050ce4b00d200d4050802105cd01de14f805f030a01dc04482751e6101de02f8185019602ec0b487751e5e12ec24d850501f6118c1be80772322051205dc0cb051203ec79784630516017c08b8145001201940b180d100ee3dbc18d406b830a352c167806b0232139c24d84bd04623cc2050c06904a9015606780a100a902ae0108d70814b048c088409180121282045cdc3004233846b34087814602d2034c29b022a452a032c0091c790036006800999c20022022c0350042011202bc0571b9e0e546ea4057872e0e446eb404584d20bf417f83bd0222370c02281890fd10026180800505fa002402b80650002022c043806901763a2c12b804d006200cc005800904da0b54063826b029e0a2a034c2ff0a2e07e404882fd0602044c17f86d909460a8c0cf87c5014a0c0417e82ff184e34a4693816b00d234aa052c11306020bf40c8823e812300d40488021022600d417f851703f20c04052826f1a390296180811305fe3d0425180a518ba06440cf87c4814b) (ReplayFast.packedGroup 5 0x440048ce1002a003c00c8021006a0194062401f8046019c29d81390a32095c05f8f7b00a5006e1a3809b00110066004800f19c200642e48021171100660038ce108790046003801900223384049810080333384008803501220202008c0070362095404680058022001403b4011800e050a002c019000e00446e481b1000a3712008c1b1003615bc00c80830021006e0048dbb003306c40254011800e371402a8d448017002c670825500322e34009801e8017000400381c90016004200cc0070016006c0e4801880373f946e08ce100d5006600080119bd6172407a400b800e004400c8021001500662e48011003200846708bb91b3500660988011800e37cc00485c901f9000e03382cf1fd2000c29d85190159003e5dc8112800f001c0158010800f003c003808500f1003e0038019010a3722003c021000e338401a4007814e003c003804d0021003e042800f0022021400d818b0115006e1a38042802300441d1803a8023021401680010066029c0248dd10022006c5f24011814e00040088001026633840538dd5049600646e985b707ce011484d822100fe1b0c3608e99070e015c3ad8e9706c607bc03885770b3900b601980a7000e0c046ed8ce1005900ce0428033003200f403c8dc8807b0004003803d19c2010201ec03d0066021400c8007009e07a46f18de50b6e03a4099813d016a017405e403d800e3784019cce1004200fa00cc03b016a00640038137053e104c01e40198aba0c0400c8eeb0a4a18f414e806d0145006600c919f014e13ec05c40198032011c01981f300a22f8c06e808b000e36ec007808f233e083c6e5404780a207cc003804680a307cc0108035001e00d4003800117a20194028404f800e36ea018c021003a00c2025c00f023d012600380a71bb600046e0403b800e338401d4031829600c466a404399c2010a023cd63000235ca021c007010e00ee12a8333000206e2015c007014e0132003c02b003a0f9c00380970005001e0038347010d00ae6708007068e029c0158087017100ae09a8ce1006a019c05e8340800f010c2b6806f1db6121c1fc8009009e02ac0038e41005600940b080b5044e0282015c0d5001200940d781c9014e00ec01540438086002467081c9014e0c04024803f0ace011a024c08707f5010e053804319c2364404c808700870024027856d00de3b6c02181fb02ba058405a8129013e012c04e8faa80870024012809b00de33840538035008602f4012404399c206bc6c8403780c60092015c03700f900966708025023600ac01a402f805201f2015c01d000500960018ce1003a02e2003c50b02f211f4060802a8007)) (q (ReplayFast.packedGroup 4 0x260018011014a001c005801518ba001c0088009002a002c705800319c2003c70680130a5a147c3668dfd025a0fc400c82a48027001c00a800b0026382400880091c16093c0078ce11b0e000c7039113070e0e5429b8dfd0ada01bc01781b306c20524671401380221324001400b80060044052800b00220024001800f002a004c0448436802700440308011001233840078218801733840934003802200246708003006a002c00780150026172463280171c0a0bfc2b6863b1c2607a400d80251c32464423d84251a49005e0088009001e000c00a80130b923194670803500160d1c00e8031002d007600a801119c20f3c0a5838d004e3492009c0070006005462e8011002637f4004800f1c1a338401a800b006e026c0ae8e0b003a0a8c1cb8615203900760038011002a004c6fe8f1f058a06cc6a8800318ba002400580251c1646441cb824f1ce23472009c0070006005462e80110012003c1a38019002e3d040094019800e00540088009001e383413182491c160a8c07c4013800e000c00a8c5d180a0d4438b869b002200240078ce1006a0074126813723220b147d08d1c8007000c01c800b00223384009817b026a00fa00bcce10549000e00380110012000c0078015173e17245cb400399c2019400b8095003e000c1f24015800e) (ReplayFast.packedGroup 1 0x8085000a338412a80010096358a000c0010016001c0088ce10006002408e8035214600440018029001a001c0088ce10006002408e83310069))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27133 : (runProg 6 (evenMask 217) (s27133,get4 s27133 0) p27133).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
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
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 54] [63] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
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
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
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
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h50 h57 h88 h89 h98 h122 h123
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u24 := (R u88 Z1201 88)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u95 := (R u96 (R u88 Z1645 88) 96)
  have u94 := (R u96 (R u88 Z1649 88) 96)
  have u92 := (R u96 (R u88 Z1652 88) 96)
  have u80 := (R u96 (R u88 Z1655 88) 96)
  have u128 := (R u96 (R u88 Z1656 88) 96)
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
  have good : Claims4 f s27133 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z4604,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1039 u92 92),Z5373,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2143,Z7009,Z2143,Z2143⟩,⟨(R u123 (R Z3049 u121 121) 123),(R Z7743 u98 98),(R u123 (R Z3049 u121 121) 123),(R u123 (R Z3049 u121 121) 123)⟩⟩,⟨⟨Z282,Z4842,Z282,Z282⟩,⟨(R u89 Z1283 89),Z5493,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨Z2328,Z7187,Z2328,Z2328⟩,Z3394⟩,⟨⟨(R Z510 u66 66),Z4973,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5760,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2472 112),Z7308,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3639⟩,⟨⟨Z695,Z5167,Z695,Z695⟩,⟨(R Z1973 u98 98),Z6798,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2768,Z7511,Z2768,Z2768⟩,Z3877⟩⟩,⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z4744,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨Z1102,Z5397,Z1102,Z1102⟩,⟨Z2198,Z7055,Z2198,Z2198⟩,⟨Z3141,Z7798,Z3141,Z3141⟩⟩,⟨⟨Z343,Z4897,Z343,Z343⟩,⟨(R u122 Z1353 122),Z5545,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨Z2345,Z7207,Z2345,Z2345⟩,Z3451⟩,⟨⟨Z556,Z5013,Z556,Z556⟩,⟨Z1815,(R Z6063 u98 98),Z1815,Z1815⟩,⟨(R u113 Z2552 113),(R Z7357 u98 98),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3677⟩,⟨⟨(R Z772 u80 80),Z5212,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z2009,Z6887,Z2009,Z2009⟩,⟨(R (R Z2813 u51 51) u53 53),Z7541,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z4032⟩⟩,⟨⟨⟨(R u2 Z157 2),Z4786,(R u2 Z157 2),(R u2 Z157 2)⟩,⟨(R Z1146 u94 94),Z5436,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u123 Z2235 123),Z7089,(R u123 Z2235 123),(R u123 Z2235 123)⟩,(R u122 Z3201 122)⟩,⟨⟨(R u88 Z389 88),Z4930,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R u32 Z1430 32),Z5603,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2378 112),Z7231,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3517⟩,⟨⟨(R Z613 u80 80),Z5080,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1868 u98 98),(R Z6533 u98 98),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R (R Z2649 u50 50) u51 51),Z7407,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3758⟩,⟨⟨(R Z931 u81 81),Z5271,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z2028,Z6918,Z2028,Z2028⟩,⟨(R u88 Z2873 88),(R Z7588 u98 98),(R u88 Z2873 88),(R u88 Z2873 88)⟩,Z4192⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4812,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1186,Z5465,Z1186,Z1186⟩,⟨(R u112 Z2280 112),(R Z7132 u98 98),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3320⟩,⟨⟨Z471,Z4946,Z471,Z471⟩,⟨(R u32 Z1532 32),Z5633,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2428 112),Z7266,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3572⟩,⟨⟨Z656,Z5118,Z656,Z656⟩,⟨Z1923,Z6751,Z1923,Z1923⟩,⟨(R u113 Z2714 113),Z7489,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3824⟩,⟨⟨(R Z988 u81 81),Z5331,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u112 Z2071 112),Z6958,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u122 (R Z2994 u121 121) 122),(R Z7646 u98 98),(R u122 (R Z2994 u121 121) 122),(R u122 (R Z2994 u121 121) 122)⟩,Z4352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4688,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5377,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R Z2162 u58 58),Z7039,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R Z3077 u59 59),(R Z7749 u98 98),(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨(R Z295 u66 66),Z4851,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R (R u89 (R Z1304 u81 81) 89) u121 121),Z5511,(R (R u89 (R Z1304 u81 81) 89) u121 121),(R (R u89 (R Z1304 u81 81) 89) u121 121)⟩,⟨Z2333,(R Z7192 u98 98),Z2333,Z2333⟩,Z3427⟩,⟨⟨Z522,Z4977,Z522,Z522⟩,⟨(R u2 Z1730 2),Z5778,(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u112 Z2478 112),Z7313,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3647⟩,⟨⟨(R (R Z720 u80 80) u94 94),Z5173,(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,⟨Z1978,Z6805,Z1978,Z1978⟩,⟨Z2782,(R Z7525 u98 98),Z2782,Z2782⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4753,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1116 u24 24),Z5411,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2217,Z7060,Z2217,Z2217⟩,(R Z3152 u121 121)⟩,⟨⟨Z349,Z4909,Z349,Z349⟩,⟨(R (R Z1382 u25 25) u59 59),Z5552,(R (R Z1382 u25 25) u59 59),(R (R Z1382 u25 25) u59 59)⟩,⟨(R u48 Z2349 48),Z7211,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3456⟩,⟨⟨Z561,Z5030,Z561,Z561⟩,⟨Z1822,(R Z6195 u98 98),Z1822,Z1822⟩,⟨(R u113 Z2602 113),Z7363,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3703⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5227,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z2015,Z6901,Z2015,Z2015⟩,⟨Z2827,Z7547,Z2827,Z2827⟩,Z4068⟩⟩,⟨⟨⟨Z161,Z4792,Z161,Z161⟩,⟨Z1162,Z5443,Z1162,Z1162⟩,⟨(R u48 Z2247 48),(R Z7097 u98 98),(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R Z3232 u59 59)⟩,⟨⟨(R u65 Z434 65),Z4934,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1488 u25 25),Z5610,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨(R u112 Z2388 112),(R Z7248 u98 98),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3524⟩,⟨⟨Z618,Z5091,Z618,Z618⟩,⟨Z1873,(R Z6555 u98 98),Z1873,Z1873⟩,⟨Z2668,Z7428,Z2668,Z2668⟩,Z3762⟩,⟨⟨Z936,Z5301,Z936,Z936⟩,⟨(R u48 Z2039 48),(R Z6936 u98 98),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u57 (R u49 Z2910 49) 57),(R Z7592 u98 98),(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩,Z4264⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4817,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1200 u95 95),Z5473,(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨(R u112 Z2287 112),Z7144,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3331⟩,⟨⟨Z478,Z4950,Z478,Z478⟩,⟨(R u32 Z1576 32),Z5646,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2432 112),Z7272,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3591⟩,⟨⟨Z666,Z5132,Z666,Z666⟩,⟨Z1937,Z6757,Z1937,Z1937⟩,⟨(R u113 Z2724 113),Z7494,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3831⟩,⟨⟨Z993,Z5340,Z993,Z993⟩,⟨Z2084,Z6970,Z2084,Z2084⟩,⟨(R u123 Z3030 123),Z7652,(R u123 Z3030 123),(R u123 Z3030 123)⟩,Z4392⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z4735,(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨Z1082,Z5383,Z1082,Z1082⟩,⟨Z2169,Z7044,Z2169,Z2169⟩,⟨(R u57 Z3106 57),(R Z7755 u98 98),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z300,Z4862,Z300,Z300⟩,⟨Z1324,Z5520,Z1324,Z1324⟩,⟨Z2337,Z7196,Z2337,Z2337⟩,Z3433⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4992,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5822,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2507 113),Z7319,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3661⟩,⟨⟨Z735,Z5192,Z735,Z735⟩,⟨Z1990,(R Z6819 u98 98),Z1990,Z1990⟩,⟨Z2786,Z7531,Z2786,Z2786⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4760,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1124 88),Z5422,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u123 Z2225 123),(R Z7072 u98 98),(R u123 Z2225 123),(R u123 Z2225 123)⟩,(R Z3157 u121 121)⟩,⟨⟨Z353,Z4922,Z353,Z353⟩,⟨(R u123 (R u89 Z1401 89) 123),Z5571,(R u123 (R u89 Z1401 89) 123),(R u123 (R u89 Z1401 89) 123)⟩,⟨(R u48 Z2360 48),Z7218,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3489⟩,⟨⟨Z565,Z5055,Z565,Z565⟩,⟨Z1851,(R Z6361 u98 98),Z1851,Z1851⟩,⟨(R u123 (R u113 Z2612 113) 123),Z7398,(R u123 (R u113 Z2612 113) 123),(R u123 (R u113 Z2612 113) 123)⟩,Z3708⟩,⟨⟨Z883,Z5238,Z883,Z883⟩,⟨Z2019,(R Z6907 u98 98),Z2019,Z2019⟩,⟨Z2836,Z7553,Z2836,Z2836⟩,Z4128⟩⟩,⟨⟨⟨Z186,Z4799,Z186,Z186⟩,⟨(R Z1169 u24 24),Z5447,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u48 Z2255 48),Z7101,(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R u123 Z3248 123)⟩,⟨⟨(R u65 Z443 65),Z4938,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u89 Z1510 89),Z5618,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u48 Z2402 48),(R Z7252 u98 98),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3530⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5096,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6718,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2674,(R Z7446 u98 98),Z2674,Z2674⟩,Z3794⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5318,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u48 Z2048 48),Z6947,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u122 Z2985 122),Z7599,(R u122 Z2985 122),(R u122 Z2985 122)⟩,Z4288⟩⟩,⟨⟨⟨Z244,Z4828,Z244,Z244⟩,⟨(R u96 (R u88 Z1236 88) 96),Z5477,(R u96 (R u88 Z1236 88) 96),(R u96 (R u88 Z1236 88) 96)⟩,⟨Z2313,Z7176,Z2313,Z2313⟩,Z3339⟩,⟨⟨Z491,Z4956,Z491,Z491⟩,⟨(R u32 Z1582 32),Z5673,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2436 112),Z7282,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3615⟩,⟨⟨Z670,Z5143,Z670,Z670⟩,⟨Z1953,(R Z6769 u98 98),Z1953,Z1953⟩,⟨Z2750,Z7500,Z2750,Z2750⟩,Z3860⟩,⟨⟨(R u88 Z1016 88),Z5346,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6981,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u123 Z3034 123),(R Z7733 u98 98),(R u123 Z3034 123),(R u123 Z3034 123)⟩,Z4452⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z4739,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨(R Z1094 u81 81),Z5390,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R Z2184 u98 98),Z7048,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z3121,(R Z7765 u98 98),Z3121,Z3121⟩⟩,⟨⟨Z320,Z4876,Z320,Z320⟩,⟨(R Z1333 u58 58),Z5537,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨Z2341,Z7202,Z2341,Z2341⟩,Z3445⟩,⟨⟨Z546,Z4996,Z546,Z546⟩,⟨Z1796,Z5846,Z1796,Z1796⟩,⟨(R u113 Z2516 113),(R Z7353 u98 98),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3668⟩,⟨⟨Z749,Z5200,Z749,Z749⟩,⟨Z1998,(R Z6842 u98 98),Z1998,Z1998⟩,⟨Z2807,Z7535,Z2807,Z2807⟩,Z4012⟩⟩,⟨⟨⟨Z141,Z4767,Z141,Z141⟩,⟨Z1131,Z5431,Z1131,Z1131⟩,⟨(R u123 Z2229 123),(R Z7085 u98 98),(R u123 Z2229 123),(R u123 Z2229 123)⟩,Z3182⟩,⟨⟨(R Z379 u24 24),Z4926,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u32 Z1419 32),Z5592,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2364 48),Z7226,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3503⟩,⟨⟨Z593,Z5071,Z593,Z593⟩,⟨Z1864,Z6377,Z1864,Z1864⟩,⟨(R u123 (R u113 Z2616 113) 123),Z7403,(R u123 (R u113 Z2616 113) 123),(R u123 (R u113 Z2616 113) 123)⟩,Z3716⟩,⟨⟨Z920,Z5256,Z920,Z920⟩,⟨Z2024,Z6911,Z2024,Z2024⟩,⟨(R Z2865 u24 24),Z7563,(R Z2865 u24 24),(R Z2865 u24 24)⟩,Z4164⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4804,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u88 Z1178 88),Z5457,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u112 Z2273 112),(R Z7128 u98 98),(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u65 Z450 65),Z4942,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1521 32),Z5625,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2407 48),Z7258,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3540⟩,⟨⟨Z647,Z5106,Z647,Z647⟩,⟨Z1918,Z6734,Z1918,Z1918⟩,⟨Z2678,(R Z7452 u98 98),Z2678,Z2678⟩,Z3816⟩,⟨⟨(R Z983 u81 81),Z5322,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u112 Z2064 112),Z6952,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u122 Z2990 122),Z7614,(R u122 Z2990 122),(R u122 Z2990 122)⟩,Z4332⟩⟩,⟨⟨⟨Z261,Z4833,Z261,Z261⟩,⟨(R u96 (R u88 Z1244 88) 96),Z5483,(R u96 (R u88 Z1244 88) 96),(R u96 (R u88 Z1244 88) 96)⟩,⟨Z2318,Z7181,Z2318,Z2318⟩,Z3388⟩,⟨⟨Z504,Z4969,Z504,Z504⟩,⟨(R u32 Z1638 32),Z5718,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2463 48),Z7293,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3620⟩,⟨⟨Z688,Z5159,Z688,Z688⟩,⟨Z1960,Z6793,Z1960,Z1960⟩,⟨(R (R Z2757 u50 50) u53 53),Z7505,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3873⟩,⟨⟨(R u88 Z1022 88),Z5357,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R Z2134 u121 121),(R Z6995 u98 98),(R Z2134 u121 121),(R Z2134 u121 121)⟩,⟨(R u123 Z3045 123),(R Z7737 u98 98),(R u123 Z3045 123),(R u123 Z3045 123)⟩,Z4568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4632,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1042,Z5374,Z1042,Z1042⟩,⟨Z2145,Z7011,Z2145,Z2145⟩,⟨(R u123 (R Z3051 u121 121) 123),(R Z7744 u98 98),(R u123 (R Z3051 u121 121) 123),(R u123 (R Z3051 u121 121) 123)⟩⟩,⟨⟨Z283,Z4847,Z283,Z283⟩,⟨(R u89 Z1286 89),Z5497,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨Z2329,Z7188,Z2329,Z2329⟩,Z3395⟩,⟨⟨Z512,Z4974,Z512,Z512⟩,⟨Z1723,Z5768,Z1723,Z1723⟩,⟨(R u112 Z2473 112),(R Z7310 u98 98),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3642⟩,⟨⟨Z697,Z5170,Z697,Z697⟩,⟨(R Z1975 u98 98),Z6799,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2774,(R Z7522 u98 98),Z2774,Z2774⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4745,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1105,Z5398,Z1105,Z1105⟩,⟨Z2202,Z7056,Z2202,Z2202⟩,Z3145⟩,⟨⟨Z344,Z4903,Z344,Z344⟩,⟨Z1360,Z5546,Z1360,Z1360⟩,⟨Z2346,Z7208,Z2346,Z2346⟩,Z3452⟩,⟨⟨Z557,Z5014,Z557,Z557⟩,⟨Z1817,Z6081,Z1817,Z1817⟩,⟨(R u122 (R u113 Z2553 113) 122),(R Z7358 u98 98),(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩,Z3688⟩,⟨⟨(R (R Z773 u80 80) u95 95),Z5215,(R (R Z773 u80 80) u95 95),(R (R Z773 u80 80) u95 95)⟩,⟨Z2010,Z6888,Z2010,Z2010⟩,⟨Z2815,Z7542,Z2815,Z2815⟩,Z4044⟩⟩,⟨⟨⟨Z158,Z4789,Z158,Z158⟩,⟨Z1148,Z5437,Z1148,Z1148⟩,⟨Z2237,Z7090,Z2237,Z2237⟩,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨(R u88 Z391 88),Z4931,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u32 Z1432 32),Z5607,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2385 112),Z7232,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3519⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z5083,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1869,(R Z6535 u98 98),Z1869,Z1869⟩,⟨(R (R Z2651 u50 50) u51 51),Z7410,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3759⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5274,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z2029,(R Z6922 u98 98),Z2029,Z2029⟩,⟨(R u88 Z2876 88),(R Z7589 u98 98),(R u88 Z2876 88),(R u88 Z2876 88)⟩,Z4204⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4813,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1187,Z5466,Z1187,Z1187⟩,⟨(R u112 Z2281 112),(R Z7133 u98 98),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3322⟩,⟨⟨Z472,Z4947,Z472,Z472⟩,⟨(R u32 Z1533 32),Z5637,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2429 112),Z7267,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3575⟩,⟨⟨Z658,Z5119,Z658,Z658⟩,⟨Z1924,(R Z6754 u98 98),Z1924,Z1924⟩,⟨(R u113 Z2718 113),(R Z7491 u98 98),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3825⟩,⟨⟨Z989,Z5333,Z989,Z989⟩,⟨(R u112 Z2073 112),(R Z6961 u98 98),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u122 (R Z2995 u121 121) 122),(R Z7647 u98 98),(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩,Z4364⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4696,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5379,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u122 Z2165 122),Z7040,(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨(R u123 (R u122 Z3080 122) 123),(R Z7750 u98 98),(R u123 (R u122 Z3080 122) 123),(R u123 (R u122 Z3080 122) 123)⟩⟩,⟨⟨(R Z296 u66 66),Z4854,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R (R u89 (R Z1305 u81 81) 89) u121 121),Z5512,(R (R u89 (R Z1305 u81 81) 89) u121 121),(R (R u89 (R Z1305 u81 81) 89) u121 121)⟩,⟨Z2334,Z7193,Z2334,Z2334⟩,Z3428⟩,⟨⟨Z531,Z4978,Z531,Z531⟩,⟨(R (R Z1733 u33 33) u50 50),Z5797,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2481 112),Z7314,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3649⟩,⟨⟨(R (R Z721 u80 80) u94 94),Z5181,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨Z1980,(R Z6808 u98 98),Z1980,Z1980⟩,⟨Z2783,(R Z7526 u98 98),Z2783,Z2783⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4755,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1117 u24 24),Z5418,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u123 Z2218 123),Z7061,(R u123 Z2218 123),(R u123 Z2218 123)⟩,(R Z3153 u121 121)⟩,⟨⟨Z350,Z4911,Z350,Z350⟩,⟨(R (R Z1383 u25 25) u59 59),Z5558,(R (R Z1383 u25 25) u59 59),(R (R Z1383 u25 25) u59 59)⟩,⟨(R u48 Z2350 48),Z7214,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3458⟩,⟨⟨Z562,Z5036,Z562,Z562⟩,⟨Z1828,Z6349,Z1828,Z1828⟩,⟨(R u123 (R u113 Z2603 113) 123),Z7366,(R u123 (R u113 Z2603 113) 123),(R u123 (R u113 Z2603 113) 123)⟩,Z3704⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5228,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z2016,Z6903,Z2016,Z2016⟩,⟨Z2833,Z7548,Z2833,Z2833⟩,Z4084⟩⟩,⟨⟨⟨Z172,Z4793,Z172,Z172⟩,⟨Z1164,Z5444,Z1164,Z1164⟩,⟨(R u48 Z2248 48),Z7098,(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R Z3234 u59 59)⟩,⟨⟨(R u65 Z437 65),Z4935,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1489 u25 25),Z5611,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u112 Z2389 112),(R Z7249 u98 98),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3525⟩,⟨⟨Z628,Z5093,Z628,Z628⟩,⟨(R (R Z1892 u33 33) u53 53),Z6603,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2670,Z7429,Z2670,Z2670⟩,Z3763⟩,⟨⟨Z941,Z5315,Z941,Z941⟩,⟨(R u48 Z2041 48),Z6937,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R (R u57 (R Z2916 u25 25) 57) u58 58) u59 59),(R Z7593 u98 98),(R (R (R u57 (R Z2916 u25 25) 57) u58 58) u59 59),(R (R (R u57 (R Z2916 u25 25) 57) u58 58) u59 59)⟩,Z4268⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4819,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u96 (R u88 Z1229 88) 96),Z5474,(R u96 (R u88 Z1229 88) 96),(R u96 (R u88 Z1229 88) 96)⟩,⟨Z2295,Z7173,Z2295,Z2295⟩,Z3333⟩,⟨⟨(R u2 Z479 2),Z4951,(R u2 Z479 2),(R u2 Z479 2)⟩,⟨(R u32 Z1577 32),Z5663,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2433 112),Z7273,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3594⟩,⟨⟨Z667,Z5136,Z667,Z667⟩,⟨Z1946,Z6758,Z1946,Z1946⟩,⟨(R u113 Z2725 113),Z7495,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3833⟩,⟨⟨Z999,Z5342,Z999,Z999⟩,⟨(R u57 Z2086 57),(R Z6972 u98 98),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u123 Z3031 123),Z7653,(R u123 Z3031 123),(R u123 Z3031 123)⟩,Z4432⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z4736,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨(R Z1089 u81 81),Z5384,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R u122 Z2172 122),Z7045,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨Z3108,(R Z7758 u98 98),Z3108,Z3108⟩⟩,⟨⟨Z308,Z4867,Z308,Z308⟩,⟨(R Z1328 u25 25),Z5522,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨Z2338,Z7197,Z2338,Z2338⟩,Z3434⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4993,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5831,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2509 113),(R Z7322 u98 98),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3663⟩,⟨⟨Z738,Z5194,Z738,Z738⟩,⟨Z1991,(R Z6839 u98 98),Z1991,Z1991⟩,⟨Z2787,Z7532,Z2787,Z2787⟩,Z3976⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4761,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1125 88),Z5423,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2226,Z7073,Z2226,Z2226⟩,Z3158⟩,⟨⟨Z360,Z4923,Z360,Z360⟩,⟨(R u123 (R u89 Z1402 89) 123),Z5588,(R u123 (R u89 Z1402 89) 123),(R u123 (R u89 Z1402 89) 123)⟩,⟨(R u48 Z2361 48),Z7219,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3498⟩,⟨⟨Z567,Z5061,Z567,Z567⟩,⟨Z1853,(R Z6363 u98 98),Z1853,Z1853⟩,⟨(R u113 Z2613 113),Z7399,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3710⟩,⟨⟨Z894,Z5248,Z894,Z894⟩,⟨Z2020,Z6908,Z2020,Z2020⟩,⟨Z2839,Z7556,Z2839,Z2839⟩,Z4132⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4801,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R Z1173 u24 24),Z5452,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u48 Z2260 48),Z7102,(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R u123 Z3249 123)⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z4939,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨(R u89 Z1511 89),Z5619,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u48 Z2403 48),(R Z7253 u98 98),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3531⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5097,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1899,(R Z6721 u98 98),Z1899,Z1899⟩,⟨Z2675,(R Z7447 u98 98),Z2675,Z2675⟩,Z3799⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5319,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u48 Z2050 48),(R Z6949 u98 98),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u122 Z2986 122),Z7600,(R u122 Z2986 122),(R u122 Z2986 122)⟩,Z4308⟩⟩,⟨⟨⟨Z247,Z4829,Z247,Z247⟩,⟨(R u96 (R u88 Z1238 88) 96),Z5480,(R u96 (R u88 Z1238 88) 96),(R u96 (R u88 Z1238 88) 96)⟩,⟨Z2314,(R Z7178 u98 98),Z2314,Z2314⟩,Z3341⟩,⟨⟨Z497,Z4960,Z497,Z497⟩,⟨(R u32 Z1627 32),Z5679,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2437 112),Z7283,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3616⟩,⟨⟨Z671,Z5150,Z671,Z671⟩,⟨Z1954,Z6779,Z1954,Z1954⟩,⟨Z2754,(R Z7502 u98 98),Z2754,Z2754⟩,Z3861⟩,⟨⟨Z1018,Z5353,Z1018,Z1018⟩,⟨Z2110,(R Z6992 u98 98),Z2110,Z2110⟩,⟨(R u123 Z3035 123),(R Z7734 u98 98),(R u123 Z3035 123),(R u123 Z3035 123)⟩,Z4468⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z4741,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨Z1095,Z5391,Z1095,Z1095⟩,⟨Z2189,Z7049,Z2189,Z2189⟩,⟨(R u57 Z3124 57),Z7769,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4878,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u89 Z1341 89),Z5542,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨Z2342,Z7203,Z2342,Z2342⟩,Z3446⟩,⟨⟨Z548,Z5000,Z548,Z548⟩,⟨Z1798,Z5973,Z1798,Z1798⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),(R Z7354 u98 98),(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩,Z3670⟩,⟨⟨Z761,Z5202,Z761,Z761⟩,⟨Z2004,(R Z6843 u98 98),Z2004,Z2004⟩,⟨(R (R Z2808 u51 51) u53 53),Z7538,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,Z4016⟩⟩,⟨⟨⟨(R u2 Z152 2),Z4768,(R u2 Z152 2),(R u2 Z152 2)⟩,⟨(R u88 Z1133 88),Z5432,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2230,Z7086,Z2230,Z2230⟩,(R Z3184 u58 58)⟩,⟨⟨Z380,Z4927,Z380,Z380⟩,⟨(R u32 Z1424 32),Z5597,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2375 112),(R Z7228 u98 98),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3505⟩,⟨⟨Z600,Z5073,Z600,Z600⟩,⟨(R Z1865 u98 98),Z6381,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u113 Z2617 113),Z7404,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3733⟩,⟨⟨Z922,Z5268,Z922,Z922⟩,⟨Z2025,Z6912,Z2025,Z2025⟩,⟨(R Z2866 u24 24),(R Z7568 u98 98),(R Z2866 u24 24),(R Z2866 u24 24)⟩,Z4168⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4805,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u88 Z1180 88),Z5458,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u112 Z2274 112),(R Z7129 u98 98),(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z4943,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u32 Z1522 32),Z5626,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2408 48),Z7261,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3564⟩,⟨⟨Z651,Z5109,Z651,Z651⟩,⟨Z1919,(R Z6738 u98 98),Z1919,Z1919⟩,⟨(R u113 Z2708 113),Z7453,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3820⟩,⟨⟨(R Z984 u81 81),Z5326,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u112 Z2065 112),Z6953,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u122 Z2991 122),(R Z7643 u98 98),(R u122 Z2991 122),(R u122 Z2991 122)⟩,Z4336⟩⟩,⟨⟨⟨Z262,Z4837,Z262,Z262⟩,⟨(R u96 (R u88 Z1245 88) 96),Z5487,(R u96 (R u88 Z1245 88) 96),(R u96 (R u88 Z1245 88) 96)⟩,⟨Z2319,Z7182,Z2319,Z2319⟩,Z3390⟩,⟨⟨(R Z506 u66 66),Z4970,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u32 (R Z1642 u24 24) 32),Z5725,(R u32 (R Z1642 u24 24) 32),(R u32 (R Z1642 u24 24) 32)⟩,⟨(R u48 Z2465 48),(R Z7297 u98 98),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3632⟩,⟨⟨Z692,Z5160,Z692,Z692⟩,⟨Z1966,Z6794,Z1966,Z1966⟩,⟨(R Z2758 u53 53),Z7506,(R Z2758 u53 53),(R Z2758 u53 53)⟩,Z3874⟩,⟨⟨(R u88 Z1027 88),Z5362,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R Z2135 u121 121),(R Z6996 u98 98),(R Z2135 u121 121),(R Z2135 u121 121)⟩,⟨(R u123 (R Z3046 u121 121) 123),(R Z7740 u98 98),(R u123 (R Z3046 u121 121) 123),(R u123 (R Z3046 u121 121) 123)⟩,Z4584⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4644,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1044,Z5375,Z1044,Z1044⟩,⟨Z2158,Z7018,Z2158,Z2158⟩,⟨Z3052,(R Z7747 u98 98),Z3052,Z3052⟩⟩,⟨⟨Z293,Z4848,Z293,Z293⟩,⟨(R u89 Z1292 89),Z5498,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨Z2330,Z7189,Z2330,Z2330⟩,Z3397⟩,⟨⟨Z518,Z4975,Z518,Z518⟩,⟨(R u2 Z1725 2),Z5773,(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨(R u112 Z2474 112),Z7311,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3644⟩,⟨⟨Z702,Z5171,Z702,Z702⟩,⟨(R Z1976 u98 98),Z6800,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2777,(R Z7523 u98 98),Z2777,Z2777⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4751,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1112,Z5402,Z1112,Z1112⟩,⟨Z2204,(R Z7058 u98 98),Z2204,Z2204⟩,Z3146⟩,⟨⟨Z347,Z4904,Z347,Z347⟩,⟨Z1368,Z5548,Z1368,Z1368⟩,⟨Z2347,Z7209,Z2347,Z2347⟩,Z3454⟩,⟨⟨Z559,Z5015,Z559,Z559⟩,⟨Z1818,(R Z6131 u98 98),Z1818,Z1818⟩,⟨(R u113 Z2555 113),(R Z7361 u98 98),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3699⟩,⟨⟨(R (R Z774 u80 80) u95 95),Z5220,(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,⟨Z2013,(R Z6891 u98 98),Z2013,Z2013⟩,⟨Z2816,Z7545,Z2816,Z2816⟩,Z4056⟩⟩,⟨⟨⟨Z159,Z4790,Z159,Z159⟩,⟨Z1160,Z5438,Z1160,Z1160⟩,⟨Z2242,Z7091,Z2242,Z2242⟩,Z3211⟩,⟨⟨Z392,Z4932,Z392,Z392⟩,⟨Z1466,Z5608,Z1466,Z1466⟩,⟨(R u112 Z2386 112),Z7234,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3521⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z5088,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R Z1870 u98 98),(R Z6547 u98 98),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7413 u98 98),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3760⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5277,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u48 Z2032 48),Z6932,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u88 Z2879 88),(R Z7590 u98 98),(R u88 Z2879 88),(R u88 Z2879 88)⟩,Z4236⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4814,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1190,Z5467,Z1190,Z1190⟩,⟨(R u112 Z2285 112),(R Z7136 u98 98),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3324⟩,⟨⟨(R u2 Z474 2),Z4948,(R u2 Z474 2),(R u2 Z474 2)⟩,⟨(R u32 Z1534 32),Z5638,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2430 112),Z7268,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3578⟩,⟨⟨Z660,Z5122,Z660,Z660⟩,⟨Z1930,Z6755,Z1930,Z1930⟩,⟨(R u113 Z2719 113),Z7492,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3829⟩,⟨⟨Z991,Z5335,Z991,Z991⟩,⟨(R u112 Z2074 112),Z6962,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u122 (R Z2996 u121 121) 122),(R Z7648 u98 98),(R u122 (R Z2996 u121 121) 122),(R u122 (R Z2996 u121 121) 122)⟩,Z4368⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4700,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5381,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z2166,Z7041,Z2166,Z2166⟩,⟨(R u123 (R u122 Z3081 122) 123),(R Z7753 u98 98),(R u123 (R u122 Z3081 122) 123),(R u123 (R u122 Z3081 122) 123)⟩⟩,⟨⟨(R Z298 u66 66),Z4859,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R (R u89 (R Z1306 u81 81) 89) u121 121),Z5514,(R (R u89 (R Z1306 u81 81) 89) u121 121),(R (R u89 (R Z1306 u81 81) 89) u121 121)⟩,⟨Z2335,Z7194,Z2335,Z2335⟩,Z3430⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4979,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1765,Z5801,Z1765,Z1765⟩,⟨(R (R u112 (R Z2487 u80 80) 112) u128 128),Z7315,(R (R u112 (R Z2487 u80 80) 112) u128 128),(R (R u112 (R Z2487 u80 80) 112) u128 128)⟩,Z3651⟩,⟨⟨(R (R Z723 u80 80) u94 94),Z5182,(R (R Z723 u80 80) u94 94),(R (R Z723 u80 80) u94 94)⟩,⟨Z1988,Z6809,Z1988,Z1988⟩,⟨Z2784,(R Z7527 u98 98),Z2784,Z2784⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4757,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1121 u24 24),Z5420,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2219,Z7064,Z2219,Z2219⟩,(R Z3154 u121 121)⟩,⟨⟨Z351,Z4915,Z351,Z351⟩,⟨(R Z1385 u59 59),Z5559,(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨(R u48 Z2352 48),Z7215,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3467⟩,⟨⟨Z563,Z5045,Z563,Z563⟩,⟨Z1834,Z6351,Z1834,Z1834⟩,⟨(R u113 Z2604 113),Z7377,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3706⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5231,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z2017,Z6904,Z2017,Z2017⟩,⟨Z2834,Z7551,Z2834,Z2834⟩,Z4096⟩⟩,⟨⟨⟨Z176,Z4794,Z176,Z176⟩,⟨Z1165,Z5445,Z1165,Z1165⟩,⟨(R u48 Z2249 48),Z7099,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3235⟩,⟨⟨(R u89 (R u65 Z440 65) 89),Z4936,(R u89 (R u65 Z440 65) 89),(R u89 (R u65 Z440 65) 89)⟩,⟨Z1490,Z5616,Z1490,Z1490⟩,⟨(R u112 Z2390 112),(R Z7250 u98 98),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3527⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5094,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6714,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2671,(R Z7444 u98 98),Z2671,Z2671⟩,Z3764⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5316,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u48 Z2045 48),Z6941,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u122 Z2983 122),(R Z7596 u98 98),(R u122 Z2983 122),(R u122 Z2983 122)⟩,Z4276⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4825,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 (R u88 Z1232 88) 96),Z5475,(R u96 (R u88 Z1232 88) 96),(R u96 (R u88 Z1232 88) 96)⟩,⟨Z2306,Z7174,Z2306,Z2306⟩,Z3335⟩,⟨⟨Z486,Z4952,Z486,Z486⟩,⟨(R u32 Z1579 32),Z5665,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2434 112),Z7274,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3613⟩,⟨⟨Z668,Z5139,Z668,Z668⟩,⟨Z1948,Z6763,Z1948,Z1948⟩,⟨(R u113 Z2726 113),Z7496,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3854⟩,⟨⟨Z1005,Z5343,Z1005,Z1005⟩,⟨(R u57 Z2089 57),Z6974,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u123 Z3032 123),Z7655,(R u123 Z3032 123),(R u123 Z3032 123)⟩,Z4436⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z4737,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨(R Z1091 u81 81),Z5385,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u122 Z2178 122),Z7046,(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨(R u57 Z3117 57),(R Z7759 u98 98),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z309,Z4871,Z309,Z309⟩,⟨(R (R Z1329 u25 25) u58 58),Z5523,(R (R Z1329 u25 25) u58 58),(R (R Z1329 u25 25) u58 58)⟩,⟨Z2339,Z7198,Z2339,Z2339⟩,Z3436⟩,⟨⟨Z541,Z4994,Z541,Z541⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5841,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2511 113),(R Z7333 u98 98),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3665⟩,⟨⟨Z741,Z5196,Z741,Z741⟩,⟨Z1993,(R Z6840 u98 98),Z1993,Z1993⟩,⟨Z2795,Z7533,Z2795,Z2795⟩,Z3984⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4762,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1127,Z5424,Z1127,Z1127⟩,⟨(R u123 Z2227 123),Z7082,(R u123 Z2227 123),(R u123 Z2227 123)⟩,(R Z3179 u58 58)⟩,⟨⟨(R Z377 u24 24),Z4924,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u32 Z1414 32),Z5589,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2362 48),Z7220,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3500⟩,⟨⟨Z590,Z5063,Z590,Z590⟩,⟨Z1854,Z6365,Z1854,Z1854⟩,⟨(R u113 Z2614 113),(R Z7401 u98 98),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3713⟩,⟨⟨(R u2 Z895 2),Z5250,(R u2 Z895 2),(R u2 Z895 2)⟩,⟨Z2021,Z6909,Z2021,Z2021⟩,⟨Z2840,Z7557,Z2840,Z2840⟩,Z4140⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4802,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u88 Z1175 88),Z5453,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u48 Z2261 48),Z7103,(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R (R Z3261 u95 95) u128 128)⟩,⟨⟨(R u65 Z447 65),Z4940,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1516 u94 94) u95 95),Z5620,(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨(R u48 Z2404 48),(R Z7256 u98 98),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3533⟩,⟨⟨Z645,Z5101,Z645,Z645⟩,⟨Z1905,Z6722,Z1905,Z1905⟩,⟨Z2676,(R Z7448 u98 98),Z2676,Z2676⟩,Z3810⟩,⟨⟨Z970,Z5320,Z970,Z970⟩,⟨(R u112 Z2058 112),Z6950,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u122 Z2987 122),Z7601,(R u122 Z2987 122),(R u122 Z2987 122)⟩,Z4312⟩⟩,⟨⟨⟨(R u2 Z259 2),Z4830,(R u2 Z259 2),(R u2 Z259 2)⟩,⟨(R u96 (R u88 Z1241 88) 96),Z5481,(R u96 (R u88 Z1241 88) 96),(R u96 (R u88 Z1241 88) 96)⟩,⟨Z2315,Z7179,Z2315,Z2315⟩,Z3384⟩,⟨⟨Z498,Z4966,Z498,Z498⟩,⟨(R u32 Z1628 32),Z5692,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2456 48),Z7286,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3618⟩,⟨⟨Z676,Z5157,Z676,Z676⟩,⟨Z1958,(R Z6783 u98 98),Z1958,Z1958⟩,⟨(R (R Z2755 u50 50) u53 53),Z7503,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3866⟩,⟨⟨Z1019,Z5354,Z1019,Z1019⟩,⟨(R Z2130 u121 121),(R Z6993 u98 98),(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R u123 Z3043 123),(R Z7735 u98 98),(R u123 Z3043 123),(R u123 Z3043 123)⟩,Z4556⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z4742,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨Z1100,Z5392,Z1100,Z1100⟩,⟨Z2191,Z7052,Z2191,Z2191⟩,⟨Z3139,Z7775,Z3139,Z3139⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4888,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u122 (R u89 Z1342 89) 122),Z5543,(R u122 (R u89 Z1342 89) 122),(R u122 (R u89 Z1342 89) 122)⟩,⟨Z2343,(R Z7205 u98 98),Z2343,Z2343⟩,Z3447⟩,⟨⟨Z551,Z5001,Z551,Z551⟩,⟨Z1812,(R Z5991 u98 98),Z1812,Z1812⟩,⟨(R u113 Z2549 113),(R Z7355 u98 98),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3672⟩,⟨⟨Z763,Z5203,Z763,Z763⟩,⟨Z2006,(R Z6844 u98 98),Z2006,Z2006⟩,⟨(R (R Z2809 u51 51) u53 53),Z7539,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,Z4024⟩⟩,⟨⟨⟨(R u2 Z153 2),Z4777,(R u2 Z153 2),(R u2 Z153 2)⟩,⟨(R u88 Z1137 88),Z5434,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u123 Z2231 123),Z7087,(R u123 Z2231 123),(R u123 Z2231 123)⟩,(R u122 Z3189 122)⟩,⟨⟨(R u88 Z382 88),Z4928,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u32 Z1425 32),Z5599,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2376 112),Z7229,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3506⟩,⟨⟨Z606,Z5078,Z606,Z606⟩,⟨(R Z1866 u98 98),(R Z6409 u98 98),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2628,Z7405,Z2628,Z2628⟩,Z3735⟩,⟨⟨Z927,Z5269,Z927,Z927⟩,⟨Z2026,Z6916,Z2026,Z2026⟩,⟨Z2867,Z7569,Z2867,Z2867⟩,Z4172⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4806,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1181 88),Z5459,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u112 Z2275 112),(R Z7130 u98 98),(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z459,Z4944,Z459,Z459⟩,⟨(R u32 Z1530 32),Z5627,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2409 48),Z7264,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3566⟩,⟨⟨Z653,Z5113,Z653,Z653⟩,⟨Z1920,Z6749,Z1920,Z1920⟩,⟨(R u113 Z2712 113),Z7454,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3821⟩,⟨⟨(R Z985 u81 81),Z5328,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u112 Z2067 112),Z6954,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u122 Z2992 122),(R Z7644 u98 98),(R u122 Z2992 122),(R u122 Z2992 122)⟩,Z4344⟩⟩,⟨⟨⟨Z263,Z4839,Z263,Z263⟩,⟨(R u96 (R u88 Z1247 88) 96),Z5488,(R u96 (R u88 Z1247 88) 96),(R u96 (R u88 Z1247 88) 96)⟩,⟨Z2326,Z7183,Z2326,Z2326⟩,Z3392⟩,⟨⟨(R Z507 u66 66),Z4971,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5733,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2466 48),Z7300,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3633⟩,⟨⟨Z693,Z5164,Z693,Z693⟩,⟨(R Z1971 u98 98),(R Z6796 u98 98),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R (R Z2759 u50 50) u53 53),Z7507,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3875⟩,⟨⟨Z1031,Z5364,Z1031,Z1031⟩,⟨Z2136,(R Z6997 u98 98),Z2136,Z2136⟩,⟨(R u123 (R Z3047 u121 121) 123),(R Z7741 u98 98),(R u123 (R Z3047 u121 121) 123),(R u123 (R Z3047 u121 121) 123)⟩,Z4588⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4676,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1063 u5 5) u17 17),Z5376,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R Z2159 u58 58),Z7021,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R (R Z3075 u58 58) u59 59),(R Z7748 u98 98),(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩⟩,⟨⟨(R Z294 u66 66),Z4850,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5502,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨Z2332,Z7190,Z2332,Z2332⟩,Z3424⟩,⟨⟨Z519,Z4976,Z519,Z519⟩,⟨(R u2 Z1727 2),Z5777,(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨(R u112 Z2477 112),Z7312,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3645⟩,⟨⟨Z715,Z5172,Z715,Z715⟩,⟨Z1977,Z6802,Z1977,Z1977⟩,⟨Z2781,(R Z7524 u98 98),Z2781,Z2781⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4752,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1114,Z5407,Z1114,Z1114⟩,⟨(R Z2210 u59 59),Z7059,(R Z2210 u59 59),(R Z2210 u59 59)⟩,Z3147⟩,⟨⟨Z348,Z4905,Z348,Z348⟩,⟨Z1377,Z5550,Z1377,Z1377⟩,⟨Z2348,Z7210,Z2348,Z2348⟩,Z3455⟩,⟨⟨Z560,Z5020,Z560,Z560⟩,⟨Z1821,(R Z6193 u98 98),Z1821,Z1821⟩,⟨(R u122 (R u113 Z2557 113) 122),Z7362,(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩,Z3701⟩,⟨⟨(R (R Z775 u80 80) u95 95),Z5225,(R (R Z775 u80 80) u95 95),(R (R Z775 u80 80) u95 95)⟩,⟨Z2014,Z6897,Z2014,Z2014⟩,⟨Z2821,Z7546,Z2821,Z2821⟩,Z4060⟩⟩,⟨⟨⟨Z160,Z4791,Z160,Z160⟩,⟨Z1161,Z5442,Z1161,Z1161⟩,⟨(R u48 Z2243 48),Z7094,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3226⟩,⟨⟨(R u88 Z398 88),Z4933,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1486,Z5609,Z1486,Z1486⟩,⟨(R u112 Z2387 112),Z7237,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3522⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z5089,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1871,(R Z6553 u98 98),Z1871,Z1871⟩,⟨Z2659,(R Z7424 u98 98),Z2659,Z2659⟩,Z3761⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5285,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u48 Z2035 48),Z6934,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2887 u128 128),(R Z7591 u98 98),(R Z2887 u128 128),(R Z2887 u128 128)⟩,Z4256⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4816,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1193,Z5472,Z1193,Z1193⟩,⟨(R u112 Z2286 112),Z7138,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3328⟩,⟨⟨Z475,Z4949,Z475,Z475⟩,⟨(R u32 Z1535 32),Z5642,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2431 112),Z7271,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3589⟩,⟨⟨Z665,Z5126,Z665,Z665⟩,⟨Z1934,Z6756,Z1934,Z1934⟩,⟨(R u113 Z2720 113),Z7493,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3830⟩,⟨⟨Z992,Z5339,Z992,Z992⟩,⟨Z2083,Z6964,Z2083,Z2083⟩,⟨(R u122 (R Z2997 u121 121) 122),(R Z7651 u98 98),(R u122 (R Z2997 u121 121) 122),(R u122 (R Z2997 u121 121) 122)⟩,Z4384⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z4734,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨Z1076,Z5382,Z1076,Z1076⟩,⟨(R u122 Z2168 122),(R Z7043 u98 98),(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨Z3105,(R Z7754 u98 98),Z3105,Z3105⟩⟩,⟨⟨(R Z299 u66 66),Z4861,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1307,Z5516,Z1307,Z1307⟩,⟨Z2336,Z7195,Z2336,Z2336⟩,Z3432⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4981,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1770,Z5818,Z1770,Z1770⟩,⟨(R u113 Z2506 113),Z7316,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3652⟩,⟨⟨Z724,Z5186,Z724,Z724⟩,⟨Z1989,Z6812,Z1989,Z1989⟩,⟨Z2785,(R Z7530 u98 98),Z2785,Z2785⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4759,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1122 88),Z5421,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u123 Z2223 123),Z7068,(R u123 Z2223 123),(R u123 Z2223 123)⟩,(R Z3156 u121 121)⟩,⟨⟨Z352,Z4921,Z352,Z352⟩,⟨(R u89 Z1400 89),Z5566,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u48 Z2359 48),(R Z7217 u98 98),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3488⟩,⟨⟨Z564,Z5046,Z564,Z564⟩,⟨Z1844,Z6353,Z1844,Z1844⟩,⟨(R u113 Z2605 113),Z7379,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3707⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5237,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z2018,Z6905,Z2018,Z2018⟩,⟨Z2835,Z7552,Z2835,Z2835⟩,Z4104⟩⟩,⟨⟨⟨Z185,Z4798,Z185,Z185⟩,⟨Z1167,Z5446,Z1167,Z1167⟩,⟨(R u48 Z2253 48),Z7100,(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R Z3236 u59 59)⟩,⟨⟨(R u65 Z441 65),Z4937,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u89 Z1509 89),Z5617,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨Z2401,(R Z7251 u98 98),Z2401,Z2401⟩,Z3528⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5095,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6717,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2672,(R Z7445 u98 98),Z2672,Z2672⟩,Z3793⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5317,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u48 Z2047 48),Z6946,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u122 Z2984 122),Z7597,(R u122 Z2984 122),(R u122 Z2984 122)⟩,Z4280⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4826,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u96 (R u88 Z1235 88) 96),Z5476,(R u96 (R u88 Z1235 88) 96),(R u96 (R u88 Z1235 88) 96)⟩,⟨Z2312,Z7175,Z2312,Z2312⟩,Z3337⟩,⟨⟨Z488,Z4954,Z488,Z488⟩,⟨(R u32 Z1581 32),Z5671,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2435 112),Z7277,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3614⟩,⟨⟨Z669,Z5140,Z669,Z669⟩,⟨Z1950,Z6765,Z1950,Z1950⟩,⟨Z2734,Z7497,Z2734,Z2734⟩,Z3859⟩,⟨⟨(R Z1010 u24 24),Z5345,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u57 Z2095 57),Z6975,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u123 Z3033 123),Z7659,(R u123 Z3033 123),(R u123 Z3033 123)⟩,Z4444⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z4738,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨(R Z1093 u81 81),Z5389,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R u122 Z2181 122),Z7047,(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u57 Z3118 57),(R Z7762 u98 98),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z310,Z4875,Z310,Z310⟩,⟨(R (R Z1330 u25 25) u58 58),Z5525,(R (R Z1330 u25 25) u58 58),(R (R Z1330 u25 25) u58 58)⟩,⟨Z2340,Z7201,Z2340,Z2340⟩,Z3443⟩,⟨⟨Z544,Z4995,Z544,Z544⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5842,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2513 113),Z7336,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3666⟩,⟨⟨Z742,Z5198,Z742,Z742⟩,⟨Z1996,(R Z6841 u98 98),Z1996,Z1996⟩,⟨Z2796,Z7534,Z2796,Z2796⟩,Z3988⟩⟩,⟨⟨⟨Z139,Z4763,Z139,Z139⟩,⟨Z1128,Z5430,Z1128,Z1128⟩,⟨Z2228,Z7083,Z2228,Z2228⟩,(R Z3181 u58 58)⟩,⟨⟨(R Z378 u24 24),Z4925,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u32 Z1418 32),Z5591,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2363 48),Z7221,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3501⟩,⟨⟨Z591,Z5067,Z591,Z591⟩,⟨Z1863,Z6371,Z1863,Z1863⟩,⟨(R u123 (R u113 Z2615 113) 123),Z7402,(R u123 (R u113 Z2615 113) 123),(R u123 (R u113 Z2615 113) 123)⟩,Z3715⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5251,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z2022,Z6910,Z2022,Z2022⟩,⟨Z2841,Z7560,Z2841,Z2841⟩,Z4152⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4803,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u88 Z1177 88),Z5456,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u112 Z2269 112),(R Z7108 u98 98),(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z4941,(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨(R u32 Z1520 32),Z5624,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2406 48),Z7257,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3536⟩,⟨⟨Z646,Z5103,Z646,Z646⟩,⟨Z1912,Z6724,Z1912,Z1912⟩,⟨Z2677,(R Z7449 u98 98),Z2677,Z2677⟩,Z3811⟩,⟨⟨Z979,Z5321,Z979,Z979⟩,⟨(R u112 Z2061 112),Z6951,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u122 Z2988 122),Z7608,(R u122 Z2988 122),(R u122 Z2988 122)⟩,Z4320⟩⟩,⟨⟨⟨(R u2 Z260 2),Z4831,(R u2 Z260 2),(R u2 Z260 2)⟩,⟨(R u96 (R u88 Z1242 88) 96),Z5482,(R u96 (R u88 Z1242 88) 96),(R u96 (R u88 Z1242 88) 96)⟩,⟨Z2316,Z7180,Z2316,Z2316⟩,Z3385⟩,⟨⟨Z501,Z4967,Z501,Z501⟩,⟨(R u32 Z1635 32),Z5717,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2459 48),Z7289,(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3619⟩,⟨⟨Z678,Z5158,Z678,Z678⟩,⟨Z1959,Z6784,Z1959,Z1959⟩,⟨(R (R Z2756 u50 50) u53 53),Z7504,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3868⟩,⟨⟨(R u88 Z1021 88),Z5356,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R Z2133 u121 121),(R Z6994 u98 98),(R Z2133 u121 121),(R Z2133 u121 121)⟩,⟨(R u123 Z3044 123),(R Z7736 u98 98),(R u123 Z3044 123),(R u123 Z3044 123)⟩,Z4564⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z4743,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨Z1101,Z5396,Z1101,Z1101⟩,⟨Z2193,Z7054,Z2193,Z2193⟩,⟨Z3140,Z7781,Z3140,Z3140⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4892,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u122 (R u89 Z1343 89) 122),Z5544,(R u122 (R u89 Z1343 89) 122),(R u122 (R u89 Z1343 89) 122)⟩,⟨Z2344,Z7206,Z2344,Z2344⟩,Z3449⟩,⟨⟨Z555,Z5012,Z555,Z555⟩,⟨Z1814,Z6045,Z1814,Z1814⟩,⟨(R u122 (R u113 Z2550 113) 122),(R Z7356 u98 98),(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩,Z3675⟩,⟨⟨(R (R Z771 u80 80) u95 95),Z5208,(R (R Z771 u80 80) u95 95),(R (R Z771 u80 80) u95 95)⟩,⟨Z2007,(R Z6847 u98 98),Z2007,Z2007⟩,⟨(R (R Z2810 u51 51) u53 53),Z7540,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z4028⟩⟩,⟨⟨⟨(R u2 Z154 2),Z4785,(R u2 Z154 2),(R u2 Z154 2)⟩,⟨Z1140,Z5435,Z1140,Z1140⟩,⟨(R u123 Z2232 123),Z7088,(R u123 Z2232 123),(R u123 Z2232 123)⟩,(R u122 Z3190 122)⟩,⟨⟨(R u88 Z385 88),Z4929,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u32 Z1426 32),Z5600,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2377 112),Z7230,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3510⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z5079,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R Z1867 u98 98),(R Z6411 u98 98),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2647,Z7406,Z2647,Z2647⟩,Z3756⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5270,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z2027,Z6917,Z2027,Z2027⟩,⟨(R u88 Z2870 88),Z7571,(R u88 Z2870 88),(R u88 Z2870 88)⟩,Z4184⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4808,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 Z1184 88),Z5464,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u112 Z2279 112),(R Z7131 u98 98),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3318⟩,⟨⟨(R u2 Z470 2),Z4945,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨(R u32 Z1531 32),Z5631,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2411 48),Z7265,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3569⟩,⟨⟨Z654,Z5114,Z654,Z654⟩,⟨Z1922,Z6750,Z1922,Z1922⟩,⟨(R u113 Z2713 113),Z7460,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3823⟩,⟨⟨(R Z986 u81 81),Z5330,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u112 Z2070 112),Z6955,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u122 (R Z2993 u121 121) 122),(R Z7645 u98 98),(R u122 (R Z2993 u121 121) 122),(R u122 (R Z2993 u121 121) 122)⟩,Z4348⟩⟩,⟨⟨⟨Z267,Z4840,Z267,Z267⟩,⟨(R u89 Z1281 89),Z5489,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2327,Z7184,Z2327,Z2327⟩,Z3393⟩,⟨⟨(R Z509 u66 66),Z4972,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5754,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2471 48),Z7307,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3635⟩,⟨⟨Z694,Z5166,Z694,Z694⟩,⟨(R Z1972 u98 98),Z6797,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2762,Z7508,Z2762,Z2762⟩,Z3876⟩,⟨⟨(R u88 Z1034 88),Z5365,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z2140,(R Z7000 u98 98),Z2140,Z2140⟩,⟨(R u123 (R Z3048 u121 121) 123),(R Z7742 u98 98),(R u123 (R Z3048 u121 121) 123),(R u123 (R Z3048 u121 121) 123)⟩,Z4596⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27133 ok27133)
