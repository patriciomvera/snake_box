import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s33152 : Store4 := (node (node (node (node (node (node (lf 22541666230281) (lf 3195253) (lf 1062940778772856870) (lf 22541666230281)) (node (lf 11437512784544570728486) (lf 6862999537914772619308) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 65426781003847) (lf 2105380) (lf 65426781003847) (lf 65426781003847)) (node (lf 9298276040562678857908) (lf 108856349327372) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14362787992) (lf 9298059812248247402512) (lf 9002920928561263624234) (lf 14362787992)) (node (lf 12684992669) (lf 7822320307239519846454) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956933029609626) (lf 1157554860700041298) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9298289549712696230074) (lf 1098956382189010958) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 160532187643941) (lf 9297978754052024352796) (lf 1044943972181000260) (lf 160532187643941)) (node (lf 127008023109831) (lf 9298140910026889052236) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892581) (lf 1125984577425457160) (lf 1892581) (lf 1892581)) (node (lf 3457297) (lf 1044919782925025306) (lf 3457297) (lf 3457297))) (node (node (lf 26941189349415) (lf 8043735266125826129950) (lf 8707908148962381332554) (lf 26941189349415)) (node (lf 114912858300559) (lf 108862456250380) (lf 114912858300559) (lf 114912858300559)) (node (lf 13429734148749316948012) (lf 16375513096) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3260741) (lf 4563812388) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1171471) (lf 3375485) (lf 8707809049979369701414) (lf 1171471)) (node (lf 12416639157) (lf 9150503889449974857772) (lf 12416639157) (lf 12416639157)) (node (lf 16577650887) (lf 1157554858015686698) (lf 16577650887) (lf 16577650887)) (node (lf 136905775308983) (lf 945866977925742604) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 3959676955) (lf 7379454317788934766616) (lf 9224471008630530801706) (lf 3959676955)) (node (lf 12819325087) (lf 9298239977124063477814) (lf 12819325087) (lf 12819325087)) (node (lf 16980353237) (lf 1157560360003092588) (lf 16980353237) (lf 16980353237)) (node (lf 139104664527037) (lf 9224317870850037137422) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 31338833174565) (lf 7896161312436369653788) (lf 1098993765584617540) (lf 31338833174565)) (node (lf 118761216090310) (lf 9298239994716249522262) (lf 118761216090310) (lf 118761216090310)) (node (lf 15503777959) (lf 909820588183601160) (lf 15503777959) (lf 15503777959)) (node (lf 3408159) (lf 7748524308352129875994) (lf 3408159) (lf 3408159))) (node (node (lf 855780697969049742) (lf 7600842277067709333544) (lf 127557442535506) (lf 855780697969049742)) (node (lf 5436465169) (lf 725164211931660302) (lf 5436465169) (lf 5436465169)) (node (lf 9298240007367613317292) (lf 891797393312530444) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3457357) (lf 909835981346619428) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1187857) (lf 9371630615761105649680) (lf 9224480013630762303526) (lf 1187857)) (node (lf 67623924949019) (lf 9150422825756193669166) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564368585) (lf 141303753916466) (lf 14564368585) (lf 14564368585)) (node (lf 136905775554777) (lf 15838576652) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10478164998020239958042) (lf 9372026936926361485336) (lf 1098987168514752562) (lf 10478164998020239958042)) (node (lf 96718788214909369626001440) (lf 9298140900131284402234) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587355) (lf 3355541512) (lf 17114587355) (lf 17114587355)) (node (lf 2105473) (lf 891797393312612378) (lf 2105473) (lf 2105473))) (node (node (lf 1342130966160048171) (lf 7600815249972386922526) (lf 7748542346939895201862) (lf 1342130966160048171)) (node (lf 1053962173398221003) (lf 141296773742600) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 132506789159081) (lf 137447141163016) (lf 132506789159081) (lf 132506789159081)) (node (lf 3522857) (lf 9224317877447106904090) (lf 3522857) (lf 3522857))) (node (node (lf 11879686313) (lf 9150422822457658785832) (lf 134156257230956) (lf 11879686313)) (node (lf 8855378520966094717072) (lf 88521021095962) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 7986896979) (lf 294924) (lf 7986896979) (lf 7986896979)) (node (lf 3391835) (lf 1062964968028782628) (lf 3391835) (lf 3391835)))) (node (node (node (lf 12147990681) (lf 7527046280379342618640) (lf 11409063978) (lf 12147990681)) (node (lf 4094124085) (lf 9371909855430677545006) (lf 4094124085) (lf 4094124085)) (node (lf 138003542139083) (lf 945864778902454305) (lf 138003542139083) (lf 138003542139083)) (node (lf 69827243630651) (lf 78068681310222) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 12819095695) (lf 7600815248872875294748) (lf 1062977062656868402) (lf 12819095695)) (node (lf 9445588753034933305504) (lf 9150539933640156676168) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1827033) (lf 1098956382188716040) (lf 1827033) (lf 1827033)) (node (lf 3514795) (lf 91269800181786) (lf 3514795) (lf 3514795))) (node (node (lf 59926403964965) (lf 8043618172535514284062) (lf 129755660517446) (lf 59926403964965)) (node (lf 130306960629963) (lf 2105352) (lf 130306960629963) (lf 130306960629963)) (node (lf 15906726091) (lf 1044946171204288520) (lf 15906726091) (lf 15906726091)) (node (lf 3359031) (lf 91262820859940) (lf 3359031) (lf 3359031))) (node (node (lf 31339638579237) (lf 9371873823335123632168) (lf 31339638579237) (lf 31339638579237)) (node (lf 133055538430163) (lf 10335821850) (lf 133055538430163) (lf 133055538430163)) (node (lf 68727597867061) (lf 909820588183601164) (lf 68727597867061) (lf 68727597867061)) (node (lf 3178857) (lf 7453250308979743342630) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1188972293469110281) (lf 3162487) (lf 1125991174495567910) (lf 1188972293469110281)) (node (lf 135802505322663) (lf 7527109346167288709164) (lf 135802505322663) (lf 135802505322663)) (node (lf 12618104422856315822150) (lf 91270270189606) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 69827109511223) (lf 129749620391948) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10330573028833030774792) (lf 8855391997673941401616) (lf 115460130095146) (lf 10330573028833030774792)) (node (lf 4228341815) (lf 9298077847537477845046) (lf 4228341815) (lf 4228341815)) (node (lf 6241869901) (lf 1098993766457311314) (lf 6241869901) (lf 6241869901)) (node (lf 68727732084829) (lf 9530015758) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1324087980348211239) (lf 9371783744745506291740) (lf 1107994367903711300) (lf 1324087980348211239)) (node (lf 126458200178887) (lf 9372081008709192351820) (lf 126458200178887) (lf 126458200178887)) (node (lf 1990887) (lf 294920) (lf 1990887) (lf 1990887)) (node (lf 3375385) (lf 1107970178647736346) (lf 3375385) (lf 3375385))) (node (node (lf 11142112670088899674126) (lf 8855401012569777553438) (lf 9224416983027188301898) (lf 11142112670088899674126)) (node (lf 122609439694991) (lf 115459526115340) (lf 122609439694991) (lf 122609439694991)) (node (lf 139104396091597) (lf 1126035154961088520) (lf 139104396091597) (lf 139104396091597)) (node (lf 3211591) (lf 127550328553508) (lf 3211591) (lf 3211591)))) (node (node (node (lf 43433863667727) (lf 3473789) (lf 9224317884044176670758) (lf 43433863667727)) (node (lf 12416622761) (lf 9298140892434703007788) (lf 12416622761) (lf 12416622761)) (node (lf 8120901719) (lf 17247535154) (lf 8120901719) (lf 8120901719)) (node (lf 9372063017957968363734) (lf 1107996566926999564) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 102815008792731) (lf 7527046284777389129752) (lf 115454224400434) (lf 102815008792731)) (node (lf 17114325175) (lf 9372080996614564446262) (lf 17114325175) (lf 17114325175)) (node (lf 1826911) (lf 16778535034) (lf 1826911) (lf 1826911)) (node (lf 9445872510601273245884) (lf 9076861011850404134926) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 57727649128485) (lf 9298122869240100470812) (lf 15570108484) (lf 57727649128485)) (node (lf 50033081294923) (lf 9298276025712291807322) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528037642281) (lf 11408850952) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178789) (lf 9002902905366661087258) (lf 3178789) (lf 3178789))) (node (node (lf 3288719377) (lf 9297942731852075089960) (lf 9003074072938827055186) (lf 3288719377)) (node (lf 7583965257) (lf 88520216051726) (lf 7583965257) (lf 7583965257)) (node (lf 111225898279994892218925104) (lf 1062934181702746124) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3293523) (lf 13288128548) (lf 3293523) (lf 3293523)))) (node (node (node (lf 82209907429036952849072140) (lf 8855139796094808195088) (lf 945849385739501610) (lf 82209907429036952849072140)) (node (lf 138001394393259) (lf 8855337970971087274030) (lf 138001394393259) (lf 138001394393259)) (node (lf 16711884953) (lf 141300800766020) (lf 16711884953) (lf 16711884953)) (node (lf 9445854497302812229816) (lf 16375513100) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14832345243) (lf 6715326497336932417564) (lf 1044946171204288562) (lf 14832345243)) (node (lf 1564833) (lf 9298276008120105762874) (lf 1564833) (lf 1564833)) (node (lf 14967038111) (lf 115454223941640) (lf 14967038111) (lf 14967038111)) (node (lf 1056881) (lf 1062934181702828058) (lf 1056881) (lf 1056881))) (node (node (lf 129205167038635) (lf 8855193846986918133790) (lf 9002920943954426413126) (lf 129205167038635)) (node (lf 128657491869899) (lf 10805084168) (lf 128657491869899) (lf 128657491869899)) (node (lf 8855486620552901755048) (lf 129749620391944) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3309867) (lf 9076843004048964386842) (lf 3309867) (lf 3309867))) (node (node (lf 16174686377) (lf 7600959370658021179432) (lf 137455329034356) (lf 16174686377)) (node (lf 5839167571) (lf 88521021358106) (lf 5839167571) (lf 5839167571)) (node (lf 7718199347) (lf 91262820859916) (lf 7718199347) (lf 7718199347)) (node (lf 3408225) (lf 1126015363751493668) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1482909) (lf 7379508356586416799760) (lf 7453376411968333201450) (lf 1482909)) (node (lf 4094074925) (lf 9372080992216517935150) (lf 4094074925) (lf 4094074925)) (node (lf 138003676356819) (lf 1157552660871446598) (lf 138003676356819) (lf 138003676356819)) (node (lf 114248065300118170422165562) (lf 1125977980355772430) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 270367) (lf 9297915703657241051164) (lf 15838576690) (lf 270367)) (node (lf 178126521434181) (lf 9298122893429356281928) (lf 178126521434181) (lf 178126521434181)) (node (lf 1810649) (lf 747682203089190920) (lf 1810649) (lf 1810649)) (node (lf 3293449) (lf 765696603612069914) (lf 3293449) (lf 3293449))) (node (node (lf 33538124849165) (lf 7600959365160463040542) (lf 134153707094086) (lf 33538124849165)) (node (lf 1062970472298815690) (lf 141296773742604) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 15772246187) (lf 1126010965704917000) (lf 15772246187) (lf 15772246187)) (node (lf 3391803) (lf 11140382756) (lf 3391803) (lf 3391803))) (node (node (lf 11363716799950966136882) (lf 9371900844932887904296) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 64327403610181) (lf 1107974029354909722) (lf 64327403610181) (lf 64327403610181)) (node (lf 13724918087124272185396) (lf 1107978974740693004) (lf 13724918087124272185396) (lf 13724918087124272185396)) (node (lf 3178861) (lf 9224137740059081523238) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 24740957921293) (lf 3408249) (lf 108862791794726) (lf 24740957921293)) (node (lf 3825655849) (lf 8855274919476792344620) (lf 3825655849) (lf 3825655849)) (node (lf 135804250415303) (lf 1157562554328760358) (lf 135804250415303) (lf 135804250415303)) (node (lf 13798732086666477846614) (lf 909835981346619404) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 14564139161) (lf 9372026932528314974224) (lf 8707908131370195288106) (lf 14564139161)) (node (lf 4228309039) (lf 9150512902146787754038) (lf 4228309039) (lf 4228309039)) (node (lf 6241820701) (lf 1157562557281550418) (lf 6241820701) (lf 6241820701)) (node (lf 68727329366077) (lf 108861181181966) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 100617059377319) (lf 9298059818845317169180) (lf 1062960569982206020) (lf 100617059377319)) (node (lf 57729259987013) (lf 9150666037728258162766) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443580645) (lf 891803990382395400) (lf 16443580645) (lf 16443580645)) (node (lf 3490073) (lf 945840589646626842) (lf 3490073) (lf 3490073))) (node (node (lf 105015105904807) (lf 9150566932148176764958) (lf 9224434997425697816650) (lf 105015105904807)) (node (lf 936862535504150670) (lf 141303082745868) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 139104127590573) (lf 945833992576417804) (lf 139104127590573) (lf 139104127590573)) (node (lf 3342663) (lf 135247849472036) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1216014783430770703) (lf 3383707) (lf 9076843010646034153510) (lf 1216014783430770703)) (node (lf 16711622825) (lf 7379517380278345973806) (lf 16711622825) (lf 16711622825)) (node (lf 5973385241) (lf 127552006717490) (lf 5973385241) (lf 5973385241)) (node (lf 9372063017957162926262) (lf 14093533196) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 102265185861787) (lf 7379535382582227583000) (lf 134148203774002) (lf 102265185861787)) (node (lf 516153) (lf 9150485882748046737466) (lf 516153) (lf 516153)) (node (lf 6376054863) (lf 1126034058066739316) (lf 6376054863) (lf 6376054863)) (node (lf 14093889002893577273406) (lf 137448483930126) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 128104984289447) (lf 9298140883638609985564) (lf 1099008059235991620) (lf 128104984289447)) (node (lf 12175328519692063703115) (lf 9372063014101892137072) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 1621361843598065704) (lf 4563812360) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3309861) (lf 8560199061995336056858) (lf 3309861) (lf 3309861))) (node (node (lf 7583703085) (lf 7822239234749645635624) (lf 137453047332946) (lf 7583703085)) (node (lf 16174948559) (lf 1157540562485264398) (lf 16174948559) (lf 16174948559)) (node (lf 1153054011328954544) (lf 93461307228172) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3473749) (lf 945866977925742628) (lf 3473749) (lf 3473749)))) (node (node (node (lf 936845490254913678) (lf 7379409277394614468624) (lf 1098971775351799850) (lf 936845490254913678)) (node (lf 138001528610971) (lf 8855364992568851546158) (lf 138001528610971) (lf 138001528610971)) (node (lf 67626072694859) (lf 141302814277700) (lf 67626072694859) (lf 67626072694859)) (node (lf 69827377979507) (lf 1126034055449444364) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 34636696870927) (lf 7822131141761518780444) (lf 1107996566926999602) (lf 34636696870927)) (node (lf 1548449) (lf 8855355999663247949896) (lf 1548449) (lf 1548449)) (node (lf 778333) (lf 693632409685573640) (lf 778333) (lf 778333)) (node (lf 2105585) (lf 1125984577425539098) (lf 2105585) (lf 2105585))) (node (node (lf 128654538801323) (lf 7379481342685233922078) (lf 8707809067571555745862) (lf 128654538801323)) (node (lf 59928551710789) (lf 141300800765960) (lf 59928551710789) (lf 59928551710789)) (node (lf 1925227) (lf 137447141310472) (lf 1925227) (lf 1925227)) (node (lf 3359023) (lf 9076861018447473901594) (lf 3359023) (lf 3359023))) (node (node (lf 63225610018867) (lf 9298059825442386935848) (lf 63225610018867) (lf 63225610018867)) (node (lf 6107619411) (lf 945840592800858138) (lf 6107619411) (lf 6107619411)) (node (lf 16846348531) (lf 1062940778772611084) (lf 16846348531) (lf 16846348531)) (node (lf 3514795) (lf 1108015258624950308) (lf 3514795) (lf 3514795)))) (node (node (node (lf 116560313417880) (lf 7379535378184181071888) (lf 108863060230186) (lf 116560313417880)) (node (lf 8389107757) (lf 9371864822732938641460) (lf 8389107757) (lf 8389107757)) (node (lf 138003676356763) (lf 1157562556476244038) (lf 138003676356763) (lf 138003676356763)) (node (lf 139105067032763) (lf 765690005334343694) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1319071) (lf 7379481341585722294300) (lf 16375513138) (lf 1319071)) (node (lf 1468220762757857351) (lf 9298239987019668127816) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1777873) (lf 891797393312530440) (lf 1777873) (lf 1777873)) (node (lf 3293453) (lf 8707628899397204787226) (lf 3293453) (lf 3293453))) (node (node (lf 130304812884139) (lf 9150485867354883948574) (lf 9224471024023693590598) (lf 130304812884139)) (node (lf 44535523139655) (lf 91270269943820) (lf 44535523139655) (lf 44535523139655)) (node (lf 68726792478765) (lf 1098993765584617480) (lf 68726792478765) (lf 68726792478765)) (node (lf 3440961) (lf 891806189405683748) (lf 3440961) (lf 3440961))) (node (node (lf 1499191) (lf 9298140890235679752232) (lf 1499191) (lf 1499191)) (node (lf 14564368595) (lf 8657453092) (lf 14564368595) (lf 14564368595)) (node (lf 136905641205973) (lf 111055640870924) (lf 136905641205973) (lf 136905641205973)) (node (lf 3375473) (lf 945847186716246054) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1206988891270283277) (lf 3187075) (lf 111061815083046) (lf 1206988891270283277)) (node (lf 3825639449) (lf 7527172396562072010796) (lf 3825639449) (lf 3825639449)) (node (lf 135804116164807) (lf 1157533967294447658) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204444672215) (lf 13288128524) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 50029859676187) (lf 8855139800492854706200) (lf 9003074050948594499626) (lf 50029859676187)) (node (lf 8523341871) (lf 9298113876334496874550) (lf 8523341871) (lf 8523341871)) (node (lf 14832853197) (lf 1157560359734657128) (lf 14832853197) (lf 14832853197)) (node (lf 114852675792886373586534460) (lf 9224281842053018107918) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 126456052383911) (lf 7822347314543632957468) (lf 1126010965704917060) (lf 126456052383911)) (node (lf 99135754527527676485877768) (lf 9298122900026426048596) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257863) (lf 1125991174495322120) (lf 15638257863) (lf 15638257863)) (node (lf 3473693) (lf 1098962979258925082) (lf 3473693) (lf 3473693))) (node (node (lf 7010555477762724118670) (lf 9372026940224896368670) (lf 9076897073632771997770) (lf 7010555477762724118670)) (node (lf 1712209) (lf 135250735710220) (lf 1712209) (lf 1712209)) (node (lf 9298240007368016167084) (lf 747682203089190924) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3195211) (lf 129749620391972) (lf 3195211) (lf 3195211)))) (node (node (node (lf 113260302041231) (lf 3506559) (lf 135251071254566) (lf 113260302041231)) (node (lf 34638576050203) (lf 9150404811357684154414) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564384981) (lf 1318962) (lf 14564384981) (lf 14564384981)) (node (lf 66528306077785) (lf 15570108428) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 119859250970779) (lf 8043681219631762702360) (lf 945864778902454322) (lf 119859250970779)) (node (lf 466993) (lf 9371864826031473524794) (lf 466993) (lf 466993)) (node (lf 6375989279) (lf 78066265194504) (lf 6375989279) (lf 6375989279)) (node (lf 140204578693311) (lf 747682203089272858) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 127555698294953) (lf 9372062967922403770396) (lf 16778215492) (lf 127555698294953)) (node (lf 1486246157188972619) (lf 2105377) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 136904835899561) (lf 129749620244488) (lf 136904835899561) (lf 136904835899561)) (node (lf 3227943) (lf 8707809043382299934746) (lf 3227943) (lf 3227943))) (node (node (lf 11879702701) (lf 9371765736944066543656) (lf 9224435013918372233320) (lf 11879702701)) (node (lf 14027432081) (lf 10805690382) (lf 14027432081) (lf 14027432081)) (node (lf 8255348851) (lf 111055640756236) (lf 8255348851) (lf 8255348851)) (node (lf 3424599) (lf 1098989367538040868) (lf 3424599) (lf 3424599)))) (node (node (node (lf 679963) (lf 7600815242275805528080) (lf 909820588183814186) (lf 679963)) (node (lf 1126004373065261210) (lf 9298113871936450363438) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 104576584825608357357895706) (lf 141303619682372) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727732002907) (lf 7748326143371455447054) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 10671579279) (lf 9297870667660967264284) (lf 14093533234) (lf 10671579279)) (node (lf 2105529) (lf 9150512912042392404040) (lf 2105529) (lf 2105529)) (node (lf 729169) (lf 945833992576417800) (lf 729169) (lf 729169)) (node (lf 3350935) (lf 7305658335394219212826) (lf 3350935) (lf 3350935))) (node (node (lf 26941055131685) (lf 7600878300367170224158) (lf 9224317901636362715206) (lf 26941055131685)) (node (lf 59928551710733) (lf 127554154201096) (lf 59928551710733) (lf 59928551710733)) (node (lf 8255266891) (lf 13288128520) (lf 8255266891) (lf 8255266891)) (node (lf 3309875) (lf 137449289236506) (lf 3309875) (lf 3309875))) (node (node (lf 7717969971) (lf 7896134297435675148328) (lf 7717969971) (lf 7717969971)) (node (lf 120410953392339) (lf 1062934183112704026) (lf 120410953392339) (lf 120410953392339)) (node (lf 2007157) (lf 1125991174495322124) (lf 2007157) (lf 2007157)) (node (lf 3228003) (lf 16778215460) (lf 3228003) (lf 3228003)))) (node (node (node (lf 14429905055) (lf 7822320286348798918672) (lf 7748542331546732412970) (lf 14429905055)) (node (lf 12685107357) (lf 9372080995515052818484) (lf 12685107357) (lf 12685107357)) (node (lf 138003407790235) (lf 1157559258209747018) (lf 138003407790235) (lf 138003407790235)) (node (lf 9372081034555501134042) (lf 78069889384462) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 29140078370853) (lf 9297942725255005323292) (lf 1126034055449444402) (lf 29140078370853)) (node (lf 179226167328839) (lf 9372081006510169096264) (lf 179226167328839) (lf 179226167328839)) (node (lf 1712289) (lf 1062934181702746120) (lf 1712289) (lf 1712289)) (node (lf 3244303) (lf 9224137733462011756570) (lf 3244303) (lf 3244303))) (node (node (lf 1062952877965025450) (lf 8043708244528061857822) (lf 115462277578826) (lf 1062952877965025450)) (node (lf 52232104534031) (lf 8657453068) (lf 52232104534031) (lf 52232104534031)) (node (lf 62129722466349) (lf 1126027458379579400) (lf 62129722466349) (lf 62129722466349)) (node (lf 3547567) (lf 1062942977795899428) (lf 3547567) (lf 3547567))) (node (node (lf 65425170161715) (lf 9298275998224501112872) (lf 65425170161715) (lf 65425170161715)) (node (lf 16443449557) (lf 141300532297764) (lf 16443449557) (lf 16443449557)) (node (lf 9298276040563618513076) (lf 409612) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3482023) (lf 1107976775717503014) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 40133852274697) (lf 3277173) (lf 11140628518) (lf 40133852274697)) (node (lf 12416639143) (lf 7527091331768779194412) (lf 12416639143) (lf 12416639143)) (node (lf 65427317907527) (lf 141303619682340) (lf 65427317907527) (lf 65427317907527)) (node (lf 2023543) (lf 111055641018380) (lf 2023543) (lf 2023543))) (node (node (lf 14362787998) (lf 8043699229632225706000) (lf 9076707904856236048426) (lf 14362787998)) (node (lf 16980091053) (lf 8855337975369133785142) (lf 16980091053) (lf 16980091053)) (node (lf 9224362949183415074970) (lf 14094180434) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9372076526007534436538) (lf 1107963581577969678) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 160532187676709) (lf 9371765730346996776988) (lf 1062958370958917700) (lf 160532187676709)) (node (lf 117661570236615) (lf 9150666036628746534988) (lf 117661570236615) (lf 117661570236615)) (node (lf 1925349) (lf 3355738120) (lf 1925349) (lf 1925349)) (node (lf 3490065) (lf 1062934181702942746) (lf 3490065) (lf 3490065))) (node (node (lf 34637770743847) (lf 8855392005370522796062) (lf 127556905664586) (lf 34637770743847)) (node (lf 114912858267791) (lf 141300532297740) (lf 114912858267791) (lf 114912858267791)) (node (lf 13429788191944845393964) (lf 16509747208) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3293509) (lf 108856349179940) (lf 3293509) (lf 3293509)))) (node (node (node (lf 25840603766799) (lf 3391869) (lf 115459861659686) (lf 25840603766799)) (node (lf 12416639145) (lf 9298077842039919706156) (lf 12416639145) (lf 12416639145)) (node (lf 9076798002144061571270) (lf 17248370730) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 135805995245751) (lf 1044946171204288524) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 6107160603) (lf 8855193843688383250456) (lf 9224480015829785559082) (lf 6107160603)) (node (lf 17114325179) (lf 9372026953419035902006) (lf 17114325179) (lf 17114325179)) (node (lf 16980353229) (lf 1157562559026380908) (lf 16980353229) (lf 16980353229)) (node (lf 9445872513900345131196) (lf 9076842997451894620174) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 22542605918217) (lf 8855392004271011168284) (lf 1108000964973576260) (lf 22542605918217)) (node (lf 1044953874766045382) (lf 9372026971011221946454) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1108013067185733798) (lf 945849385739436040) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3440927) (lf 8560181047596826542106) (lf 3440927) (lf 3440927))) (node (node (lf 855780147877691534) (lf 7822203205952626606120) (lf 9003056058540317540434) (lf 855780147877691534)) (node (lf 5436448841) (lf 1157509776159227918) (lf 5436448841) (lf 5436448841)) (node (lf 1974385) (lf 909811792090447884) (lf 1974385) (lf 1974385)) (node (lf 3490125) (lf 945864778902454308) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9346855575561) (lf 7379400270195359711248) (lf 93463052173354) (lf 9346855575561)) (node (lf 67623924883483) (lf 9297996778346138517550) (lf 67623924883483) (lf 67623924883483)) (node (lf 16711885013) (lf 141304022384690) (lf 16711885013) (lf 16711885013)) (node (lf 136905641238745) (lf 1099008059235991564) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 85837127663781805736280076) (lf 9372062965723380514840) (lf 1107994367903711282) (lf 85837127663781805736280076)) (node (lf 1564861) (lf 9371927876426256826426) (lf 1564861) (lf 1564861)) (node (lf 14967070879) (lf 4563501064) (lf 14967070879) (lf 14967070879)) (node (lf 1056895) (lf 909811792090529818) (lf 1056895) (lf 1056895))) (node (node (lf 1342130966965354539) (lf 7822176178857304195102) (lf 8560199086184591867974) (lf 1342130966965354539)) (node (lf 119860593524939) (lf 88521021014024) (lf 119860593524939) (lf 119860593524939)) (node (lf 136904835670185) (lf 108856349327368) (lf 136904835670185) (lf 136904835670185)) (node (lf 3162411) (lf 8707908122574102265882) (lf 3162411) (lf 3162411))) (node (node (lf 11879686289) (lf 9297996775047603634216) (lf 137454792163436) (lf 11879686289)) (node (lf 1728595) (lf 765700457674129434) (lf 1728595) (lf 1728595)) (node (lf 7986896947) (lf 135247849357324) (lf 7986896947) (lf 7986896947)) (node (lf 3539291) (lf 14093533220) (lf 3539291) (lf 3539291)))) (node (node (node (lf 14295474329) (lf 7379481334988652527632) (lf 1098971775351947306) (lf 14295474329)) (node (lf 4094124077) (lf 9150666020136072118318) (lf 4094124077) (lf 4094124077)) (node (lf 121510733373595) (lf 945864782056669254) (lf 121510733373595) (lf 121510733373595)) (node (lf 69827243499579) (lf 78069889269774) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 14966579343) (lf 7822176177757792567324) (lf 15570108466) (lf 14966579343)) (node (lf 46734412161093) (lf 9298113886230101524552) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827025) (lf 1107963581577674760) (lf 1827025) (lf 1827025)) (node (lf 3547567) (lf 9002758790178584969242) (lf 3547567) (lf 3547567))) (node (node (lf 59927477723179) (lf 9297996769550045495326) (lf 9003074066341757288518) (lf 59927477723179)) (node (lf 1062970472298815690) (lf 141303619682312) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 15906726059) (lf 1062960569982205960) (lf 15906726059) (lf 15906726059)) (node (lf 3424567) (lf 91264028819492) (lf 3424567) (lf 3424567))) (node (node (lf 33538661834789) (lf 7896161319033439420456) (lf 33538661834789) (lf 33538661834789)) (node (lf 133055538446547) (lf 17248239642) (lf 133055538446547) (lf 133055538446547)) (node (lf 66528305913909) (lf 945849385739436044) (lf 66528305913909) (lf 66528305913909)) (node (lf 3211625) (lf 7748398214159633039398) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1188989885655154697) (lf 3211639) (lf 7748524314949199642662) (lf 1188989885655154697)) (node (lf 16577388711) (lf 7822257251347178405932) (lf 16577388711) (lf 16577388711)) (node (lf 119311441748167) (lf 141298384797734) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528440148023) (lf 557068) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10330573028833030774792) (lf 9298113855443775946768) (lf 9002956957358282653738) (lf 10330573028833030774792)) (node (lf 4228341807) (lf 9371864823832450269238) (lf 4228341807) (lf 4228341807)) (node (lf 6241869853) (lf 1157559258746617938) (lf 6241869853) (lf 6241869853)) (node (lf 68727732084797) (lf 1098956382189158414) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 161631296618535) (lf 7527172387765978988572) (lf 1126008766681628740) (lf 161631296618535)) (node (lf 1646665) (lf 8855392031758801862734) (lf 1646665) (lf 1646665)) (node (lf 1990891) (lf 765703198936973320) (lf 1990891) (lf 1990891)) (node (lf 3408153) (lf 1125984577425653786) (lf 3408153) (lf 3408153))) (node (node (lf 97318524510375) (lf 9298122870339612098590) (lf 129755928952906) (lf 97318524510375)) (node (lf 122609439662223) (lf 141301337702412) (lf 122609439662223) (lf 122609439662223)) (node (lf 139104396091565) (lf 693632409685573644) (lf 139104396091565) (lf 139104396091565)) (node (lf 3227975) (lf 129749620244516) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1215997190170869775) (lf 3506557) (lf 8707908129171172032550) (lf 1215997190170869775)) (node (lf 12416622745) (lf 9372026947921477763116) (lf 12416622745) (lf 12416622745)) (node (lf 5973401625) (lf 141300800766002) (lf 5973401625) (lf 5973401625)) (node (lf 9372063017957968363702) (lf 1126010965704917004) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 120407194837147) (lf 7379481339386699038744) (lf 127550328700978) (lf 120407194837147)) (node (lf 12819226783) (lf 7527172404258653405242) (lf 12819226783) (lf 12819226783)) (node (lf 6376087639) (lf 17249026170) (lf 6376087639) (lf 6376087639)) (node (lf 2089087) (lf 9224434964440348983310) (lf 2089087) (lf 2089087))) (node (node (lf 31338833158153) (lf 9371909845535072895004) (lf 1108013059601662020) (lf 31338833158153)) (node (lf 58829174317131) (lf 9372063002007264231514) (lf 58829174317131) (lf 58829174317131)) (node (lf 62129453998121) (lf 1098971775351734280) (lf 62129453998121) (lf 62129453998121)) (node (lf 3195173) (lf 9076689881661633511450) (lf 3195173) (lf 3195173))) (node (node (lf 7583703087) (lf 9371729708147047514152) (lf 9224435001823744327762) (lf 7583703087)) (node (lf 7583965201) (lf 141296774184974) (lf 7583965201) (lf 7583965201)) (node (lf 132507057856689) (lf 10334978060) (lf 132507057856689) (lf 132507057856689)) (node (lf 3375445) (lf 1098987168514752548) (lf 3375445) (lf 3375445)))) (node (node (node (lf 82209907429036952849072136) (lf 9297861653864642740240) (lf 1044928579018047530) (lf 82209907429036952849072136)) (node (lf 138001394393243) (lf 9150485876150976970798) (lf 138001394393243) (lf 138001394393243)) (node (lf 1794139) (lf 115457378631748) (lf 1794139) (lf 1794139)) (node (lf 9445854497302006923448) (lf 16509747212) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 121508719730843) (lf 6862900449926877265948) (lf 1062960569982206002) (lf 121508719730843)) (node (lf 2105535) (lf 9372062984415078187066) (lf 2105535) (lf 2105535)) (node (lf 17114587343) (lf 98312) (lf 17114587343) (lf 17114587343)) (node (lf 2105599) (lf 10335059994) (lf 2105599) (lf 2105599))) (node (node (lf 129205167055019) (lf 9297915704756752678942) (lf 9076707920249398837318) (lf 129205167055019)) (node (lf 1679437) (lf 17247535112) (lf 1679437) (lf 1679437)) (node (lf 9150634525732254580904) (lf 557064) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3326251) (lf 9224416956638909235226) (lf 3326251) (lf 3326251))) (node (node (lf 16174686353) (lf 7822320299542938452008) (lf 137455463252086) (lf 16174686353)) (node (lf 63228026200147) (lf 891801247240732698) (lf 63228026200147) (lf 63228026200147)) (node (lf 16577896691) (lf 91264028819468) (lf 16577896691) (lf 16577896691)) (node (lf 3440993) (lf 15570108452) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1745053) (lf 7379517363785671557136) (lf 7748524317148222898218) (lf 1745053)) (node (lf 4094074909) (lf 9371765743541136310324) (lf 4094074909) (lf 4094074909)) (node (lf 122610245066907) (lf 1157554859894734918) (lf 122610245066907) (lf 122610245066907)) (node (lf 140204713140459) (lf 91268994875406) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 270365) (lf 9371702679952213475356) (lf 1099008059235991602) (lf 270365)) (node (lf 178126521466949) (lf 9371909869724328706120) (lf 178126521466949) (lf 178126521466949)) (node (lf 1810641) (lf 765696601867108360) (lf 1810641) (lf 1810641)) (node (lf 3326217) (lf 7305676349792728727578) (lf 3326217) (lf 3326217))) (node (node (lf 59926403915789) (lf 7896107270340352737310) (lf 135253218738246) (lf 59926403915789)) (node (lf 129757137707210) (lf 88521021014028) (lf 129757137707210) (lf 129757137707210)) (node (lf 1126029664986939562) (lf 1044950569250865160) (lf 1126029664986939562) (lf 1126029664986939562)) (node (lf 3350935) (lf 1125991174495322148) (lf 3350935) (lf 3350935))) (node (node (lf 16443187381) (lf 8855401018067335692328) (lf 16443187381) (lf 16443187381)) (node (lf 64327672045637) (lf 1107970179386490906) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724936101522781667380) (lf 1125993373518610444) (lf 13724936101522781667380) (lf 13724936101522781667380)) (node (lf 3244397) (lf 91264028917798) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 42333143965709) (lf 3424633) (lf 7748542329347709157414) (lf 42333143965709)) (node (lf 3825655833) (lf 9150422824656682041388) (lf 3825655833) (lf 3825655833)) (node (lf 14564384967) (lf 93469293297706) (lf 14564384967) (lf 14564384967)) (node (lf 13798705064518622036022) (lf 945864778902454284) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 1269787) (lf 9372080975723843518480) (lf 127554758180906) (lf 1269787)) (node (lf 4228309023) (lf 9298086854736732602422) (lf 4228309023) (lf 4228309023)) (node (lf 6241755165) (lf 1157554862176436328) (lf 6241755165) (lf 6241755165)) (node (lf 114852675792889672658419804) (lf 8707773007988211138574) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 127005875364007) (lf 9371846795140289593372) (lf 13556596804) (lf 127005875364007)) (node (lf 40136939708425) (lf 9298239990318203011150) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443613413) (lf 909818389160312840) (lf 16443613413) (lf 16443613413)) (node (lf 3522841) (lf 1044919782925172762) (lf 3522841) (lf 3522841))) (node (node (lf 96218744414351) (lf 9298140884738121613342) (lf 134153975529546) (lf 96218744414351)) (node (lf 999913480378728590) (lf 2105356) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 130307497500845) (lf 9529573388) (lf 130307497500845) (lf 130307497500845)) (node (lf 3490121) (lf 108856349327396) (lf 3490121) (lf 3490121)))) (node (node (node (lf 113811198713999) (lf 3408255) (lf 129753513033766) (lf 113811198713999)) (node (lf 16711622809) (lf 7600878309163263246382) (lf 16711622809) (lf 16711622809)) (node (lf 8120901705) (lf 141302814277682) (lf 8120901705) (lf 8120901705)) (node (lf 9372058511608756486326) (lf 1098993765584617484) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 119857371906203) (lf 8043618169236979400728) (lf 135247849619506) (lf 119857371906203)) (node (lf 516145) (lf 9298059835337991585850) (lf 516145) (lf 516145)) (node (lf 8523604055) (lf 1157562559563251828) (lf 8523604055) (lf 8523604055)) (node (lf 14093889002893308837950) (lf 9076897040647423164430) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 128105521160359) (lf 9371927859933582409756) (lf 1108015258624950340) (lf 128105521160359)) (node (lf 1486237360290627659) (lf 9372081028500401651824) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 136905372803303) (lf 111055640870920) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326245) (lf 111061009776666) (lf 3326245) (lf 3326245))) (node (node (lf 3288670225) (lf 8855256902879259574312) (lf 9076897078030818508882) (lf 3288670225)) (node (lf 14027448465) (lf 1044923633766301710) (lf 14027448465) (lf 14027448465)) (node (lf 9445818463007429755056) (lf 3355738124) (lf 9445818463007429755056) (lf 9445818463007429755056)) (node (lf 3490133) (lf 1044946171204288548) (lf 3490133) (lf 3490133)))) (node (node (node (lf 936845490254913678) (lf 8043492064049366286352) (lf 1107978974740758570) (lf 936845490254913678)) (node (lf 138001260044443) (lf 9150512897748741242926) (lf 138001260044443) (lf 138001260044443)) (node (lf 50033349713947) (lf 141303082745924) (lf 50033349713947) (lf 50033349713947)) (node (lf 69827377979499) (lf 1126035154961088524) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 52231030431771) (lf 7895918118056491204636) (lf 1126010965704917042) (lf 52231030431771)) (node (lf 2105533) (lf 9298077857433082495048) (lf 2105533) (lf 2105533)) (node (lf 778329) (lf 765690004797243400) (lf 778329) (lf 778329)) (node (lf 3219847) (lf 6272640667264605274138) (lf 3219847) (lf 3219847))) (node (node (lf 128655344107691) (lf 8043564129339985739806) (lf 115462009143366) (lf 128655344107691)) (node (lf 42336231399437) (lf 115454224113672) (lf 42336231399437) (lf 42336231399437)) (node (lf 8255283307) (lf 909835981346619400) (lf 8255283307) (lf 8255283307)) (node (lf 3162419) (lf 9224434971037418749978) (lf 3162419) (lf 3162419))) (node (node (lf 3959857203) (lf 9371846801737359360040) (lf 3959857203) (lf 3959857203)) (node (lf 7718232147) (lf 1157540563290570778) (lf 7718232147) (lf 7718232147)) (node (lf 16577880275) (lf 11140382732) (lf 16577880275) (lf 16577880275)) (node (lf 3539297) (lf 1126029657402867748) (lf 3539297) (lf 3539297)))) (node (node (node (lf 12282224793) (lf 8043618164838932889616) (lf 9002902914162754109482) (lf 12282224793)) (node (lf 8389107741) (lf 9150512901047276126260) (lf 8389107741) (lf 8389107741)) (node (lf 138003407855819) (lf 1157540566511796298) (lf 138003407855819) (lf 138003407855819)) (node (lf 140204578791643) (lf 765690006542303246) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 1319069) (lf 7600842270470639566876) (lf 16509747250) (lf 1319069)) (node (lf 1468220762757857351) (lf 9372026963314640552008) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2105561) (lf 909811792090447880) (lf 2105561) (lf 2105561)) (node (lf 3326221) (lf 93468823470106) (lf 3326221) (lf 3326221))) (node (node (lf 103365905588394) (lf 9298059819944828796958) (lf 9224480031222948347974) (lf 103365905588394)) (node (lf 44535523106831) (lf 93469293232140) (lf 44535523106831) (lf 44535523106831)) (node (lf 59930564993069) (lf 1126015363751493640) (lf 59930564993069) (lf 59930564993069)) (node (lf 3473729) (lf 909820588183601188) (lf 3473729) (lf 3473729))) (node (node (lf 65424767508531) (lf 9371927866530652176424) (lf 65424767508531) (lf 65424767508531)) (node (lf 134705007206611) (lf 17247387684) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905641074869) (lf 115454224252940) (lf 136905641074869) (lf 136905641074869)) (node (lf 3408241) (lf 1044926379994791974) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1207006483456327693) (lf 3219847) (lf 9076707902657212792870) (lf 1207006483456327693)) (node (lf 8120639541) (lf 8855337969871575646252) (lf 8120639541) (lf 8120639541)) (node (lf 14430134471) (lf 1157536166317735978) (lf 14430134471) (lf 14430134471)) (node (lf 140204444672183) (lf 1098987168514752524) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 3959660571) (lf 9371648634557661675544) (lf 9224434979833511772202) (lf 3959660571)) (node (lf 8523341855) (lf 9371900852629469298742) (lf 8523341855) (lf 8523341855)) (node (lf 16980353243) (lf 1157562558757945448) (lf 16980353243) (lf 16980353243)) (node (lf 139105067245805) (lf 8560235084195285319694) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 126456052433063) (lf 7896134290838605381660) (lf 1044950569250865220) (lf 126456052433063)) (node (lf 128107132035271) (lf 9298239993616737894484) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257831) (lf 93461844148232) (lf 15638257831) (lf 15638257831)) (node (lf 3490077) (lf 1107970178647883802) (lf 3490077) (lf 3490077))) (node (node (lf 855780697969082534) (lf 9372080983420424912926) (lf 9224471026222716846154) (lf 855780697969082534)) (node (lf 5436465229) (lf 135248588226572) (lf 5436465229) (lf 5436465229)) (node (lf 8855504637150434525356) (lf 765696601867108364) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3244363) (lf 557092) (lf 3244363) (lf 3244363)))) (node (node (node (lf 113261375783055) (lf 3539327) (lf 137450094542886) (lf 113261375783055)) (node (lf 67624193450011) (lf 9297978763947629002798) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564384969) (lf 1056818) (lf 14564384969) (lf 14564384969)) (node (lf 66528306077753) (lf 1099005860212703244) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1286173) (lf 9298059816646293913624) (lf 1044943972181000242) (lf 1286173)) (node (lf 1056825) (lf 8043735281518988918842) (lf 1056825) (lf 1056825)) (node (lf 8523603999) (lf 84664140267528) (lf 8523603999) (lf 8523603999)) (node (lf 9445881521099733975230) (lf 765696601867190298) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1400875) (lf 9372080982320913285148) (lf 1108019656671526980) (lf 1400875)) (node (lf 120410416455883) (lf 10804625416) (lf 120410416455883) (lf 120410416455883)) (node (lf 128108474212521) (lf 409608) (lf 128108474212521) (lf 128108474212521)) (node (lf 3309863) (lf 115459056353306) (lf 3309863) (lf 3309863))) (node (node (lf 11879702697) (lf 7379535391378320605224) (lf 137454523727976) (lf 11879702697)) (node (lf 16174948553) (lf 17248141326) (lf 16174948553) (lf 16174948553)) (node (lf 7852679251) (lf 115454224138252) (lf 7852679251) (lf 7852679251)) (node (lf 3490135) (lf 1107996566926999588) (lf 3490135) (lf 3490135)))) (node (node (node (lf 679987) (lf 8855193839290336739344) (lf 945849385739649066) (lf 679987)) (node (lf 9224227824150619963546) (lf 9371900848231422787630) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510733439179) (lf 135250735710276) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727732002875) (lf 84671925010446) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 12819095707) (lf 9371657643955939688476) (lf 1098993765584617522) (lf 12819095707)) (node (lf 1450145) (lf 9298086864632337252424) (lf 1450145) (lf 1450145)) (node (lf 663585) (lf 1044913185854963720) (lf 663585) (lf 663585)) (node (lf 3416479) (lf 7748380193164053757978) (lf 3416479) (lf 3416479))) (node (node (lf 59926672416811) (lf 7822239229252087496734) (lf 127556637229126) (lf 59926672416811)) (node (lf 59928551661581) (lf 141302814277640) (lf 59928551661581) (lf 59928551661581)) (node (lf 8255266859) (lf 1098987168514752520) (lf 8255266859) (lf 8255266859)) (node (lf 3326259) (lf 9076897047244492931098) (lf 3326259) (lf 3326259))) (node (node (lf 7718002739) (lf 8855364989270316662824) (lf 7718002739) (lf 7718002739)) (node (lf 133605361377491) (lf 1157554856941944858) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528306159669) (lf 93461844148236) (lf 66528306159669) (lf 66528306159669)) (node (lf 3260771) (lf 1126035154961088548) (lf 3260771) (lf 3260771)))) (node (node (node (lf 12215107736) (lf 8043681215233716191248) (lf 8560199070791429079082) (lf 12215107736)) (node (lf 16980091067) (lf 8043618185729653817398) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956933029675210) (lf 1157560357721391178) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9372081034555501134010) (lf 909805195020877838) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1315079681447624741) (lf 7822239228152575868956) (lf 1126035154961088562) (lf 1315079681447624741)) (node (lf 118211393167559) (lf 9298086866831360507980) (lf 118211393167559) (lf 118211393167559)) (node (lf 9445732885817342951584) (lf 10334978056) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3293455) (lf 84666959151130) (lf 3293455) (lf 3293455))) (node (node (lf 129754989961386) (lf 9298086841542593069086) (lf 9002956974950468698186) (lf 129754989961386)) (node (lf 12322848423588720623630) (lf 17247387660) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 68726792233005) (lf 15838576648) (lf 68726792233005) (lf 68726792233005)) (node (lf 3178821) (lf 11408850980) (lf 3178821) (lf 3178821))) (node (node (lf 65424633258023) (lf 9372062974519473537064) (lf 65424633258023) (lf 65424633258023)) (node (lf 16443482325) (lf 141301337702436) (lf 16443482325) (lf 16443482325)) (node (lf 9298276040563618382004) (lf 134148203626508) (lf 9298276040563618382004) (lf 9298276040563618382004)) (node (lf 3506545) (lf 1125991174495420454) (lf 3506545) (lf 3506545)))))) (node (node (node (node (node (lf 40134926016521) (lf 3309941) (lf 1098969576328691750) (lf 40134926016521)) (node (lf 135802102669479) (lf 9297978762848117375020) (lf 135802102669479) (lf 135802102669479)) (node (lf 12617996333166656897094) (lf 141303753916452) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 69827109511283) (lf 115454224400396) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1253401) (lf 9371864802941729341456) (lf 8560235099588448108586) (lf 1253401)) (node (lf 16980091037) (lf 9150485880549023481910) (lf 16980091037) (lf 16980091037)) (node (lf 9224371956382669815962) (lf 17248698450) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072701) (lf 1125977980355887118) (lf 2072701) (lf 2072701))) (node (node (lf 1368103) (lf 8043618171436002656284) (lf 13288128580) (lf 1368103)) (node (lf 126457663258823) (lf 9372026965513663807564) (lf 126457663258823) (lf 126457663258823)) (node (lf 1990885) (lf 111055640756232) (lf 1990885) (lf 1990885)) (node (lf 3522833) (lf 10335174682) (lf 3522833) (lf 3522833))) (node (node (lf 25841409253391) (lf 9298113863140357341214) (lf 9003056054142271029322) (lf 25841409253391)) (node (lf 122609439695047) (lf 111055640731660) (lf 122609439695047) (lf 122609439695047)) (node (lf 132507057873069) (lf 16778215432) (lf 132507057873069) (lf 132507057873069)) (node (lf 3342661) (lf 111055640870948) (lf 3342661) (lf 3342661)))) (node (node (node (lf 43432789811215) (lf 3416479) (lf 9002956955159259398182) (lf 43432789811215)) (node (lf 12416639129) (lf 9371864818334892130348) (lf 12416639129) (lf 12416639129)) (node (lf 5973401685) (lf 1157560355573907498) (lf 5973401685) (lf 5973401685)) (node (lf 140204310323383) (lf 13556596748) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 50031738740763) (lf 9297915701458217795608) (lf 108856349327410) (lf 50031738740763)) (node (lf 12819292335) (lf 9298276005921082507318) (lf 12819292335) (lf 12819292335)) (node (lf 14832738461) (lf 17248977012) (lf 14832738461) (lf 14832738461)) (node (lf 9445872513900345000124) (lf 9224416950041839468558) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 57727112241189) (lf 9371900838335818137628) (lf 1126015363751493700) (lf 57727112241189)) (node (lf 127557846040777) (lf 9372081014206750490710) (lf 127557846040777) (lf 127557846040777)) (node (lf 1908841) (lf 1044928579017981960) (lf 1908841) (lf 1908841)) (node (lf 3490079) (lf 8707755000186771390490) (lf 3490079) (lf 3490079))) (node (node (lf 1450033) (lf 8855220874082240544808) (lf 9224416987425234813010) (lf 1450033)) (node (lf 7583965261) (lf 141296773922830) (lf 7583965261) (lf 7583965261)) (node (lf 13577380161132188794928) (lf 945840589646282764) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3359055) (lf 1044943972181000228) (lf 3359055) (lf 3359055)))) (node (node (node (lf 26939175854093) (lf 7600761199080276983824) (lf 891806189405749290) (lf 26939175854093)) (node (lf 94905178124558541550665754) (lf 9371783754641110941742) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711885001) (lf 108862456250436) (lf 16711885001) (lf 16711885001)) (node (lf 136905641107641) (lf 1108015258624950284) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10478164998020239958028) (lf 9372080980121890029592) (lf 1126008766681628722) (lf 10478164998020239958028)) (node (lf 1564857) (lf 9150666026733141884986) (lf 1564857) (lf 1564857)) (node (lf 14967038159) (lf 108856348868616) (lf 14967038159) (lf 14967038159)) (node (lf 1056893) (lf 945840589646364698) (lf 1056893) (lf 1056893))) (node (node (lf 1342130966965370923) (lf 7895963155152276619294) (lf 8707773038774536716358) (lf 1342130966965370923)) (node (lf 128656686547147) (lf 3355713544) (lf 128656686547147) (lf 128656686547147)) (node (lf 9150666052579048063176) (lf 111055641018376) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3195179) (lf 127553684439066) (lf 3195179) (lf 3195179))) (node (node (lf 16174686381) (lf 9371783751342576058408) (lf 9224471044914414518380) (lf 16174686381)) (node (lf 50033618231379) (lf 1157518573057687578) (lf 50033618231379) (lf 50033618231379)) (node (lf 8255332435) (lf 137447141048332) (lf 8255332435) (lf 8255332435)) (node (lf 3318163) (lf 1098993765584617508) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1482905) (lf 8855220860888101011472) (lf 1107978974740906026) (lf 1482905)) (node (lf 4094124061) (lf 9298239972726016966702) (lf 4094124061) (lf 4094124061)) (node (lf 138003542139035) (lf 1157540566243360838) (lf 138003542139035) (lf 138003542139035)) (node (lf 67627146502203) (lf 945833992576598030) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 8191210140627843104910) (lf 7895963154052764991516) (lf 1108013059601662002) (lf 8191210140627843104910)) (node (lf 1459212463857270853) (lf 9371900862525073948744) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 2105567) (lf 1125977980355592200) (lf 2105567) (lf 2105567)) (node (lf 3178761) (lf 9076545766473557393434) (lf 3178761) (lf 3178761))) (node (node (lf 59926403964941) (lf 9371783745845017919518) (lf 9076861042636729712710) (lf 59926403964941)) (node (lf 120960239378634) (lf 141303753916424) (lf 120960239378634) (lf 120960239378634)) (node (lf 16846250187) (lf 13556596744) (lf 16846250187) (lf 16846250187)) (node (lf 3522871) (lf 891803990382395428) (lf 3522871) (lf 3522871))) (node (node (lf 64324987412517) (lf 8855392010868080934952) (lf 64324987412517) (lf 64324987412517)) (node (lf 1744981) (lf 1098966830100152346) (lf 1744981) (lf 1744981)) (node (lf 68727329169461) (lf 11408850956) (lf 68727329169461) (lf 68727329169461)) (node (lf 3309929) (lf 8707628905994274553894) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1188989886728896521) (lf 3252619) (lf 8560181054193896308774) (lf 1188989886728896521)) (node (lf 1107989974287311014) (lf 7896044227642150830124) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 135804250415315) (lf 1157540564095877158) (lf 135804250415315) (lf 135804250415315)) (node (lf 65428660084791) (lf 134148203773964) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1515673) (lf 9298122862643030704144) (lf 9076743933653255077930) (lf 1515673)) (node (lf 4228341791) (lf 7822347328837284118582) (lf 4228341791) (lf 4228341791)) (node (lf 6241820749) (lf 1108000965712068690) (lf 6241820749) (lf 6241820749)) (node (lf 68727731888189) (lf 1125977980356034574) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 161631833489447) (lf 7896107269240841109532) (lf 945866977925742660) (lf 161631833489447)) (node (lf 44535120453701) (lf 9298122896727891165262) (lf 44535120453701) (lf 44535120453701)) (node (lf 133056612319460) (lf 91262820859912) (lf 133056612319460) (lf 133056612319460)) (node (lf 3424537) (lf 891797393312874522) (lf 3424537) (lf 3424537))) (node (node (lf 97318524510351) (lf 9371909846634584522782) (lf 9003074068540780544074) (lf 97318524510351)) (node (lf 999913480378728646) (lf 127554154201100) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 132507057627309) (lf 78068681129996) (lf 132507057627309) (lf 132507057627309)) (node (lf 3260743) (lf 409636) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1216014782356914191) (lf 3539325) (lf 127554489745446) (lf 1216014782356914191)) (node (lf 16711622837) (lf 9372080991117006307372) (lf 16711622837) (lf 16711622837)) (node (lf 5973385289) (lf 141301337702450) (lf 5973385289) (lf 5973385289)) (node (lf 9372063017957968232630) (lf 1044950569250865164) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 120409073885339) (lf 7379517368183718068248) (lf 129749620391986) (lf 120409073885339)) (node (lf 17114325167) (lf 8043681238323460374586) (lf 17114325167) (lf 17114325167)) (node (lf 6376087631) (lf 1108019659557224564) (lf 6376087631) (lf 6376087631)) (node (lf 14093889002893577470046) (lf 134149948997646) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 57727112224777) (lf 8855419025868775440412) (lf 1126027458379579460) (lf 57727112224777)) (node (lf 58829979623499) (lf 9372081016405773746266) (lf 58829979623499) (lf 58829979623499)) (node (lf 66527500509225) (lf 1107978974740693000) (lf 66527500509225) (lf 66527500509225)) (node (lf 3227941) (lf 9224263834251578359834) (lf 3227941) (lf 3227941))) (node (node (lf 3288703017) (lf 6863008542915004121128) (lf 134154512400466) (lf 3288703017)) (node (lf 14027448525) (lf 909815644944941070) (lf 14027448525) (lf 14027448525)) (node (lf 1153054011597586640) (lf 1098962979258581004) (lf 1153054011597586640) (lf 1153054011597586640)) (node (lf 3391829) (lf 1107994367903711268) (lf 3391829) (lf 3391829)))) (node (node (node (lf 82209907429036952849055752) (lf 9371648630159615164432) (lf 1062942977795964970) (lf 82209907429036952849055752)) (node (lf 105015911211163) (lf 9298059828740921819182) (lf 105015911211163) (lf 105015911211163)) (node (lf 51133398278219) (lf 141301337702468) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445854496202495295672) (lf 16778215436) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 990895282853224602) (lf 7379409283991684235292) (lf 13556596786) (lf 990895282853224602)) (node (lf 1548473) (lf 9372080998813587701818) (lf 1548473) (lf 1548473)) (node (lf 14966972575) (lf 134148203315208) (lf 14966972575) (lf 14966972575)) (node (lf 2105597) (lf 1098962979258662938) (lf 2105597) (lf 2105597))) (node (node (lf 102266259734699) (lf 6862963501421172195358) (lf 9224281872839343685702) (lf 102266259734699)) (node (lf 44535388921925) (lf 108862456250376) (lf 44535388921925) (lf 44535388921925)) (node (lf 9150666052579047833768) (lf 134148203773960) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3391789) (lf 129752707727386) (lf 3391789) (lf 3391789))) (node (node (lf 32439284441139) (lf 7896107275837910876200) (lf 9224480056511715786868) (lf 32439284441139)) (node (lf 6107603027) (lf 909815645750247450) (lf 6107603027) (lf 6107603027)) (node (lf 16846332147) (lf 891803990382395404) (lf 16846332147) (lf 16846332147)) (node (lf 3473761) (lf 1126027458379579428) (lf 3473761) (lf 3473761)))) (node (node (node (lf 14295670941) (lf 9297978747454954586128) (lf 8560181056392919564330) (lf 14295670941)) (node (lf 8389107765) (lf 8043618184630142189620) (lf 8389107765) (lf 8389107765)) (node (lf 138003676356811) (lf 13288874054) (lf 138003676356811) (lf 138003676356811)) (node (lf 139105067229371) (lf 9002758783581515202574) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 270361) (lf 6862963500321660567580) (lf 1108015258624950322) (lf 270361)) (node (lf 1630279) (lf 9298140907827865796680) (lf 1630279) (lf 1630279)) (node (lf 2105565) (lf 84665750994952) (lf 2105565) (lf 2105565)) (node (lf 3178765) (lf 7748398207562563272730) (lf 3178765) (lf 3178765))) (node (node (lf 90673421238059478307651596) (lf 8043681222930297585694) (lf 137452242026566) (lf 90673421238059478307651596)) (node (lf 129757137731789) (lf 10804822028) (lf 129757137731789) (lf 129757137731789)) (node (lf 1941613) (lf 1062964968028782600) (lf 1941613) (lf 1941613)) (node (lf 3375425) (lf 93461844148260) (lf 3375425) (lf 3375425))) (node (node (lf 16443220149) (lf 9298122875837170237480) (lf 16443220149) (lf 16443220149)) (node (lf 12544308438262711230546) (lf 1157562553523453978) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 139104933028053) (lf 4563812364) (lf 139104933028053) (lf 139104933028053)) (node (lf 3342701) (lf 891803990382493734) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 42334217707533) (lf 3449251) (lf 8560199068592405823526) (lf 42334217707533)) (node (lf 8120639543) (lf 9297996777246626889772) (lf 8120639543) (lf 8120639543)) (node (lf 16577667287) (lf 141298653085738) (lf 16577667287) (lf 16577667287)) (node (lf 13798732086116386258998) (lf 1044943972181000204) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 2080612379) (lf 7379400274593406222360) (lf 9003056036550084984874) (lf 2080612379)) (node (lf 8523341879) (lf 9371873831031705026614) (lf 8523341879) (lf 8523341879)) (node (lf 8389369885) (lf 17248878696) (lf 8389369885) (lf 8389369885)) (node (lf 114852675792889672658288700) (lf 111060204470286) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 100067236446375) (lf 8043699236229295472668) (lf 1098989367538040900) (lf 100067236446375)) (node (lf 57729259986953) (lf 9372062995410194464846) (lf 57729259986953) (lf 57729259986953)) (node (lf 134156258181349) (lf 945847186716147720) (lf 134156258181349) (lf 134156258181349)) (node (lf 3375389) (lf 1062934181703090202) (lf 3375389) (lf 3375389))) (node (node (lf 105015105904783) (lf 9371927861033094037534) (lf 135253487173706) (lf 105015105904783)) (node (lf 999913480378695822) (lf 134148203487244) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 139104127393965) (lf 1107963581577674764) (lf 139104127393965) (lf 139104127393965)) (node (lf 3539273) (lf 111055641018404) (lf 3539273) (lf 3539273)))) (node (node (node (lf 113811198828687) (lf 3441023) (lf 9003074048749571244070) (lf 113811198828687)) (node (lf 1531963) (lf 7822239238048180518958) (lf 1531963) (lf 1531963)) (node (lf 5973286937) (lf 141303082745906) (lf 5973286937) (lf 5973286937)) (node (lf 2039929) (lf 1126015363751493644) (lf 2039929) (lf 2039929))) (node (node (lf 981886983952629915) (lf 7527172385566955733016) (lf 137447141310514) (lf 981886983952629915)) (node (lf 516129) (lf 9371846811632964010042) (lf 516129) (lf 516129)) (node (lf 6376054815) (lf 1126035157578367094) (lf 6376054815) (lf 6376054815)) (node (lf 140204578889951) (lf 9224470993237368012814) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 101166882300070) (lf 9298239962830412316700) (lf 1126029657402867780) (lf 101166882300070)) (node (lf 1486246156383649867) (lf 9372081032898448162936) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 136904835915977) (lf 115454224252936) (lf 136904835915977) (lf 136904835915977)) (node (lf 3162407) (lf 9002920919765170602010) (lf 3162407) (lf 3162407))) (node (node (lf 7583703081) (lf 9150404808059149271080) (lf 9224471030620763357266) (lf 7583703081)) (node (lf 14027432137) (lf 1062938032275816462) (lf 14027432137) (lf 14027432137)) (node (lf 1990771) (lf 4563697676) (lf 1990771) (lf 1990771)) (node (lf 3539285) (lf 1062960569982205988) (lf 3539285) (lf 3539285)))) (node (node (node (lf 114361021759633) (lf 8855148803294062952464) (lf 1125993373518676010) (lf 114361021759633)) (node (lf 855787295844155546) (lf 9298086850338686091310) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 67626072629275) (lf 1318980) (lf 67626072629275) (lf 67626072629275)) (node (lf 69827377979483) (lf 693632411296284686) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 10551960982613844549658) (lf 8043492070646436053020) (lf 1044950569250865202) (lf 10551960982613844549658)) (node (lf 1515697) (lf 9371864833728054919240) (lf 1515697) (lf 1515697)) (node (lf 778273) (lf 78068681129992) (lf 778273) (lf 778273)) (node (lf 3252619) (lf 747682203894595610) (lf 3252619) (lf 3252619))) (node (node (lf 128655344124075) (lf 8043591150937750011934) (lf 9002956972751445442630) (lf 128655344124075)) (node (lf 59929625469003) (lf 115457378631688) (lf 59929625469003) (lf 59929625469003)) (node (lf 7315742795) (lf 945864778902454280) (lf 7315742795) (lf 7315742795)) (node (lf 3195187) (lf 134150754304026) (lf 3195187) (lf 3195187))) (node (node (lf 7717953587) (lf 9371864816135868874792) (lf 7717953587) (lf 7717953587)) (node (lf 7718264915) (lf 1044923634571608090) (lf 7718264915) (lf 7718264915)) (node (lf 16846315731) (lf 1098969576328445964) (lf 16846315731) (lf 16846315731)) (node (lf 3162467) (lf 16375513124) (lf 3162467) (lf 3162467)))) (node (node (node (lf 14429708441) (lf 7527172381168909221904) (lf 9076689890457726533674) (lf 14429708441)) (node (lf 12685107381) (lf 9150539922645040398388) (lf 12685107381) (lf 12685107381)) (node (lf 120410684874907) (lf 1157552661139882058) (lf 120410684874907) (lf 120410684874907)) (node (lf 140204578660539) (lf 93468018163726) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1319065) (lf 7822203199355556839452) (lf 16778215474) (lf 1319065)) (node (lf 179225630408775) (lf 9298276015816687157320) (lf 179225630408775) (lf 179225630408775)) (node (lf 1777825) (lf 945840589646282760) (lf 1777825) (lf 1777825)) (node (lf 3162383) (lf 9002776804577094483994) (lf 3162383) (lf 3162383))) (node (node (lf 1062952877965025450) (lf 8043699237328807100446) (lf 8560235117180634153034) (lf 1062952877965025450)) (node (lf 52232104534087) (lf 3355713548) (lf 52232104534087) (lf 52232104534087)) (node (lf 68727060930637) (lf 15570108424) (lf 68727060930637) (lf 68727060930637)) (node (lf 3506497) (lf 945849385739436068) (lf 3506497) (lf 3506497))) (node (node (lf 65424767508519) (lf 9298239969427482083368) (lf 65424767508519) (lf 65424767508519)) (node (lf 14832804051) (lf 10805084196) (lf 14832804051) (lf 14832804051)) (node (lf 139104664461493) (lf 127550328553484) (lf 139104664461493) (lf 139104664461493)) (node (lf 3441009) (lf 1062940778772709414) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1207006484530069517) (lf 3244411) (lf 9224281855247157641254) (lf 1207006484530069517)) (node (lf 3825541145) (lf 9298059827641410191404) (lf 3825541145) (lf 3825541145)) (node (lf 16577650899) (lf 1157540564364312618) (lf 16577650899) (lf 16577650899)) (node (lf 136905775440087) (lf 1107994367903711244) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 6107144219) (lf 7379409281792660979736) (lf 134151828045866) (lf 6107144219)) (node (lf 12819325111) (lf 9150566945342316298294) (lf 12819325111) (lf 12819325111)) (node (lf 14832853149) (lf 17248911468) (lf 14832853149) (lf 14832853149)) (node (lf 139105067245757) (lf 115458251046926) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1384489) (lf 8855364982673246896156) (lf 1062964968028782660) (lf 1384489)) (node (lf 128107668906183) (lf 9372026969911710318676) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577781959) (lf 93463052107784) (lf 16577781959) (lf 16577781959)) (node (lf 3522845) (lf 1125984577425801242) (lf 3522845) (lf 3522845))) (node (node (lf 792729753094504590) (lf 6715398561528040243240) (lf 9224480033421971603530) (lf 792729753094504590)) (node (lf 5436465225) (lf 141303753916428) (lf 5436465225) (lf 5436465225)) (node (lf 9298240007368015970476) (lf 84665750994956) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3293515) (lf 134148203773988) (lf 3293515) (lf 3293515)))) (node (node (node (lf 927837191354318991) (lf 7379382255796850196496) (lf 9076897053841562697766) (lf 927837191354318991)) (node (lf 32439015923739) (lf 7600896323561772761134) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711885015) (lf 2105394) (lf 16711885015) (lf 16711885015)) (node (lf 113643749955257345633878072) (lf 1108013059601661964) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 33537051025421) (lf 9371846792941266337816) (lf 1062958370958917682) (lf 33537051025421)) (node (lf 401441) (lf 8855419042361449857082) (lf 401441) (lf 401441)) (node (lf 14967070935) (lf 91262015340552) (lf 14967070935) (lf 14967070935)) (node (lf 1153061709118423230) (lf 84665751076890) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 32438747504683) (lf 6420223629252828135454) (lf 1126034055449444420) (lf 32438747504683)) (node (lf 129207314784459) (lf 17247076360) (lf 129207314784459) (lf 129207314784459)) (node (lf 136905372803273) (lf 134148203626504) (lf 136905372803273) (lf 136905372803273)) (node (lf 3326247) (lf 9002956948562189631514) (lf 3326247) (lf 3326247))) (node (node (lf 11879702673) (lf 8043618178033072422952) (lf 9224471042715391262824) (lf 11879702673)) (node (lf 14027399313) (lf 1157559254183215118) (lf 14027399313) (lf 14027399313)) (node (lf 7852679219) (lf 127550328438796) (lf 7852679219) (lf 7852679219)) (node (lf 3539287) (lf 1126010965704917028) (lf 3539287) (lf 3539287)))) (node (node (node (lf 150638596341786) (lf 6862963493724590800912) (lf 1044928579018194986) (lf 150638596341786)) (node (lf 1126003273486385306) (lf 9150548926545760272430) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 138003542139091) (lf 141303753916484) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727731871803) (lf 9002704740385986658318) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 14966579355) (lf 6715371533333206204444) (lf 1108000964973576242) (lf 14966579355)) (node (lf 2105521) (lf 7896161336625625464904) (lf 2105521) (lf 2105521)) (node (lf 106390194915959185433296928) (lf 1062927584632881160) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3449251) (lf 8560036932408750424090) (lf 3449251) (lf 3449251))) (node (node (lf 33538124898341) (lf 8043600158137004769310) (lf 9003056051943247773766) (lf 33538124898341)) (node (lf 100344827939109294114947084) (lf 141303082745864) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7181262891) (lf 1126008766681628680) (lf 7181262891) (lf 7181262891)) (node (lf 3473717) (lf 9224470999834437779482) (lf 3473717) (lf 3473717))) (node (node (lf 11289920815357227335731) (lf 9150512894450206359592) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 119861130461395) (lf 10335035418) (lf 119861130461395) (lf 119861130461395)) (node (lf 64329148440629) (lf 93463052107788) (lf 64329148440629) (lf 64329148440629)) (node (lf 3309923) (lf 765703200681836582) (lf 3309923) (lf 3309923)))) (node (node (node (lf 14362591384) (lf 8855337954478412857360) (lf 8707773023381373927466) (lf 14362591384)) (node (lf 12685058221) (lf 8855274924974350483510) (lf 12685058221) (lf 12685058221)) (node (lf 8191345281055680184474) (lf 1157562556744679498) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9372081034555501002938) (lf 945833992576712718) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 1315079681447624741) (lf 7896026204447548293148) (lf 909835981346619460) (lf 1315079681447624741)) (node (lf 127007486189767) (lf 9371900864724097204300) (lf 127007486189767) (lf 127007486189767)) (node (lf 942187) (lf 1098962979258581000) (lf 942187) (lf 942187)) (node (lf 3326223) (lf 891797393312727066) (lf 3326223) (lf 3326223))) (node (node (lf 129754989985965) (lf 9371873817837565493278) (lf 9076743951245441122378) (lf 129754989985965)) (node (lf 12322848423588720590862) (lf 10805084172) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 13429788193594314408012) (lf 1099008059235991560) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3195205) (lf 1107978974740693028) (lf 3195205) (lf 3195205))) (node (node (lf 65425170161703) (lf 9372080988917983051816) (lf 65425170161703) (lf 65425170161703)) (node (lf 1098999269854716114) (lf 141302814277668) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9150688575524852891828) (lf 135247849472012) (lf 9150688575524852891828) (lf 9150688575524852891828)) (node (lf 3539313) (lf 891803990382641190) (lf 3539313) (lf 3539313)))))) (node (node (node (node (node (lf 40134926082057) (lf 3342709) (lf 1107976775717650470) (lf 40134926082057)) (node (lf 12819292327) (lf 7379535393577343860780) (lf 12819292327) (lf 12819292327)) (node (lf 12618104422856315822162) (lf 141298384650278) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 69827109511255) (lf 127550328700940) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1261056277933719577) (lf 9298086833846011674640) (lf 8707809052178392956970) (lf 1261056277933719577)) (node (lf 1564735) (lf 9371846809433940754486) (lf 1564735) (lf 1564735)) (node (lf 6241869909) (lf 1098993765584617505) (lf 6241869909) (lf 6241869909)) (node (lf 68727732084845) (lf 945833992576860174) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 30239724216359) (lf 9297996768450533867548) (lf 1098987168514752580) (lf 30239724216359)) (node (lf 126458200129735) (lf 9372062994310682837068) (lf 126458200129735) (lf 126458200129735)) (node (lf 1925351) (lf 115454224138248) (lf 1925351) (lf 1925351)) (node (lf 3522835) (lf 1098962979258777626) (lf 3522835) (lf 3522835))) (node (node (lf 34637770743823) (lf 8043744273325080887326) (lf 9076843030437243453514) (lf 34637770743823)) (node (lf 113813078204559) (lf 111059332055052) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104396091621) (lf 1126034055449444360) (lf 139104396091621) (lf 139104396091621)) (node (lf 3162439) (lf 115454224252964) (lf 3162439) (lf 3162439)))) (node (node (node (lf 43433863553039) (lf 3441021) (lf 9076743931454231822374) (lf 43433863553039)) (node (lf 16711622839) (lf 8855419034664868462636) (lf 16711622839) (lf 16711622839)) (node (lf 5973401673) (lf 1157562554597195818) (lf 5973401673) (lf 5973401673)) (node (lf 135805189939383) (lf 1098989367538040844) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 6107389979) (lf 6862963498122637312024) (lf 111055641018418) (lf 6107389979)) (node (lf 12819292319) (lf 9372062982216054931510) (lf 12819292319) (lf 12819292319)) (node (lf 16980353181) (lf 17248993398) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513899808129212) (lf 129751902421006) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 57727112241161) (lf 8855401011470265925660) (lf 1062977062656868420) (lf 57727112241161)) (node (lf 1663051) (lf 9298239996915272777818) (lf 1663051) (lf 1663051)) (node (lf 66528037642313) (lf 1062942977795899400) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522847) (lf 108861986488346) (lf 3522847) (lf 3522847))) (node (node (lf 3288719401) (lf 9150368779262130241576) (lf 129756465823826) (lf 3288719401)) (node (lf 5436448785) (lf 141296774037518) (lf 5436448785) (lf 5436448785)) (node (lf 13577380161131920359472) (lf 1044919782924828684) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3277139) (lf 1062958370958917668) (lf 3277139) (lf 3277139)))) (node (node (node (lf 26939175854089) (lf 7822122127965194256400) (lf 909820588183666730) (lf 26939175854089)) (node (lf 103916399583387) (lf 7600959373956556062766) (lf 103916399583387) (lf 103916399583387)) (node (lf 14564270233) (lf 141300532297796) (lf 14564270233) (lf 14564270233)) (node (lf 9445854497302812360920) (lf 1126029657402867724) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12684861595) (lf 6346391615862070296604) (lf 945866977925742642) (lf 12684861595)) (node (lf 1564849) (lf 9298239979323086733370) (lf 1564849) (lf 1564849)) (node (lf 17114587351) (lf 111055640559624) (lf 17114587351) (lf 17114587351)) (node (lf 1056889) (lf 1044919782924910618) (lf 1056889) (lf 1056889))) (node (node (lf 102816082665643) (lf 8043537107742221467678) (lf 111063962566726) (lf 102816082665643)) (node (lf 128657491853515) (lf 8657453064) (lf 128657491853515) (lf 128657491853515)) (node (lf 9150666052579048063144) (lf 115454224400392) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3244331) (lf 9003056027753991962650) (lf 3244331) (lf 3244331))) (node (node (lf 11879653521) (lf 7527172394363048755240) (lf 9224480052113669275756) (lf 11879653521)) (node (lf 63227757764691) (lf 141297579343898) (lf 63227757764691) (lf 63227757764691)) (node (lf 8255332403) (lf 765703198936973324) (lf 8255332403) (lf 8255332403)) (node (lf 3375457) (lf 1108000964973576228) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1745049) (lf 9297942718657935556624) (lf 1125993373518823466) (lf 1745049)) (node (lf 8389107771) (lf 9372062977818008420398) (lf 8389107771) (lf 8389107771)) (node (lf 122610245066955) (lf 1044943976006484038) (lf 122610245066955) (lf 122610245066955)) (node (lf 114248139091603013227069498) (lf 9529753614) (lf 114248139091603013227069498) (lf 114248139091603013227069498))) (node (node (lf 1318945) (lf 8043537106642709839900) (lf 1126027458379579442) (lf 1318945)) (node (lf 178125984563269) (lf 8043744296414825070664) (lf 178125984563269) (lf 178125984563269)) (node (lf 1826977) (lf 84664811470856) (lf 1826977) (lf 1826977)) (node (lf 3211529) (lf 765696602404110362) (lf 3211529) (lf 3211529))) (node (node (lf 26941055082509) (lf 7527172388865490616350) (lf 9224434995226674561094) (lf 26941055082509)) (node (lf 129756332400842) (lf 88520215609356) (lf 129756332400842) (lf 129756332400842)) (node (lf 16846250155) (lf 1098989367538040840) (lf 16846250155) (lf 16846250155)) (node (lf 3359035) (lf 945847186716147748) (lf 3359035) (lf 3359035))) (node (node (lf 64325524299813) (lf 9298113868637915480104) (lf 64325524299813) (lf 64325524299813)) (node (lf 64327135158341) (lf 1107970178647597082) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724936103172250681396) (lf 1098971775351734284) (lf 13724936103172250681396) (lf 13724936103172250681396)) (node (lf 3342697) (lf 93469628776486) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1188989886728962057) (lf 3309943) (lf 8707755006783841157158) (lf 1188989886728962057)) (node (lf 3825655861) (lf 8043618180232095678508) (lf 3825655861) (lf 3825655861)) (node (lf 14564384979) (lf 17248337958) (lf 14564384979) (lf 14564384979)) (node (lf 69826975031351) (lf 135247849619468) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1777817) (lf 9298239956233342550032) (lf 9224317886243199926314) (lf 1777817)) (node (lf 8523341883) (lf 7896134305132256542774) (lf 8523341883) (lf 8523341883)) (node (lf 8389369941) (lf 1157560358258262098) (lf 8389369941) (lf 8389369941)) (node (lf 68727329366109) (lf 8707754993589701623822) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 161631833538599) (lf 8855337961075482624028) (lf 1044946171204288580) (lf 161631833538599)) (node (lf 48933166964805) (lf 9371909873022863589454) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906709733) (lf 91264028819464) (lf 15906709733) (lf 15906709733)) (node (lf 3473689) (lf 909811792090791962) (lf 3473689) (lf 3473689))) (node (node (lf 97318524477583) (lf 8855419026968287068190) (lf 9076861044835752968266) (lf 97318524477583)) (node (lf 8191291231262545068174) (lf 141302814277644) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104127590605) (lf 78069889089548) (lf 139104127590605) (lf 139104127590605)) (node (lf 3293511) (lf 134148203626532) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1216014783430656015) (lf 3359103) (lf 9003056034351061729318) (lf 1216014783430656015)) (node (lf 12416524441) (lf 6863008546213539004462) (lf 12416524441) (lf 12416524441)) (node (lf 8120901717) (lf 127550328553505) (lf 8120901717) (lf 8120901717)) (node (lf 9150697582724241866934) (lf 1062964968028782604) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 120409073901723) (lf 9371765728147973521432) (lf 557106) (lf 120409073901723)) (node (lf 17114325151) (lf 8855337977568157040698) (lf 17114325151) (lf 17114325151)) (node (lf 6376087583) (lf 1157560360539963508) (lf 6376087583) (lf 6376087583)) (node (lf 115457138711704186634616894) (lf 135249460641806) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 89464347826477860678582280) (lf 9150566931048665137180) (lf 15838576708) (lf 89464347826477860678582280)) (node (lf 58829979639883) (lf 9298276037806919712880) (lf 58829979639883) (lf 58829979639883)) (node (lf 1621357445551554600) (lf 1125993373518610440) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3260709) (lf 7748542322750639390746) (lf 3260709) (lf 3260709))) (node (node (lf 3288702993) (lf 7379517376979811090472) (lf 135254024044626) (lf 3288702993)) (node (lf 14027448521) (lf 945844441963970574) (lf 14027448521) (lf 14027448521)) (node (lf 1153054011597390000) (lf 1125984577425457164) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 3424597) (lf 1126008766681628708) (lf 3424597) (lf 3424597)))) (node (node (node (lf 114359947894926) (lf 6198817656675055681552) (lf 11408916522) (lf 114359947894926)) (node (lf 138001528610987) (lf 7822347324439237607470) (lf 138001528610987) (lf 138001528610987)) (node (lf 67626206978123) (lf 127554154201156) (lf 67626206978123) (lf 67626206978123)) (node (lf 2056315) (lf 1108019656671526924) (lf 2056315) (lf 2056315))) (node (node (lf 1302559) (lf 7600770212876601507868) (lf 1098989367538040882) (lf 1302559)) (node (lf 1548465) (lf 7600977402648716738632) (lf 1548465) (lf 1548465)) (node (lf 17114587295) (lf 137447140851720) (lf 17114587295) (lf 17114587295)) (node (lf 2105593) (lf 1107970178647621658) (lf 2105593) (lf 2105593))) (node (node (lf 1053944579064430763) (lf 8043555122140730982430) (lf 8560235114981610897478) (lf 1053944579064430763)) (node (lf 51132458688581) (lf 141300532297736) (lf 51132458688581) (lf 51132458688581)) (node (lf 9150666052578913616040) (lf 135247849619464) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3506477) (lf 9003074042152501477402) (lf 3506477) (lf 3506477))) (node (node (lf 3691421747) (lf 8855337967672552390696) (lf 3691421747) (lf 3691421747)) (node (lf 7718215763) (lf 945840589646340122) (lf 7718215763) (lf 7718215763)) (node (lf 16443662547) (lf 945847186716147724) (lf 16443662547) (lf 16443662547)) (node (lf 3490145) (lf 15838576676) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1745077) (lf 9371765723749927010320) (lf 8707755008982864412714) (lf 1745077)) (node (lf 4094009373) (lf 9150485879449511854132) (lf 4094009373) (lf 4094009373)) (node (lf 122610245001371) (lf 17248600134) (lf 122610245001371) (lf 122610245001371)) (node (lf 139105067163867) (lf 9224119712466432475150) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 270353) (lf 7379472334386467536924) (lf 1126029657402867762) (lf 270353)) (node (lf 47834058006599) (lf 9371927884122838220872) (lf 47834058006599) (lf 47834058006599)) (node (lf 1810593) (lf 84666958954504) (lf 1810593) (lf 1810593)) (node (lf 3244301) (lf 8560054946807259938842) (lf 3244301) (lf 3244301))) (node (node (lf 130304007577771) (lf 8855337962174994251806) (lf 9076897071433748742214) (lf 130304007577771)) (node (lf 1695823) (lf 17247272972) (lf 1695823) (lf 1695823)) (node (lf 68726792478797) (lf 14093533192) (lf 68726792478797) (lf 68726792478797)) (node (lf 3408193) (lf 93463052107812) (lf 3408193) (lf 3408193))) (node (node (lf 134153036562613) (lf 9371909852132142661672) (lf 134153036562613) (lf 134153036562613)) (node (lf 134704738771155) (lf 3355738145) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104933028021) (lf 108856349179916) (lf 139104933028021) (lf 139104933028021)) (node (lf 3285391) (lf 909818389160411174) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 42334217805837) (lf 3506553) (lf 8707773021182350671910) (lf 42334217805837)) (node (lf 3825639465) (lf 9371783753541599313964) (lf 3825639465) (lf 3825639465)) (node (lf 14967038163) (lf 141298653233194) (lf 14967038163) (lf 14967038163)) (node (lf 140204444672231) (lf 1062958370958917644) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 32437673631771) (lf 8043483061248158040088) (lf 129753781469226) (lf 32437673631771)) (node (lf 4228243487) (lf 8855392018564662329398) (lf 4228243487) (lf 4228243487)) (node (lf 14832853205) (lf 1157559260223012968) (lf 14832853205) (lf 14832853205)) (node (lf 114852675792889672121417788) (lf 9076707889463073259534) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 126455515512999) (lf 9371864809538799108124) (lf 1107996566926999620) (lf 126455515512999)) (node (lf 57729259970569) (lf 9372081009808703979598) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577798375) (lf 11140382728) (lf 16577798375) (lf 16577798375)) (node (lf 3391773) (lf 10335322138) (lf 3391773) (lf 3391773))) (node (node (lf 105015105872015) (lf 9298239963929923944478) (lf 137452510462026) (lf 105015105872015)) (node (lf 999912930287337614) (lf 141303619682316) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 9298240007368016167116) (lf 84664811470860) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3162443) (lf 115454224400420) (lf 3162443) (lf 3162443)))) (node (node (node (lf 95668115996815) (lf 3473791) (lf 134151559610406) (lf 95668115996815)) (node (lf 67624059232307) (lf 7896026214343152943150) (lf 67624059232307) (lf 67624059232307)) (node (lf 8120901657) (lf 409633) (lf 8120901657) (lf 8120901657)) (node (lf 66528440393833) (lf 1062977062656868364) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 119859250954395) (lf 7822320290746845429784) (lf 909835981346619442) (lf 119859250954395)) (node (lf 1056829) (lf 8043699252721969889338) (lf 1056829) (lf 1056829)) (node (lf 8523604047) (lf 1157562559697469558) (lf 8523604047) (lf 8523604047)) (node (lf 140204578889919) (lf 9224480000436622770190) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1044936280432255142) (lf 9372026939125384740892) (lf 16375513156) (lf 1044936280432255142)) (node (lf 1486246157188956235) (lf 10805583884) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 136904835915945) (lf 127550328553480) (lf 136904835915945) (lf 136904835915945)) (node (lf 3211559) (lf 8560235090792355086362) (lf 3211559) (lf 3211559))) (node (node (lf 7583703057) (lf 9297978760649094119464) (lf 9224480037820018114642) (lf 7583703057)) (node (lf 16174948557) (lf 1157554856136638478) (lf 16174948557) (lf 16174948557)) (node (lf 7986913395) (lf 108856349065228) (lf 7986913395) (lf 7986913395)) (node (lf 3359063) (lf 13556596772) (lf 3359063) (lf 3359063)))) (node (node (node (lf 417819) (lf 7379454313390888255504) (lf 891806189405896746) (lf 417819)) (node (lf 1126004373065261226) (lf 9371873826633658515502) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 104576584825608357357961242) (lf 2105412) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 69827377979451) (lf 693632412504244238) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 10551960982613844549646) (lf 8855148809891132719132) (lf 1062964968028782642) (lf 10551960982613844549646)) (node (lf 1515681) (lf 8855365006862502707272) (lf 1515681) (lf 1515681)) (node (lf 761945) (lf 78069889089544) (lf 761945) (lf 761945)) (node (lf 3318163) (lf 747682205102555162) (lf 3318163) (lf 3318163))) (node (node (lf 1417261) (lf 7379517371482252951582) (lf 9076743949046417866822) (lf 1417261)) (node (lf 51132458688525) (lf 141301337702408) (lf 51132458688525) (lf 51132458688525)) (node (lf 7315742763) (lf 1062958370958917640) (lf 7315742763) (lf 7315742763)) (node (lf 3277107) (lf 135250265948186) (lf 3277107) (lf 3277107))) (node (node (lf 3959873587) (lf 7822347321140702724136) (lf 3959873587) (lf 3959873587)) (node (lf 12470512453668972429395) (lf 1062934181702803482) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 1126035163149394130) (lf 1107976775717404684) (lf 1126035163149394130) (lf 1126035163149394130)) (node (lf 3195235) (lf 16509747236) (lf 3195235) (lf 3195235)))) (node (node (node (lf 14429905049) (lf 7600959357463881646096) (lf 9224263843047671382058) (lf 14429905049)) (node (lf 12685107373) (lf 9372026952319524274228) (lf 12685107373) (lf 12685107373)) (node (lf 138003407855771) (lf 17248632906) (lf 138003407855771) (lf 138003407855771)) (node (lf 138005018534075) (lf 9002776797980024717326) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 1319057) (lf 7895990175650529263644) (lf 1108019656671526962) (lf 1319057)) (node (lf 179226167279687) (lf 9372062992111659581512) (lf 179226167279687) (lf 179226167279687)) (node (lf 2105553) (lf 1044919782924828680) (lf 2105553) (lf 2105553)) (node (lf 3211535) (lf 9076563780872066908186) (lf 3211535) (lf 3211535))) (node (node (lf 129754184655018) (lf 7896134291938117009438) (lf 8707809069770579001418) (lf 129754184655018)) (node (lf 43435743043599) (lf 10804936716) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727060930605) (lf 1099005860212703240) (lf 68727060930605) (lf 68727060930605)) (node (lf 3522881) (lf 1044928579017981988) (lf 3522881) (lf 3522881))) (node (node (lf 34638307680295) (lf 9372026945722454507560) (lf 34638307680295) (lf 34638307680295)) (node (lf 16443416787) (lf 17247535140) (lf 16443416787) (lf 16443416787)) (node (lf 9298276040563618513108) (lf 129749620244492) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 3457393) (lf 11140481062) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1207006484530167821) (lf 3277179) (lf 8560235097389424853030) (lf 1207006484530167821)) (node (lf 8120639513) (lf 8043699245025388494892) (lf 8120639513) (lf 8120639513)) (node (lf 14967038151) (lf 1157552658992398378) (lf 14967038151) (lf 14967038151)) (node (lf 136905775440055) (lf 1126008766681628684) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 50031738724379) (lf 8043492068447412797464) (lf 137450362978346) (lf 50031738724379)) (node (lf 12819325103) (lf 9150666024534118629430) (lf 12819325103) (lf 12819325103)) (node (lf 14832804045) (lf 1157559260491448428) (lf 14832804045) (lf 14832804045)) (node (lf 139105067180221) (lf 9002956941965119864846) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 26940786663461) (lf 9298086840443081441308) (lf 14093533252) (lf 26940786663461)) (node (lf 1044953874766045382) (lf 9372081013107238862932) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 16577781927) (lf 891806189405683720) (lf 16577781927) (lf 16577781927)) (node (lf 3359007) (lf 7453376403172240179226) (lf 3359007) (lf 3359007))) (node (node (lf 855780697969082510) (lf 7379481348182792060968) (lf 8707908153360427843666) (lf 855780697969082510)) (node (lf 7583965263) (lf 141304022384652) (lf 7583965263) (lf 7583965263)) (node (lf 9298226494919463764140) (lf 84666958954508) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3342667) (lf 137447141310500) (lf 3342667) (lf 3342667)))) (node (node (node (lf 113261375897743) (lf 7822104113566684741648) (lf 9224471006431507546150) (lf 113261375897743)) (node (lf 67623924949035) (lf 8043618181331607306286) (lf 67623924949035) (lf 67623924949035)) (node (lf 14564384921) (lf 141303619682354) (lf 14564384921) (lf 14564384921)) (node (lf 136905775554793) (lf 1126027458379579404) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10478020867438799962124) (lf 9298239960631389061144) (lf 13288128562) (lf 10478020867438799962124)) (node (lf 1056817) (lf 9150566947541339553850) (lf 1056817) (lf 1056817)) (node (lf 14967070927) (lf 93461307031560) (lf 14967070927) (lf 14967070927)) (node (lf 1153061708849987774) (lf 84666959036442) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1342104577880981547) (lf 7379454321087469649950) (lf 1126035154961088580) (lf 1342104577880981547)) (node (lf 129207314800843) (lf 88520215609352) (lf 129207314800843) (lf 129207314800843)) (node (lf 136905372803241) (lf 135247849472008) (lf 136905372803241) (lf 136905372803241)) (node (lf 3424553) (lf 9076743924857162055706) (lf 3424553) (lf 3424553))) (node (node (lf 16174686383) (lf 8855274917277769089064) (lf 9224480049914646020200) (lf 16174686383)) (node (lf 16174948497) (lf 1107974028549603342) (lf 16174948497) (lf 16174948497)) (node (lf 8255365235) (lf 129749620129804) (lf 8255365235) (lf 8255365235)) (node (lf 3359067) (lf 1044950569250865188) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1286297) (lf 7379472327789397770256) (lf 1062942977796112426) (lf 1286297)) (node (lf 1126004372998013082) (lf 9298122879135705120814) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 121510733439131) (lf 141304022384708) (lf 121510733439131) (lf 121510733439131)) (node (lf 69827243630683) (lf 9076491716680959082510) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 122606218076303) (lf 7379454319987958022172) (lf 1126015363751493682) (lf 122606218076303)) (node (lf 2105505) (lf 8855392028460266979400) (lf 2105505) (lf 2105505)) (node (lf 1827037) (lf 9529573384) (lf 1827037) (lf 1827037)) (node (lf 3482023) (lf 8707610884998695272474) (lf 3482023) (lf 3482023))) (node (node (lf 24741897609229) (lf 9297978755151535980574) (lf 9224416980828165046342) (lf 24741897609229)) (node (lf 130306155323595) (lf 1318920) (lf 130306155323595) (lf 130306155323595)) (node (lf 16846266603) (lf 945866977925742600) (lf 16846266603) (lf 16846266603)) (node (lf 3506485) (lf 9224480007033692536858) (lf 3506485) (lf 3506485))) (node (node (lf 1482805) (lf 9298086847040151207976) (lf 1482805) (lf 1482805)) (node (lf 133055269994707) (lf 10805788698) (lf 133055269994707) (lf 133055269994707)) (node (lf 68727597867093) (lf 891806189405683724) (lf 68727597867093) (lf 68727597867093)) (node (lf 3342691) (lf 7305676356389798494246) (lf 3342691) (lf 3342691)))) (node (node (node (lf 117659959279768) (lf 9150485859658302554128) (lf 111062083518506) (lf 117659959279768)) (node (lf 16980091061) (lf 9150422830154240180278) (lf 16980091061) (lf 16980091061)) (node (lf 9224371956933029675162) (lf 1157552661676752978) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9372081034554964132026) (lf 9529868302) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 160531650773029) (lf 8855256896282189807644) (lf 945864778902454340) (lf 160531650773029)) (node (lf 127008023060679) (lf 8855419052257054507084) (lf 127008023060679) (lf 127008023060679)) (node (lf 23757471850) (lf 1107970178647539720) (lf 23757471850) (lf 23757471850)) (node (lf 3440913) (lf 945840589646479386) (lf 3440913) (lf 3440913))) (node (node (lf 1433647) (lf 7896161313535881281566) (lf 9224317903835385970762) (lf 1433647)) (node (lf 114912858300615) (lf 17247535116) (lf 114912858300615) (lf 114912858300615)) (node (lf 13429788193594314407980) (lf 1126029657402867720) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3227973) (lf 1125993373518610468) (lf 3227973) (lf 3227973))) (node (node (lf 11437512784544570728498) (lf 6862972516317008347180) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 1761367) (lf 141303082745892) (lf 1761367) (lf 1761367)) (node (lf 9298262528114529304756) (lf 137447141163020) (lf 9298262528114529304756) (lf 9298262528114529304756)) (node (lf 3178869) (lf 945847186716393510) (lf 3178869) (lf 3178869)))))))
set_option maxRecDepth 524288 in
private def p33152 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x317633d8b0784a648aa57ecc7f00b630ca56ac4ff23c20cd255cc6cf0d962c1c3688b050d9a0b4c165859d256a2b5428985972526141c2af92790a8e275412b852925562ae256ad2b503be1b34368859d02ae1b2c3678b0716122c1427b84f309da0b7416992d30bbe2bf40b992930a02141428783fd25aa18dc2938ad5063e481462e92bf18094b565fe92c118a14b4e36886cb0d9e2c1c9698b04a56b1b3436586cf160e2c245388b4f25694b4e36686d10b3a055c16e82d302e6300c949850f192e3164293852925a30b9c967d2a901fd2d3e36886cf0d9a144c2fc850b0b2d1fde38b88250e15168636f87f68b3b1684281859c8a9f153c280854c8c032d3c5a5831116b517ee30085050bf54b2e16e82d9026d1d06371874080c31b2c3688aa30d9a2aa49658a8b0aea018464e52cb80c24b0e27b84ed06d94a8602686ff24e31b743868088954f0b74543c2d302f922be17b886f85d21366904878680c31b2c3678aa70d9a2aa416c82d3150e018428785132542325a030ca870ada1b2c3678aa70da22a8c3668aa90d8213cc276927100c2135c26c842f086e2a6c45783fd0bb2018c48182730d32208c36d92c50fe621bc0db85a880c349c436686cb0d9e2a9c55484f309da01842ec85df07fa2a6a030ca870ada1b2c3678aa70da22a8c3668aa90d8213dc16f82dd00c2240c24a827325961a6415c88230db61fcc96140618da22a1c2b686cb0d9e2a9c55186c100c218f440986dd0fea4b1443792cd836e0eac2d44a6b84da1a62030c21f043622bc0308a6aa59709cc24a863d0d322044964c82510454b1e8f28142a58b13dc16f82dd00a94b0e2d483ab00aa21ba960d2bd05d54afe17292bd8f0a4aee3998102a4e349c495cc5cf24494ade3a5810ca5531cc43c1c7c50f0549c636586d10d9a4aa42cc82d924e21b2c3678aa70d9a2aa495ac5e1194949c69388a6aa5670b7416c81388e271b8c38952af89ee4aba543c6cb0d9e2a9c3688aa30a4e2a1c958c4f70a4a4abe2798324a55b326c63a845118fd4aae6198c1f047e326a954c5610ac6140c36886cd09ee13b416e82d302e60d942d052a785ce4a9627f877b254720643ea52a18bc207bc535529f98422e440af8bfea52f175494b529d80b630d294dc0d9016548761a9921c90c30d4c0af804310c14a6600687350dcb206437252978d9a1b2c925c67908ee48aa39ec73d24960bda94ac41b06114a4e36886cd0ac6165a948c6cb099613ea947c1c102694a3616584e501c91eb63d684dca5171374357882f0f8d4a26523847ca50f1734286528596fa2dfc1705283893e0d922d9c6d10b654a063b782c0a3c713fc8f18140948f0f741ef85d5090125a64b48027004a25424b4c9690046291a93fc51b023518c62e5862a8c5b18b42848630a4d71b8c3e949b989ba1c5c41287c8933b26e414c899c817f49ac05f474d904a1d325fbc0f3094a03323d6c7c9104a1eb23e7c6e10f9e13723d1c7d10f4520be418882e97eb2fdc5fa82e0a4fb0904821527b8abe167a5b7c5430c992db65b78b6d05c149e60e0927784fa05ca93ac5d10a1949ce2b3850ca4e309f40f7526f8a1e1432936c55f0a1949ae38d82c10dc21dd2609cc1518260b8290cd219028549a61bb90fea47713fc91d810aa4cf00c4932c7390df3203437c52638ad20d223b3c8310ecd498628c8fca8d671b0c359525f904a1c5a91ac6c50d9215fa8f9c8250fe52076406881c959b13743df88310f8d270641887b6937f1fc43d2c8310f491fa640c87e88ccb486419b466189ee0b7c16e80508cb31b3436586590cb619843328b2c93771b4436789c11376149c4df465f8ba648d232cc6cd0d96197c56186591599197e32f865315811e3e3e2878e8dab1b548f9525d830a051292dc52d05ed4966085925782021d2e91687348db31b643a552558e960b9c36c8784a4a7157419c92190289494690982f4a49f1b6439e524d8e7a0be4925c6d90f211bde40d86f6a493106c041524186ee490254fc6d10d9e14ac2968a9ea4831554910d22109fd1e6e406879a97a749045e980571859490602d9240a48f30ac2298bc68e671b6439952458206490e9168742a48301645e347a98f8a1ea291fc01517211e9e3f787a6a47b13fc91dc73710361f5a8ebc05b23ad48e60928100a46f015c5f152358d9e1b2c900523386b248a2918c5010da21b3c27b84f30a320c842a7522fa3b61d52916c8190e5148ae5f1805718791bb640c86eca4531554913c6d7066d47868f0879aa44b1b3c36683f70bed1d5e3f78756a447145c6534a678c1e299a58ac60b162948863ee921fa42e0ce290ec3372437482c17352198e92485e3e2879c8daf1e7427f86d70fb9485617c9213a3ea1e62908c351241f0cdc906c2eb24171e5c904c8190ef5481e1758c56a40b1b3c36584190c51480e65381fb1879480620e86288da71d143698737021547fe0b08c00a3fb0d4417551fb82c2040a8fcc4ff05f247de3eb91f590361e228f9c747028547c627f91e3028947be4068746a3db1f6427f51eb8a1647a620d83e2a3cf15e42bd8b26a3cb13fc8f1c74723c320343ec51df821e47763a291db90361cda645cc8b0b9216ec61f4c8b991616f461651d98622315a8ebc05717a547561d481b50a56169a8e9c2dd05b247460888136a39f13dc27982fb063d) (ReplayFast.packedGroup 6 0x13dc27982dd05b204e419189fd17fe2be2034c0690db603ea420c41b00f91c5e36886cd0e2e02a236dc4f709da0d941b68561118101a691580930bb21b3c36686cb0d8213dc27982df05ba0b4c07d806902fa01542b68c930db60c94292884101da205c59a871b1271205e076821f086e021c40b863c8db7011436786cb0db62104461852711791b6e02286cf0d9a1b2c36080ed109a1c6c59a88930db62be2426c0450d9e1b2c36089391226213436dc21f0a4e1b6c966471b892a09cc34c80c110561b763e8871a8db703b436786cd0d961fcc3fa86db0dba1c3404384d7086e2cd493c89389083011436686cb0d82210444d88c5075606dc24a82730b5247cc626493389ee13cc484c3090606146419241498da21b3c28c8546815729ac0a4850c814b02ac4998909014a236a055c0ab12ca02645614a6b85ba0b4c289817c9457173c8f449c5938a28ac1208243182928ae613823d18851b8e3718726938b2f145f6823f178d230636886cd1123144c2cc48238da21b3428985630b311dbe02286cf0d962b2c29489c48157027c04b899480db090c0a1404580da01140558b96808b1b2c3688045126e01a636786cd00d201ac2fd40ab8ede1b2c36884f705ba0b7c02a889100da13b41698045126e03342798b6300862ef441188c100062bcc1b2836d064215841c38349015600e2411c6cb0da2011402f89368edf1b2c36884f705ba0b7c02a889100da011449b80fb16c61dbc4fb800110451dbe36586d101f601b43b78a2b15e501b636586d1008a24dc3668b330d9e2cc42ef85e100d928ae36586d109ee0b7416f80551122011449b8b630006208e02f88c08edf1b2c36884f705ba0b7c02a88910ede0b4c2798aa7064a05cc29d929290230b740be476f81521b4436686cb14561674582923e8e2f16745828b908e171dec175404782e61662022c6cd0d961b445998273092a1b3c59886c1008a1b6c411876f008a1b6c38b870b0d961b4416982dd02fa28ac27b82df0022011a3b7c56d14d61a6453b85df00de2c72385c6cb0da21b345998273092a0ace07580c4808b1b2c36880eb0d9e2cc43858045118210dc10f8086808f015444840458d961b44022806514ed01163b787210e161b3436586d1166609cc07586cf16621b0427b82df05ba086c95088c11022134c2148b2300ea01dc4cc806105260b0406b802100a2224402386d10d960acc02280d700ea2662023c6cb0da21b3c598881108522c8c269870b2542230410d876f0e421b34599827301d61b0403a80771332018414982c101ae011c59e48118d961b3c3688b3104361b3459985e10d82204431e85250d961b3c3688b3105ba0b649578c28a543086c0758437010d49e61398c4c8c631b3c3658630a44b0b040448771194320543864c6b8ee20b02628c0ed25411ece38688150dfd01b658e806d14ed1b8637087b28ecb1b8c3b2476190621d82626c6c109ee13b441186990ada0db240bc8170e231f443884c47835616a2614c139176d2ffe29592d494d717845354a258c0228925dbc6d10d962edc2938bfe976f1b4436592d715e52d7638f87c68e031c3440a87ca8dbf1b7c38047c38dc61f0a5a7c7f10e3f20c438f4a25988e314418a8b4a9017206c40549d38d9e1b2c210862881f702a436886cf0d9a1b2c27b84f309da139416e82d901f60c845a78bb70c022bcc57b8a250a26165c2af85610a1604e491289d308f614a49568aee944b13cc27b8321144a2d3c16e82d902722d72300c601062e49e25fdcc6b190210046504bb781f62d3c27984f706421b4436786cb05ba0b645a58c4718a20c545798af70a5204e44e94b4f89e613dc19086d10d9e144455c854e944b1b4436686cb15f215d457940fb976e144428c86d10d9e151c2a2830b01f628945a74b058da21b343658b05256a2cca512c5110d9e1b3451285f900de17da512c0a90b9e28945bdc2dd05a605f458292aa969f30a40548c3506b62dea07dc11d0da21b3c366859d169e165c0ab81df0a1648942fb83e517f62fcc07d8c2897f7313407d805b17f5313602d8c4c81f703ec95482e8976f02a496c8bb71927019436786cd00ce17ea5aec4f709e60c9436886cf0d962d746498b3115e62ffe29689f6976f0b7416c813909ee13cc19286cf0d9a1b2c5ff8b5d0aea2cd457c88c513fa149c5db52d98da21b3416e82d30b3a144c949817296bb13dc27983250d9e1b2c6498c5316ba0c5c57b92d78a52274a96ac00516b54b4e36686cb0d9e2cd43688b3309ee13cc1928af90a4e000c5ad52bf8d9e1b343658b350c162c9295ac57914594aae36686cb0da22ccc27b82df05ba0b4c02a817d112628b400a857917212c1636886cb160949e61898c6897ff1b44367854f0d962cc446089f715e614b45dbc00716b52c162ba857b14552ae636886cf09ee13cc16e82d9026a0c8428d854494e3245c1734a2580b632024eac2eb122f4aa408040a995721b2c3668b090da22c1416e82d3015205f4512857716b92216371870481530b6416e86cb14e2275409a8ab90d9a2c243688b0509ee13b416f82d302fa015451288850aee4a7c5c880110086245c5db80cd03260534054803694e32ae436586cd16121b4458284f705be0b74169817d00aa2894442857717fe2e4407c801114e201a448b51e1a3ee13fa606c05b1819)) (q (ReplayFast.packedGroup 6 0x19e433d8b3116820b74165819b05b20b4c1068255015e00fc1808b3c96af32145a5c05b18792d0636585090a0e1b3433c867b09e6139416c82d30596083412a80af08ee108c0414b318a0e1e7494b8b099762016c5d34ac593f61b443678ac30cae26ec562852d155d2b0e36886cf0d9a2b0a531c78f05f127ee36786cb008a2edc4fd852b15ed292e294852b1495269653189a50a5a29224d6c50908ea0f8a3ced22b0f3a0b7416589ad0a42066c5dd838714f926b616982cb04ae48ac3ce89ad0a3e2eec27984e51612108c5984b3d81b2020a4d6c2d30596095c4d6922a966b0cec2cb4b0988ea28b24d6cbbb135a2c243138b3181b202c402f807c935b0b6416589ac945f1b3c3658a45148228bc3048ca68fb71f6c27f4a8585be13dc16e8a8380aa00e24dac6d10d9e26d454f8a830a522a12597cc4300b63242596cc0503f62fca4dac6d10d9e26cc4da8527135d2c8e91e810c8f3b1e7461149ad841a2c223cec79d09ee139416e82cb135a147c28e819b14ef0e3453e8bba93bb276c4ee8527139127ee36786cb176e27ea4d6c79d177626b453b811305a60b2c12b8b0981b202c453fc05f00f529de53b8a7c8e4f1b3c3658726946f05fc53e49ad8f3a2eec27b84e505ba0b2c0cd89ad0a320e3453e47278e4e29fc3048607146d29fe36586cf0e4e01843058a6094fb036401f49ad994e32541658cab05b20b4c12b820d2596303c36886cf187a07ec11f8a7d14fe14a44d64b05a49a043a57cd23d021d1f7e3ef84fe95e71f5c27f4acb87fe0be2561cb2f13ea14b45784ab989ee13cc18f4a798b7e171c6204a398cc619740234a2d81b202e249cc34b066d1e7661185070a021b443668c770aba28b42cb85990696055c51c879d0f8a1d2449c4a2d89da139424082d30596096c53c89130da21b3464e8a2d141e2af42bb8ac094f3157427684e509020b4c165825b02ae27140a187490f8a1e7451c855d14f228b419c4a798da21b341948abd158215d464e4a7789ee1394290838c94cf0c441734a5d97260d6464e46658cca051251cc55d066e28b65f18455195524e64e2814292272f8c1218caa918b2c0457f8577143d230e27f91f705e9224e5698a190aee2b4243bc96910ed022e075821d0115204e36481b50a5616a23fac4c10d7d1f0e26384228e4f28e45338a5c850b0a143534717876a126427d45a78d92169a386c1ab0b491c06366822d0bde192231ec2730d2d10ce28784cf055e1afc35e85d10a2e49b2217c4dd16ba035a07dc0d508ae1f0c39340c581de004c24980c480d3173c1fb83e080cb087c21b805389ba1c0404340478d9a1b2c3678b3505be13dc16e8055112603bc02388c5043e10dc38b88150e1a021a023c4f709e6011c19285250d961b3416e82df00aa224c03486cf166a011436084ed00ca29e410d805f00ce24ec58f842f0bc62e5c31e801310262c2440a836d0fea230a023c0530d961b3427b82dd05be0154449804700d21b3c59a80450da20b6457c8527086623140328a7900ce03ec58f85e3192e153c09a851903260c1c03a803688671b3436586cf166a10cc27b82dd05be015444980ef043e1c5c00192708e2f1b2c36684f705ba0b7c02a889325a6149402286c109da1fd4966856d06da2dec58447038ba219ea023c6cd0d960b7c27b82dd05a60154449804702e61b2c3668b09145a005438b404789ee0b7416f805500a61b3436884f309da0b4c165836506da158438183870076066c2908305064a143c02347038ada011436586cd09ee0b7416f805511260eac0db80ef00a600843678b350d8213cc1908af90a4e4b343fd87d10e06315c637831300951ede39e810c80e7064c0aa40538d9a1b2c16f84f705ba01cc02988928e13147448940738e120f940398ba517561b34365806700d62d045b488c51276000c00080110f2b4b3c174470980d201cc5de86cd0d961b3c59a82d905a62c7c2f181ef14f110160b983650b3901ce36686cb0d9e0b7c27b82dd00a6224c202870900ea01cc554862d257e2d940218b9c8e130b7c36586cd09ee0b7402988930596266c0118a6903421b34365899b14ee1e5427b82dd05be2ae40298893004a2c5c17d82d9080a020c0118a6900d20b4c08881ef029229e4282806705be1b2c36684f705ba014c44980690d9e2cd458f83df0bc62b0c49c440585b2101403482d309da13cc1fe81ef1595101636686cb0d9e2cd44628437043e1e5455c84f705ba0b7c029889301de146417684e505960f0c20d9295010e2c9403e870901ca20c43db840509562cb423a839295971b2c3668a7909ee0b7416f8053112601a43678b35163e178c5b18ac380862e5a55cc6cd0d961b3c59a8045157214a495989fc957301a464b8bfd0d9a1b2c16c82d303de30cc0f28a7894ef1b2c36680450d9e2cd457c852714ee2d6c3ca8519060e106c49c4a778d9a1b2c57c879500d20b7c27b84f309da0b7416c80531126010c00289fd02721464183841b07fa2c7c5bf8b9707ce2e2a49ccb4b00d22d8c36686cb09e613b45ab83fd07ce2c7a489c5d324091e5636586cd09ee0b7416f8053112603ee27984f706421b4436786cd0d9613b407d854f1572143c1b692ab16111c1638287790f29230e2b692cc91371fec426c7d10e05022607680888db7172c28885170a1903ee02286cd0d96) (ReplayFast.packedGroup 6 0x1c2a3c4c86f05e91dee17e80610a0a140c931834707c20f8c1b7834b07ca0ffc17c878710321dec903465f89b20b9a17ecc6f00c20bf428286cf0d960664314862b0cbe01e427289dd09ee0e3416f82dd0f121e745418b088f13066432f85050d9e1b2c31483ff0a0621fc17c817f0f12054440d87d714d6322c27f42fda456277453c84ff0fae206c3c4810505960b6410684f709ca0e3451782f905fa329a517c4f709ca0e343ce8c95177628dc51749dd8ab231da32cc6d10d9a196459a89dc8e071b3436587029467016c615406180c2066432f8b5680c301842b38cab00c215a42a8922b14f2041416582d9041a31bc64a920309fe1f5c40d87890e6e043454f82f505ee1e741ff8b3d177501865ab922b020a13dc27282d9059608340308a8f08ea0e5406c8a7f016501865ab929719562d5c0cc850d245613dc272838d020a0b2c16c820d0b9e1b3c3668c95194e3294901863700c22a44552879d0caa2eec54e83db167928be27f923b0fae049440d8737165a043a4eec553193926d60cc865e935b1b3436584790ba219e24d2c31112270f9c174487f83321b3c365862b0c5207c41ff8b048dfb1dac37e4727a4ce043a37dc7c50df5153616e82d9026a066436886cf09ee13cc190854c860347fc61141998602066428d92b28c0f2a3c915430185b20b7409a819885ff306460f8311182d0bf636786cb05fa2c5403042fd8c0e183c54841998332146c64a81990a42139427b830100420e545ab850724562a3c4d6879d0c4d066617e8b570602008416e82d90596066417f887f0e4e146428e841b17462eaa43fcb570a12141c36686cb05a60b2c33d867908ee0952393c3011746139427b8021072a0b74165819916ae141c36686cb05b20b4c12b8727151e1e7452b8a55147a325432b8517146632da393c2d30596095c1808ba300420b740cc86cf0d9627145208a45192a1c9c30492228e4f0c045d18c0f021e1cdc40d87451956308c16982cb04b6244c5d182dd059600840cc86cd0d96290c5228653028a308a17fc2dd05960bf4180802103322d5c28382d905a60bfc5d187270a3a30941068c41252e095c5178cb68e4f0b7416582fd060200840cc8ba3134a149455c42ff85ba0b2c17e83010042066416c8603041a21fc5d189a505fe1c9a43fc6030a4a148a42ac2530cf50bf617e851b192a0bf428f8ca705fa2154089852109ca13dc1808021072a2d5c28386cf05be27744fd8627136a1e743048a8f251a198443f8a51a3b231ba4eec9ad05f9215617e89ad05be0c04010850716ae0bf429084e509ee0e54313879d151e4a3436889a50cc2009c014885510a214ac42749ad8a42146c55c42fd8602008416e82cb03420bf24d3cac513f61b3c366887f16ba14a432b89d092e318dc309487f92e2009443f46278da22774313852d0a522b5a313c6d10d9e2c442958ad885fb0bf4313851d194d189e31382fd0a0e2d5c180802109ee13949158395151e1e7452892231929189e60782fd0a0e05545ab8301004213dc27292232456148c1ca8c95174e189c55c89ad0f3a269a5d3c52324562ae45d34bed824e0432519c20d14652a3e23a8348946728cc36786cb14ae182452942fd8a0e055417e8c0f0c060b2c16c820d0d9e1b442a7830b0a3208d45ab85090a0e14043669297245631bc6558c3d0b7e07ec54783ff05ee1e2440d875503ba077c2fc8ca5178f07946004a8f80c22d5c27284f7060200841ca86cf135a1e74547860715210bf65e38c0f0c060b2c16c820d16ae106c64a8c3d03f60bf44da4bc78c06148a5e2c6cd0d962ef62398678903f1fbc40f4bb780ce01f2517c23f145d294636886cf1342294c2948a50976311e49154bab975632624d3c9a713b92eae1068726934b1b3c4d24ba789ca13dc1808021072a145c2838c95136a041c4ee879d004e00a41a48661015e213a4eec6d10d9e27725d2c25508f219e25aec6cf16ba26ea525cc691932100463f49a7824e2d823cec79d18dd26964d28a4b134e149c4cf4ba3981e06146114b9785f247d43a24b7f82c2050a575c351245124ce39b881b0e56040a3cec37718ed0c0628485070d9a1b2c1808b7f0cf6094c3ce86cb0a12141c3668b7f0cf224cc290830103262d5c2398aea96ff0b4c1658507060224cc5dd819302aa09645bdc0d9258a00da595c10314ef13fc951872892670c0428485070d9a1b2c62e8a770a3a142427684e505b20b2c1068bbb16ae106c1f182fd06060e1c59e848085fb0bf449949f38d9e1b2c0228b2b0a5227ca593c6d10d9a01145938657157929de18085090a0e1b343658c5d14ed2bae16f84f709ca0b741c6805500752b9e36686cb15d62b9c32a8ae896d3476c3be4b65a54a0baa5a0c55908aa0ce253bcbbb168229dc5ab4a85981a301a53bc6cf0d962d945428a76934b1b4436789a4950b13dc2728627135a03641c68a8496cb145c16982cb04b232ac64a8c3d17c6090436792cb157226ec562852b16bb14a45584b5b80b632125a0c52305ba0b6409a92309663015c5f64a77883a18b23cecba700ae2e8a180c2dd05960c0428f819b0a3a1b2c28485070d9a1e7433d867909ee1394169825508f229da180c3010a421b2c28485070d9a1e7433c867b09ee139416982cb04aa11e40578477071a2a1458443018d96142428386cd0f3a))) (q (q (ReplayFast.packedGroup 6 0x7ec0874615830a043a0c0c1810c292e8e8f082f696f70d4456a4b6fa54a15325aec43d0c911af635e869525921fca59ac1e502052cc68f6818523de0502596c12324752c5618882f6879b0bac1e68336962306140a04b0980b642ba582c31505ed2bee0f8811d02312b6618b8cf095af18dc2f44ac586ee485419a4ab981b200da125c24b04a20b82552c3e705c92a7e1ac8a73808600722bfc161150903f653980fd039b016c7c6412983be17f207ec6d7245a47b43ea91ef15e6202c3278161150a48d40a18141046a05fc54f8aa500b22a0c28385090afe07c408a811d01fa073461b81288aff185430986ab0cf603fc34285290afd2a962008d58953f14845414a9d86260bda3b3c76706092a4602d8f82950b04b407f43c586a20bac1e283369507045c53cc11d01fd29ce02d90e293a706ac63549ada3de48b43fc49a78de21d22418c30506160b9a412c2830d51206e08d811902fe04740a08819a48603fa40bc7310e921fe240ac3511027486c19a480d8efe200e3ea85828fff1b643fcc0ff02821fd608e817f022d1fbe02d8ff48fd71f3c41c457d8d0a168c2be47e394fa28b40bf87e1846a05123b3c36f066909861ac833482530a441078261048a1d9c4d3812901fd1f7602d8ff68fb30ddc17c47d18b421f2207dc0e901f502fe07580be81570664055406581da0192219c6cb08651c6e075871a85ff018417f408b8862022a386c6c90e191f1636388168c7b1b1431e47bb8d92311a3bcc6cf16dd030e07580c2818303ac06046af8d861aba358c6c30d611ab636186ac809b03bc026404981de01222d4c6c90b51021e07680868d2b1b1434a46998d8a1a62349c6c50d251a5e36286968b4b1b242d2405d8ef2017238ec7790e391e4e3e887ba8ed71f443c947258fa21c923adc76b0eb51bce3b586f28dd71dac37546f18f8a1bc2374c7c50dd11e863fc87a08f7320543dc47af902a1eba3b1c8150ec51f0641287c08ed320943b447bf90621efa3ebc7ef10051f5640687ea8ddf203437747d390361f8a373c81b0dcd1f3640c87fe8f9720643f044ff8fba13fa26ec7d309b91f263e684dc8f8f1f2c26e47758f9213723b9c7c709b90b063ba82c08e0f1dcc160405d8e0e017206ac0e901a9012e077804a81af03a406b479d8aca26b23bbc3a910251dc636587f4850b1b3414247478d924b3239fc19913a51cde114928e8e530ed4941405581ee0152027c0f7009d014607b8050819b03cc06645b18da216c22d7c6d10b5d16b636885ac8d7f157419b46bd8d924752354c6cd0d511936367864c8d771b2c35f464b8d9e192a324c6cf0c91191e367864681cb03c407246a78d961af2352c6cb0d751a8e36686a68c631b3435241fd8d9a1a8a0fac1990c61060e1408bf682c704bc1608771102a1cfa0adc2c109ba49ac3bb41218f3a43a409090d51f0e04940b0877a824304840ad816123c5056e5f78bf109fe1f644068747028205140ad816315f207f40fa8a7282433e340b084ff0fae1f643ea881b101a206439b87470e52050c0908181820e03fa090c16103060604521810d185e30c4090810304c229ce02c876d858209143b3876c934f1db4160479d83f6269c02d879d233d291616087790eed269e522805b134d29ae06c8038948b291402d8fbe948b058427f87d90faa203440c87470e52050c0e981029487049408649bb8ab2156c2a9907c934f07ec3cec4ff0fae206c39b810d024e0e5e0928d0687230e441cb90fb0b9246da1cbc5c50b8e43721c8c5c10b8616fc86f41a3872e138c1c8419d833a0b1c0d1454d86a20b9a030c0610ace4a5c5ab4061937601843ce8b5709ca13dc2a6839505ba277416982cb151e09640be81528f3b153427284f7072a018436684ed195631dc5dd879d134e143c2888363193a315c65283510d0e2bea4d3c0610ea3066436886cf0ea115362a689bb134d15362a680609377066436780610da2140c3a8c9bb0a8906260c487f110621d42520c2f5145f47d439549dd83321b4436784f709e6143c1908544937713dc279832080c30184637477b94ee03fa36bc7d509fd01860cc86cf0d9601845ab86618ba6480216fc193007d018636686cb0dae15a433080610baa2ef2030c6610dae0b7c0308c111886277459846618dae15a4330834905be32ac23c8bd28cc3139427b83950cc21dea4d3c19302aa0b4c1658a2f04b11dee0308a848daf018416f8c0f09ee13941c681990d9e1b3436582d905a632546558ca718ee159c61e85c316ae17542868679089619845dd879d248232742898a408cc3066416e82d903261dea313c44b24410b7e5ab864f00c2066427b84e505ba0b4c1658c0f192a1b5c2b489dd04b205540a98193072a0d241a282df07b614342c9817c85bf01846078b57192a1b5c2b4864f05a60b2c4ee825902aa064c27284f7072a198416f80e5177630f45f182410106044455c89bb158a189c29589a693bb15a427b84e5151e28bc1ca477b8272045a36bcc3d246e31dc4ee84f709ca0e3465385bf0ef62eec3ce86d707fe47e236bcca70b7e1b5c19c844b187a1b3c16c82d307c6173c520cca50c6e30040f781e514e528f626c82f6945f064c5bd487fa4260ce23bdc19314f90bf60c9811a80c30bf4030850316ae4a5c65542fd98de0bf49158b5708ea1dea385c7871032) (ReplayFast.packedGroup 6 0x4c3617f92a697c719640308bc585ba0b4c0b948c38622230a32cc65918ad184631b861094eb17545e2465989da13cc5d885d917c60ff432c85050a1e1cfc16c85d905a607bc3678c01192a32146538a7518792f8e32c850f03322f8a95ed2bd05cd4c2e18483db24c5196636886cd0ac216640ab859706962ec4055819905ba0b4c5ab8709194e16dc0b98c01028e14342ea8cab187a07940818731245a1e0c36b82e70cb22fda983c15701fd2ec65d88ca4a5ff13dc27684e505ba0d2423f80d900aa00e25d8cbb125fe30f25d8c5610a264c225adc34b05cd052605586d10d9a1b2c2ce8597028e141433d40aba61602ac2898ca481572d6c5fc80ab0e7e329a055c5b7180202ac983856116b6308c0a48bb10fbe1ccc07f815f17252ec636686cb0ab632ac5d886788fc31f8433d530ba60e15845ad9309833214324b8c5b712e12d862dd83e707ad02ae983856117f22d6c0cc850d02a2055c28781550156315c6008c95194a052407f872b0e621f4c3c19309190a0f9c5b082e8a6131c24653863716c214c2983cb5b03321b4436684f709da10142b1850d0a1e0d942ce8157172631dc62b8c01192a0d4c0a480ff0e621e0c1738b61862e2d82659c5bd0dad2fd65fa8cb2988332bc2de8c4097eb16dc2dd8cb70e12324240cc819028505265fc811d17ea0522982d217066d4c0e9648774a6034a94174521fa43e1d22345c68b02b54bf61ff8612992f094c0aa4c7f98fe0f9c64b52f188420c22957c19918192f8e9578c0c94eb079431b83e714e92d6e5fc85050d9a1b44285859725e231dc62b92fd020a30f416c82cb16b6083402d8c8500ae2f8c20d84750102019c1ee52fd8332303c97e811696b71c245ad52fd987a4bf465292ff8b9e2d6a97ec11d0696066402d8c85252a106c19d83dd07ca30040f289d48293052464a468d83561c343f887fb0ffa20bc52287cf0d1a1ac297dc55d15a94be695b80fea5ef476c08652f1864e4bc297acaf30fa614c2979c54502714bc636886cd0a0a142c2cb92ef89ee13b41b25251a4a20cd241bc5a1106d1bfe025821f086e1bfc6508088a5db1b44366855f0b2e16641a5815702821b34365874923de485c8f686bf0b6a112c33c4c5f98e2317c1888c9aa5d71e6c32891eca5d316f461e52e78aba1b3436582e70efe1e0c3cd84ff0d7e16e42258bfd8cf232aa202c6d10d9a13dc27682dd05a610125fcc0610da21b3416e82d313ba05cc2ce834b192a30049738bf5825a2d825c7c2dd05b20b4c1658bfd17ea0c445fc4b8385ba0b6416982cb171e2e0c1889284a5cf01846118c5718de32546008b9302be0c449684c1780c247b427f91ef0f06050460b82ff05cd4b960af877aa5c71ccc07f52df86224b7a970c4d905e94b7e32f82f496c7325c0968b628293143c0a442b981de1f243e386df1942012c15c8088a5bb125c24052dba5ae00d41a252d9806a4b5e15580e49833175460c52d586161522969c03f00724b3e0de8054a59b3c4402b90a8a5971bcc3cf52c59b3a01646f952bfa5924a0295ac02700954ab60fd810ca557015c67d52a980ae3c5a951c3ff25430f941ef52938c6e43c28f5c47723d54a3e23b8bfea51b3fac941c0571dad49e62258068989b0d44626527188ee30a2608c351182149b613e81b905c12e2e5c58b8905c149ae31b8530a4cf18dc2f351e382ae478a921c35906a237b2920c059247f016c782523780f610fc2114cd59cf20c4c66a4acd959a115a91acf3b2463015c86c522983e20432911c0571be548561bb8334a40f0c4c67b520588020bda901c3b10609153618b854ca403016478b51f9821a47de0fd8f04a3e7059400e4c3182ca29ca33fc20d00f509b633f879e81fb09b407e85d51f360d448f684ff0f361e0c61886be984f0d4461351d588364a5418383af23a947661f283e0a3ab0c1c5ff831d08d109b60b0864f04da47b436b91ef245a050c08181d3215d46de340867b05521dc264cc2270c9103f607e8fc30c9e0584136911e8dab1b5439643c582c20f12618c44b06a230c2649c44b06961afa634c35118bb47b427f879b0f06313619b8c47889630c2619c3ff05ed30c61f08c2f87ca0baa07dc4af01f530a620d8bfe984f2dec418c4ff06de1e0c4184c1988ee0f82608c33506de4a52606c41b060d1d9e1fa83e08d7b0c2c3b3426d86a247b427f86d70f361f543c1922d066e160c2c082e705d6040c07f848704da179435e4c078baa0f82602c7e90dad11a622e846909f52ffe2ea83e2879b47b427f879b0f060f325fbc30b06092a0e28d8a8294c713fc1bb8a62950704cc1018118839b1e3c17b40fd81fa0732090c05b1b6503f60b0812101fa47b436b91ef245a05040bf851b02c22a0a5f9c131022d26b62e687e38a221432229c6fb0e910f168f689ad0dad060602c805b1df904863ee81211f360d445bd84ff23da0dbc90b91ef066e112c2298ecb030205040b28dc0830306143f18e6682431f740b08af309fe47b436b880b242e47bc3ea922d0282050c11a8bf3066e160c22586850cfa1aac0c087dd09fe485c5f9833506de1e0c1e183ff08020f1488281210a320c225f9c35906a2382a5f8c2e717df00745e9c6f30f092ef6184830706de0c2c409467f8db2050233ec67f0a1619f25ddc12301fd04862b6864f02412eae2258338974f)) (q (ReplayFast.packedGroup 6 0x28722f2c06101560b74169857525de05d450c440594a21cfc6428c7705fe1014185879d0156179452e8ad48f3b172461e473f86164aba2f2c1990bc919962e8873e8cc30c0494f465189ee13940c983928bcb0dbc18244058aaa31da1fec7150e3e035217fc0ab193907d62288c8482931f3436b40ab83ea0bfc05585e518ea312418b8b508157101405585590f3a32aa055cc0124562fe4202856307fa07d418585e505ba0b6427b866105fe13941c980ab032604dc33289fb0a4e19440bf81490fbe302c92787028ca31b3436585b50ca221545fa414981562fe420284f70cc20bfc27283930326179433281f505ba0b6409b8527061627ec2b1836f23da1e6c19a833906960d4c32a8149173d1c0e092810a8ccb179464a452786161b3c3668ac30a56149c4fc466183ea0c2c32cc199060918ae0308c228bcb07d418581990da21b3c287854484db16dc27f41f5880a0bfc36886cd09ee13b42b181f50a1e09b21fec56305fe1b4436684f709da144c136c3650b2d07d664a82ff0da21b3427b84ed0bca07d4030856306ca165c282873e83eb179431581f505fe016c4da8c7283eb1794136862b03ea1c0c32c85c7136a0ff232cc05b136a32421fec05b07fa30720fac1f505fe1b3436582d30596095c12a85d10cf211dc02d8c8b18e61f8460e462b84da179416982cb0c56095c0fa86cd0d96174433c82ff05ba0b6416982cb1856304c12a847719161f82315c26d0bca0bfc05581990d9e1b2c16e82d905a60b2c3818c430cb2066c088862b1856304c2da83fc8cb31c0c17f81990d9e1b2c27684e50cb2198423d426d8bca02ac0cc86cf0d960b74165850b0c56082c0cd41f585fe02ac0cc86cf0d9a1b2c16e82d30596144c2e581f50c5217dc136855f0336044412b86650cb232aa332c4ed09ca0f6423d426d8a261b340fa852505fe02ac0bf86d109da13944e185970696208c8e988c1089611ec381823504da016c615855d0cc909b617f826d18e5230636685cb0d960b4c165867904ae1964597482393e630722f2c5e50f3a208c46085e513e227ce02d8c1485cb4a9417249f18aba02ac0bf89f113e632bc28992ec93e716ec3f049f18b821f823b7c55d0edd277609280ff0e971d2c08549cba49e1f9a2f2c5e5195523062f28cab1046272c4ee87e10f3a30723f0c55f015605fc36686cb0aba4bb48f6850523de1f82136c55f015605fc36886cd0d96144c2e688c10b2e19ec33c8157028e0d2c2258c1d0d7e157413649dd8d961b342af85d52495272e4e58c8f138631024e5c5c3185a16dc2e18c3f1387144c95c49398a261432411c2ff0bca31f42af8823252e31ca411c2ff14651e762af82ff09ee13b41b281488edf09b419a46598cb21dba2f2d2b10bc91dbe3b78a3913e5196636886cf0d9a196451c8655158e2b2429489c28cb31b3459386590a5227c432b89bc8cb31b3c3668b290cae2afa2f2c79d0b720bfc05586d10d9e1b3436586590bca312463d8c1b0c6e2bd457b86570ca62ac427f81470f062d6c2ce45e598ae10142ac879d0b72176405586d10d9e1b3436582d905a6208c31b8af515ee13fc32b87831562051c2ce81ef069629bc2f282e4904713fc3c182e706a62e7232cc6590f3b149417f879d18f232bc2ac85bf18061f7c36b87332412316436886cd05ce0d2c5b193070b391e7628992b91046193c17f84ed09ca0b4c165847b0f3a095c49c479d9046193c16982cb04ae28e436686cb0f39208e289864f05fe02ac0cc86cd0d9613b42728563104614340a385cf08f624e451c879c92731b343658aad15de195c576479d956a195455946598b720bfc63b83fd8ab613fc3ef92170db20ff2202c2ff08090ff62ad80ab02fe1b443668141028a055c51c89390b390bfe36786cd0d9613dc2798bb10cb201844ee831f0f3a0ff43278b8305fe156c60f8c250c6e2bd43298af687fb1e7462b84f309ee19644ee831f176217642b084ed09ca2a944e58c9b14ea0ff42118a4b18fe2b724e5c561139629d465549cb954a1e74055865900c22bf408284f309ee277418f8bb10bb21b4436786cb09da13941fe8423171e2b745728ae115be12cc31b863b0a521ab44e5883502221d8c540829504012e3e3ce84f30cb213b45d885d907fa277462b84f7063e0f9c5f14aa58cb2277451242ff85fe156c62f479d8cb20184552879d0ab6308a3cec5610cb201843ce8caa95fb0b74165819a954b19640308b83171e277462f85611762315c57e84f309ee0c7c36886cd188616f436b9209174a18dc65b8c170a0a174c2cb8c9106962a9260bcb83171e15845d8865913ba315c57e806109e613dc18f8c5f188616f436b9209174a18dc65b84ff0f1e31c40cc86cf0d9630cc3144ba585a60b2c12b86cf156227145d2847516b60d1a5d2c5d90d9e13cc27683fd19220f9c5704b8f8ac22ec432c89dd18ae2e0c57e84f309ee0c7c03085d909da29d41fe8ba5171e1e7402d8be38bb21b3c36682d905a631941888c8f0c6e2bd457085e503de29ba3cec2d305961e725d2c5d919152e3e2b0865900c21b3436582d305962e3c5d2867a971f158432c8061015605fc36886cd0a0a16648f18c1495fb326c53a8afc8f3b1c0c3ce825497072ec42dc8c570cb22774055817f0da21b345f1859d06964c3436b920905ce2e0c5c7815f182d) (q (ReplayFast.packedGroup 6 0x184178850b0332011c1c3930b25fd011e178850b05ba0b2c02381a102a202ac543404785e2142c02382d302a202ac408404785e20b9403080450a16011c05581990da21b3c36584f709e613b41b6834505b218b418381110a8e0c9216cc2f105b2011c0cc86d10d9e0b7431182fb25e60462172c04505e2142c05582d3059618140a9825905ca175c96186ac85cb0b945ab460581562a9a2efc73f132515d604c890685e30114023819905e2149e2b4850c85e302ac1788c9c86c71b5408143018bd60bfe95d880685e3011c0cc850d19560b4c165825705e202ac36882dd187a308c11f82ff02ea284217fc04519560bfc6118c3d047e0b4c165825705e21b2c2ba8bc5142e282432a833d141d0bfe6118cab187a08fc16982cb04ae0bc405586cd05ba05d450a42f185e2011c98442f1808a15a418041f5922e0ba2054c3870691011602281f5195501169778045008e4ae497780450e320f0c178404581560b74169817d0a4e01143308567160e054a022c363008a1b3c51082ff0bbe02a430245df8ace054c616825323ad0bfe1b180470332177c939856702a6094c33b82ff23ae491a2efc0a918461b3c5108363008a31dc2ef8ca690ab0dbc42a45278a4e31da3a8c4bb05364a2a38cc04703321b7e2ea92728ccb17449394639922a25d404b8ab68c5711dc05945df8aaa177a302cc7706c615546478c1d0bbf181407e409f918e253c04f894c85e331dc1b1855505e218e46118ca50b6e03f2272c56704a6054a202c6df0e310d8e05581f519460bc43158c81245647ac94b40a98cca0bc2022c04501510bfe36886cd05fe287c5148575144d0bfe0ab86d10d9a479c2ef41f589ee13b405582f103ea0d8c02386d103321b3c2a2830b0a8e04743278c7709ca0bfc2028c5706a2300431c92d1078611440ab847b0bbd101662b81f518ee0bfc2df80470da206643678545061615645b743698caa2a22172c047257107d60558c9d05e207d41e186390b7e0da40fa8c95008e101463b85590d9e1b3465285cf0bee315c1f2835105c90da634385b905e207d464a83c318ee156431c87db0fae499c5e38c3c83eb13b432784e508f631dc2ac80ab09ee0da40fa87510b8a31dc29392268ea3156405586cd05ba0b6416982cb19022e2c1ac875083eb07d463b4751866e02a49758b0085e31d44178485582fe1dba3a8c0470ea10bc602382f11929208e11f91f08fd7058440d47e18b7e13fa3cec567192d1cfe56080971261180603380808bbf1b4436688c48a7705943b7452785ba0b6416982cb0a4e0d6494283510a4f02ac62983531721011e02385270a764aca198c16106a24b42023c04718ee149c08e8047015613dc27686010a220d8c17f833105a60b7405581750d9e1b346528c0118ae308c1a881611446177c51043318c02011c281819909ee1394030830507260cc40a8817f0326149c288873f023a329460792e924750cc6300852700c20664182836f05fe144439f811d0a0a140c36686cb02ae32946008c5701fe0d44398872d242e1f54198858308961a1c5fe45e1a45a04022efc5e10bbe275232cca77020119461a98ad48c031804600852705ba0b6409b80ab0f3a055c3288c2302c23272328c0470a06018432c865102a11e7639f86d7245a29e4293473f8156155464e462b81564a72293c04718ee02ac64e8c5706a213dc27683630c56180464a85550da21b3c3668c010a2a1b5c916920923fa0b9c1f285270bf6077c59581010aee14b45814601815632740238c7709ee13b462b836306a2180439f85c318791cfe3ce86388c03315c0558c9d09ee13cc16e82d300c20c7c30081750e7e2862315c04718ee02ac64e85050a061b4436785110a9e315c652830b06a21f842dd85b725ce18e431547e198ae1b44367854f0616011c63b80ab193a1e661a882e70f06155427f4709980a160a10dc52b01fd011e5a5821b190901160228575008d1b0609187b68d5b11d41a3445388a600c2303c65512c9086e28186070436106c28180ab0d5a0f6496183468d5b018416982cb0a0629d412b850501561b4436786cd05ba0b641f0847506762714356851103de05d43608a0b140228445098a09142a178c2ba8c9e8d830184330c0ab0cc11ab68e78a2500c2271416982cb04ae02ac36886cd155e2acc555857517b6015c61a43a987ee0f7a10dc50507c61b3c19d847507be140c53a80ab0da213dc27984e505ba0b4c165806f176e019c03580e525b605f402a838702a20c8412d8661138a28044768a0d114e28445098a0910ba281c4ff821b084e06ac1d480130006314231ccca70e1232122f2c37724a10bc62f282ff18ee101405584f709da0da4637806105ba0b4c05581790aaa1b3c36686c1172629746118b3905e20594054837106ea288c51086870d1e18dc31c87eb0d590bc60cc86cf0d962b5419a85b50b6e1e6465391f50c520ffc17845e5994a31dc03080ab0bca30842ae84050a4a13dc279831f257202ac62986cf0d9a32043f085f707ca30d42e493008fc302ac27984ed09ca172c2e6842317f6328c23d8ae68bcb101429280ab0da21b3427b84f309da17941b1831f0e7e15e42bd8af08e7f1b443668ad10aee2b4a2f2c52509ee13cc18f840500c202ac36882dd05a617940ba8a1a8bcb101403086cd01560b7416985e502ea) (ReplayFast.packedGroup 6 0x25c4c84897812e12544c9466381e203cc07a889f012e225a2d9c4f905b614fc2d9457581e203cc05284ef05a2193c35186550aea03c44b080f3012a241232ac0f101e6198c32b85de8aeb03c407986550aea258a59ccad305b92cbe0dc817c9653057c07f4ab595ea2ad2593c31117452c1e07580ef00312c0e0c98116960315a41a24afd8386015257bc55716fd2bd618383af06110d8e27e83628ae315c42f54a298b9624e2437c5d10abe1a0a179c86f05e525461a383ad069124261af86ac91e3157c2e6869b0d01237e3e9872a8d4b133c35248cd951e11d428583e2917b06540c6825e9173138427189089163055c408c23502a513b61d685d509da17545ff881107c122b6173832b05e922ae1f8840f07b922862e685670d361a0433d82ad0ee122760b580fe912b03dc078803890e303dc0788869870e00e242fcbaf08ea2e823a5c1230e962eea421c12325a121065e58313168520f607880f30ab232a43158bde8eab03c407a88408ea718fc2fc47098d0e16e438443fd8d7e157490c42b387fa0302084c087194231aa05fc2730d29026607b80f1017e21440848af712ae026441e893f0222254401b8b67004e2df444a91f505920b6c16b82d101e203d43a940bf90860b5c07882d105b60b2407a8b3b119a23c415980bf0ea701f45bb83ff05e62e0420d805b17150ace59d88cd15ee042404c80f710e2217c434806f10f212442188b7701ee21ac16482db05ae0b445b6889d0eaa1d4c373922d001a040c10e826f0bce0aca42fcb3b02122df407980f503be01c41f2885f14520ba242fc2c905b60b5c1688b6d01ee04740968b8d0a36045c07c885f028e05ca44ec1dd0b86082c5cc484381322df416b80f701e60b4416d82c901ea1e1c3c692090eae227408e883d10862cec0848af711e22db409682e9171a0f9428d807103be07bc5bb851103ba152c2e1863f173122768fa8b7d112b0b5c16882db0592237c5b6483d80022cea04cc0f502122bdc456820b013102fe07b80f106de009401c8b66813303d4079889501e2227447888b101ee20f40848af7115a22e44558111114206cc5bb8099166e0b245cc85c300fa0ffc02d8aa5171222f420d829b17020bdc3c6875703ba015c1358217017d23c607880f3046a025c0588b6a91bf03cc07a872b0efa23c2084cb7d05ae03dc07882d105b60b2407a8b7111be2cec5b6812310ae24fc45c8afd15ea042257ec0f301ea1cec39a8783245a23c6174810107ca077c03848b981ee03c4478409981ea03c444e80f3016622e404c8b6a95ef03c407a8af583e201ea478c17f004600dc5b348df85ae0b6c09a48cd85ae03dc07982db01ea210c44a800111be23344788111026923c607a80f100f5233607980f1119a03dc421803711e2008c5b34aef862e0c445a64ac9844a0462114c229044204620bdc3170c6e0ba4564853082ef05dc167817a95db0d4c5f84ae7836e0eac2d34ae581121ecc0254ae180460a5c06b4adf844606ec8e84add8542039420b84c307c52b4e2208439060d2b4626f84eb07252b263c187e4958f0e1c1a24a339466480c2d84ac38a422314184843b0649152628d85489583147c93a4ab7840e046a55ac325060d2ace73f8ab1a19a0ddc85f4aaf89361a8a555c3b300a92a9e35185fe950f128c5434aa5898219d435249b58ad20a944da4a89855a286a543c0170d4609ec0a94a818ad20d1493183050612282625e8a0894f30d4c1734a758d0e17aa537d3030d2929760bf815094a31bcc3f64a4b862e0b9a51cc043001928ce1dd85b09453287c0064a27a1760c4c8554a25884202021b5c3ad07250d9e1b584eb06cd288e26586a6943f1bac3c246f58dca1bd250ec31305cd286e26586ba942f08bc03d4a158a42046a463c8c70a61284e25f84c507c528462398bfe941b055413b815094170f7c96e83e2941310ec1704a018ac614324ffc1710492054a4fdc56913f314840aa811713e7054414e8223138927c60aa89c502a1272e2b48152938b070413b825e9387045c08a8507136b0a740aa496581ee03c44a7c193006d253628e92f092630d2c175491784ae02c248ac4a30c61241e47783b10b620e340d181cb099a00da477c3b1037e16c2476c3110a5e0bd4463c78f0fc9231629083049183141c28088a78b3e16641db85b0902310e43fbc4c505b91de68fa86e723b60bdc007810d07fe02140f880808e3311cc1a3471786a20cd2368c1c302f91b3e8ed91f505ee182c08646cd80aa06f40a846cb8c42326234bc43d0c9519de20e85d307bd1986118877881871254964925f0e9a1a5c061824302d906c60d885a48c47155c0a04017850616543514015802a004c00b885e802b23bc00a88428c0b049c29889cb0219179e3fb808689f705948f989a7028113de224864c89e711cc60344ed8932127c1f044698abe49ba17dc133040a0462022c04524d90bc602291d485cb0114234424b808a092a170c0450e2d0b7602284fa84bf0114170425d84ba0b0c12f42d98b6216b40df82d382de0542023c04502a2045c08d816f04460b82022cb4b008a011c2b28a751909011e5a5804685970d2c0ccc36f068902ae0a485e6808f0bc40558c850b9e329464e8047184632ac61e823f0d0e0b4c165804704ae308c05586cd05ba05d48ff8a1480c308d40aa4047808a))))) (q (q (q (ReplayFast.packedGroup 6 0x28241a440478ac6011a2c2c6c90cb9150607487508a7f15545bd42f18a320bc229ec9f9142914a62db926689ef16dc56b40fd8aaa03f2032c6c700c902860db80a089af06444e144a795fa1b32250c5550e2d124e4fd8a14890b1b1438d429b87560a6a0bac51702e902fe24a80be8907158448442fb8a2e0bea21bc56713fd0de62b2871886bb059431142c18aba0cd2158c4950c790a3e2b48346850b14841844265855e1a9211dc521060d08e611984f6835710f4365419b85462a9200bc4a3002d05b62b4815481cf129c14240d386221b3c29840c588960ffc1f140c3862e0ba205ec28309421a8a052c5210a19028e246835c81430eac024889b0535027e24284df0905027628f820b0235025e13d866d0c61022e0d585a6809b13043534013817a004c0538013017a027405e801301e203cc05188ca802703cc0098905017a03c40504013817a022c2b680f10cc2198c04b80c501a6030c158823b16a2195c21b80130bbe225c31e88271942022405e8661012e03c407b88530cc6031406980c30562022c2b6823b0026225c2ef863d1056258c4b688290b420a2c4a9828912ba00044a38adf0a4a15043a3853e802702f43308663012e031406980c316a2195c21b80f101e60a3c052828b12a60a244ae823901ee214c132808b0ada139c07384f9058214fc1d5804d013e16542c889750026124c0b687fb109a1e8c3e7804906ba0de40108327072625e20b6c0f701e2214c1d584e705b60b242d48529128e1a9c35d81110c4a19940cd404d875600440b6874f0e9a21343f9804d0b5200042928adf128d0b0607880f710a6139c27c82db059216242c389750b621a9c35d80130a2e19945b940d381ee03c405e8661012e214c04586c90d8a14fc4c9858912ea004c59b40c581ee03c405e8661012e214c04584e701e60b240d781b7013e14fc2c2858b018a1a9c35d85d10d01031607b80f1017a198404b8853036e14fc04580f3035e027c2c689750b16225c2ef82650ada034c31e882b0dba0312061c0f1017a198404b82650cc6039c07982d109de030c26984d7085610c421b8435130e260432b896d0c322d5c0528a451322193c32a85ed0c61030e07880bd0cc2025c331808b0ada03cc0618213043e08644ae865712aa186c05282c10bbe225c32a863d1056208441785ef0966261c310853d169614fa2f7c0f701e202f4330809710a6039c3e783ab0d5e14fc301853c8583022c27a82d109de1c042f7886f0c61030e07b80f1017a198404b885304ca198c073870725020b042d08963018624bc05e8661012e03c44a3896d011615b427c82db0b4a14fc2a085b0818703dc07880bd0cc2025c4298265011615b407983a7075618e429f85890b1a177c04f8011018519ae24a86988cc302f4078809512c119761d587d10e8d14fe07880f3125a025c4c7453d817a13d416b864b0cc603dc29f853d0cba2d7c000800710f5197607880f311ce025c4a34657817a195c55f45df817a03c407985de8caf03c4079889e8c0f03c407a807c8beb147c28645f38d0219f42e88a1a8b671f344044577a3b6075c08745758ba610741f1429b836e1692137c5cf07c108765e484f509f22104190809882eb144431f85448213154c38440d381a6197432b899481a7181c4b040d18dba030205ec0f101e602d45ef408b81e203cc05a8bdf017a029c04540bd811603c407980bd013a232a05ec0a30117235427c82db0aee03d446a88b301162afc21b821f0e2203cc48280f710e603c44b082d701ce0b4427782db036e0eac069873f0d461aa42e680d1021209ac13780bd14da283c62885f5000226f439b813902ea146c93940d181ea22cc07b887301e22584079829b01a20a5c14980a50dfe28fc53d866b00022b7c4de4109836e0422069c1b7086e087c139821d01a6042210ec49507560192045c71111aa03d445980f3120a03dc43980f112c215d427a82d701ce0b442778b4d011608741098219137a29ec53685b30c362af405283ab097617cc35486490cc21cfc3018aad092a10d43a845f381ea22cc079890501e2258407385d90be617bc55d873f092210c4537471191aa13e416d86c90aef16bc55e408b91aa2db45a68b5b01ea22cc079890501ee21cc07889610aea13d416b80e705a213bc16d82c125021c444b192c9155a2dac4de800101162aec5b186a90c9a1cfc29e84950c7a2af42bb817d141d2dae46a8b6d169a2d6c2ba8b6a96db03c44b080f305360a4c052861b14f52d3607988d5120a03c44b082d109de09ac1398a6d169a1cfa5b5c0f5116603cc48280f710e603c44b084f501ce0b0494087112592258c556866116c62aec218808692c71c4421a896296c717642f6873f092a1a525adc0f710e606cc0db89bd0b662af25abc4f501e2087410c894712aa17cc330499189ea0b5c078883b105a1abc30186490bb217b44c8461989ce0b2430c86ba96a303c40798289051e257430d80a4925f08744974b4d8bde1aa25a5c0f1012e03dc429826509ea0b5c380864b1932225c4c985250bb21a5441485a115cd186e27382c90c361aea59dc5670d01264634a899292c7000c04448d581362352497c00103664892335c4e7059219ac36d86ba91ab03c407980a1814223523e3c7c70f72101a2bac64f09ce0b2435385748e271c4c043489f925e) (ReplayFast.packedGroup 6 0x3f3c8a6855d20ed3f3e2ad855920d13ece8b6855b20e13d8692786989d572a243414ea98d36165a751c5591eb13a662ac90f49d27158c0b8824702a532de65b855f0ac2434a65bd0ef0aca432a647c561191d2306284869b11e219ec4608caf858e1dc2655c55d209d06362838151031a2302654c55d21110abe15786ba994f17349394ca58b9a11a262fc69b18be23c2651c69b0bfd327e2b18a28993b42242ad91b09937326c83c8559211d326e2ad855d22fd32562ad91c2937732544dd909a992f462c2ac91c2992b156c2ae91909923090484d4c8f86fe0e1416e836108c60d1a1fec35302be0ff2556c1df155a17f2645c36108c60a3a644c5c30b92409a643c387129932160ab817f13b916261828589061132060f2861a975f2ebc3144ad783be2b5a066c0cd00e104a631a812898ff17048794c7d8aca0d22438c4eb09c60ed423f83428dc7172c43846b38d66035c371883a98f7159493a48718c7e17f22c4c871070e16245634c7987ce43c23c9c7930ebd31de31f862898eb159c0aa40bd817a17e2639d08f0b8e4122638c31b0b5d31be2e185c7239531ae82985bf20a9319674285b91d01317e33c8c5985461aea62bc4a306d9314e0c9853c98a317fc2fb8c49845a1a5a621c30b060531062b285d50a1930fe86e85b721b530f674185bf1d0930d67fd85bf1ff130b67848c2b8b7e3c2a612d0f30b7e43d2611d06f0a1e41b2610d1450a1e450a60fd14f0a1e454260ec5552421306e0ab84e48ff3155c3fc4c178a0a1404210862e982b0ab4511421b86b605ac10d4c078aba301c40b4c1382c20502607c3510aaa1af2605d04d0a2641425c7cb8f0a26143c84a4bc78aaa2f1a603c3510d79301620c83088e3b1c743da4a6f8aae29ba601c38b07060b72600d1550a22453a5fec10317f71cc435ec783242e1af41734bf98aba425a5fac479068d1a66092869897e303d416880f305ae07bc0384be38b222cea5efc1e522c52f6e79285131e511fe60b087f89797170407e4bc78aae41fa43fc87110fd2f161c3887115012ec6120907694df05845374baf8c5e0aa4511487f958e0e1c462858905091f261bb887f0fb11aa628285030d0619e412486a88f431e843e44ba59e32144c78a4b9f86de00fa5ced1150a22443a5cccfb50a263ee25c9cec70a223b325c8cb910a26143c8174b91a056144481a4b8fa122144484c4b8397063ed25c6c7af07d92e2e842850f210d2e2683e850f20f52e0e2878fb297032e04287851123192e068c0851323091eb61f68c89190e1eb25bfc6f10e612df67dc85111f652dee79a85111e612dde0b2814296e72f4c00f4acb86de2b2a5b8c4731eb92dbe5b7850f0a223d3a5b7cf470a263d0a5b6ce330a2238b25b5c12516512d8e282850309ca094c3ce8479165e0a0c3404b4d82be206a3fec20b10351d065a686d685030a040a9473f8f9a1cfa097c12f0e821ff25adc35b14cd2d5e7f2816b1b8d2d462ab8142969b48245334b4ba5ee1df259bc5bd0b8e46d257bc47906912b7e1898a3e95af1a144964abfa1aa171c8d2481782c2205a0ccc34b03320bd255ec3110f221e1455dc2f50596299a556c6350a612a968338f1d047a42d253dc1250a061cc439d869981fe1a643814a6f847a050a536c205023529768748557209d27ce281850103260bf458189f300e528fe9708a1c8447045c08d82230271286e7c481271ec1285e7e785531fb1195e0968656942b17242e090b2941f0c4c17a4a099aea143c6bd49ff862e04b4968421b89fe47b436b87830faa48b410d82e693f739f42e38ea093f317142e48e8493870f9c3ca49bd8b7617247c7499589be13ac1c6499386261e224c8c553234d263e2a991608437086c2c04987897e4b724c0c30b06de2312050c0a10a5d25e62a986d692eb0d241a284bd093211fa4b6c12d03e91fae10587ea92c71ba43984961820615cc50e41318262097a4aec05b1d39255613e82751395254e3438668928f1564593492f88962baa496c1030b061f543964909824a1962482c7710cf5239e8f08a9c91ab0a7412f440b8a0a140420548cb8ce2232a205c40b15a60f7a465c27b0c6122ce04680770232046c0dd8138913f15541898b6e912f3a542ae8e7490f7115491347f7869225443fb48738406285c08c486f84160462429c1bd00a120463c282ea8d4f0ab43534809883a18ba3f3ce7b0aba39c23e8d22d24121f3408082e90a5a17a23d1c0571cfd1d46091800e8c4f0ffc31383e28e9f0c4c174474d863a104c183473f8c6a17a239bc497093e0d1a38dc55d06711c66174920b06711c5e0fd89708e233a8c2878ea88e13103c1f883de8e0311cc1f046ff8dd61f9a36ec085001d1b3620783de8d970ba426c92048d8f0c4c45746a582462eec085869982ae29721bcc47306f213b41a4466d88860f7a332c49705b9198e40881dc8cc31084183465d88320f7a32bc1010bc614c231ec12503ca04022bdcb6905d115c62c6863c8adf0794180c57b06020bac3c287810e661f5c2b88102860315cc2b783008af71f6c3ef8b650fae1ccc2f5857b020519560f881dc8c7b15541a88b648c7307942f7462586224c02310c6210ab2154c74946219d321554755461b847e177a30cc23f028517be092831103e9177e0b0924515ed16361f286768b170c4c09181f48b13)) (q (ReplayFast.packedGroup 6 0x154c27f433b978e2fe2191c0970b310b6e0ab82d78a26426a168c15f0daa2ca204ac3530d7d00ae3be877f0dee1bbc015809500350b263cf82c084b71744317421d8a3a327a0cfc55504c105e62aa8c9682970d4c5b3411182464a6408640f78246040207ac3e50f1103ce39e810e8023004461c40f19352277c014894a8133057c1b14015922e4972009d1e500d90046567875518da13e427a8acf0eaa03d418f801309ce03dc07882d105b62d7c00a894f071a00e4476847306761f040b98010802b2b3c00984f909ea1d5407a831f0786005423a87c101320b5c07b82db0272015c42f8bd516862f04021812d10ad00565678607083a0ffc07a8755138e005427384f9071e13d418f80f101e613bc3e083650022015c08880b1028e0c8c34b883d175904465ea8bcd179220f4593401589ce13e41c784f5063e0b6c164819f112d004604c80f701e6005448588750022286207acacf0eaa004c5af80f101ea01ec30383d907b60444273838d0a3603cc2778bf10a22143402b817904b61204058814b0eba31520bcc4ef09f20d9407b82d105b611dc2348567043a2e845a18bcd17862f045e4817910c1044623984750a3613d416884f905b60c845f885110a1a149c2d786a9067a0cfc0b9854903fa2254088867e8d53158435445af89f20b6c7fc85af0d53280412d467f9126015c4208bc880270b4416480131766095412c867f16be2b3c5ff841d0baa159c27384ef0592146c9398469135a1aec354467f85a2004c1648bb304aa2b3c12c8bff083a19fc3aa84e709f221441ca926290a32b3c3aa87c109f213d418f82d100260b245d9825504b22ffc20e867f09ce03c416d80f510a20e3c5d3807b044603dc07984f909de04440a38099002a0d9445a8967167d2e9e56782c905a2004c5d982590baa09545ff841d0cfe1d5427384f9071e1f041f083e507fe0bdc3c387912412493c5d4817f05d2316c5d38c088cff0b5c07b80f1059203d44a7867e90a32b3c3aa87c109f213d418f82c905a2004c5d9825917fe1074273838f10a2148a5d4c7c109f213d418f869705d22ea2428c0f101ea01ec089869710a12ece07880f30165225e3e083230d2e225a5b3c3770fb2484c1994b5f959e0b5c07882c901ea181c03d841d04192d66017926502152d26091810a95df157c5144acf80b6320a4e3c5bd0b86271c5678cad07ee170c2e38cb51832015c5f44acf8b7a171c4e3841d0cee0fdc658928f00ae2f924e3c5c9190514ee1ac81850a75224e34b889292cf03dc078887512ce0094567489381ee03cc5b38bb5002a224a45ac0f701ea271c45a800110e91f0657787c118890c8e27a84f906462bbc34b8bbf17662ea42e18b26828315740a046058c6e1812577c7c1189e0c545a449699622245e8ee861484b7096c476891684b7139c16884ef0592096a48bc4e705a213bc164825708f6004a476c0f101e60b44164862b122d096e12d8481002521de90f814090c706144ee483f87ca2752003c007107d214602b8ba08d2f03dc0788696906f0614085475d8eaa1d723e0caef16b20c4c633475d89f2139c1ca84f5064203dc0788c6d16be2ee4189869792d21a5c431802910a11a5e07b80f110ed0e3627380f701e213e41c680388cdb0c44457465f86a6483a2d3c313153a0d6c32f44db8c961a5c33644d58abe46da0fec1fd155e0e943514459853e2ada194c1c700a90a9e153808086330ca424487750f82116215ec2ef06310ad626d82bd056a13542d388370d6115e628085070b2d0fce20e928e874b0fcc1374215824a0c4496f88ed0af20bd43c483a50f0e1e4491687cb249e0404298810d021609a410a85e3039e07a43ae92598b421c322bcd2df0af223b246ac22111a9492e34d855f11e219ec260849708f9491e28c850ca457048c92c46838ace1a0a59ccb390729489620b83e288731cdc21c433b89320cec24052198ad2054204fd219013d0a0614080b0845708ac03d521988fe1264580521182fa158c0aa43bf877e16c241dc7651075482e2848507068e0f841f1849f087310e43fb520386a6489a8ffc353066d0eee1dd8596a3e725449488348a3d7088411385f8898b13141c951e78636480c2a251e382d6040a8eac1b923a9475e0c2904e8d830c4c3604871875e21c22c2c0ef0b0913ee2ab84fa8a831b0c2a04bf997f2462a612cc6f18490de62b283788c2316dc30847538a221d4a817c51f205d01b62ad806ca04f14448134c958aae32525fcc55517f12cde2e48b3681170e7c045474d8a321d32330c51d0cc11a36362868c989b155462651d581720aac0d04c538b9a157c28980a492cb2594629427784ee09528e9c69b0cf147465b480c2a1bb144c9434a39862e04b451c4a6d8a3e064c4b28a6d21b9473e09292f88263146c5818965205e04cc09849f392ca27ca8c0c51b0aca26b24e2c5670a3627127e9c50f1fa543765818193205e27c22c4c3870b1142ee1c383088ea7172c3a9509b8d3649ea84cc1fb0c2942562ae9146938b25940c9807316060544127813313892aee1888fe50f1e1e0c55d4bf58aca2fd257bc56515ed42461f285fea0fb145c93a5035862204943db502f8412065c08d41c9876e0722815c54b039307242d750278b9618fc2fb49538aa6254a2fac5cb0be93fe62b085ae9fcb1cc439d86989f9f) (ReplayFast.packedGroup 6 0x171c2ac8d4909fe0c540e648bd8e5a144c35983f7183225e428283e1089622f48b391450b8e15649018e16917b1cb460c86b312f2144c45e83110d660ffc17b87872412299c1a989470a26391a4a3c5c7128d25e6282850308ea00441f0472d8e5a144c02d91a690870c4451e8b5a8e5b1cb43bbc05b1c611cb63bb805b00ae1cb47888ec506b605ac5df472d8eee016c4218f971a8e05ac02d8a85245a1cb41a58359221a25e45fa91248e5b05ac542872d23de1cc43788a73003a3a1c02080d9006e05fc31189dd20b6253c7ff484380b6210c4df816b1f8526fe1ad87770d660ffc281850100b626fc683831705ce1df43bf91f50dde0bdc5398fa30b123992421c35b0eee016c5dc8843137e0d6c7d88d070a9a0c5c3bf8aed0dde1e6c021801f066e399405d844b253526fe4ff8bc69087016c0ab816b02ca3ec46838f75062e13947e485c70f311dde288805b23411ace28885d900b60ea44df8bbd0d66446c6b588430eee0d6c5b647778a223efc88d85d90eee2db2421c31316851dde28092d105ce210c08e877f0f0a407c37791ef0e661fe4539908516063a6a359c6b317822ef402d83a9137e2f247cb8bc31a0e2f34173877f0dde36ec539801d1cca010406c88930eee00e404784bf08c60e0416e4bd58216009c0064bcd86b636ea5e4c6b317822ef402d83a9137e2f246a38a850e6248b43788979224a11e45fa877706963a1c5398e0492f3171c4bc4bc98752016c4df8bbd178e27fc1ad8e30978f016c6b74bc386222d0a5e0cbbd00ae016c1d489bf0a223c4479b8ec51b4a0d6c5dfc9ff19e92ef602d83a91f86016c1d489bf02d6016c1d48e30937f144c8d346b38752144c02d91a70752144402d8bb90d663e5c88d910d137e05ac70249bf80ae016c78889bf1ffe38141ac8bbd0e62040c0ea84fe977b1bc490b801f066a0cdc05d836f08964a6c14292691d0d26fe09291cf137e03fa5dcc55522f11ace1d4805b0d660d441ad8e20937f48b40ec86d68d670ea402d89bf16860b9c3c292090e662ee43598fb11c4205ac95e81d50dad2ee62888fa3229e3554542816b1c252d0e288850106160c1c8a789d3862e35524dfc3a90a22016c4df8313062235aa4dfc3a90a220b9c3bf879b13a626fc19a49d380b6015c79791751f621d042e381db03aa45fc2ef92bd183641e24dfc2e70efe1e6c1d4851100b6015c19b8377089626fc79b87771d3526fe1d4805b00ae1d040ea8f3b0eee399495e816b1b211dde449805f25351ace2808bbc8817141420583e28bcf12cc4e942018922179a076c211020e0802029c0ed0922014a097c777000a14ac09744bb897600a43594135845e04d2045c08b00520a5c5a1437d873e022c4df837c81130a4c25c80d68007000c109843501112b9e25f839295cb096412e829f02a12b167378377203910ee21d82dc913709ec12f43d78b8a172478543ab8f52485c1eb84fd066d0afe573889b07550aee27e8ac485730ae415d82bf15c90ea62e783a88cd709cc335464d81d6125498182b08bdb17b432645e78bce03025dac321071622e25d9c41b07b92eb64858d971d760594764442f897210ba24fc49f17530ed416e49d38c1e1aba46ac6c913a50ace25a82b287570eac46a4ba797522e9c837816b1bbd2ea67d38db702ca3dc25d3c16102be385a5c6c695171a209a5d0c275053e097a5bfc35325bd2d9e2b48af708f2094c2f94b5f8b8247849024b4f821e47740a0432987660ca239bc2cf058606840a6403581c2036401a8155141a0962332c69712a2106c1c3838507ba1cdc3324b43969e035a59fd02d025a3da259cc0d900f52b3e6848d3b03ca360250dca1b024604b47f94a27944e0c5418b90a48edf05843b74a818202075457942a7854e0392415c05b21150346068882a9433057c6e849f18286271e3a1922d166926e602d8f74930f42b41a990ca92cf259c6ff823d1b5d259e121823f1b39245e06c80b09217242c0b5815f1de1242e6d481611b350c66256839b063123b602d8f6c91ab06dc02548bda322358c1ff841b083a45148c788bd0b7e47d464b8af2917b2a748884601841610743008676916b12fc45c48978a420a1457a84bf05b92256184850907bd224e06c807c8e330c4c1bb871890eb057c59a486187d212b44dc485f82be040a428c3e507fe19b2420c519252a47a420d82f10e9a12fc3e08af508be0b7241ec20b08421a9a140c24705011a9e28e82850476046c08c86a7156a150c12d8c150c591a9e270844504b61a9c31647f783f6043c91781dc8f830f7c4c383e28f4f1754234478d80b6411a3aec05b1dcd1d5602d8efa865b16ec3ec87870f1a47d490487a715e60bac1968b608e7b15942c44439a4420ffc22583dc824f049c0bd4011802210e236ac01123e51aa600887f68d2f0044905467f80222352332c0111671181e0088c8e8be30044601437980220de22d7c011117913b600884ec8a7b00444f8453980222a02249c011092513e6008853c808f0044023404580220112178c01105e10b9600882e48497004412542e180220b8227ac01125210b7600882dc84bf004412f440b8022140418484bf15ea0f7c205866489df140410581190c5e14e411885f10886193206fc0df25a5139e20b846b07c50f6e081838f96fe29ca1c6c55f15810cfe20c928e867b))) (q (q (ReplayFast.packedGroup 6 0x35bc7e1852b0e5a455460f85bd0ada384c1ad816b0206042491691590dae2d8c2ab906a8e5b140c280858923423a74718850f234e0d6c0b583da8c7705ac95e429b85fe073402d85250b0e14542b6872d100e0a6c6b7812d12f216ce4b18100853735548aa85b3025a04040fa872b07d21b9c3e9800d001e14c4297863b053525e628185010b1238c451c8e9c90170c5c0968a708e5b0bfc0e685250a2a15b42c3805b06221acc3988979166e0664396880b1eea156c7e4497995ee2fd41b7834b25bd202e10f81031a46057c664480780b63f0a396c05b05fe161c0e685250a2a0c4435987310e5a29ec7e1472d9d2615b43968fc290030d2c5fa472d8a02087c0808d15023a045c08c84d703161c3e101825e8d67140c355c78f0f060bd4165c2cb05cd16ce18889d28333140c579874123ea06622c7cfa303ca45522c3c1cd00b614ae8d6805b03ca3f0a214cd0703ca35c217fc8430a560cbc17f81cd0a0a44542c785870ada143c7ca910f03ca351410fc12d062a040439591f50dce1f4c17b800f001a14bc2988429043e0a6e043829b0b2316843874587a222155c2a9905916764462295c32f05fe161c295850f221d14ae17f832f0b0e2e742de852b221e3e540f28a770202040c0ab816b02c21cb22c7c40b21f9161e19782ff039a3e5488a8bc303ca1b5c579922d0f9a202c5e4452b865e0bfc8c5432f8a0a11d44bc83e285ff016c88f8be30ab215745df86b3039a14145f4850f05fe11dc7cf912d227a07946a8812d062a040439591f50dce0bdc17a800f07fe0ddc04288931d190bfe2878be30ab215745df81cd0a0a140c1f083e307ca0ffc20e82ff227213942d98f6f20c64174832858f0b0e079427b8801100e47d439982f705f20404295832b065e2bfa17fc50f0a0a140c0ab85910b663e7c896913d227e079417f84f68b6719e434086ab04a63dbc831905d20ca079427b85b30c212fa682f91351677094c60c847709ca0fd44128b3a97c71acc5f1912e97cb13fc3c785052442031417c4be397c6143c8944be3839a2f0c36b87df249e2bcc4058f9b0f9a48b45df81cd1792073c0f28a43200a383491686e51a9a04b418a8b29001a418c02189f31d152f26080811d024a04b46a68d0f0a0a1404277811903e2353c27b92a312e12efe35981cd1086102c88191070a1e16f47c9910103ca2efc36b922d020204b46a14bbf8a0a15742ac90570782442a421c05b223d1ace42186b3245a15540e68bbf0dae2f0e2e185bd16da0fcc89d4bc181b22eda277c505083a13bc33b4bbf839a016c659912096db171c2de913c908707342b685150a0a0c9c02d8f9710823e4c7ce85bd0aaa1b5c27f91ed0f9a1e3c40e884307ca2db41f183ff0fb2398c5dec06b25352db62de805b1f2e112c23b8f9f0d0e254c0e985ea9087155428283e10896489c1ac8db48817106c20546b3839a016c35981d503ca210a497c05b2359210e2aa856d064e141428a91211082441c4218e0d06b21b5c9138ad50dda112c1bb801f1d1602ec94d484382d63832359c1030202055c0b581610e5a1aca3f4c18b04bd1cb62818ddd02a6054414f82471986048c6e58a8303164a12359c56d039a1452309c1490bd10f06272825308ee2f8a0e6c1cd0c261554421872d0d66106c20e83c1221201a42e1844b0fd238021e0c72d0d661074309892f10860f040e683ff00d2112c23b8b6d1773171c2e1913e96db155491384ff06b21e3c17b83151985184e359872d125e25e442183c1039a0ffc7ca80690836107423b8e0321fa445c88c816b0b86154c59586d709fe2bcc0e7922d0f1e202c309925b01fd24be42183c1039a1cb435983ff00ae106c20e80691e1a3c6c22585c3125e3c3c2398f1d0aa613fc3c782f7062a33ba497c555244e0d646cf48438782073439686b307fe015c5b6884306a228f420d841d1e5601a42e1892e90872db41e081cd0e5a1acc1ff8057083610745dc8bbd10863b0479580690b8611cc10d85531e592ef639686b308362db402b8da10d661cb45b683c1039a0ffc282805706222ef417b878724120ba41f287011b5d2ee639686b308362db41e081cd07fe015c78f88431b452db61e081cd0e5a1acc1ff897916da2ee4188884305ee1e1c90482e907ca30647158bbd8b8e154c5934bb996da1acc3968979078207345be85c308363e8403484771c2245342a9821a96fb107420d914a96db0f040e6872d0d660ffc1a889bf0b8e170c51e841d08362db251ec311147a299a5b6d17316870fdc60c49bf8aaa1414634494789fe482445ed21718990f0639686b30836073439686b30a22015c1e08f13083a01a44bc912b1c0e112c88785c324651fa61ac92268783073439686b307fe1444282805707823c8c03483f7083a112c7a485c315d63cc43808f4b0aa613fc3c78a9d19ed0f060e6872d0d660ffc28885130bb225e44a3914316fa01a4207841708ee117c16e8e2306ce462445e835b02d6154c36b84ff0dda48243f4878f003a0b9c2c082f900820c2c2d1836f0781251e39683f7039a1cb435985110a0a0f8460c844b15d622f62e385c3083a46fa0e6c72d0d66144428985d900ae07348938f4300d20fdc4bc8c1908962e048dc8e370b8e156490141cd8e5a1acc20d851300ae3d3439685130d660ffc1fb8c1912f222f489a91112206) (ReplayFast.packedGroup 6 0x1564611858722ce143c8af433788160cbc14d855d0ab20cdc7b88fcf024a20fc60c43378816161c7d7880b1ab908a60e68261081621440d582ff117a21542058229066e13bc4548e1b1c3a38546db8637198a22ce18b812d0202237c29848a988163ea41a981570816057c8ad880b1a3e139414d85591ab908a62058229066f37348068f6506a6202c688422988163864277851508160cbc282850106a608a42058731100a040c7d58fad1f4a13dc14d83e50ab230647d7422986a61bc43c19217003e0bac05d83e507c230641ef844b11660cdc0388fcf04523a4c0f748558a06143c70b900f1f4e0d4c5418d571152040c39886f1003a29cc0208e8f01b227cc01c803710aa41ba45ec1cd04c2102c42889bf05fd22a60ab8691174d21863c188bc8c0b07ec30248518b8e170c2de917107e645ba3e2c5550a0a10743e2867690131414280880886d34adc08041ab84c2102c0e681ab06d236dc0f28e1a8f8b0d441f283e30f5b112c9074369835607341b481e51c910da61b481ab03aa098417f83c1062236f428789bf1b7d0f0628289bf0b2636fc27f855d0ab236c41e08dc4835706ac1b4c261065e07341b481e523251c565cc85532335164e282878f0f060d9c17b43fd9ac60cf46b44369865e3eda1b3c3ff25420ba2132d28f10a230620d5c1d504c20bfc1a9826503560d9c2ae829a86cf102c1b38f710e823ddc28789bf1ef10d9e2aa85591ee23dfc7bc928f0a1e0ffc51e8f768357099417f8353039e074c130840b065e073428281e506d20ffc0d583fd02be0d9a1fed073147a2e3a1b3c3530a0a15741fe814308961d241f08783185d06ae2b6816b02ee0d9c28a8a030a4a06ac03b8a210f8a22a21b4c353251e0f8c1ef844b07ca0ff490783358ab24282199cfd31f5e3f34734837725bd099617f835303aa0984205850504ca0a6c2aa85590b0e3f4c7d78fcd06664b7c1ff837707be2f0473443339f5e28f47e6429b8a0a3172132c2ff03aa073c130840b039a016c02b81e503c60a6c19983530a0a09941f0844b244d09962c38353065e14141f283f500d60bac907877f08961bbc3cd83e3016e02cc00f8335083a091c03c8265091612b431880c10e2a1efc22b836906ce164c2b6848514090da61b48a8a866715542ac83330f5a143c2c391c48f5b46f42c3cc1908ee094c03580b686670d4c205850513fe356c5bf8a3d06ee0ffc94783df17823ad214dc15702d603e42728333053615648e4433381f205ac1a9851522c614941998d7c85370d4c287829b1aee1d046ad429b8a1e0d4c14d915d06670c4c173877d0dce1de40068b91008627cc756429b8e8245a2130c2ff039a016c14d880704c20ccc0e981d503ca45ec71983530f5a422c6b8886102ae13942c391b490c327fc8d1850f166a46a23d6c55d0d1f057c963442982c2378a199c26100b60bfc4038bc714f638c428083530852202c34787310f06485c35e82e70aaa156418583050cc20dbc199844b17161eb48d5850f23491eb628285030f3a094c755468f8a0614040808103023a048c0ab816b0d1e04641018b8b0d23054c0a8824d048e1fa2347d01f0a1e40822c3c55915fd10a61a985010aba057c5fe4261900e0a6c17f81cd00b609848bd914103ca10a48ba850f22ee357c189863b1c4110a629285150ada087c6af4261900e0bfc0e6805b04c210a42c78d5510160d4c709442985fe201c02d84290b0e202c6b7442985fe201c0e6805b06a610a40f28e3288530bfc0e688070a4a14542b6805b043e0d4c664426185fe016c130835106a610a42878e2c8853016c7174261900e0bfc0e6805b04c2076c0ea85bd166e30048d1850f2352177c84584e51ae2055c2144261900e0bfc0e6805b04c215b42878c1f234607947168d6b06260b9c95e878302ae057c27f90850ab213948d243a18626048c538426180b6469c2aa880705fe073402d80570f5a318c630858f22aa384c0b58103125a1cc4348868f0de21e0c90b801f003a47f4130833701820e8443047ad8aaa201c17f81cd00b62bac29f86d716ca12b41b8922d2412121c50e82e7061e1eb40f2810302d6332259ac55515ff1404418c83115a929ee14d899180b645e24bcc55506a21d02396c3510bc91c3e210820b010208e431746b3862618ee1ad863a88530c4c95e429b85360bfc0e6850100b61cb421491a31ad60c4c35987310ae6467c7df81e50202040c716811d0246057c80f9085022e135c0c581191d261c3a2b9c56d0a2910a64c8842912f2143c17f81cd00b615cc6b88d0706da33245fa835b02d604246b94573885225e4287836d05fe1cb418986b30e6226440e6850300b62fd41a28b3706de13fc56f8553179a15cc59a91b4932310a44bc850f0e5a0bfc0e6805b235216f46b6836d06262fd435991ab132213fa214c50f0e5a0bfc281805b08c60d1c1a4834b06de10a456f8d6c8853118c2818347094a02dc11a834906de0d2c287872d05fe073402d8adf1ae210a46838cc90bbe05ac691810916c635ca4bcc05b0a06254423c82ff0e5a25e41a2836f039a2cdc28789d315e647d45078d6e93a726448d84979839a2cdc287805b069625e48d58fc91c6a46d40b581e5257a0c4c6b949798a1e016c4c886d709fe48b435983130a1e073402d84291a0e33248f18d6c8e5b0a6c17f81cd00b6)) (q (ReplayFast.packedGroup 6 0x40d42f7c1cf0201169e771865719d111ae1fe83c100ae073403283110b261cec1f2846b1dc6079410f8ce888d717bc0e78a428783015c0e6806508163ca476c85bd03ca049417f81011e561cac397867723b61f5c1f2810d0bd207c419ec63510110cde19b841d07fe11ac287840b07fa019402b833d1d923b0467385a71b2d0cf6205806500ae0cf41e08f2519e23684795812302d615ce0fd92f887830ff403281cd00ae15cc67e83c11eb515ce02b806507fa15cc0e685050b7a079430d810923b115ce67c8f51078307ec360410988962bac1e08cbb19e60d6c0b584730212340219ec40b07fa01940e680571dc63b7c6748ed90b7a07941e0433788d6143c20583fd00ca073402b833d066e3b8c76f8ce91db236640f286b2866f14141ef83e507c60ff403281cd00ae15cc0ea81e51e9e0cdc6d6865586b62d9219ec40b07fa019402b8ce717263b2476083130b7a08a42c98ec3067a2844768462b8b7a15ba2b9c50507be0f9420583fd00ca073402b861b1e5215cc792461b8b1633e4302ccfd0ae716f4180446b88160ff403281cd0a0a015c7a38ec71dba3c8c0f2846b07be0f942c58cf688d7102c02b80651e460ff41ff841d1e9207ec3608cf685c7048c17143fd87fa01940e6805b00ae3c647888f130b7a143c78a8ebf08d6079453b810302d6367a1fec06500ae0ff475f446b8aaa154c78783791e390ff602b805b00ca0ff45d281e51e22102c786821f19dd0ff60e685250ae50cde2aa855316e23cd2199c40b1db213bc79542ff824a0b8e0fd836885370d6c0b5892c84c30c5c30242298a0a0f8c1ef844b07ca30720d5c15f0c31019611481ab04c20cbc17f81cd00ca0ffc20e83370666359c2de8d0505c60a6c6b182f70b26143c3c387310eb2203c6b087d1020604041f28157023a049460c862b1a250b8e0e6822904c20cbc6b385bd03560bfc28285030ada0c041f283e11832112c6b483fd0c36154c2c98d2123da0b8c40e81091162254a199c33704c2019420e83ff045206ac19782ff039a0c4c23582f70b261e1c402880f24120ba41f28c19066613fc38a8655067a3ef232acb831f7614a430886531f7918ae2818501023207c4101897103ba1a448ce823f210511ae17f8337062601941ff822903560984197846b05ee164c3c387312412040c08082e902ae047409183e5183204b42818501170216f427f862b202a462408c855b04061a445c4462b8a06143c80b89bb15061a42235c2ff066e0c4c1308065083a0ffc11481ab065e18ec714826105fe170c1e0c313153a164c3c3873109fe48244b0433784c2019411481ab08160cbc17f81cd10a2354c5be83c1229a30641f28e11066e0d6c175846b0f090f06205832f1aa645247d083c11842188631b88b28783154c53b83c088d73e8439983c1820605ac7084065845206ac130840b065e0bfc0e68505251e0f7c1f2833300ca45246a9914d066e1a1c2f587d70f020bac1ad8e10866f308418b896d1f4101960e68261065e08a494783330a0a0f7c1f281ab05fe0cdc6b28261065e08a4947850507be0f940d582ff06260ba42c987890efa1d6440291f505ee01941e0862b08d60734130832f04524a3c199850507be0f940d585530c4217a42f586350cb61954404462ba036162c7dd43c1839a09841978229251e0ccc28283df07ca06ac17f83c108d740742c58fbc80cb12c4130850507be0f9417f831305d21df437381cd065e08a4947833307c611ac22f83f105ba0e645e081ab09de01948cb83c18aa60f04310cb99043e2e021e0c5e90bd6182c32d81dc80cb46648ce8e971c5217a42f5868900860194005433789fe1f6c2c987d706260a6c6b38a751ad10cce2e385bd23350a6e18883131ac2143c6b142298356098417f850504520cdc1e0829b083a19dc277928f07c60f942258bc1066618842e384ff17ca164c1bb83110626336c2878cdc8c43098417f81cd0c420c4c38c85931d6a16f427f4621839a361c67285bd06ee2f92199c40b065e0ccc3158788866715641bb832b158a33941d083328783170c19b82290356098417f81cd0c422f942ac862b0f120bd438883e50f0e143c60c920905ce0d4c1e08e3f043e333a315c5590aba0c44189862b0ab2157469385871afd1c463c482f507ca1e1c60c920914f2391a310c32f0a0a0ddc3888593100a13fc2ac832b05ce1df48fa82f707fe4a3c1ef83e51782188475a850f09ee3a92388c31106262822315c50f1af2161c692429b866e08a413082ff039a0a6c1a9862b0f8a1c4427f8593062239142878e3c8e231564729462b85fe0a6c1a98337045209840e6928f18320ffc1f28e450a1e393c71e85bd06222c9c195878885370cdc114862b04c20bfc0e687110f8a21542ac829a8e234a3c60c83ff07ca28f4175877d23ea1f6438848559d6e471c1bb850f25be46fa315c337045206ac13082ff039a036442a862b0f8a0a6c2ae85592146471c7ed8d8913e6143c10f83a12061215613082ff039a01ac60c87c5053620fe2ac91ca8f8b171c2de91cc866f08a413082ff039a26fc1a887c50b8e170c2de91cd251e306423b83ff05762ef475942298356098420582ff039a214411483371b6e26fc70b850f1c2a0494080872b245a476c36b87030aba15640bf8ddf0f3a387a19bc40b06a60cdc4df829b0aba) (q (ReplayFast.packedGroup 6 0x240414a84ba9183157c86e4855995e16c22bec25f0cfe0a8403f454392b2255c4af84b1073a1b1432642a38a860b720cdc82303da15f441181ed05ae157c289869b0b320edc2e685f70546126416e86430c8214340cd867b10aa2302494c491091e24a2460c5b1058e0b6412a4855893211e41b2419b8abe066c46042a38abe144c34d85cd0bee207447882a30d761ae630b850c8afb0b5c2af85130d3616641db85cd0bee208c11684e10afa207435c88550b56097a2bec4df05ae157c289869b0b320edc2a1c46d06c9118625f846106fe0b720bad0270afa05d212dc45f07ea0f72104c66108421464105809d10de020c2a182ab04b50816104820504bd209628e8c048683159423983408da7174c1f1467d830a1b4c588462d8a42045a12dc94d0842147412d8a230c59128e0a9867d09462092448c69b112123360b58a9e917b05840a0471384320fb438987b4877f23ec490860f1249072e0e583be916f016c6a348558d6a21543254001834e000495a42a7854e01f2458c4b109662782119c4490466192a43cc99d052a0a444d540079162001c43c48b1800a000445b4299853212ea454ce630246335a43dc87b167e345a43dc123024a35d2055c5bd03ca02aa42ac2d50b61214e3388aae90a337546e78dd916863662411c5cd0a26328a028c12506d100ce0288033038e045a40ec5cd0abe474a397c5d30e5d13de1ad816b101a0baa1ecc3d9015a01c20a4c5b7029213da409c5010a1217f201cc3af077a00e2407c50506cf0c441b38b1490130ffc3ebc3e507b900ce1d980328fa3065c55b472d8aaa1cb23c0ca7d15962cf23b4c4c325ad1cbe28e84190e330f8c38bc3df06122bd425f849715a60b72122c76904891c56109808685a7158c169467f84ea19fa388c4bf075a0b722a3c5190a9631c42a347018a2e31da359c5b701f91a461ad81650b051a261bb82f4881b174c1f083df08b6103416e44c989921334466466386b62872019c03310a5196e1d982dc8ca716dc31b92f48c43057c0a041ef8442083416181ee8c37156443d46118a420462302c5c30b7a46ca2f7c31514822a122f4c4e5190a1e722b7c3fd0e06075492b454f83b207541b443fd824a0f0657986d723b648b42f7810c86b3010c1ac84fa867b0d4c40943338e562a02192c5c7104502962b285cd01490c06183807d0453023c19241cd80b63cea084c0571dc101961fe8065039a015c19e840b04520f040848f291d8236840f2863a82130f0402b81cd00ca0c0419e84ef0a520ff41998515045214942c989bf09fe154c2a7810916f60de47ae454f9d860de4768410980ae0734032852907fa14142b781e507ca0f841ef83ff02110f0602b81cd00ca0c0419e84ef0a5208a4199840b07fa140c2808f251d923d3c0f285930e621d640808103023a055c5d683c1023114a62e185bd1eb508a619e85050a9e0f7c1f2833308160ff403281cd00ae14a42f4860507fa0cf4114840b00ca015c7608f1f0c362844796454f86660cf420583fd00ca073428280570a9e0f8422585290bd218447948ec10b7a186c796847315d63c7a30dc065039a015c79483fd0d0e154c14d8da08c23015c0e6806507fa0cf420585050a9e17a4199852907c20ffc1898ce719fa16f4084454f839a0c041fe83330a2a2a0c19e84ef16ba103c20b830b08160194281805707ca0fd41ec82dd0c22153c1db83b1068214a430d8f291e3e16f44df461b87fa019402b831319f5184608e85290bd21844302c3130c0a339a308cec113aa0d6c6d045e98bd20c4c79481e51d8117a667381e519f9169e01b8329007d14a6792831319f10cce03280571d960ccc03281cd00ae07947aa43338ada0cf42058065039a015c1998ecd17b62dbc10f8cfc8667143c180833d09de102c1fe80650a0a140402b85bd06663b1c7608ecf062218dc2c987e5100a203c29885e9023a0f9408c83df03e24bf2199c50f067a102c1fe806500ae0ccc235c46b0622481a235cad91e450cce287833d08160c0408283fd00ca015c23583331e461884678446b86020cf42de850f0ada13bc1fe80650a0a015c235821f0b2633fc65d8805101e14a42d383e509ed169e1ef83ff164e28f41a98cf30c221c043298d0088d70ff403285030a02015c6d385930e621d640808103023a055c0af81191dde0f060f88662867b019419bc05b00ae3cea180c3fd00ca0734281850100b6015c19b8f3d1d8a3b6c0f283011e4211ac080872b0e621b9c8ed878319ea0cf418582e7001a36941a980431e5e162472c433d80ca016c02b8661021a07ec79f430187fa016c03281cd00ae0cdc79e8ec51db60c041f583e903ca2f445e7833d08d60ff402d81010e561cc48fa91db0f0604340fd83c088d7048c67a43c185ee0bd417384b107361f1a19ec31319e90c0602d8065039a015c79e81e50b7a0ff419e810103ea1cac18591db021a07ec79f86611e420c44180433d824a0c0679b850f06023ce219bc3fd00ca015c205833707823ae476083110b261cec402846b07ca0cf45f68ce6867b015c03281cd1d9a16f40f881cf03f617a419e8ece88d70ff402b840b00ca3b040e683110b26203c766850507be19dc1ff87171d9d0f060e683fd066e149428a856d00ae019428283c10622164c39887e508d60f7c1ff82f70f0e482417485a7024a) (ReplayFast.packedGroup 6 0x15b415b829905ba12a412842998ada1a6c2af85130b2e17342fb80290c86409c0db80531046066c07480030a1a14d4116851b01ae011415b92470a4a0e64271835f18be04dc33a803d05662c845328aa1132e2ccc3078298856706d415a85a90ff61dac1598027804e0afc73581231ccd0ade56d8a9314aa221c0978b1284a300a42e685130d3617dc2af850d0a6a165c3219027036e014c07480030a4a0944578888f16422c6c532842d073a00140d98027057a1c1402542518b9a1a6c411855f0a2617dc1168029204e143428d80d70a6a491c2cb8643036e014c07480030a4a15b412882b591022234436886705de041c8084251836a03c43fd876b0fe21e941cf82510567296452f8a4d084a001415e4251873e009c1bd832706c908ce34084c10cf503c61cf85a881d3157c28985cd0a6e1432029c3ad0e2213d440e40038b9a144c34d85f70052190c81385250abe165c411819b04fa08b42b685d90c9e03c428692470a3614d406b81b7046619ec40e8045015a11141cc83b901d201d4150825f034a000c12889e713fa27444db88e9114a1b0c216821313be12dc029425191f619ac4714003904e20a465085a10b52273c451885b000626ca119c5250ada193c21982ad098e1f0c16e8c1907320ee40c180e981d2134411987f325921a4c4ef84b9129508ce11984b910b21d1c4ed423392921eec49e40e981d223844e4885913b6275c4ef8495085a1612074c23301d227d44d4808b129508ce4a18251134503a607488fb0eea2084216871f127e267c570885681e300a42e685130d3617dc2af80f10a6a1432078c5cd0a261a6c2fb80290c86409c2af8597036e03c41af82dd08da0d22078c5cd0d36208c2af85130bee08b401485250b2e066c2b685d90c9e04dc1598399077208cc15680e901e227644a289cd13c627b425c831e81e303c425884b5128103c615a82e113be27d44e889a901e20bbc1be42b59286268c4eb825181162792074c0e901de213a119c2b3073208cc0148513026e173434d88230abe17dc11690270a92035c2928597033615b42ec864f0cf601140568879056a22c423882510d8a0dcc30788dd135e0adc4d843738a8227a215ac9d913de27344f189ed13d60ad425b831f885a1dd2159c0290a261a6c2af8597204e06dc1b2425193fa183c4db42338052144c34d855f0b2e409c0db85cd18be138c1b241b78abe173448f413780521a6c2af85130b2e173421983df11b1035e8db829d0419011614f804480531a6c28988230b9a17dc11680290c9608cc62484e101ae0abc35d82a900fd035e2e688230a261a6c2fb822d0336157c2cb80291892192c33d80d7046609f41dd857c81db05bc13b40d7903a11e41da40ad815a060a014c69b0abe144c2cb8823033609f42e685f7045a190418f82b304be1adc33d881d04a21264014867708f900a641185cd0a261a6c2fb822d0336157c2fa85970c820c7c159813704fa097c35b867b04a2060c40e84990e220a845d0867f050e180c2b685d90c9e12a425e84710a8606dc2598425097603ac24880ed01ae266c5348b3300521b241cf842e81af1b0c357883510721ee439287cf08120dcc1cf80d7132d03b65498b1714aa1abc41d80ec8967109447d8821105e1c7c3b089c10d5e179c25980e901ae1dd420480ed06e6295a259c6c511b62664259897c8bcf1b1454a890309662a8a0dbc27d045a097c14385d9036e23ec410882f0e3e1abc587898d14c200a406b41b794be262c5928299161904be0db812e8a8709f4116825f050e150c10885e70d5e249452d8b1f163a09cc076876301d623522f3c833106a4b243b180ed11ea0ac452c45439536256c51a8299151911c623885410d5e20cc41c92c90e4a23ec4db894b01e202244ef454193de27f44f089f711d6109436284b3873e1932238c9e91286268c14c89d6863f0d7c1b082dd08da1ad440e4023919e211401188f285671734289869b0bee157c15986b90cf50b86212877485671734289855f0a1a0b84159819b038206e42e685130d3617dc32086030abe165c2b685d90c9e185c28e861f0c3a207418f892d08ca02b4388809306ca0e642388b1915d22c94494842d0a8111c6074848511ca243448d88fd1242249c47b892b042210b425c82930d190b8615985cd0a261a6c2fb86410abe165c2b6864f1182185c28e861d103a0c7c4968465015e02b43888365131225dc469898d12d6262c4bf83990d9212dc15bc42d0c990ace2e685130d3617dc2af892d0d72066c2e685130d3617dc60c8093038206e4320855f0c06165c2b685d90c9e207446c846508e202b416e871105c20e64159861f0a190ace391842505660adc07484b50eea2a4c51d829915510ade2a188c885670acc15b82950bce12cc2128833106a4b243dc840911f625cc177897a91f7123c34942b79336121446d42b3884a03a425a82930eea035425d871f09220acc15b87728e47254c25a88fb0526035439187250ec620e42f389e901da296a47dc8fb090a2a624a9c8d1090a26123bac6c5091e1dd2496c19b077705bc1638276876b13a42788364863f0c7c1da83ba8eeb1dd49648692923f137c24c8c5e855b0ab4022412f8422041c09748d98abe1a6c2e6867b103a126426180af08f9111624c84bd05b90c7e222831e8977247c49d88d911f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf9c36543c780ca108c6fd83c7088601946fe4443873601941be86371bde0c442c987e50a6204b46604435825a0c544638b04878f13bc1d3c3a700ca37221d3c0651bde0df41d38a430e761e3c3c183c7101e0e6a1e3c37d074e0e6c52187350f9648b439d8783249e04942118311206a0404174852f0a621b242f18b951c66028c1e387de88670dbc51b43a786fa01946e480650736108c0f881251bf637bc18883a70e561df408089a505d237cc2f188c7101d0e9e3e991f50a0a14041888b150a620ffc31a86cf0c5e392a1cdc0651bd9028e3c2879106220bd417b8a67115a0ba4258839b0146123421287a08473289411c8c16835f0c5c096923b0fbe2bcc27f86eb0e66493c3e98783001a003c5dd8bed0a5e292c0d783a7043209a492c82910e0d10be1f288ae8847144c204c0651bed0efe2ad85591bc10ef62aa91fd06a220321ddc3ff08961f221dcc5c30dad0ed60b085570ef50df6032837c873f0c4c489437d9bee143c6fa437b87d20c3c17443738ab246ea1b2c17f0c410cb6398873b0d490c961a98bfb16510c7e0bf862c85c31e1462642d3853e226a043c435010d0afe1418595165d0af628985ff0b3e0f9449842b986b605ac1c7889c856f48f430a42b592a20d1c1b082dc85670e2416e422f845e2b22158c5bb0b8a43e2157c5bd0b8645ba156c55b0aba4462154c7331ec10a8e541819104bd07262a581c90a890a6616a82cd02fa0a5e5728152836b116c16e417586a247f417383e5061605d2026c63f036a18bc154804c84cf0794143413784ce04da14ac20b01050a2e24b8ad3112d0a1e096810084fb147c387427387ce0cb2133c4e3176909462e187f6849f492c000423388621c4a100c4310401085e2ad832481bf138c06f40eb8abe03aa014c2730051079e2ab8c12838b155c34841b788561c520dac5cb0e0106ce2e187c4834f1724302419b888617b20bcc32702f1060e28886e282e709ec42941378882127a097c49b119503c626782ae81db155c40b40eb8b9a317a074c63f0b9614442fb827f0dc503960c582d281af0584398874901fe040c0a18623042e069c0f281e705161db2068c35102c2483c8fe844d0efe1e148f787d50e66050c311858301fe040c14581a704ce1a5410b92be809f0ef402740bf8aba4072056c16b1775022e81585448113170c07e40758aba21da029c05921b100960128cde808b0f9c3364029817e125406840279dd610047764025824639aa011d2a9215d000e91e8a428003066c0008513104609f42e6869b0bee08b40e2825f0abe143429985b109e2192c35b867b049e49da000c82303361734289869b0bee08b42af856d0bb2193c2cb80290a4a409c32181b700a603a4001850d248e146c29a80d700021a0433d823308660ab43b882dd05320a1c1cc80750f860f0c60c81830046009c2488045056e022c1f687ab0f621c7c2d082a3132e2a840448025111d022e269842d12e62bc40458a4c808b1244075804504e60ac41088b8d1042134c216871f10d6255c5708a3080eb173434d88230abe144c2fb822d0052409c2cb81b70c86000411982dd06be1a0433d8771058e066c13e82ad07be0acc0b940458d8a09cc1588829105a168452282a3034e06cc432403d89860a8405780e4804f03c4158882110521c7c2d082a3026d008e12882b51222212c49a88f9025e2402003c4c718b100062e680290d36409c2af8023000220742638c5e8003008c2e685130d3617dc411822d033609f42af85970052190c81381b700a6011414c850d0a36035c29a924701d2000c292856d0bb2193c22284bd0cea02b41cc84230786306400380ed056e03c4248802700ea00f41f687b50f6222142d082a3111e299400088be807b10c421688ba804f00f401340f195c62c6c54c888b025e2962013c0eb0bb2124414a81b501e21fec37083ed085a29340138880852b265c578888f14ca2ccc14b8025085a1b0c21740ed8ada12541588821104e20a438f87af0b4203b4151813707da134c216887d14922b844b741379616260c54b8137111103b615080ed04bd001e2ec82bd00ea0a8456e825f00420694003891d126a24dc48788491246226425b842d000a123c15c40078b521fc43fd87f3105e2134964800711f60a5415b4007908e001c02542959276240414a84b70d610af62ec803d04a20ad415b884b126a009c47c42b58d2623ec2688923123223d404588d084a32084414871f0b420944151c1b50b51094648e88ff11ae212409bc0250111008e2e685130d3617dc411822d0336157c2cb8029204e06dc02282990a1a146c06b85250ada1764327825105460e64271835f18be19d40568023026e0efc47d88290b424a2412581a50b5224dc47f860f124d04de34d855f0a26165c2e68029204e06dc0cd829905460d7c2718c5f04a215b42ec82b480471a6c2af85130b2e17342fb80290c86409c0db805303360a6409b8c5f248e15b42ec8023056b1214049928885671e7423e4023a2d600f48ca8eaf06ee008a151c69b0abe144c2cb82b30052409c0db85cd0bee190c15142b38d36157c28985970052409c0db8365103a1a6c2af85130b2e17342fb80290c86409c0db86d485330ee457e425190461734289869b0bee08b40cd80450abe00a4813850d0a36035c29a85970c8606dc02980e90006) (ReplayFast.packedGroup 6 0x1c9c3968f371e721c3c77f472d8daa0c442c98fe48e4f3c8c792872d1df91c960fd85c316450cc639285c31e023bf41988f028e473b9c7788eef1dd61c3e2e189788663049418883308c7b157c46086b90e1e18f420446b99e423cdc79e8eff024a0c440f286b88e1f1b7c37a86d5024a0c442c9873b0fca4ab49358f068deb019477e463d8e0e157457987df0dae47d439992090c7a1bd479b83fd1dfd1bd62ea850d101e1b560328f008c7b3c8c794863d1df910263918ef484373ccc10d8f110f4e3bec2e1870f0da5086e799821b0daa1c9c38387010812155479c870f1e05102638386d709fe482490b86f50e1e102479e46f59dfe1bd478147278a221734939871f9de61b8c07e8f4c8dab1e9c79d440983ca0b8c67a421b9d8a1e9c38f8ec8824f1b5420487150e261d5479984c70e42049c02d85c11e06155410d8d9c824f1c84460805b1e0e0f9c0938cec8e43016c780440988123cfc38cc5d50d45102636a8f330e323c4c75f8ed71e22175477d85c30e4210247744721824a15749728d9e8e331b5479987190e4e1c8476e8edf0aaa3b542e1821b1b311c8679987210e7e1c942da85c31e023bfc781812502c24b8c12247258aba03f47a183fd1e051c8679985670e4a1c8465387470b86102c77f474788163cdc77f8f39024a07ec2aa8b228e7f3b9c7788eef0e5b07ec2e1855500051c9e7648ec50e3f3af42e180fd1d7619f436f47198abe1c7c38c8eda8e3f2304799871f0abe1c842db87250e46157436b922d0e4e0794171923919ed1c9e2db86d71e02121467647258e4a07ec0f2806500a21b7c79b47259dfe102c36f47239dce1abc77747218e323cf238fc55f1d8a1c662ea840b0a191c5e2aa80d68e2b016c78446d5a47e1b52389c05b1da91c4602d8d9c8dab1b547ab46dd8dbe019478446d58daa1b7478b470580ca3bea36ec7111e663b2c36e8ee10e0e155436b84ff245a482490b87048e230b9479d470f80ca1b7a383c5c30b6e3c1a382c6f51e7a33d477f81e501ed1bd62ea8c4c8dab3ccc4d68ca50daa1bd47ab47019e9a03f477946f58b82159c3ae80fd00b63c0a371c5c31e091b761788f388dab0bc479d46d39e2a03f477446cf82461b2e0fd8b228d93048c59146c582460cc2361c3e702f51aee1f280008ce7020408e86dc8c671f7c36b93010e661f2c1f28aad020118be28f886e89df100454e40ad94ee02b2022c4010089112628e8421144a2ad4224862e89830c4c22144358a3e174c33b820b09de1b4c31984350a19125624a8435898219cc96e4129886a04a422646b9a4d6237c08046918b9e31441f080010d211ade2e188e68d6b47445f646b18b9e1c5c51546af83ca0bfa351c41b0e311a5618593008d27142c145469189361202346c511248d19fe1f2844b176519f60328ebc8ceb0c44396466b8aae2cc232ec34712a2315a2bdc10d062215ea32bc23f258d1936189855b16bd190e02d9022887712f421d4641a49a0432314c16102be37da30fc0f91645132e2e983e100221b4a11ec4cb047a3244778423d847e08f47a944cba09a43bc1218f0281d7207426580ea8c3b1bd401743979a2a0e5c6b546178842020a1c0c59f07021672307c2cf034117b62f686ac881b174c206846707c10e0628788ee85670e0415945f98bf22b1a116c50904fe192c166822d154d09fe284881304fe17da302c23502da14d22fcc50721750906120904517623baa120c5f90482090c86245f99dfa08fc796427f84fe1a8a120c241047a41da2f6c50b07c1179e2f38e2f02be3f022f3c165085236ea2f1c1610cf916c60bb8b2f18e916a65808461051d16862c285958ac2181c1a245858ac20d841af84450d510b9628c87a685c3175416e82e524490a368f4841b0a120c22131c677083a0f943d686d2848b1e7c17040d58f3a159c14087e8802b15740c28b4f0c2a005439382630e760a3490b871b058212bc24480d501f61c8402d8244851714841ef828b07c50c7628c8af5063a0c1a2bec4750d2d0ac62e482b08a8b05fc8f844d186b61342214c16b0851150e2a191ab0ab6421a2a1c5530aae423a2a0cb69149506d623381b48a6f0d841af82dc8a6b2a94299c533048608fc77d4533a4fa3ba227ac0572091134e5b982e6860b0d8418244d1a4aa0d72267c059098f016c75e44bba57a05840af8e2e860b0c14184841f175112e602d905a896f1fbc810431d863a0b72259c2a5053a0b1c1619211029912a60af87330ffd127e2b18964892f0c44355418383062b5c81340058e921d0c3788783245a0074173800501fd125628385510c521cfc36b44918b9a1a742fc44098816106c94a86df0a4e1f021cdc4010fb10df60bc8c970aa6465a11cc5051425030e0328db300ca10242898dfb092210241be839b00ca33046f68495025a37b4061877d23b6144c292850504fa08e49148dc8892b14141f283e70cba37ca248c4090a260df41cd80651bfa12442058df2892337b46fd848f87ce0e9c66044858f9648b418b812d0cae05ea23ec41f097e0c22238c5bf0ab21f7a1d3c12d02f50e6e1be83a7073511361438423945e2c121d3c065084637ec238844d078e0e9c0328df30622141428089a50efa47d43e98dfd10de082c08e85310c6a30cc317447180ca37ba226c0651bde0e6c1e3806508460c446fd8df30887)) (q (ReplayFast.packedGroup 6 0x1f843c18f4d06a2287467d41638ee23d4c79683510e5a13fc3c18a1d1a01053e79980610e8e173c7ac85590ac614940828f270fc211c490b87330eb63c145ee8be11eaa07940b1814f0326396c0d68daa8b271ccc36c87f88ae33ccc7ac873f1de611c42548daa8a9b3cec78b83bd1e663a8c7999295181a0dbc185833d1b55125620d9295181a2bd4573830b0ea90ef679d84950c9e3b2c79987a70a9a2f9c5f58f1b1ea23d6c1de86dd1ded15363d384951e66153478c85b70b261b4a2a6c7a71e66153436f8707137e0cc22a6c7070f4e1c0224acf3b1eae144436f87a70e3e3cca201c555184d0fa639386d28007000c77043c794ee099a1dcc5551e990d3691680f685df1b645a84003a47e000a10dc5cb0c7e25342108bae82eb0f2417b404d89fe1e0c3d4891324420bbc5b040039e2e0ee4799821b0ee201340018f371e7219bc27f87830a9a33d2001c04d1e660ee410d8003080605d210ec72512f2369a0bac5d31e661dc43018f4317b22f5c10e834d0d463c92026cf330772086c001804d1d8a3ce43b88eff0cde05d438b8f3c82eb47b40ba84fe809b086c1dc8003078e01341f4877b1eb90fa62dc85bd1e1501362e9841d009a0f8a1e3cf330ae23d3210ecf530b8e3c0a10dc3b90006180c79984950ed6086c7628bcf17a23d0479b8559043a3c84337834c843b3cdc10e86671e7a0fa477f421b8ada0ee40018f330ba6327c500863d0cfa086c2ac83c70b721dee2e38f0684373d747858f2d04363d2a1e3c725078d1dae79d87518ba6018238bc1e50dae48b407b8cf4892b0ee476584950e2d0d363a08625164e230c1a6834f084a0dd43e347179e661cfc7a286d50e270ff4782449580060ee4765850f1e761b542e9868b0a1a3d547828677083a07941f2849507c51b567ac85c71e091afe77c85c71dcd1a2e1fb86768cdf3d042e38efe8ccf3d042dc8f3c8c7b174c35146398ba62102305c3cf05d118267aa8f050c723c9a263c55d1de50b6e00083e505b50ee691f83b8895b47f43c18716894305840c143b987721c3a1f4c1e512110ee61dc80030ba23ccc76583e909421c1479980030ba20ee476583e9094212b42018330895b3ccc2e884a115de1b547aa8f271e0a086e188821a89431b7c286855f1e2e3d341a88f45024a3bcc0b092d106223c9a1f4c0030ba21a8a1dcc3b91e750ef61a887170f06485c8fe82e709421afc1f483eb073a12b456643b98772000c2e88f330f4e3b2c1de83310e0a3ccc201c3510aaa098a1dec64f0dbe0ef478b8ef31eaa2f745f0863c877b1e9c7a643b987723cea0c1c3510aaa060c1f283bd25821a140ef875287730ee400141758faa1e0c0ba43b98a2241f41fb80690cde409a138c12325c9049e0f282e280073c5c00181270e2908de2288aea824f000c3898237024e09c400142ff86a61af2138cf3304e211c49278cfb024647e2138c05b1e1508de263800380063d5a0fcc3fd1e1107ce78485c70fbe1ccc91c81e508360ea47ad400380063b820d6c3532429058e0f28559077248b40818101035a16fc3ed881f03e607e417f816304e208dc05586090ccd0bfe0fc81f303ca15641dc922d020604040d687e10f060dec3c78a9d0e9e283c201860b07d60dc434580aa8007000c0938f331d46049c3968ecb03e203e63648cfa80c3143c500400381f2049c3a8870f1e663b2c001872d05fe1dc403042ff8ee21dac17f47718ab215547a942ff89fe485c17f8125164607ec6088f0285ff3c040fd86c919ed000e79980030e8e1dc42ac8f2d1e963c2c0fd82ff206a07941ff83a91eb91d1e2da87470eeb144c50047718ac62bcc3ef91db0e661d6c06981fb07fa043c0bf814f1b4e07941a9922724f23d1a001cf331d461cb494a836f0eea19440018da68ea303e40938f3b1e661cb47518ecb0ea23ccc3b880618ef6142c2e780608ef72bcc8ed877b09fe485c36b9209189a33e23bdc123255a3bf444f8f028ee3158c287850d0b9e158c030414f83ba040c11a8157029d01863ef873315e6476c3528ced03f61d6c67e810f03ca05fc03081dc8ea33ccc3b58ea31e662bcc27f86e70ee2106c1838081181e0c2c042875119f11dc63b88021252a492420d84cd15ea0e4a3bac1fb252a0dbc3288d9c8ee3143c50085cf0ee2395472e81e505c633423b8c563252a00d4924476d8b9e2802242c485050e04b4119800e81a71f4c7808efd024a034a3b5c5b50d451d8e1a98a6681f3049c07c8ee08ec313fc90b929508360dbc183871b0616112c3aad30107ca2eca3a3c5b70b7e3d7207ccf331d9647dc39f872d1de63d6407c823f1e0903e63ef875b0db22bcc8ed81431e0a077407c810c8e7f15642ae8ef88c3f187c0ee472d8b8630aa358c41b0d611c9e2e18efa8e4b0d4c62e470f866e3bfa35cc0ff181e1cc231ec8610e2d164e38286de8813170c76a433180ca3c0a093c1271ead086e2c981e50e6248e2093c1271e66086c75c8ed706623b6476b8edd1daa170c4bc8edf11823b8c31b81e5116633a2198c3310e263b6a198c5d50f4e3b7c2aa8ed50b86251c1dc421ba47e086a16dcb65258e0d2c16d421b9e66086c1988f131d7e3c4409284091e2a15543928efa881317542af87050a190cc610d8f331d9618f438785150d720cc436f84088e1f3ccc10d8ecb0c7a0cc43918567194e) (ReplayFast.packedGroup 6 0x2fd427690d88e0f0484291870709f63cea383c5231e4d13ee2398c28868328441a0840f082e14da15fce791a6242b4091869082431c1c5fa834b15ee0dbc09082bf00b63e0456f8d0282431c9c15f81210e0e2fd41a58af70e8e0afc02d836f020a39847c181851a06010c27d8b591f161c5c50d4747857e1c1c06d88ec8e7f155c3ef472d82464be215fc70715ee2fd41b782bf16120d2c56f805b1a750afe15f87278e0e2bdc1c3872380b642fa304c5650c1226b238fcbf515ee0eb42b2907d0a1e137e1b684df07291c1e383923e857f016c15f47178e9a181a15fc707057e3c145fa834b1cfe37e40af8d3b071e2eea15fc7071e0a2bdc1b780db1a3639c46ed81230086475c5ac40db88f22fd4129879d09ca02e415f80db16cd1c1e1e180570e0d16c663a81530372068416185b08e27147463d47078a461c1a387c3130d551c1e02c8f868e0b1e3c196452380b21c14291856506f2015c38387011a691c16382805900ae0de46f947058a46016438285650e1e057c02b83791a6a0c4c5dd86ab0e611c3e02b83792091125e24b87308e0f0164382c05706f242a2335c1610cd51c0618986ab06591bd602b8d3a8dc7284427983ff07ca1b1a36fc3f709e51b760918a0f06262f52369c0592461148e02c85228d9f06140f346cb824a1a462ab85e28cfb17042e490c28a47148c9184675a1aa37cc73e845d2091199e718908908ba3a720f7c20d03de0b34066465d870a11b4931458da11a348c2e186ce8a47148c2c686028c1315944a883490a12145c075865d06da1a0433c84df18b1180e02b90be8b1b11cc28491e88aff015c85e457b8aae1952291c5230e3248c2291c379093f015c85c445d82be218a1dcc507260e054a195c45d01a70ee436a80d283f33c742e38efa81a70ee4799800301a63a8c28e851f0c2e07e476c849f1dad07e679986171d960ee4751871283e705fc08a40d39e66000c1dc861701a63c5c1958ea307d2127c79340d38c2e3b2c1dc80f900063ccc0f983e901a63d7c2ac81f881a70fa409280d31e3a3bec2ac86ca81a70fa4092850901a607ec1fe85591e5a0c442bd92a30f6d0fa6616872d0b8e3d7a0f9c3b91e663a8c765861703e61cb41dc86171d963ccc75181f3024a2bcc8ed91f883e707cc7af43b99e66000c7658617042a3c5c301857f06563c14793849f077225e42998f5503ca087c67d432b8a423b8210acf3300063b2c30b82150a3a3c5c1958f050b7a3c9c7aa853307523d341ff835114790cae79389791e9a14cc2c68608842b185c799800301f20fa476540d3824a3c2477e80d306221cac3be8af305ce03fc195821487d30414291866707d219be20d83a88ccf3c147ab83fd077214cc3578f548c2f03e47a246038a3e3b822fbcee10a423c9a2bfcf050b863d5a2b8c44b07be48841f2831586de310c98040a18aba13fc3c786d70f9648b4372812d062a15fc00692e50d12028224fc50909fe18943c783e507be0ffc5828cfa81f3117400180f91e66145c7ab8ea30a121cb424f8f168a9b005c14b40f98006146c770800301f2145c7ab40f98dc63ccc76580f907723c142998f5503ca0b8c67d40f99e0a07ec07c42b783f60ada204c4091dc90a4e14980fa8a670fdc00045298e66099a1ebc3d70cdd125603c80e31415081e58182fd0326080c103853c890b1c6422ec3371e0910e604e820b129a185c26692d88847108c5424435887a17da1f4c7070a523c2216dc18f17e502ae2e6824f046a0b6a001d23f0e1e02ac0a78002877b0f843cd8baa835b47d4507414f883a10d2055c70f1eae3c5c79981ad01561dc40a783bd0e5a0fa421c89791e4d10e6792874106a636a21f4c4ff0f063d0c1a8846b05cd0ef679981ad01561dc439683bd00061a8c24a850b12c90d3e4a781931606071c11140ab835a053c0018f331d9602ac78e8f130ab216fc27f878f069e3c3477d845d07d2011c0f28e5702920ddc3ec83e50871117677d8f330ab21f7c36c87330a663ba40a2817f022e047408081e51e32173c242434f8b7e15641a78efa87d315b478c8ba50ed90d3e351841b252a173c1b78f19244218dc0f2844b0fae184a055cf330006053c0d68ecb07d202ac7518f331e8a1cb427f878f008e3c9c18887410d120d4c6c540478ac6064c55b8a0d008d02ae79980030e5a1cfc3ed87570fbe1ccc36c845d069e153428585050b9e15c431b81e501562cac080868502ae04742cf8119069607c43a0824103b915c63ef8ef5095236b22a6cf330e5a1cfc24fc7251b5512161fb851307be105c348434f8fbe1ccc27f86e90dae3bf418886250e820d3c2428cec88bb1cfc7808f4b1dde08fc0a1815f1b4d0fa679981ad07d23a8c001872d093e12521f4cf33035a0ef6396873f0ec23bca0d6c14f00063ccc0d68ecf1e363d2478483bd1ea20d4438c8f2b0cea299c72f878301da3bdc4f986de877b17542af833180ca143210ec45d0ecd06b62ea814f00063ccc0d683bd0dbe27cc38c87050662155419883e9043a170c72a86751df90876198821d0de90fa67808f230b8608721dec1ad0baa053c0018f33077a0fa435187230baa3d3443080ec877b3aec75e80891d9106b62ea855f0a1a0194782414f9e763c5c2a683bd1d96000c0a78f5682c71cc43ac810115f607720a7cf330ae2053c3b881631e4e))) (q (q (ReplayFast.packedGroup 6 0x16c6c9819b8aba1f7c27f86f30e661e0c90b819a833b005409086030656067473a879d09ca161c0bf81570e9633620cec05b00e902ee02d9152814711dc947841d0e8d005603a81210c060cac05d8015014606742ae81851c7204942b7419d830a1174310805b0e8a1d243a191db0de21e0c90b922d2132066c89583f32235028e0c2819d1c062e1c5c28e23024a1b2c38191db249e016c1998e210146175423b91e91c21067622e815f00b645d49478b43083a46140ce9186802b02ec03a81210c06193c0d18e2503ee0ddc00a855d030a07640eb91f083ef0484301832b00ea02ec0d18e2500b607dc7028e01251e2d0c20c82e51c1a383c3598e0883ef15740c280750242180c19581f705e214642ae813b1992048c14985e70d7238ba149c4690b6a2cb20fbce13251e2d0c20e8e1b1c3a16f415b41e38ba211a20d1c0bb030a01d409086030656193c0af805b034615740a087450e921d0c37b91db0de21e0c90b922d2132066c0f18377242a043c38d803106ae07dc07d41e383c64a3c1788245883a44220f1d12321fe174428b894d08d20dbc29d911c834701d4032815f0242180c19584530aa226445a1907d232646540cec1e51266426205dc0750242180c19580bb1bca13940ab879d02fe161c3a5805b199102ee03a81210c060cac02d80650346078c27285e90176161c88d8157033a35aa05dc1210c060cac27281570ace01d408280bb048a351c091907d0ae6448a122c1050242180c19580bb09ca055c6b7819d824606720f1d0610242180c195835303c60ddc122928f18320ffc1f2870b0fb109161a9823195be348a0f1c1210c060cac83892712111068e83f879d02fe139408280bb00b6055c3a58d5e833b0d4c1c780fe8337057c1a980950206007c17582e7090e07940f180c1085a1c741f640bb88ee0aaa03ace7f01760484301832b00ea066c3148862833717a4827407580ea02ec0908603065604140cd82bf2095066e87086cf02c21d0c9168bbb1a6d02ee73f80bb00ea0484301832b048a438c2f490e3024a157c082819d1956475c38189dd24761cec39a873902ae16d490b922d23de0404149904f028a08d41aa90f10bba176c1cd868103360cfc33a419b9566068c4d08a4f14a608c40cd439b88ee43621aac8f119260b5a149d1d70e061ce48f78cab024a48ec2da829308ba051411a835521e216dc6fe43558abe1a6c47882d7112219ec1db8854852741248298477251e16dc3a39050848b02ec0908603065609142f481251956475c91d870313ba16ec39d8157079e0f4c1ea83ab06960b5c878424580ea438a0f3c3e702f6346a05dc0750242180c1958e7b219217a4864904708ba37c203ac0bb0e3e0484301832b020a09141768ab3057e39fc32791d703ce413c87486cf02c21dbc3a28b4f00ea0d5437b82930061079e82781e721d1091605d81210c060cac0828245057f159c12985b0848b39fc38f80bb02420afc85f839b09421b3c0b087430db248b45dd8d351a62175412244a18c12435a1cdc60920910afe655839b209e19ac15f85e309421d52335d0e90cd616ec87845e38bc643a23aac1231a710e6e82790f3179643a205dc71f0242180c05d832a84e7483416040bb9cfe02ec139839b0a2e1e9c86c439b820a43648798477251e0aac1ff874719561f64878878f04d90aae129879d23aa1392139c50f0abe41f4139855d073643ca139d04f21e606e420090f104e642ba05dc0bb05551d1e478800710390aae85f82e521b106e612988a10f3902ee05d81b90aba061487885bb165a34ea0dcc50f0abe173492390be8177157c082904f04a61e7427281570372068415580b1017637e469d832d00861bc400c439b873617048f041e7830a19ac0f383d3172d1b4e1ff92a10e9d180e3d180570c061bd436983770e4f42bc38b8ade8da70484276460380ae1b4c09087270dea180c2ea872f08360f7c1d490af07ca43c487183a721e51c9e02b85d5108242fa38fc12121991c5e1a98df88e0f0ffc3cb83df241230ba333c353102118262ea8840843b175410e458f8b8216ec87b45238aaa1f7a276c057219912d60d085ab0b310e5e0828123072d129602b90c6849f173412743eb9472287c52543ad86b64b4209fc567135904861bc81211f8604fc1d6847915ee2fd42768121223d04fe1d6847915ee2fd4276834b027e0e1c1b7812122a62b7c6b7413f824204fc1d68af717ea11e42768e87024204fc1d6847915ee2fd42768e05024204fc1d680db094a06141f5847915ee2fd4276845d223618248908d4703ca48aa252c47915ee2fd4276905a87d711e457b8bf509da42a209fc121027e0eb457b8bf508f2036c1b7834b09da4b7c56f8d231a6a35ac66c818515ee0dbc5fa834b15be11e427682ed0e3e1824664815f1ae2079495e810325820c3c186872b0e620fac8fa86f723b61bc417c803121322c1c25a8c8d0f8d114e4b481d916610eb61bc852302423cea09fc1210e0e2bdc5fa847901b60dbc1d684ed0e4e163c2f3836d094a02dc0598235019e3a740c28453027d163e090870708f22bdc5fa84ed1d3a048438380db08f22bdc5fa84ed0b1e181c3a686672341163e090870701b61c9c38b847915ee2fd42768e1308ba453c38f860922ae163c1718d548e4f11e457b8bf509da422238bc47915ee) (ReplayFast.packedGroup 6 0x4d6193863903120414193841b08161d3457a929507261334924807d1932089410682c7026a151a2b9d0f10b7243d22b7c5c70b7a3ad218bc1b309410c5618a922085270a4c81e85bf207d0a4e2dc85b7208106260c48293062d0b8617092948a9f42cc2df90b48a53111c153447186a61b5c9048ad513020b9a234c23f0d1d0d361a98830831311a41a681890e3111a602b834d05da106c38c928f0bed0d36397834d1ff630d47f5855903120ba21a6c34d0a120c1c20d91e907be112c1f28469200505260f2814888d3197c6e9434d869a1ac42348f63200e402480284710a52343a29dc55d0ab23fa2234c469181a4a54185836f0a7641042ac833d1bad14ee17485591ed640fc0f2863711663462297d29321e514962e78774897b15742ac905489470cf472544a1894216e42db90fa894343dc2df90f885d313fc3c18c0d252a0c2c1b782e90cfe4882243c5c30b7a40f2234c5c30b8e4102149c52505e20a4a22fc1610e621d2407f87f5117908de2e2823686032bd4180445d8a42301a13fc50104fd114e09d85e680670ecc019427d841209f2220c66505190e663278398845308a4323421b8a32086a20cc51923cd0ad62b082b4826f110409b43d1897a22d21e0c5c90b1d0ee628b875081af155c06b40d18aaa03421d2c56709450d36149832708360d3429082e105090d36149902c8613015c7fb43078ab240ea149c519064e0d3430b841b060e0c2c184836f15ea0c9c5738bb307ca0a4c02b90f485272d043cb920905d20a4a1ccc5c718d50d36193851908360c2457a839315ce0374059806b17650c5e20d8521050a0c9c170c41b05832bd41c984e1156902d642085d30836146457a929515ce0e4c5d980dd249201f41128063041a0a7405a42298c9232640998610843b08fc0af89f08347117c1d2418d89521f7a0c4c5211fed01d628e84210cc2224c57a82288093486c16040199f86005600c80150242062403a81a30092468203ac075002a0ccc00c8121014d01d60d1812122f2006400a812100ea062602b81e682cf161c053c057065501d600c81a3014e049403a40a7803217a419b4075995206da020c55d036d00660c6834d062e37e403a8125002a04845b5815f0e561cc48e789dd23ea1bc490b81f102fe1e04195871f0aba2064053809b0e3600641b78041007501d60b385d51bb6159c6f680751981059e85781250baa00540108311043a1c24170839907720d4c3b192d10efa05ac0b391db0fa6290c381852f0522062438643b98baa0484823856700ea34ca0f3c3330655063638f834d217e00542ea80490e32106c8f483df21c6112c1f28125215e0634655865f03cd06360928df90896197c1a9855505d643a43c2873301fe0ee40ab867103190d360d190d883cf08742ea870905c237bc1c1841b104a0c0c1d48dfd0616194c6fd41a380b6079c0d143178092438a0d1c34d062e37b41e0834d03460054090831100b20cac20c855d085a47d48ed8b1507a2290a216c77d0c162bca20cc34d1bb60c5e8578317209d0f061a68049209642ac18b8df4869b068c0248121208e43248538125062237c4853815f25a2270c3ca835b130e1aec86741a38346079e02490e3024217a40ce41af89fa0d520d1d0af0092005409081a3217e14742108af50602016406c832a83471c7c02481a303ce157418b8b751bfa2de46fa85c101fa06ba18bc55d0831079e091804920a6412c0f385c1062e41443cc85cd181632ac31941af8dae06bc1a641a38e3e33040248d1b0aba34fc69b85c1024a4b92024c1a3009213940ab879d02fe161c1e0874b1add0f0602d83c087ab03c433d43c18346012427281570f3a05fc3a58d3a8093068c00a8049066711dc5de8c1883c7057c1a992c083af048c0dbc54f078106a602d906a8093068c09083d5085a210c09181a30126005401081211322016c0f1855d08a6454c18981d7066647d437391db141e2a74007800d021a042c1b881b703521ecc02444538246146471883258aba0c920f1c1e320d6378c189812306a60e8417381cf1695078e28c8453211616f40f2840305c6421c0f1908c88a714642e6868d194a1544843858d0852060a216c8b7012610b402d8d2303ae3322216c05b1abd0f5685790d907aa1c7c21684530626048c6ed835305ce1de43be442d88a610b2139c34b04e5114e2ae871706a910b68228ddb06a610b4826855506a910b66ed83530a3211a465285b520a20f9c6558b6487ab0f5468d855d06aa0d4c660441986a60d521eac1211a650f461ff81f11679075e0eb819a8757016c827439b80b6429a1c7caf30aee47c21abcaf3244247d41e882f886ab0f341e783d5241d0b968ed922d0d49068e0d1812106560a4e02b90ae8347068c2ea829302420cac17285670dea01d619680750f061b4a172c1a305260484195835500ae0d5c2ae838f1a760b94874438f8abe143c299907d1a7643c48798123062616dc3bc8af286af015c8274355824213b4195433f84da1e3c50742e586261b1215fc36f141d0ade0d38c3e8347068c09082aba4620caa003c679000e1a02149c1210656015c85f82f1034643620fbc5cd0d19068e090819d80b20caa03ac7051539005600a8e89033a048403a80151d2a180c090832b00b6068c2e181d71b220fcc6ca41d782be076c0ea83628347)) (q (ReplayFast.packedGroup 6 0x4c459b824701d218fc0a6806f01790a8e0338ea11d3e159c0fb428b80ce0a2c811429388f61274058428b8092010419380a70706100c07285631d260a8c27c407580921464020806700ea171c149813f851604fc81442938412069e2da851900ce0e440d3851124e501d60338075204501260248067002a09841cb81b68093019c811883d00910a362b38964838f171c6b9404980ce012481141c186a60faa024c067009205ee2e191ae809301040bd8075009105ee29089651606064c2b38ab704460b3c0e081c7029a253c06c825880eb019c020833707160e0a024c0671d39010603380411eea36ec7cb835300ea3f1c024866080eb019c02080751f2e14646dd8f750b86106a03ac07500ce01047ba8fbf003211c203ac06700823d9c03a82091f8e170c6dd8f970a42106c7ba407580ce01047b383271eea1574307831d00ea108416041438b4e18b2020c28d02f6183c1498143024601020a1c55d00ce3ffc6e7835302be00144ff8143203e074c28c8bfc8527024c03386171a8e171c0cd8cc8851b05ec0338fe300ce0c9c00a8c9b03ae348a0bdc4550c7216f42e3852100ce05ec2fc8293056e0a34223417b8aba14840338453103618f415b820b02f518f60338e0508ba38ba31cc06708aa18ce31982b71c6118ce22a855d00ce0a9470246179a2a00546b9460f864e029a2fcc067034e23041c844038bf21484201438b8b0614841c584030bf10e2e03385631d26039427c819104be0e2c1a983eb150646822fcc067234d160e0338d6e89f7057c25480ed06b61fb437884fb0b050126024894c879b0d4c1e642b786a614842ae82b68be315740338f811bda05ec15244ed80b613b227dc029003d0c7e39f83b50db2047418f835c89db019c8bc447180ce3f0c2ae80672362171c1fe445580ce4222223c5c70b9244921eac05b07a9106e1a9855d09fe4bec3c1836f17ee29e21eac067204506e6129879d09ca159c0dc8b2f05021a741ea43f582be050a1e0c4711b610e2e0338e308707019c88f42a58fbe4b9436c811d05490d960338fc2863b019c7cb8f671f8e36ec2e18470860742042ad919a85e3097c0c88ab685d3019c1c888c107810ade19286bd023a1d24152c3650c590a4e2b68067018638d4719855f0be90a366299120851716f459b9025002a3f12142c55521d109862ac91b084b7019c86c422587820ada0bdca152246170c8544137900e3e32033c41b00ce05ec1c390bb0bf20c0c284813707bd05ee112817b04c23cca112c41b00ce224c1128521050a08ec57a838b088e096c16e426182f613b20c4d07f1f6e465c8c98c81231505ee145818902f63a6439782e883131cbc0bd828b0cde0c5c1308105044a015c751818885170984082822505163bec0bd90b508aa1cbc193866f0942106c74c922106de0a32145c261020a4aa4112c0670e5e106c06c8893167a089410682c7054a00fc01b838300a90986178826102f61cbc193866f05260c1c0c4426188360c9c27d806705160a141c5831d02f60984205823b06160fd45d9844b243a37e227dc32700ce106c1458285071613ec18e44b391262cf411284b304190bc617885190e9a42bc193806708364a542f884fb84b6163a178c32720060a2e20d80670a420a1411d8ab5071613a456984471126291a130c41b00ce1a4c4b2417b8cde183c00a84fb083617541ef83e505160bc4397817b1a123f2c7ea82611fad05ee6818f911f123e3c50d817a8c1f19bc20d85d505160bc427d83df07ca1cbc7b490391a2e40dc1d3902c89f742bc20d84fb251e163a305c5bf227918268f8922102fe2e7a301c0cb016d02fe2ad80be877f0efc6f545418a822fb22a3c5471f6d0c1e18390188bef40cc2a9903a8bd315742ad90d28b2f15742ad919c866b0cd484042ff85fe376a2c4c5610b1114a61a9861a899b15a490c89cb053e183c57244418b7e170c869439380ae3cca160c52105820a121bfc597232d0c6e2e185b7219d02d61bf831b1189019e03380b5099a4332033c72f07261104284857d0d2e119c20d806688831cbc2208393816a444c8ca841b0726142428c852107be460c80c83e503f61ad46b244cd88361104284857d099a1a5a14dc1e50d0e0a6a266c46700cf019c1ef439388362bd494a839315ce1332220c41b0d462bd460692950a160e1422084750a5206d2033c067054d13365d984cd176d179e2ad84688bc7174c28645db88ea01a20c6c55b031916c602b8f588b2f156c83f458f80ae034a2c6c0571f090a36146889511724b7209ac135187901261b7830b009115c689d85b9227d0ba6612818988360ba4284857107c502d60c480b5002a0c9c20d928f042a015c7c645778aba1564833440b8aba156484f43158ab2428a09ac5c30b8e3ada05ac66f026a39fc05a81351d32146428e83170a0e438c7c681890fbe493c39987030d32475a09ac0b50a3a0c5c0c4851d0a1204d420583150a8f15647ec4315883647a41ef844b07ca0c547cd440b87fa15648e586af239104d628c837324c2041443d81b6816b18f405a813503120414193841b08161a8c57a8c0d252a142c573839315a22ecc266924900fa089410682c3058e18c451987290b2d02d61938639031204141938317252a0dbc05a80f900ae3a6491082e908aa42d2170c5591d6104d609a832705c1) (q (ReplayFast.packedGroup 6 0xbbc198c52b0206057c71842ef8e620bbc88f42c7804e1594163905b210e378c691842906b60c4c19492bd210a07948c0908a858f009c2b28453058e147c0bd91a70aae447c27f82ef8e1e35ba163c565058e0bba194c49715090bbe2b291a705de173419842ef876a1cfc08e87330db2045c081817f03ca0d7471942c78b6a0cc214ac557234d063e0138137031e147c28d805b217e159414a90af058e412c8298d1b0802130433686bb20a10b1e87190f31bf234ec20082c582be108a14aca5d215e31fc36b84ff24121c3c69b8d3916b633020c7c05900b6009c782814388f210cc06c8a2d031e21cc125405582c20bbc39f40398e7e1b6453740278072009c14a805502860caa155d049017a41e20a1c4a5017a436202ac2950a42009c01c887f178a16241c390bb0aa22314330830b10e20b6c02a8869007601e40bf86110286047423e8de3210e416c21483ac852b00e401382ab004e00e409b82c7193a0a5416284f5259a0b1424f83290a0e147c28d834907220dbc1e84329865219fc91143298722063491142c59dda0f5c77f84691b490a567a0805721bd009e01c819d004e148414a803910fe2f142c48387217615444628661061621c416d805510d201e4308811d099e0b1402c8d9b12160eb477842c580b2242c40d4027804e00e40ce4027852a00e41638137004e0b14163805906521d74388851f0cfd009e1628059004e0ca62ad8ef2804f0e441948eeb1dce3bdc67580270d6d0ca6793871508021f848f6878f23de2a7467681ab19750b1602c8f58852b480401cc671007104c61309178822745648bf8d7306260cf201cc131022600e405482572092431c85482b71be5095e05e9178815302a47c340398072044a0a1cf751f2e36ec2688fc08227095c089832901be12fa089c13121b204c409b8c9d01b2095c1c484630286147c1c8840302262bcc53e91f506de0acc047889307fe0be4835915908d2384a0a1c25708c603641c48131026e327443987d1058a05fc0c7825f018e02c411a814304160a5420a813f211211f6229881a82870e440a182172111050e64e91f1211d04c6338864d0a42036412b81430072112c23e817f026211ec11a84eb034e0dbc02d90cd24a6413a25ec4bd0bd11936338864d00b61a022f4c5e9208d1a0628f8df91f1a43d4827815f0ab61ff233fc15f0ff9193602d90bf21ea34ec85790f30c9a413a25fc47b09d6069a219c0d905890dfe205837e8653265421940df897e037a162c03f006e0ca408b409d8a3e02743178873031e04e2039c1930a0e146c0398a0d05890b1e0c9856902da081c50682c680730e1c4628521007242ea33cc5c90b8a43d233ad0f50ce7156c82742db8a360b6a261cc950986425a271d1390ab64182261cc950aa6427a24ccb3721be16e486d441189d6265402a803a86930d241a2849908fe130c1c443d191862bcc0d68d6a8713138c1c492d2840b104410286a6815302f47d8409f8ad20e1c05483d1013d19864628871158510ee7b98db902ca3ed2117c521045e104c1018080886712fc23d403981b2095c01c84630875069e0d38a7c871704dc18e8f8d01e6161c1c540f39f1a0e2c7cd866f0a8e3edc33a86731ed20c747cd866f0a8e3edc7c681370cc23f5c0fd8dc1096634241a983ff062603cc21992508ce73e6c33785471f6e19cc33ace6706ee34241898dc106a64942339c31d0ce3036416f466f9f1a0e2c7cd831d0ad204dc54786ad06de0d2c56f8d0887e70b0c1f945a78ad219aa265c56909950b7e0c982df129e169c1d981170a0e129a265c475099514962e78525053b1a5c22d8467053a04fa335c475151e1ab426fc95109bd135e2b480730326081c506857d058f146c162c259058a0b1c09c84d68ccb3a4c329428b86260a2a329c0e505e114f6541851b0ad22adc29e811685e32a0c28d82f0874b0e942e6868287e713340becb2f02fa05b41638258858715a416182cf0342283218ecf8d063a3dec09b86530cd6015c1f980d28ca7194c1bc8fb68ca73f5c2e18f9b1a1217542ae86468bcb0c4431e431d9fb20c7409b8f8d0ca6399c3328f9b1a120c4c7db85e506a63702335c0571d9611d42ba46659f36342418985c70c8e13fc28586aa8cc3015c069841d883a2f0433b46539ef604dc18e8fd91f1a194c7db823f0b8e015c06982570c13036422586088ca7168c1c54647862618f657991f505ee4a8c98046178b9e0a761f786cc84f3146c3d3425781b228b494d827904ae0a7453f4459945a4a6c30b827904ae142422c463985d60be41a5836f068518b618986ab04d9185e5de83e08c1f107404e85750ed20a522fcc01107c510be1ff842e8b670f94225826e8b4711d45de929b11560f741f080c90a161aa22c0c2b501ba105c5db83dc89f31584514449d90020b9a238c20b0ce618ba22ac05b1f0910361a58ade8807036491b8b3c872f4784507438b80ae3b2a1c1c20b16790e061598c7c863b3f642ad8f7a854704bc1c0429387e21032145c6ab09fd069e9678a6a827f15841598537068904c651680d908fa0a4a074c05b017b01241b240758b660032024c04900ce005413081d70b0501be02182b902d604742c08aed0b464b52024c0490a32010403380750516171c09f80410b8e16f415185190b6a01840d38067064e029c0c989f3138a) (ReplayFast.packedGroup 6 0xc02280271686163a0c1c167004d06068f18de081cf0e2c7d0404586f2009a001c027008a000a03bc44101ce4342022c51b07ee14042e783e107be011424d8c50808b14042e781808007011401385cf000601dc013818305fa0d3c338849483070df4033856b0a1a019485b90d121920c44220863c80ef00ec022802709ae130c2e78077209e009c2e784d7098601dc612819c80ef009c26b80710306019c03b90a320ea0e643238d2c80ef009c26b80710306170c03b4183992a060a038c5a3004d000e02280270b9e144428680710ad6154401380670ce2000c02b90b721a234cc220864681cf11042e3919c80e3009c02284d700e2173c288850d0aa2019c2d180e7208a31ac3238d1a81cf039c0c7c3990b86428a073c5cf0a2214342a8807780ae019c775864719d501c6013803b008a063c2e785110a1a15442d181c521da43ec7848161078a090c40d836303be0fdc1d485ff00ee039c03841c58aa2019c0ce85bf196e4314076878f07520ffc54e8d40833b1f7c25483c51bed063e2e785110a1a15442d181838306015c1f441838fbe015c25483c51b5101160229112830309fc116864509b5011602280268163058432b404580d211d4011403b804e019c014c0f31f51009e01d8045004e00ec290873d016202a414682ab0052314c112863322f102c601d80450306009c01d852100520a3417481c501d232ac0c78027007600a40c08183038a0a340748cab0a420ba462982b7033a37f466083e7074e01646fa80b109090716290873d00b643320c1c03b008a060c013803b051a03a48218183007603a42f8419d854a37ea0c1c03b0a42009c39e839a8303009c01d828d11da009c01d85210e7a00a4629818108aa26f402d841b1b65060602d8f80805300ec0148045887210841c14029804e00ec290873d005201148bb80e921ad011601480270076148439e828d05560114014803b004e148439e8181017a11748544181a2fa431c2e1831f1c4101160c08029830600ec02280e9004e0a348268183007600a402280e9032f42b415b8df6830700ec02280e9004e148439e828d0676060c82990430b82063e17f84fe830700ec014804501d2009c0b2cbcb08ba42ca022c0270076148439e918b008a009c01d828d0a421cf43c64045804e00ec290873d0052016c86885c10b261cfa014c02700760a34290873d0c9e00a40228f791f323f442e0841b1b7d0116013864f0076148439e828d00520cec0228f7d1ede17041e04045804e193c01d85210e7a0a340148bcb1b86059401d80270c9e148439e828d00520cec0228027007614842e4805923ca12140a0817f086500a619d8f731f763e547da85c123da1bbc3ea843b1b7219541ad81c507ce007c02c80288303009c01d85210e7a02a2026c4650496180a022cf6d03063e1201dc04d004e00ec86c81930f3a0cda01dc03b009a064c013879d030206740c9856702a2055c53689c50716016c87290b3065234fa01dc04d0326009c3ce8181009a064c013879d033a0134013803b0692016c4e281930f3a01647808efb008a3c1a01dc04d0326009c3ce81810326009c2b38151141a1b4401d879d06de055c4e2838b028617bc02d805919d9050e02c872082370c44387812d0fca49aa08ac3e7074d027665590cc809b013404e90d88157000416b83e504e5027602690890156013409b8143023604542de809d235905ee2548353059102760a1804d026e0274055411599520274295862f023a196204ec09d022904ce25486668237050c0269178813b40bc04e8026822b0cec28f87eb234d02ae02690d9009a454c0269089009a04dc0a19179195202ac11287df0e660cc2068cb5316aa1dca055c143009a04dc0559179195205ec01380a700020f9408d80d11c0a189471640d1a3da47bc34d85cd07ea4b943108235023a05fc26a81148157013486c804d028642248bc817b004e46bc07e91a6809b016c0cb8cab009a02ac86090a507ce16ec5b283531bdd02ae0cb805b009a411465580d10286009c852813300020f94289855f0cfa2d94055834b02363aa448381cb14d5013602d8197026e03440a1904f031e32ac013804d0a3e32ac1058b4d1bf10136327819d044a024c61d8c3721e642bc878804d08860c3c1aa831906ad063e01381ed026740bc04ec133031e02720f6ccab033a009c00083e5023642bc87985c10c4a438a0cbc05b028643320c1cf8b17963e42068c05b0286433409b80d1209e009c0ce864f012630ec61b90af21d243c41f384ac81a3016c85f805b026e009c0a190cd0306413c2e085d90676009c3278c3b186e42bc87490f301a20d4428f83cb260a117a0c1d04f219a42bc87480fd12f20584879818321c5063e81782db05f618fc288825f03da1242099c24f031e0b3c12a40b185b6146c06c8a830fa2092c12f80c70161046e34d85cd0abe146c16d8267023604640cb81330496241447842678d36144c2e691eb049613520c7c24f0d3609540c7855f049e144c13b88a6831f1a7c12782750ea5027606c809c8287063c86c818f22a6063c09b80270aca0b1c1a482872116416c691870f0e62099c842851b00ae050c77642878aca0cf41ae81e505de0a1a1aed1a3224238cc6b8815f06510d2600083f907f604fc2368380850f040c0af8e2d050e332219ec5652302))))) (q (q (q (ReplayFast.packedGroup 6 0x4740678f891f02340c7c786c31f21033e16080f30f3a13940ab817f019e438a079c79d0316064406a813900f21842067c52110e6080c0678611023a03fc39586f70fa600c41b788c5061614bc29840e78a4214e424980e7107a2a24249818b0a4203cc29c40e780ce436406d84cf01fa036c32e849325ae039a07ec0db01fa124c0c5865d0e26145421b8205022d03f60a180591e0e3bec67681151e1102f646686f30a45028605080bd1ee2019c4dc40bd81fa016c05e8fa281fb019c0c0806701f9060602d80a8822f14dc2d440398a3600e205ec057018d02860508117017a016c6f140bd8176016c05e80fd1c41045e0508117030212e40c1805b0312422c052c0650149062629085d900b60794691805700ca3bb43898af717ea0d2c40590850e9a08a430381c9210e0c2c31d418380b60aaa0c0c117014206a208bc0a100b6454c12b80fd81b60cda079c74d05e216a42308249086e0e92073d1810926062c0c885210a72159c439830104be104c124869d08c217ca050c0a100ae019c063837920d1031e2c3837906550286033832700ae0cac2c3907080e7019c70c40479be215846fb403b804e1804001c02700ce011c85f80730716011c001803b0326159c0a88157138a031c3988d3b150a438a039c073004e019c02390be80e7011c827800300e6011c013803b063a028487482791a7642bc6fc90e306a6057c4ff40a1804e000c01d92431bf2058427e83271a7642bc0028313008a134c1fa809b01a501ce023904f0006011c01d8073004e011c001803b071643a413c80a080e703f48794047804e00ec00183270b1e0ccc013403b807619c402380728077309401d40c78f06438c6fc8763215d028687180a11a7500ee01d8027018e038e03390be818f000c193803b097a009c07980c701c6034c3ef86d9209e090c1fa8df881c7009c22c844b01e600ec0018327097a48843ef836f0db2413c53e817f0c4237e2063c03b21e901ce0138003064e01cc1a7820705fa038c03c850b141500ee013803b00060c9c0e540478a36081c285802705b6000c19381930ce249fc033841105be038c03c848107c500ee637802700ce011c83880030816009c023803b0fbe1b64033916d03563862023c0470006031c20584ff0f06424c83087631bc9031e0018327004e163c001840b004e031c11f860908b1031e0018047007646ec0508d84808f009c03380c7008e41c2063c003008e102c27f878320c2379469480b1862629e2023c003064e009c2c780030a36102c01d8027008e08fc2a28432808f024c1e191390336393201cc5cf0fc5000e0018039219a009c00180390b1e009c1998003007243340018047004e019c001803901ce01dc1bf80b103ca1b5c916811700ae0404799811d018e41ec1e38d20818f1f7c3ad851b05b62a0c3e8811904be07c406381dd046a245a08bc1170a361b5c91681e50206057c71183c7198d045e36b922d03ca040c080815f023a045c0bf82171c5502c6001803920fe000c01c807706fe009c03380e70fbe1b64058919b0356389a058c0030072009c03380e70b9e01dc1bf80670fbe1b6488980b1229a191c6b440b183563892023c0470ce201ca01cc02706f200e2038c55b21e900e603885d9062e00e401381830b4602c40c090f50ce6158403384ff03124114821870f1a350626033856121ea42fc3ef86d909fe062412183f51bda1c3c6604189831a3672058c03900e2009c2d185d9062e009c05881818a121a5c22d84670e1204fa058c183004e158403385b101623ecc12087df00ae1b6477583f51b4102c60f280b10ab6015c77940b18dae13fc02b922d0202047408b817f042e3ba43878cea80e315840138067030602c403883172162060486084ff0e1e34f2058c183007202c4013418389ae009a058c5a3016201c402b8f5a8163168c03880b1030342742ad91c8816302c402b8ef48163170c8f691ef016208fc1fa8e488163015c7ae40718ac2173c289829d0a1900e601380670071000e0138183000601c403380e7219a009c2de80b10fbe059c19d40b18e66462c0f280b123f606020c1c0030bb20c5c038802700ce039c866837d0fbe1ccc2ec81e5031202c60c981030202055c08e81510a0e2c0a038c02706f2009c26b84c30bb20c5c03380b1030647b403891ef209a168c11e83f51bed01c601380b109ae413c2ec8317004e019c058818309ae130c8f691ef09fe05840388f0500da43141da811d02c201b402a862302fe045c3028d410a0e1c3a0c1c66f1f0502c601384d700ce00e426180b10bb20c5c0c180570b463bc20c1c1e509861f7c3998101023a1d6c2d1823d03ba07c40f991f0816307942ec83170fbe1ccc081816102d6168c02b8d9a807319bc7d44003800607148c6919901620c6c86780390306420201cc0271f7200e40f340b186363ee4867919b0aa602c48408027039719c42c741c5804e019c0e28379062e135c26181cb20e645c48b180b12181072e013837909ae130c18b8067038a072c87c90eb20a247b40b091ef00da168c78341cb804e0de426181cb0b46015c7a741cb804e0de40e584ff0f0607b401c8de70cc634aa0f6c02703da168c77a41ed8fbe0de40588f5d0afa12a472841cba0c602c489e41c58cde3eaa022c313251e10bc60c4003838a000c02290cc838b) (ReplayFast.packedGroup 6 0x3f4827805300c20ddc3938d31075201a41ff844b02963302030c5cf1a66429c1d483ff1be22a7402187870dca1bb451c804d2192018486540fd805603ce002800700de43341bb87271a7a34c40a78d3f198216dc1a9853f25be186c69c8d3704f23502078c4d914f100ae003802b209d039e0968a390dfe49aa06bc4f3085e284206ac5510a16191a069c3130f221e141658a0e805700140038569005601bc01c80d5215e15a406990e30dd628e46fc40d5800e34ea069d0af157a438a015c0071a7601bc87880d3215e00141898569000e43a4072860f1bf243cc021811b21c6143c541853d0ca605fc0b889cb05a6167c1a5802b05cd034e00290f1215e0de42b490f50aa6183c31690f2814f183c250406f80a6001e0538005066e015c03780070b9e3c5c36f8f590b8e156c3238cfa800f01bc02b8337000a3c5c0328f5503ca16f40038f590ab602a46d5400785da15942ea8473142213cc6208ac107fe001c1f2851b0d0a11ac2f582f70f1e2012037c05700de3bca067c55b035502266b88313224101be0028057065607341bc856919f63c5c36a80650c1e3d5c0378f5507520fdc2e7803907fe04a47a2406f8ad21c3c39881e50236040c7a281570a36272c11a816280833a240588d9280670ddc5a0402996ee269c6184005800a00cc0208028806700147c68067100e001600290bf000a3a440028033008201bc7e7916d20e2022470c40a98356057c922406f806602a402b80d300ca0014020916d228e15646ac8e19220a07048ad851b00de19948b0406f86a62334528806e8197067c96588cc80c3146c03040a9800a02ea052c5cf0bf209ba019c005008200cc02b805b014a02a406580cf1b42176c70940cf8176171c02b80390aa201a423a84691dd5032e79685db22b102a602d85690072454a052c05b00ae001402080a522da02a46ef8da11c26386c23a8c811156160470b40a9800a029402080a8816b156c10e40a99f6645b42e3846920e1029602d8057006600140548da1014a384a054c041000a00cc02b805b0152019428d8527016a019428d852700b6015c2e98d5521fe3c8429e8a830c5e06440c5811d04be0ae47499150816b15a42eb80b50ca63a4c79340b58cd6263c7948f2505363c32054cf2d22b2029633285a6809b05ac1ad801c806700140208033009a3864050c55b0113171c234404d80b6015c8af8f2d22b211d43008069221635748b9804d22e100ce002805b006641b483580571dd611d4300806920ea415c8398d1f009b18dc0f288b28067001470c805b000a015c8a9915b0ad244146ac8f2707d60d2c3564005800a019c86c8005006602846fc85c50a420632019c033000a39fa019c0a5009a028404480050a42019c0208d3b219a37e4228855900860d4c90e830b0476231420f8ad106d600cc23d888281130014857404d800a019c86c804d000a413c05a8521092614e40c5838500b2022478240a580ce001486c404d800a013485790e31a7643340e08df8809b42bc8278d3b1bf2148429c836f092605fc02690e28143010400290f4809b28e4021861c800b02840268067008202a406580a50ab6016c6b7874d1c62057c0d5800500ae0d2c1ad8f3b0b2a469a065c067108502a6052823f0ab6019c02d91a11ade04b41688e30814b019c045c05b23610136045804d014303a4276404d80ce013402d90890a4214e41c28493031602d403380571e7602263a682f105ba032c1238463016d01360338041009a016c82d9085193a31cc57986e71bc628e4691404d8082019c02d85831c62148429c8493031606440338089066e01344e940898a4214e41b7849302fe010c01780650df2149c2da91ec809b3a4c303822f04bd0106020804d1f1901ce3c180d6809b013402090be809b01cc62985d900ce010402680892302028486b90a908ba431a050c13b013a148432780a1032e08240b240a1a196429c02c84fb1be10226020806721b201cc020804d107a314c8748d3b21c604b463f83b480e7019c02090d9107a01cc020804d0112028485982b71bf902865e5832700ce08942ae85f1056e37ec06183e70e9a2a0c32484190d2a08ec26288c48113019c112855d054a02842f840738082096c0208073219a010404480a500b23c143a6860715ed02968578d3b21e2438c08a90f2814337d46fd848f1bf901ce03980898ba209f2039c041009a019c112813b14ba14840ce404180823ea4020805b011201cc70940898082016c02680a100ae0cac05280cf0152146c84a9153251e30641f281332206022412240cfa1fa450413c8c190c022d0c8a283e5055e15ea052c0570656451c84a9153251e30641f28b43019e02940f140cfa202441c0a48244815309e48a940a583ca45a2050c05b00820de48a9408b80ce2572020c04d0116016c033813b008245e2045c05b06ca016c2908067014202d48c0911f0a56015c0328f3b18f62bdc5fa874d069608a430384bb0616022a050c0a500ce447c6b791a10a56202c4008336809b028485f80a1209e39fc03390d9107a159c05481f701ce0164195879d09ca094c0c8818b15061d3417880d50c92013414180f101ba0b7433d8505083102a60738067019e42a405490d5218e34d40e08df2819f20f406785cd01ce01640dc832a819f20f4073805906560b0407982030c22)) (q (ReplayFast.packedGroup 6 0xe41ff8129230500a62e791191ad218041d483f700ee0ffc06a812900724622009c005005a00a402d855d06ee0c9c176801300de171c2ae806080df44940898e3480270014003800b005a00a402d83770126193c037801303aa076c04c836302ae02ac702406f8c9e024c00981d503b6177c8d340138aba0ddc56a87df09fe298c91086fd0f1e12ac244868908ae004c21383a30f7e03bc0688773141e312a014c02d00160014037805b22f2019402d80290ac217d41c8808b1ade156c02d828b08d23812014c05b0276150c8d885c7047e01e488f91a71c620d6c014407980aa35b2037c05b000a002c003807900de45e203cc05b05da45e423c8af717ea159426f406f8a2611e457b838d01d501062ad8d84805b016c8448007000a01041bb805b0059018627f878f1ade283c88f402d805a447a020c00700b6002c00280610082019402d8d6f00de147c2e5852722f101be1c89179223e15a4145406180c2154402d813113a615b488f8d6f01a61bac0378a391c61018602d804181b645e2019c31309fe1e3c374801b85ee0ffc238400b8066006c0058007000a3a547568061008101ae3008eb680c315742de81e50dae48b403540418b7a3a5403c82e10dae48240208cde80670014019801b00c202240f285bd00ca15741bb86d715e62b549108a63245a1f348fa834b08960ffc08181010d120f741f1815702be058408e830b07ca142428586130bd618d429686850a96167c71b4089800e006c0198061011207540ed80991c9102261e18093226e066c7244061800a00cc1bb80070036002c03085bd00f2022430080a7015202dc83286511bd102de1bb833f20c102a668e8651197d029e2ac85771a5e0c4c50780f1077d0226002801b000e00cc03081e50b7a01e41bb86010112029c1e380a9067e0c4c25140a9a252382c05e8665225d029e6a58651199502262ac855502f2361410f8e9301ca0bc48dd40798126031c9478c1907fe0f9469486c720c101860028033000e006c049806100f20ddc89b91c91c92156432840798c020c5a030c0c7213900ce00280070036002c8c981e500663594030919700e23892030c1e5251e30641ff83e5089a460c13c91130c56462a019c00b20fe0014003800b0036464c0f28d650c0238948ca9113062618ec073918b0cca460a00dc95d000e001402d801b06ee24bc2de80330aba447c46183770aba4684718851b02f500ce88f8377005b42247188d6f0382032c037401b80b6002c8bc4013805e00b40c380fa8017001c00280130016006c75681e506f200cc03080750f0a1ccc035c10302be364a030cce500e232e2019ce8d00e2363a00dc00b006607941bc856f08ea15f4176806100d601d400d8cd280c311d41bc82ed003639ca019c4751cee3384745926300ea00ae1b7802a8017002c23a857d06f200cc0f285bd00c201ac03a8d8500e2332a030c1e5227201c47054033801615f41bc8061011201d43be878323ea03b40198078811333340508d8680c344f45b685e71c19002e00585bd03ca11d42be806120c234a4035807480f30afc5474075862611d43a782e707ca0d2c2f6406b8f0a1e0c3998163020208d408e80b701720464035807907b9018623a837905da006e2d3828f1d2624540728e9308ea15a44a892630afa0cbc32982d904460e542cc84c9028e02e2005c37901260bb403a8061062602248508de70b8e010c06a80d3151e1ab437586f306de0d2c006800b003a006c3c4812b02d20802044c31308ea0a3c931834b06de28fa030c47500c234aa03ac47520c601862b485a7051e22ac64586a90a6e0f742648bb680272574009892f00c2016c0f291b10ab602a471840718ab602a2030c92f03ca004c003800500b6447c032805b00c2378c6918043062618ec843821f0ac2421428d850d0bae18bc08e807480c3016c6b7831300c2087c037d1a70cca4682030c63b1c6100ce2b091c08027001c0028013006607945fa834b15ee0dbc02d8d6f00c22b7c702406182be0f6a019cbf506962bdc1b780db00b608c482d402b835a1df2009c00717ea0d2c002801300b635c489080891c660b9c021815f17dd004e06d882a800f001c78280071cfe004c015813b000e001403785cf00e2029c25e8033215e053c03040339a8200cc90b814f0fc234fa053cd3b014e035a079c3a9077601a206bc53321d1029e2ab804e806734cc0198d40809f42bc02790cc80e301bc3078005000e004c037802b0dbe34ec2e790af00c301c402ccc250c8d014e85790d909de43ca009c02b0276001c00282ed0026014c74087e700b239f40a78e8304da1e3c66a8ab305e9014e00980f2809f0ddc1898814809b433c863839f214d004e0158007000a01bc0268e8119aa39e43078e831b1a16dc06b815f00263a12026c005000e00ac0378d3b009a014c0278061014e03f428d85610a1e14342da801321e903f60af8df8814f37e40af80a701fa439c009c55b002503f651c89631509018609d8535216a37b4053855b0d1d013e09d825d215a18a46fb8177047a0c4c0218a07009e2172029c2ed142213cc1ff83e500a609e4513806105e60dbc1a04061a1560b146f640538dc642b2026c007005601bc0028d3b06f2029c026896700a9013602190af0cc62f4c026402b800e3c1401580071cfd00ae00380050056) (ReplayFast.packedGroup 6 0x3ac02040a7802a04840538f7281d3145c2f140db80ae19d2068c03b1a2d01060208d288097012c80940c986f23ffa060c3091dc1029e00a838b014e005402b80c7026d029e3278031064e0302036c0a700d9030602d80d0814f005407480a8811300541c5406d81d215648b6913900da016c130406d8ab23f64036883f011247240f282e31b090226036883f03f615647ec83a907fe1b046c2406d881605e42ac8fd90aa20c9c02d81310772174c1b991390552001a025c05b1fdd011e7c98015221500a62ad80290fbe07ec11f86d90eb6187c30c40319ee2005483b40298ab60072010c379204500766fc80ab003a1f7c39980c0803b00a40558015003a019c03c83910b8a147401084f901b600c40ac869102463502018c01500ce321c1c84021805202ac010801d002a019c01c812300260e4428e85c5064a37fa014c25b0039008669880ab1bda00740338015011209c200ed0bf215e0e2c053804b003a0084193816102be011c1458cc080431b5c9168174803b008400e8b31006200a200ece7b003a3632010c021019201b40af92c480db1b5c91680ff00da049407c8f00819303f400a80c9258d012e02585cf215e029c3238d3a80db47b48f78015258e01b44b3801d21a5029e1c58015023e029a0acc9f913f5047e1c5804b002a0fdc33b8c2481371714873404ba15e0e2c04d804b0dae48b427f8783023e03046fd8df3073e330208fc6d7245a045c66080c182be05d204dd0af0716012c36b922d013637c40af8bbb1a65026e018801d1bf100c657991db23da47bc27f92170df61e3c0c28b3106ee02dc344921524ba185441b862102ba05640188489095e0c3c186828904222de45ba815a80970e2c00a8572803f0ffc1f28638803b1b5c91691ed23de13fc90b86f102be4b943288353003a007c8ff83f51776040c08f83710096026c245826b080a03020bbc13f08b60ad20bacbbb1a7505c60f880e4829715c40a5860a82d7172455f41698aa63d620b2cd3f0b7e35020b1cb01051e116c159414f96ca16cc913414b8bb216dc2b840db81b6435a0a4c5190e9a165430383048287346c2e38d2e827715842be8058822f045c27f41338ac204cc1a24139a54a198a099c35f034d04b65b690b50b7242c2095c577055a4162094cf1d0aa63c5203fc41701ba01fa08dc0670b4d046679685531e49045e06a870e822b34f42dc8d40822716f42e38d8681f742d42a990ac81c316bc12f80e1006d037e8b9855322c900fe12c82a1006f00fc01b83b3094d01ce02d8072819308d451689170192037c23d40f58a8207c422440f181e242fa04ac353188e0252078c0571e4d03b61c9809c81d70054055408b810e16442d2407780ee016c52e40138116172400940e78cf246c42e390d881cb05fc3c040db8b8a172487740d780b6326a069d2412469027e033809e81a3019c1554025800a0092044c4470111006e00d83028197048410a40bd8ade319201dc03b0009000e0018004804f009c00240b986220662055c0ab026d02de1bb92208157019c054c38b1f5101de14a908880df165c03740759de6156c7ac406f862a420a035c559228d001e3c2879106cd00160028007071501662e7893880a70b8474a404f9cea156c758404d9bf616e46ff40339d32433200dc3270aba0cd2009c5c722fd002e2e481c6800f002c73f800500360ddc00580071a76004c85780451d3200b61898a0f0f120e5c3c583e50b6a0ef2009c005000e002c009801b1a7642bc0168e9906260ddc026402d862600b418983770065013650791f5085a4362019c78918f2436200dc0070036004c002800b1a7642bc8668561005701d40158a8e8037004c0058007000a34ec00d90af06260134016804f0a3e13e40458032809f0e4427f878f00a5013602680790066013a00dc0050aa242bc189801b0a26433438785f50e6201641a582e70efa47d4029405985da0d141a3846f072a0ebc1d8859b02ae0ca407f811d0a92438a016c2ed000200b407a401b8626154486680d30dd64364878804f073e1df48fa801a809f436487884c121e5013618982ed005a283c3c39209093a0132009c0050016004c1428d3b21d20c9c027401380160014003801300d601bc2e78d3b00e642bc300805880d7002c002806b00ee029e33c90d88117431c2e290d2811342d42e290a880ef34ec03990d9215e0c4c27f93010f1e05d2035c00b000e0014176802d1a764334857840d17e9004e0058007000a004c03b8d3b0ae60bb4039806b06de2ac454790af21e243a487a84750ad201d43438343209e1dfc1a58161100501ae176806b09fe1e3c50785a7214d01e6158849880ef436403990af21e243a487a83e70d0e13dc6fc4073a1ea154c8744013802601be1bc8d33008a429a009c64f012634ec00990d9215e43c48748c3b186e413c039839e80d7297427f878f141e42ba01ccd350b8a3502016c36f15ee2ac2014c15f1be1004e06d90cc801700a4009800b000e00144ae85cf16860b840168e890c8e170c2e3806a805b2d0c17085cf19ae33942e38725197100a6005802912ba004e0058007000a004c01c802c80c30ddc3138a6280732d0c03285cf075201a41fb83ff08961f242a885590072361409491ba805b002c0098029800e00142ed8065168600a42e385cf2226359406a83a907ee))) (q (q (ReplayFast.packedGroup 6 0x2404f80c101520cb40088057217e1c3c857401180821544793870f1e2d0026011800d0182003400d8021015600d401184cd02ae0b0c00880410aa2048c196805300561e3c37481f102fe05b412c82a1010601ec1ff8585010a2c04004836f05f23a440218e18806b003403380d280571d2c02040238aa2047a008c4e109e2006c0068551011e00441538413081e0e544ba4011801a006c04784e109e213a4010801108fe1494207829307e202044da81ee8023003400d808f09d215449318035006e01ec03e81950022105410682cd0442033200dc02100360d041b784f307ca019c00680410046264c078401b801a48d4920800d801a037403b801b001a02ac035804f005601bc010816f1d26055c07f872b23b6042c0bf816d049a097c02981f1011a00f427884e1072a498c057807a807b008400d804f02de3a4c006802b00de055c05580ff0e56476c085817f02da093412f808d00a607c4645806b0aa2020403d803d0d5101de010801b009e05bc749800d005601bc0ab80ab01fe1cac8ed810b02fe05b4126825f00a607c4046807680df006c0ab80ab005603fc398806b001a00ec37880410aa2374c7358a7306961ab405f402b81560104091803b001a008443d814920221544801802b017d013e03580ab008200ec00d8157009e03445dd872b23ea1b9c8ed806f1f661b74271406f808200ec068806b009e02ac091801b02ae2eec39591db02160614373805303e20034010806f010a01de04084130b4101be020800900863792035c0ab001a00ec00d8157004201ac068805303e22ce459e806f087e16847d9406f808202ac00d815717761cac8fa805303e203943a5406b801a168c055803b0036055c01085511d2605bc64580e102660acc048808b167207c432180538e5a0102006c0ab00de003400a837e8097012c0e18ab8801b008400d816f1d26154403780410156048c0ab8bbb0e56476c085817f02aa093412f804b25f207c419686e9002a00cc029806d03f638948ca8043011a00348898a25062601aa037c03b060e00ec05d80c71fcd006e06f803b003602ec07580f88037030c01d80df010e3dec07e80770256035c020812300ce3f3c189811107ca19dc03781fb05c6006c3db41118082019c7e78313024607d4363801b83ca0ffc1d4801a81fb021c061803b014e3f9a07dc601000503e606f808706fd037e04380df01ba138a06fc0dd0186021c06f805b1939037e020855100ce00ac7d940c3810e030c33a80dd82420de401380dc8187021c04e40bb8aba4062043c55109ca05440a9824d010e0b542a8811f0342030c0458551023e40ec05d806d232d030e04580d90aa2047c02085590176151c183832d0f1e0234889807d07fe2a748a3805b00ce04c205dc0d90aa2047c01080411916168c09982b30c860dbc1c38091015201f459c812307fe07c432080ba811703642a8811f004201040198ff71f1a322c099812305660dbc1c3809100fa2ce41ff81f10c8242fa043c55102a609340a8817f023e008474980410b5e097c05581a5037606fc0de80871fee48ac19681231cfe1bec3748041004215b46fc8043005e002442d800d073a086404540878042154408f8e9302a213940bf85af0156054c126825f037606fc0de80df008203e491580c303ca021c0108ead0276257207cc55109ca0084749806500b616642cd89150276408a043c0410aa2021c19640c3804215b42a880c30b32166c48a813b0eed037e0208551060e00cc029832d00da3894043c0410246042c39a922d17761bec374922b03c200842b68043039e00bc088800910b60e740438591036103761bc80be81a33f9c2ad903a817f190c7fb40778a7602fc7f04073844208aa025ca7d15562ae2010c55100ee047c010805b00e63fda010c0d100e6008402540d180e601dc2a8811f0bed01ce039804100ee012c2a880d1065a0374387812100ae03ea039c0df0aa6010403b804b0aa2034419680dd0e1e01cc0908129099611d489f90b5014a0b8c0f2913c81bf037c020807700961544068832d01ba1c3c09080fa81bf037c025812100ae056206fc04100ee012c2a880d1065a037438780730242132c23a80a501f644cc093913081bb01cc03380d10096048403b80410aa2037407c8119099611d406f90bd014a2f7c17140f980e6019c2bf80dd80e6019c02581210aa60374796805721890376039806701a2012c090807700821544265847501be431405282e303ca45c2039c04b024201cc4e940d18096048450b40778096130c1bc807680970cec06e8551023e03e406880f90aa2047c06e804a81f3154408f80dd01f23fbc07c8551023e03742aa8ff481f3059c1be40dd86fa005407c8fb680ff4864477859880c719dc32585fa80831bd40208551023e345c09b812501fa056c03380ab008234ec2a9855119f635ec6a58d591916132c547832f027611d42be84831576360c56788ab072a35d40fd83210d5203741b483dd01660474031854b193201fa0adcbc71a7503f607e8d84826f04dc092406b80d645320acc1691e9904de69d86f519f6016c2d18d6e824b03f46b285591b09047e092800481fb010408f8137000a03f405541378aa2031c092ca6d0005047e00a8d0881fb0054063cff700b6015c063902281f315540368f8a81a3155425b404181a2) (ReplayFast.packedGroup 6 0x16bc0468b38805f00dc90b80330dee47d41bb80b70fb21a2405d802f015e12ac186848901de2e6c3e3408b821202aa03fd2170f06313400b407781aa02a2031c061002d00e671d83b91c850066027850300ee055200bc0c70716032400b80190ad202a469d40198192013c09080c700c604b400c803880c71a2c00b80c9009e0484063806300320592031c0c9009e04840514017809e0324090801700c62ee406484cb00c6005c027812100ae07e2031c017019215a40548d4a802f03242b4804f0242031c00c801702264aac00dc03323ea2a3c356847506de0d2c17c8809011d005e02780c9024215a406380191576005c2e385c30161005e0648569014a11d4233845b0b9e031c0278121006600dc8fa878307520fdc1ff82f906de2c0400b801b012e0a64543836d12aa13c403f851100c5006e0278121027e144c0858434802f013c0908105099a022c00b85370a2610d2003c04f0036001c399924f2472074452140c9a19a013c06481091ac9034e04f804e81930e2c06340a98152013a063c0ab01c6019c6ac80c58212013a060c3770f221e7c04387d900fa16d406240b19b121b6c6bc40a981060b9401940978ad2013c090817d052d022e0278121020a0fca03fc569009e04842e7811502c60d2c543909105d501de0bf803c809f00ec3ee902300ce013c80840598b6a02ec38382ba809f3fdc06085872076171c02c90372006173c0279019019a374a035c44b011501660279019018e40ec2dc80370f06345c80180b11ba5013e02c804f00d6168c08d406b80b2034c1bc903b00d6171c7fb406b81a64a3401b805900ce013c069856900d6015c76c870f19d101ae6e48ff51fda03b468640598192034c811404f8192034c81180a901a6013c03f813b2505013e06983792076171c2b480370f06013c0ab809702a6173c09d829704f6255415e404f80ce013c06983792076171c042881f0ad201ac07c81df206e029402c85130896119c08a8537036a2c041d881d300ee15e208ac5cf07de17f421e83de809f034c02740f983ca01aa054c0d31fed025e069903700fe0de481d85b902ae045c1a5835f011e0f9404b83df07c2103c222409782ae045c06980f906c215a40a88153053e02a404b85990b5606847fb80570b463b8207cc157022e02a408a80f90a4d045e08b828e81f315a40a9836101f20c8a08ac56902a61a5c08b812f06be0b642cc40a98a0a045438480a8822f2c042b481510546054a08ac4670472498a054c50f01a60de481d90370b7201fc15a81770a6e116c0da80ab05862c041d886310b3a055c03580d3206e07941bc903b0b72019c7f980a91fd901fe06990371ec60de481d85b90ad2021c3998feb03ca015c0818ed702ae01943568a8f1d2605440a9891500fe0a7c2d184b481a715a408f40c98fba0f0c01340bd86a602f203fc56900fd00a62df802881472ee42a7403982260452005c00b0071024600184b28113034c00440198ad21c02008c5e101050006000805b0111000607580190a1e157c08b8011011200041bc8af7019241f4644836f00de3452044c0190a1e045c0758ff6802303ac048811d00210066075803b00320bb408e8ff6803300ec00c837901d602440008feb04ca3fca00cc03b0112024400a8a910031024608c8fec8113022401d8ff700b600ec044800117ea0d2c57b836f01924b7c80f4001a0320474000864f0126016c6e78851066617542de80611cd5000680c806500b602ac00090230abe175407480a3090e03348014001812240dc0008b431ffd024608e85bd03ca04941a98091203e1754066400180020f941a982eb01ae1dfc22591ef11e208d412980dd1fcd0496035815702be13947ee411d823a0f540338026823b047408c403586a600d208ec065022d04667b28ffd00b6402c1bc8c190b0e40641f28fdf0232078c6e6411983ca14cc81b4117871a000a088caaf02e61cda085c5630d421532084c123018503f62da839100f214743ba409b957e05ac04d40f9876e16b42b182d881e716f42e3903716863fa203bc68500ed00761bb802c8013002400e40f18012053a05bc009016d03b6004813881cb002408b40e180120d3206fc00901e500b6004802c80c3002403040dd80120fd206dc0090799035e004865e81a700241c740d180124c02066c0090e49030e00481b6817f002436440ad801202b205ec00904c502ee0049214817300248ff40af80121942054c0090171027e00483fc813b00248f8409180121d02047c00916c9022e0049220810f00243ef408580121f6a041c0090dad020600491ec80fb002419c4077801219a203ac009028901be004839680db2d5c0b08a1880d7002459540538012191a027c38b1ec9010e0048ba28083002491d403d80122be201bc00909fd00d600492a680670024579403182460d4444f831305ce0e843be81d125ed00ae01080bc800b3a0400480051cda02ac0eb8ce08043001401040239d12337c44f8ea6804303ac735401b80121792008c0671fe100360188fde8013004401080150012006c0198009001a0e4a010c00d0012006c2c68f32803700440368f8d002201b400a8e98802300447fb8011001a0422008c551023e0024006801b0022131a00dc00d001203b2008c0570139002600d8009001a036c03a40098036008c00680410aa2)) (q (ReplayFast.packedGroup 6 0x2fc67540038076015c0008003002a10246cc8023010d000e01d800100ae0fa4001903b1ebe07ec05f8d008007000402b803b000602846cc40038002015c0148f56800302ac00180050002019c33b857507ca0fdc225847508ee00347009107016a442a006c0671c32035c8a480b52299000e00180050002019c00680171ffa011c0508e00802f019c7c9400d8156000c002800100ce00346e68e1d002a00a470f400d80060014000806700461e7c3c280171832006400680670b9e01a41d4809508ea2df4014914c803340ec0678743245a006200bc06707ee00361578086800b000400380671ee2377c82b80fb1fbe00342e3800520ea07ec05f8d1e800b001c03386770aea0f94225847501ae41a2000c0ab002e007406181230002001c68e4001802e001c00e80a7000211d42ba818f006e006c3c787830a160f8c00f83e08003007400080c3020e048c00b8007014e05fc01080051a4100860038142800b030c0918081010a1e6c3ab802106a602bc05d836f004a03c453e8004804b02e42258353017607940ee8235145a0092010c007197d007600b803b000e3f9a00bc0650076005c055801d0afa310481d80a11ba50076000803b002e05fc05580211cd6406400e80c100471ccc36c885f03a6037200ece6b197a00746e5402194fa00841b79037066616f40f2903b00e2372c0378cbc802f0004003801700560ccc2d1831d02fe29f41b780c30246041c011802d0b8e076c0ea80991ca100b606c80370f1e0be41ff889300be359c03580b2804716f40f28023010d00ae0c280ab00563ab4061808703ca041c011c7330eb6040c09e81dc802f00040bf80170043068c2e7861714fa2ae4273865a802f00040c280ab01d6030c0918ce5014232e2000c0010042000400b8007014e050c65f8d1d007a07ec69685d30aea033423a8d20804302240ed81d923be01d2000c0170076001c0558d0b000e00841bc8001168640640369037138e0502010c2172075005e045803b000e005c0798dc71fba0c4c01a80e52031005e045803b002e01141bc90190002306423b90011b962ef41ac8020802f085c00b401980ce3d946e68875206e173c0348ffd012a11d480c4017802e01d43a291db007640ec08781d90139005e11f8017007640ea00bc1db0111001e0638017000e037c0179137009e005c0558015018e00bc0038377009a00b408980af1999001e0038e7f000e00bc75685cf002e006401180cd1b25008e0038e888033001c0178ead0032013c0558015026a171c36d81d503b201447524019818e005c285801900460184018805d018e00e400b4031806219dc1f28019002e031c01183770aea112c03e8797241247f485740238ac6001c73f80ab009e005475880c7002e171c0114019800e00642b1850b018e013c0558015002e00fc8e185c700c100fe2b190e8806300fc018850b000e031c00b80611cfd00fe02780ab002a3092018c563000e031c02780ab002a005c0188135007e2ee401cc35100b100c6018850b018e005c0308eae8063158c2858503005e013c0558015020a00c4756807f03be0fdc03485ff03fa0a0c08840318a16018c06340198ac63a9a003c04f0156005400b804d0032001c01880390a16158c01f80cd1c8100fe2e385c3238d00e6055804d000e013c00a803f02fe012c06c82810b5e00e4046815300f6055c0f8874b1b06170c01e4039809e02ac00a804d000e00fc0a3817f052e16bc06c8091011a01cc03d83d903e201a40d9803c80630064003804d009e005c06380ab006200bc01c85cf1b0100e60278017018e02ac0188d830b86033466540078032005c33b83e50aea112c06b804d0156031c2e98007005e005c02783f7199a00c401c4019809a00bc055804f0032158c02e80770cee0fdc8988d4d015a383203bc04d00ba013c05580771c1e330c0fd80be80ef013400c856300ba013c055912f015a352a00cc04d0032017602780ab002a2db43458bb88033013402780ab002a01742e783f7075201a401f804b01b20a042d781eb011a0f6459c81f1044e00642fe404b802e0c9c2c7403f82a20554506804b007d0176055804d005e03146a6404da15e00bc02780c721e20fdc33b85cf0156005469d8c2500a500be01780ab0bb2013c00a801700ba0c5c33b857507ca112c09680d70099017600b804f064e0174195802f0156031c00a80770152035485740779a6235042948cc080bb02ac047802f0bb2013c00a801700ba0c5c05e804c80bb02ac0478093005e031c0278015002e0f0c01b8783242e0dec03b8b451a822d1c66080af017201741ba8371089e1372047c02f015617640278015011e052c6f68d31015a02a42b190ac811f013c01780c7002e174c047803300c247d48ed8e79012e01040b8810c811f176402780ab002a04b2017c0ab018e005c19385bd03ca020c916802f011e174c0308057065602ac0808097809e1074454408f815616f40f2807f005e013c041922d01ee353a03fc083245a02143ab804f03f6040c01e81dd02ae05fc11a814c805f16f4017850b0ac6005c066803700fe3902017c5bd015603e40ab804f010648b40f280f7018e034c00b8327006e1e0c1bd815102a6015c032817f046a0cac1288247005e174c07480cd1c7100be02780c70066476c0bf810f03e2005c1e1802f19c6) (q (ReplayFast.packedGroup 4 0x45f410d8448801f000400180ab000a012400780a90a0e03846f9400f8002000c00280ab0092013c00a80fd072201e486b821b06a203d404d40038716007400c8313009e048c00d8a0f00de2b7c3c38791091a1b94916924f001e03dc07f810d0862084c2ee826903a2000a00dc04f003a00640108313003e0b9c24680330e5603dc2ee81230466003c37486e50e761e1c5a4810d05ee0a44107860d03a21094258801a80430c4c02781230ef1007e09183130efa1e143c191f50dce476c399803705ee003c08680f701fe177421284b1042618340e88269080e1e4c0f4401d80320c4c027838b0d8e162c09180d10e9e1e243be84b10dce476c0078b49021a10ac10982910c1a074400dc40703fe1d943de401986260064068801906260f4c4574019879e0c4c1e48042802f02ac1d58001004e003482480c30246348a006cff700b60004811400786a606bc06d40058e4600048a9400383d20fb4370875e8003000c0008009000e413a001c03b1fee000602b80010006019c7934003800e0c7401d805700023b8402b800101961b540008057019600ec001806506560014003809f001a14d4789805501d2158478a400d80ae000400185d300a633ea002c5d3000e3b4c77480cb0d7e014c67540038076015c000800700063bdc76981fb0b86) (ReplayFast.packedGroup 3 0x156001400381090012001c00180ab000200340058d73010e1b640678cc8801b016c003400981d60012003c0050012000a002c03b0019000e0028003215d001600088430007000c69d800300022f1a001c017001e0044003804f01560054001800f018a37fc11b8df680070004055804f002a000c002856301fa02a2008c017001e013c05580150cf2013c091800f01060104916817f01fe055c90c80a90ac6016c86580ad1be1003e000800f0ad202ac054804f002a039a007c0ab001e142c2da80a8801f000402780ab024600540018005001e004c86380bf002207940fd81f122f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33152 : (runProg 6 (evenMask 217) (s33152,get4 s33152 0) p33152).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 58] [63] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6331 := (m.poolC false [12, 53] [63] 0 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6335 := (m.poolC false [12, 54] [63] 0 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6511 := (m.poolC false [24, 51] [63] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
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
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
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
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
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
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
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
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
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
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h55 h66 h74 h75 h89 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u68 := (R u74 (R u66 (R u65 Z63 65) 66) 74)
  have u70 := (R u74 (R u66 (R u65 Z66 65) 66) 74)
  have u82 := (R u74 (R u66 (R u65 Z69 65) 66) 74)
  have u98 := (R u74 (R u66 (R u65 Z70 65) 66) 74)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s33152 := ⟨⟨⟨⟨⟨⟨Z158,Z3843,(R Z7592 u98 98),Z158⟩,⟨(R Z1385 u11 11),Z5432,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2203,(R (R (R Z6388 u55 55) u82 82) u119 119),Z2203,Z2203⟩,⟨Z2998,(R (R Z6992 u70 70) u98 98),Z2998,Z2998⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z4866,Z7664,(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u96 Z1559 96),Z5665,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2345,Z6636,Z2345,Z2345⟩,⟨Z3156,(R Z7125 u89 89),Z3156,Z3156⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5136,(R Z7735 u98 98),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1808,Z5809,Z1808,Z1808⟩,⟨(R u113 Z2506 113),(R Z6792 u68 68),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3395,(R Z7438 u89 89),Z3395,Z3395⟩⟩,⟨⟨Z1149,Z5293,Z7803,Z1149⟩,⟨Z2007,(R Z6066 u70 70),Z2007,Z2007⟩,⟨(R Z2757 u50 50),(R (R (R Z6878 u55 55) u68 68) u119 119),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3637,(R (R (R Z7512 u82 82) u89 89) u98 98),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z300,Z3873,Z7613,Z300⟩,⟨(R u96 Z1440 96),Z5478,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u75 Z2235 75),Z6476,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3035,(R Z7009 u70 70),Z3035,Z3035⟩⟩,⟨⟨(R u9 Z630 9),Z4942,Z7686,(R u9 Z630 9)⟩,⟨(R u96 Z1601 96),Z5703,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2386 112),Z6684,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3202,Z7157,Z3202,Z3202⟩⟩,⟨⟨Z991,Z5172,(R Z7751 u98 98),Z991⟩,⟨(R (R Z1866 u68 68) u98 98),Z5858,(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨(R u113 Z2617 113),(R Z6821 u68 68),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3462,Z7454,Z3462,Z3462⟩⟩,⟨⟨(R Z1199 u119 119),Z5332,(R (R Z7819 u55 55) u119 119),(R Z1199 u119 119)⟩,⟨(R u48 Z2039 48),Z6110,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2786,(R Z6937 u70 70),Z2786,Z2786⟩,⟨Z3675,(R Z7531 u82 82),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z353,Z4750,Z7632,Z353⟩,⟨Z1485,Z5539,Z1485,Z1485⟩,⟨(R u112 Z2279 112),(R Z6528 u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3081,(R (R (R Z7027 u55 55) u70 70) u119 119),Z3081,Z3081⟩⟩,⟨⟨(R Z694 u10 10),Z5053,(R Z7702 u89 89),(R Z694 u10 10)⟩,⟨(R u32 Z1642 32),Z5745,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2430 112),(R (R (R Z6720 u68 68) u70 70) u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3264,(R Z7402 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5200,Z7769,(R (R Z1065 u5 5) u17 17)⟩,⟨(R Z1918 u97 97),(R Z5960 u68 68),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2673,(R (R Z6838 u68 68) u89 89),Z2673,Z2673⟩,⟨Z3515,Z7473,Z3515,Z3515⟩⟩,⟨⟨(R u96 Z1238 96),Z5370,(R (R Z7843 u55 55) u119 119),(R u96 Z1238 96)⟩,⟨Z2079,(R Z6294 u82 82),Z2079,Z2079⟩,⟨(R u49 Z2907 49),(R (R (R (R Z6955 u55 55) u70 70) u82 82) u119 119),(R u49 Z2907 49),(R u49 Z2907 49)⟩,⟨Z3735,(R Z7547 u82 82),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u74 Z497 74),Z4804,(R (R (R Z7648 u55 55) u98 98) u119 119),(R u74 Z497 74)⟩,⟨(R u32 Z1520 32),Z5576,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2329,Z6573,Z2329,Z2329⟩,⟨Z3120,(R (R Z7084 u82 82) u89 89),Z3120,Z3120⟩⟩,⟨⟨(R u75 Z767 75),Z5080,(R Z7718 u89 89),(R u75 Z767 75)⟩,⟨(R u96 Z1658 96),Z5771,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2473 112),(R Z6745 u68 68),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3337,(R (R Z7419 u55 55) u119 119),Z3337,Z3337⟩⟩,⟨⟨Z1102,Z5263,(R (R Z7787 u55 55) u119 119),Z1102⟩,⟨Z1958,(R (R (R Z6016 u55 55) u68 68) u119 119),Z1958,Z1958⟩,⟨(R u113 Z2713 113),(R Z6857 u68 68),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3572,(R (R Z7490 u82 82) u89 89),Z3572,Z3572⟩⟩,⟨⟨Z1309,Z5396,Z1309,Z1309⟩,⟨(R (R Z2134 u73 73) u97 97),(R (R Z6335 u55 55) u119 119),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2959,(R Z6974 u70 70),Z2959,Z2959⟩,⟨Z3793,Z7570,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3850,(R Z7596 u98 98),(R (R Z162 u2 2) u3 3)⟩,⟨Z1404,Z5455,Z1404,Z1404⟩,⟨(R Z2214 u11 11),(R Z6410 u98 98),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3006,(R (R Z6996 u70 70) u98 98),Z3006,Z3006⟩⟩,⟨⟨(R Z590 u11 11),Z4885,(R (R Z7669 u55 55) u119 119),(R Z590 u11 11)⟩,⟨(R u32 Z1573 32),Z5678,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2350 48),Z6643,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3164,(R (R (R Z7133 u55 55) u98 98) u119 119),Z3164,Z3164⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5147,(R Z7739 u98 98),(R (R Z957 u3 3) u17 17)⟩,⟨(R (R Z1817 u67 67) u97 97),Z5816,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u113 Z2512 113),(R (R (R (R Z6802 u55 55) u68 68) u82 82) u119 119),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3432,(R Z7442 u89 89),Z3432,Z3432⟩⟩,⟨⟨(R Z1172 u55 55),Z5299,Z7807,(R Z1172 u55 55)⟩,⟨Z2018,(R Z6074 u70 70),Z2018,Z2018⟩,⟨Z2774,(R Z6883 u68 68),Z2774,Z2774⟩,⟨Z3644,(R (R Z7516 u82 82) u89 89),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z320,Z3877,Z7617,Z320⟩,⟨(R u96 Z1450 96),Z5501,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2248 48),(R (R Z6496 u89 89) u98 98),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3046,(R Z7014 u70 70),Z3046,Z3046⟩⟩,⟨⟨Z647,Z4957,(R (R Z7690 u89 89) u98 98),Z647⟩,⟨(R u96 Z1605 96),Z5707,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2401,(R (R Z6698 u55 55) u119 119),Z2401,Z2401⟩,⟨Z3210,Z7165,Z3210,Z3210⟩⟩,⟨⟨Z1002,Z5181,(R (R (R Z7755 u55 55) u98 98) u119 119),Z1002⟩,⟨Z1873,Z5866,Z1873,Z1873⟩,⟨Z2646,(R (R (R Z6825 u55 55) u68 68) u119 119),Z2646,Z2646⟩,⟨Z3488,Z7458,Z3488,Z3488⟩⟩,⟨⟨(R u32 Z1209 32),Z5338,Z7824,(R u32 Z1209 32)⟩,⟨(R u48 Z2047 48),(R Z6130 u98 98),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2866,(R Z6941 u70 70),Z2866,Z2866⟩,⟨Z3704,(R (R (R Z7535 u55 55) u82 82) u119 119),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z377,Z4764,(R Z7636 u89 89),Z377⟩,⟨Z1501,Z5547,Z1501,Z1501⟩,⟨(R u112 Z2287 112),(R Z6540 u98 98),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3101,(R (R (R Z7031 u55 55) u70 70) u119 119),Z3101,Z3101⟩⟩,⟨⟨(R u74 Z704 74),Z5061,(R Z7706 u89 89),(R u74 Z704 74)⟩,⟨(R u96 Z1646 96),Z5750,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2434 112),(R (R Z6724 u68 68) u70 70),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7406 u82 82),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1077,Z5204,Z7773,Z1077⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z5990 u68 68) u98 98),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2677,(R (R Z6843 u68 68) u98 98),Z2677,Z2677⟩,⟨Z3524,Z7477,Z3524,Z3524⟩⟩,⟨⟨(R u96 Z1245 96),Z5374,(R (R Z7850 u55 55) u119 119),(R u96 Z1245 96)⟩,⟨(R u9 Z2087 9),(R Z6310 u98 98),(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨(R u49 Z2913 49),(R (R Z6960 u70 70) u89 89),(R u49 Z2913 49),(R u49 Z2913 49)⟩,⟨Z3759,(R Z7551 u82 82),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u74 (R u66 Z502 66) 74),Z4828,Z7652,(R u74 (R u66 Z502 66) 74)⟩,⟨(R u32 Z1530 32),Z5586,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2333,Z6580,Z2333,Z2333⟩,⟨Z3130,(R Z7094 u82 82),Z3130,Z3130⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5086,(R (R (R Z7723 u55 55) u89 89) u119 119),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5777,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2477 112),(R Z6780 u68 68),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3357,(R Z7424 u98 98),Z3357,Z3357⟩⟩,⟨⟨Z1112,Z5269,(R (R Z7791 u55 55) u119 119),Z1112⟩,⟨(R Z1974 u70 70),(R Z6032 u70 70),(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨(R u113 Z2726 113),(R Z6862 u68 68),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3591,(R (R (R Z7497 u55 55) u82 82) u119 119),Z3591,Z3591⟩⟩,⟨⟨(R Z1330 u10 10),Z5402,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2150,Z6342,Z2150,Z2150⟩,⟨(R Z2970 u50 50),(R Z6980 u70 70),(R Z2970 u50 50),(R Z2970 u50 50)⟩,⟨Z3810,Z7577,Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨Z261,Z3859,(R (R Z7601 u55 55) u119 119),Z261⟩,⟨(R u32 Z1418 32),Z5460,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2223,Z6448,Z2223,Z2223⟩,⟨(R Z3020 u51 51),(R Z7001 u70 70),(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨(R u75 Z601 75),Z4900,Z7673,(R u75 Z601 75)⟩,⟨(R u32 Z1577 32),Z5684,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2361 48),Z6652,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3176,(R (R Z7141 u55 55) u119 119),Z3176,Z3176⟩⟩,⟨⟨Z967,Z5155,(R Z7743 u98 98),Z967⟩,⟨Z1821,Z5832,Z1821,Z1821⟩,⟨(R u113 Z2550 113),(R Z6809 u68 68),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3437,(R Z7446 u98 98),Z3437,Z3437⟩⟩,⟨⟨Z1185,Z5304,Z7811,Z1185⟩,⟨(R Z2026 u119 119),(R Z6084 u70 70),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z2778,(R Z6894 u70 70),Z2778,Z2778⟩,⟨Z3651,(R (R Z7520 u82 82) u89 89),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3881,Z7621,(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1457 96),Z5522,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2255 48),(R Z6511 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3050,(R (R (R Z7018 u55 55) u70 70) u119 119),Z3050,Z3050⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5002,(R (R Z7694 u89 89) u98 98),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1628 32),Z5714,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2406 48),Z6706,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R Z3235 u55 55),(R (R Z7169 u55 55) u119 119),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z1022,Z5185,(R Z7760 u98 98),Z1022⟩,⟨(R Z1892 u33 33),Z5870,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R (R Z6829 u68 68) u89 89) u98 98),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3495,Z7462,Z3495,Z3495⟩⟩,⟨⟨(R u32 Z1216 32),Z5356,(R (R Z7829 u55 55) u119 119),(R u32 Z1216 32)⟩,⟨(R u112 Z2064 112),Z6144,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2891 u119 119),(R (R Z6947 u70 70) u82 82),(R Z2891 u119 119),(R Z2891 u119 119)⟩,⟨Z3712,(R Z7539 u82 82),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R Z403 u70 70),Z4774,(R Z7640 u89 89),(R Z403 u70 70)⟩,⟨Z1508,Z5562,Z1508,Z1508⟩,⟨Z2312,(R Z6548 u98 98),Z2312,Z2312⟩,⟨Z3106,(R Z7035 u70 70),Z3106,Z3106⟩⟩,⟨⟨Z738,Z5066,(R Z7710 u89 89),Z738⟩,⟨(R u96 Z1650 96),Z5757,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2456 48),(R Z6733 u68 68),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7410 u82 82),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5225,Z7777,(R (R Z1091 u69 69) u81 81)⟩,⟨Z1930,(R Z6000 u68 68),Z1930,Z1930⟩,⟨Z2681,(R (R Z6847 u68 68) u98 98),Z2681,Z2681⟩,⟨Z3536,Z7481,Z3536,Z3536⟩⟩,⟨⟨Z1258,Z5380,Z1258,Z1258⟩,⟨(R u9 Z2096 9),Z6323,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨(R u113 Z2930 113),(R Z6966 u70 70),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3763,(R Z7559 u82 82),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u74 (R Z508 u73 73) 74),Z4849,(R (R Z7656 u55 55) u119 119),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1534 32),Z5624,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2337,Z6600,Z2337,Z2337⟩,⟨Z3141,(R Z7107 u89 89),Z3141,Z3141⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5105,(R (R (R Z7727 u55 55) u89 89) u119 119),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5784,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2481 112),(R Z6784 u68 68),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3378,Z7429,Z3378,Z3378⟩⟩,⟨⟨Z1130,Z5274,Z7795,Z1130⟩,⟨Z1978,(R Z6050 u70 70),Z1978,Z1978⟩,⟨Z2743,(R Z6866 u68 68),Z2743,Z2743⟩,⟨Z3616,(R Z7503 u82 82),Z3616,Z3616⟩⟩,⟨⟨Z1360,Z5410,Z1360,Z1360⟩,⟨(R u74 Z2166 74),(R (R Z6359 u82 82) u89 89),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2986,(R (R Z6984 u70 70) u89 89),Z2986,Z2986⟩,⟨Z3826,(R Z7581 u89 89),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3866,(R (R Z7608 u55 55) u119 119),(R (R Z268 u2 2) u5 5)⟩,⟨(R u32 Z1425 32),Z5464,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2229,Z6460,Z2229,Z2229⟩,⟨Z3031,(R (R (R Z7005 u55 55) u70 70) u119 119),Z3031,Z3031⟩⟩,⟨⟨Z622,Z4917,Z7679,Z622⟩,⟨(R u32 Z1581 32),Z5691,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2376 112),Z6668,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3184,Z7151,Z3184,Z3184⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5165,(R Z7747 u98 98),(R (R Z986 u67 67) u81 81)⟩,⟨Z1843,Z5841,Z1843,Z1843⟩,⟨(R u113 Z2604 113),(R Z6817 u68 68),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3455,(R Z7450 u98 98),Z3455,Z3455⟩⟩,⟨⟨Z1195,Z5309,Z7815,Z1195⟩,⟨Z2030,(R Z6094 u70 70),Z2030,Z2030⟩,⟨Z2782,(R Z6933 u70 70),Z2782,Z2782⟩,⟨Z3663,(R (R Z7526 u82 82) u98 98),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z3885,(R (R Z7628 u55 55) u119 119),(R (R Z348 u67 67) u69 69)⟩,⟨Z1480,Z5529,Z1480,Z1480⟩,⟨(R u112 Z2269 112),(R (R (R Z6518 u55 55) u89 89) u119 119),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3066,(R (R (R Z7023 u55 55) u70 70) u119 119),Z3066,Z3066⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5016,(R Z7698 u89 89),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1636 32),Z5724,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2410 48),(R (R Z6713 u68 68) u70 70),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3253,(R Z7398 u82 82),Z3253,Z3253⟩⟩,⟨⟨(R (R Z1041 u68 68) u82 82),Z5191,(R (R (R Z7765 u55 55) u98 98) u119 119),(R (R Z1041 u68 68) u82 82)⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z5938 u55 55) u119 119),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2669,(R (R Z6834 u68 68) u89 89),Z2669,Z2669⟩,⟨Z3501,Z7469,Z3501,Z3501⟩⟩,⟨⟨(R u96 Z1229 96),Z5362,Z7836,(R u96 Z1229 96)⟩,⟨(R u112 Z2071 112),(R (R Z6154 u55 55) u119 119),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u49 Z2898 49),(R (R Z6951 u70 70) u82 82),(R u49 Z2898 49),(R u49 Z2898 49)⟩,⟨Z3719,(R Z7543 u82 82),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u9 (R u1 Z424 1) 9),Z4791,(R Z7644 u98 98),(R u9 (R u1 Z424 1) 9)⟩,⟨(R Z1515 u89 89),Z5570,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2319,(R Z6560 u98 98),Z2319,Z2319⟩,⟨Z3113,Z7075,Z3113,Z3113⟩⟩,⟨⟨(R u75 Z761 75),Z5071,(R (R (R Z7714 u55 55) u89 89) u119 119),(R u75 Z761 75)⟩,⟨(R u96 Z1654 96),Z5765,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2465 48),(R Z6741 u68 68),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3328,Z7414,Z3328,Z3328⟩⟩,⟨⟨Z1096,Z5250,Z7781,Z1096⟩,⟨Z1934,(R Z6006 u68 68),Z1934,Z1934⟩,⟨(R u49 Z2698 49),(R (R (R Z6852 u55 55) u68 68) u119 119),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3560,(R (R Z7485 u55 55) u119 119),Z3560,Z3560⟩⟩,⟨⟨(R u9 Z1270 9),Z5391,(R u9 Z1270 9),(R u9 Z1270 9)⟩,⟨Z2110,Z6331,Z2110,Z2110⟩,⟨Z2946,(R Z6970 u70 70),Z2946,Z2946⟩,⟨Z3769,(R (R (R Z7563 u55 55) u82 82) u119 119),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u75 Z557 75),Z4861,Z7660,(R u75 Z557 75)⟩,⟨(R u96 Z1548 96),Z5652,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2341,Z6620,Z2341,Z2341⟩,⟨Z3152,(R (R Z7118 u89 89) u98 98),Z3152,Z3152⟩⟩,⟨⟨Z894,Z5113,(R Z7731 u89 89),Z894⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5788,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2485 112),(R Z6788 u68 68),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3385,Z7433,Z3385,Z3385⟩⟩,⟨⟨(R Z1145 u70 70),Z5287,(R (R Z7799 u55 55) u119 119),(R Z1145 u70 70)⟩,⟨Z1992,(R (R Z6059 u70 70) u89 89),Z1992,Z1992⟩,⟨Z2750,(R Z6873 u68 68),Z2750,Z2750⟩,⟨Z3620,(R Z7507 u82 82),Z3620,Z3620⟩⟩,⟨⟨Z1373,Z5415,Z1373,Z1373⟩,⟨(R u74 Z2178 74),(R Z6368 u82 82),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z2994,(R (R (R (R Z6988 u55 55) u70 70) u89 89) u119 119),Z2994,Z2994⟩,⟨Z3830,(R Z7586 u89 89),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z3847,(R (R (R Z7593 u55 55) u98 98) u119 119),Z159⟩,⟨(R u75 Z1394 75),Z5445,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2206,(R Z6392 u82 82),Z2206,Z2206⟩,⟨Z2999,(R (R Z6993 u70 70) u98 98),Z2999,Z2999⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z4871,Z7665,(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u96 Z1560 96),Z5668,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2346,(R (R Z6638 u55 55) u119 119),Z2346,Z2346⟩,⟨Z3157,(R Z7126 u89 89),Z3157,Z3157⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5137,(R Z7736 u98 98),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1813 u67 67) u97 97),Z5811,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u113 Z2507 113),(R (R (R Z6795 u68 68) u82 82) u89 89),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3397,(R Z7439 u89 89),Z3397,Z3397⟩⟩,⟨⟨Z1159,Z5294,(R (R Z7804 u55 55) u119 119),Z1159⟩,⟨Z2010,(R Z6068 u70 70),Z2010,Z2010⟩,⟨(R Z2759 u50 50),(R (R (R Z6879 u55 55) u68 68) u119 119),(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3639,(R (R Z7513 u82 82) u89 89),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z308,Z3874,(R (R Z7614 u55 55) u119 119),Z308⟩,⟨(R u96 Z1444 96),Z5479,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2236,(R (R Z6480 u55 55) u119 119),Z2236,Z2236⟩,⟨Z3041,(R Z7010 u70 70),Z3041,Z3041⟩⟩,⟨⟨(R u9 Z631 9),Z4948,Z7687,(R u9 Z631 9)⟩,⟨(R u96 Z1602 96),Z5704,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2388 112),Z6688,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3206,Z7161,Z3206,Z3206⟩⟩,⟨⟨Z992,Z5174,(R Z7752 u98 98),Z992⟩,⟨(R Z1869 u68 68),Z5859,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R Z2626 u119 119),(R Z6822 u68 68),(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3463,Z7455,Z3463,Z3463⟩⟩,⟨⟨(R Z1200 u119 119),Z5333,Z7820,(R Z1200 u119 119)⟩,⟨(R u48 Z2041 48),Z6112,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2840,(R Z6938 u70 70),Z2840,Z2840⟩,⟨Z3677,(R Z7532 u82 82),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z354,Z4758,(R (R Z7633 u89 89) u98 98),Z354⟩,⟨Z1486,Z5540,Z1486,Z1486⟩,⟨(R u112 Z2280 112),(R Z6532 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3092,(R Z7028 u70 70),Z3092,Z3092⟩⟩,⟨⟨Z695,Z5055,(R Z7703 u89 89),Z695⟩,⟨(R u96 Z1643 96),Z5746,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2431 112),(R (R (R Z6721 u68 68) u70 70) u98 98),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7403 u82 82),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5201,Z7770,(R (R Z1067 u5 5) u17 17)⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z5970 u68 68),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2674,(R (R Z6839 u68 68) u98 98),Z2674,Z2674⟩,⟨Z3517,Z7474,Z3517,Z3517⟩⟩,⟨⟨(R u96 Z1241 96),Z5371,(R (R Z7845 u55 55) u119 119),(R u96 Z1241 96)⟩,⟨Z2083,Z6302,Z2083,Z2083⟩,⟨(R u49 Z2908 49),(R (R Z6957 u70 70) u82 82),(R u49 Z2908 49),(R u49 Z2908 49)⟩,⟨Z3741,(R (R (R Z7548 u55 55) u82 82) u119 119),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u74 Z498 74),Z4816,(R Z7649 u98 98),(R u74 Z498 74)⟩,⟨(R u32 Z1521 32),Z5581,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2330,Z6575,Z2330,Z2330⟩,⟨Z3121,(R (R Z7085 u82 82) u98 98),Z3121,Z3121⟩⟩,⟨⟨(R u75 Z768 75),Z5081,(R (R (R Z7719 u55 55) u89 89) u119 119),(R u75 Z768 75)⟩,⟨Z1723,Z5772,Z1723,Z1723⟩,⟨(R u112 Z2474 112),(R Z6746 u68 68),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3339,Z7420,Z3339,Z3339⟩⟩,⟨⟨Z1104,Z5266,Z7788,Z1104⟩,⟨(R Z1971 u98 98),(R Z6020 u68 68),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u113 Z2714 113),(R Z6858 u68 68),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3575,(R (R Z7491 u82 82) u98 98),Z3575,Z3575⟩⟩,⟨⟨Z1312,Z5397,Z1312,Z1312⟩,⟨(R (R Z2135 u73 73) u97 97),(R (R Z6336 u55 55) u119 119),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z2962,(R Z6975 u70 70),Z2962,Z2962⟩,⟨Z3794,Z7571,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3852,Z7598,(R (R Z163 u2 2) u3 3)⟩,⟨(R u75 Z1406 75),Z5457,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2217,(R Z6412 u98 98),Z2217,Z2217⟩,⟨Z3009,(R (R (R (R Z6997 u55 55) u70 70) u98 98) u119 119),Z3009,Z3009⟩⟩,⟨⟨(R Z591 u10 10),Z4887,Z7670,(R Z591 u10 10)⟩,⟨(R u32 Z1574 32),Z5679,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2352 48),Z6644,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3165,(R Z7134 u98 98),Z3165,Z3165⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5148,(R Z7740 u98 98),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1818,Z5819,Z1818,Z1818⟩,⟨(R u113 Z2515 113),(R Z6806 u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3433,(R Z7443 u89 89),Z3433,Z3433⟩⟩,⟨⟨Z1175,Z5301,(R (R Z7808 u55 55) u119 119),Z1175⟩,⟨Z2021,(R Z6076 u70 70),Z2021,Z2021⟩,⟨Z2775,(R Z6886 u70 70),Z2775,Z2775⟩,⟨Z3645,(R (R Z7517 u82 82) u89 89),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3878,Z7618,(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1451 96),Z5505,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2249 48),(R Z6504 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3047,(R Z7015 u70 70),Z3047,Z3047⟩⟩,⟨⟨Z648,Z4969,(R (R Z7691 u89 89) u98 98),Z648⟩,⟨(R u96 Z1606 96),Z5708,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2402 48),(R (R Z6700 u55 55) u119 119),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3211,Z7166,Z3211,Z3211⟩⟩,⟨⟨Z1003,Z5182,(R Z7757 u98 98),Z1003⟩,⟨Z1874,Z5867,Z1874,Z1874⟩,⟨Z2647,(R Z6826 u68 68),Z2647,Z2647⟩,⟨Z3489,Z7459,Z3489,Z3489⟩⟩,⟨⟨(R u32 Z1210 32),Z5339,Z7826,(R u32 Z1210 32)⟩,⟨(R u48 Z2050 48),(R Z6132 u98 98),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2879,(R (R (R Z6942 u55 55) u70 70) u119 119),Z2879,Z2879⟩,⟨Z3707,(R Z7536 u82 82),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z378,Z4766,(R Z7637 u89 89),Z378⟩,⟨Z1502,Z5548,Z1502,Z1502⟩,⟨Z2295,(R Z6543 u98 98),Z2295,Z2295⟩,⟨Z3103,(R (R (R Z7032 u55 55) u70 70) u119 119),Z3103,Z3103⟩⟩,⟨⟨Z707,Z5062,(R Z7707 u89 89),Z707⟩,⟨(R u96 Z1647 96),Z5751,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2435 112),(R (R (R (R Z6727 u55 55) u68 68) u70 70) u119 119),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R Z7407 u55 55) u82 82) u119 119),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1083,Z5206,Z7774,Z1083⟩,⟨Z1924,(R (R Z5992 u68 68) u98 98),Z1924,Z1924⟩,⟨Z2678,(R (R (R (R Z6844 u55 55) u68 68) u98 98) u119 119),Z2678,Z2678⟩,⟨Z3525,Z7478,Z3525,Z3525⟩⟩,⟨⟨(R u96 Z1247 96),Z5375,(R (R Z7851 u55 55) u119 119),(R u96 Z1247 96)⟩,⟨Z2089,Z6314,Z2089,Z2089⟩,⟨(R u113 Z2921 113),(R (R Z6961 u70 70) u98 98),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3760,(R (R (R Z7553 u55 55) u82 82) u119 119),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u74 (R u66 Z503 66) 74),Z4839,Z7653,(R u74 (R u66 Z503 66) 74)⟩,⟨(R u32 Z1531 32),Z5597,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2334,Z6584,Z2334,Z2334⟩,⟨Z3133,(R (R Z7103 u55 55) u119 119),Z3133,Z3133⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5087,(R Z7724 u89 89),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5778,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2478 112),(R Z6781 u68 68),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3359,Z7425,Z3359,Z3359⟩⟩,⟨⟨Z1114,Z5271,(R (R Z7792 u55 55) u119 119),Z1114⟩,⟨(R (R Z1975 u70 70) u98 98),(R Z6042 u70 70),(R (R Z1975 u70 70) u98 98),(R (R Z1975 u70 70) u98 98)⟩,⟨(R Z2731 u119 119),(R Z6863 u68 68),(R Z2731 u119 119),(R Z2731 u119 119)⟩,⟨Z3613,(R Z7500 u82 82),Z3613,Z3613⟩⟩,⟨⟨(R u74 Z1349 74),Z5404,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2153,Z6343,Z2153,Z2153⟩,⟨(R Z2971 u50 50),(R Z6981 u70 70),(R Z2971 u50 50),(R Z2971 u50 50)⟩,⟨Z3813,(R (R Z7578 u89 89) u98 98),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨Z262,Z3860,Z7605,Z262⟩,⟨(R u32 Z1419 32),Z5461,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u75 Z2224 75),(R Z6450 u89 89),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R Z3023 u51 51),(R Z7002 u70 70),(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨Z618,Z4903,(R (R Z7674 u55 55) u119 119),Z618⟩,⟨(R u32 Z1578 32),Z5685,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2363 48),Z6656,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3179,Z7147,Z3179,Z3179⟩⟩,⟨⟨Z980,Z5156,(R (R (R Z7744 u55 55) u98 98) u119 119),Z980⟩,⟨Z1822,Z5833,Z1822,Z1822⟩,⟨(R u113 Z2553 113),(R Z6810 u68 68),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3439,(R Z7447 u98 98),Z3439,Z3439⟩⟩,⟨⟨Z1186,Z5305,(R (R Z7812 u55 55) u119 119),Z1186⟩,⟨(R Z2027 u119 119),(R (R (R Z6088 u55 55) u70 70) u119 119),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2779,(R (R (R Z6897 u55 55) u70 70) u119 119),Z2779,Z2779⟩,⟨Z3658,(R (R Z7522 u82 82) u98 98),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z336,Z3882,(R (R Z7623 u55 55) u119 119),Z336⟩,⟨(R u96 Z1458 96),Z5524,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2259 48),(R Z6512 u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3051,(R Z7019 u70 70),Z3051,Z3051⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5007,(R (R Z7695 u89 89) u98 98),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1629 32),Z5715,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2407 48),Z6708,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R Z3236 u55 55),Z7170,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z1024,Z5186,(R Z7761 u98 98),Z1024⟩,⟨(R (R Z1893 u5 5) u33 33),Z5871,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2659,(R (R Z6831 u68 68) u89 89),Z2659,Z2659⟩,⟨Z3496,(R (R Z7464 u55 55) u119 119),Z3496,Z3496⟩⟩,⟨⟨(R u32 Z1218 32),Z5359,Z7830,(R u32 Z1218 32)⟩,⟨(R u112 Z2065 112),Z6146,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2892,(R (R (R Z6948 u70 70) u82 82) u89 89),Z2892,Z2892⟩,⟨Z3713,(R Z7540 u82 82),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R Z404 u68 68),Z4779,(R Z7641 u89 89),(R Z404 u68 68)⟩,⟨Z1512,Z5563,Z1512,Z1512⟩,⟨Z2313,(R Z6552 u98 98),Z2313,Z2313⟩,⟨Z3107,(R Z7036 u70 70),Z3107,Z3107⟩⟩,⟨⟨Z740,Z5067,(R Z7711 u89 89),Z740⟩,⟨(R u96 Z1651 96),Z5759,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2457 48),(R Z6736 u68 68),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3320,Z7411,Z3320,Z3320⟩⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5230,(R (R Z7778 u55 55) u119 119),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1931,(R Z6001 u68 68),Z1931,Z1931⟩,⟨(R u49 Z2686 49),(R Z6848 u68 68),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3553,Z7482,Z3553,Z3553⟩⟩,⟨⟨(R u9 Z1260 9),Z5381,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨(R u9 Z2099 9),Z6324,(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨(R u113 Z2933 113),(R (R (R Z6967 u55 55) u70 70) u119 119),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3764,(R Z7560 u82 82),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u75 Z544 75),Z4854,Z7657,(R u75 Z544 75)⟩,⟨(R u32 Z1535 32),Z5629,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2338,Z6604,Z2338,Z2338⟩,⟨Z3145,(R Z7108 u98 98),Z3145,Z3145⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5107,(R (R (R Z7728 u55 55) u89 89) u119 119),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5785,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2482 112),(R Z6785 u68 68),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3380,(R (R Z7430 u55 55) u119 119),Z3380,Z3380⟩⟩,⟨⟨(R (R Z1142 u70 70) u82 82),Z5275,Z7796,(R (R Z1142 u70 70) u82 82)⟩,⟨Z1984,(R Z6054 u70 70),Z1984,Z1984⟩,⟨Z2744,(R Z6868 u68 68),Z2744,Z2744⟩,⟨Z3617,(R Z7504 u82 82),Z3617,Z3617⟩⟩,⟨⟨Z1364,Z5411,Z1364,Z1364⟩,⟨Z2168,(R (R Z6360 u82 82) u89 89),Z2168,Z2168⟩,⟨Z2988,(R (R Z6985 u70 70) u89 89),Z2988,Z2988⟩,⟨Z3827,(R Z7582 u89 89),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3868,Z7610,(R (R Z269 u2 2) u5 5)⟩,⟨(R u32 Z1426 32),Z5469,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u75 Z2230 75),Z6464,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3032,(R Z7006 u70 70),Z3032,Z3032⟩⟩,⟨⟨(R u9 Z624 9),Z4920,Z7681,(R u9 Z624 9)⟩,⟨(R u32 Z1582 32),Z5692,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2377 112),Z6672,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3189,Z7152,Z3189,Z3189⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5166,(R Z7748 u98 98),(R (R Z988 u67 67) u81 81)⟩,⟨Z1850,Z5848,Z1850,Z1850⟩,⟨(R u113 Z2605 113),(R (R Z6818 u68 68) u89 89),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3456,(R Z7451 u98 98),Z3456,Z3456⟩⟩,⟨⟨(R Z1196 u119 119),Z5312,Z7816,(R Z1196 u119 119)⟩,⟨(R u48 Z2032 48),(R Z6095 u70 70),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2783,(R Z6934 u70 70),Z2783,Z2783⟩,⟨Z3665,(R (R (R (R Z7527 u55 55) u82 82) u98 98) u119 119),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z3886,(R (R Z7629 u55 55) u119 119),(R (R Z349 u67 67) u69 69)⟩,⟨Z1482,Z5530,Z1482,Z1482⟩,⟨(R u112 Z2273 112),(R (R (R Z6519 u55 55) u89 89) u119 119),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3067,(R Z7024 u70 70),Z3067,Z3067⟩⟩,⟨⟨Z671,Z5019,(R Z7699 u89 89),Z671⟩,⟨(R u32 Z1638 32),Z5733,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2411 48),(R (R Z6716 u68 68) u70 70),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3260,(R Z7399 u82 82),Z3260,Z3260⟩⟩,⟨⟨Z1042,Z5192,(R Z7766 u98 98),Z1042⟩,⟨Z1899,(R (R Z5954 u68 68) u70 70),Z1899,Z1899⟩,⟨Z2670,(R (R (R (R Z6835 u55 55) u68 68) u89 89) u119 119),Z2670,Z2670⟩,⟨Z3505,(R (R Z7470 u55 55) u119 119),Z3505,Z3505⟩⟩,⟨⟨(R u96 Z1232 96),Z5363,(R (R Z7839 u55 55) u119 119),(R u96 Z1232 96)⟩,⟨(R u112 Z2073 112),(R (R Z6156 u55 55) u119 119),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u49 Z2901 49),(R (R Z6952 u70 70) u82 82),(R u49 Z2901 49),(R u49 Z2901 49)⟩,⟨Z3722,(R Z7544 u82 82),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u9 (R u1 Z426 1) 9),Z4795,(R Z7645 u98 98),(R u9 (R u1 Z426 1) 9)⟩,⟨Z1516,Z5571,Z1516,Z1516⟩,⟨Z2326,(R Z6562 u98 98),Z2326,Z2326⟩,⟨Z3114,(R (R Z7078 u55 55) u119 119),Z3114,Z3114⟩⟩,⟨⟨(R u75 Z762 75),Z5072,(R Z7715 u89 89),(R u75 Z762 75)⟩,⟨(R u96 Z1655 96),Z5766,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2469 48),(R Z6742 u68 68),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3331,Z7416,Z3331,Z3331⟩⟩,⟨⟨Z1099,Z5251,(R (R Z7783 u55 55) u119 119),Z1099⟩,⟨Z1943,(R Z6008 u68 68),Z1943,Z1943⟩,⟨(R u49 Z2699 49),(R Z6853 u68 68),(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3561,Z7486,Z3561,Z3561⟩⟩,⟨⟨(R u9 Z1273 9),Z5393,(R u9 Z1273 9),(R u9 Z1273 9)⟩,⟨Z2121,Z6332,Z2121,Z2121⟩,⟨Z2950,(R (R Z6971 u70 70) u89 89),Z2950,Z2950⟩,⟨Z3771,(R Z7566 u82 82),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z4863,Z7661,(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u96 Z1549 96),Z5658,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2342,Z6624,Z2342,Z2342⟩,⟨Z3153,(R Z7120 u89 89),Z3153,Z3153⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5131,(R Z7732 u89 89),(R (R Z904 u2 2) u17 17)⟩,⟨Z1796,Z5794,Z1796,Z1796⟩,⟨(R u112 Z2487 112),(R (R (R Z6789 u55 55) u68 68) u119 119),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3388,(R (R Z7434 u89 89) u98 98),Z3388,Z3388⟩⟩,⟨⟨(R (R Z1146 u70 70) u82 82),Z5290,Z7800,(R (R Z1146 u70 70) u82 82)⟩,⟨(R Z2001 u55 55),(R (R Z6060 u70 70) u89 89),(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z2754,(R (R (R Z6874 u55 55) u68 68) u119 119),Z2754,Z2754⟩,⟨Z3632,(R (R (R Z7508 u55 55) u82 82) u119 119),Z3632,Z3632⟩⟩,⟨⟨Z1375,Z5416,Z1375,Z1375⟩,⟨(R u74 Z2181 74),(R Z6376 u82 82),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z2995,(R (R Z6989 u70 70) u89 89),Z2995,Z2995⟩,⟨Z3831,(R Z7587 u89 89),Z3831,Z3831⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,Z3848,(R Z7594 u98 98),Z160⟩,⟨Z1395,Z5452,Z1395,Z1395⟩,⟨(R Z2211 u11 11),(R Z6396 u82 82),(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z3000,(R (R Z6994 u70 70) u98 98),Z3000,Z3000⟩⟩,⟨⟨Z565,Z4875,Z7667,Z565⟩,⟨(R u96 Z1561 96),Z5669,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2347,(R (R Z6640 u55 55) u119 119),Z2347,Z2347⟩,⟨Z3158,(R Z7127 u89 89),Z3158,Z3158⟩⟩,⟨⟨Z936,Z5143,(R (R (R Z7737 u55 55) u98 98) u119 119),Z936⟩,⟨(R (R Z1814 u67 67) u97 97),Z5813,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u113 Z2508 113),(R (R Z6798 u68 68) u82 82),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3399,(R (R (R Z7440 u55 55) u89 89) u119 119),Z3399,Z3399⟩⟩,⟨⟨Z1160,Z5296,Z7805,Z1160⟩,⟨Z2014,(R Z6069 u70 70),Z2014,Z2014⟩,⟨Z2764,(R (R (R Z6880 u55 55) u68 68) u119 119),Z2764,Z2764⟩,⟨Z3641,(R (R Z7514 u82 82) u89 89),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z309,Z3875,Z7615,Z309⟩,⟨(R u96 Z1445 96),Z5480,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2243 48),Z6488,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3043,(R (R (R Z7012 u55 55) u70 70) u119 119),Z3043,Z3043⟩⟩,⟨⟨Z634,Z4950,(R (R Z7688 u89 89) u98 98),Z634⟩,⟨(R u96 Z1603 96),Z5705,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2389 112),(R (R Z6692 u55 55) u119 119),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3207,Z7162,Z3207,Z3207⟩⟩,⟨⟨Z993,Z5177,(R Z7753 u98 98),Z993⟩,⟨(R (R Z1870 u68 68) u98 98),Z5862,(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨Z2628,(R Z6823 u68 68),Z2628,Z2628⟩,⟨Z3465,Z7456,Z3465,Z3465⟩⟩,⟨⟨Z1201,Z5336,Z7822,Z1201⟩,⟨(R u48 Z2044 48),(R Z6116 u82 82),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2864 u55 55),(R Z6939 u70 70),(R Z2864 u55 55),(R Z2864 u55 55)⟩,⟨Z3680,(R Z7533 u82 82),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z356,Z4760,(R Z7634 u89 89),Z356⟩,⟨Z1489,Z5541,Z1489,Z1489⟩,⟨(R u112 Z2285 112),(R Z6534 u98 98),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3094,(R Z7029 u70 70),Z3094,Z3094⟩⟩,⟨⟨(R Z697 u10 10),Z5056,(R Z7704 u89 89),(R Z697 u10 10)⟩,⟨(R u96 Z1644 96),Z5747,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2432 112),(R (R Z6722 u68 68) u70 70),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7404 u82 82),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5202,Z7771,(R (R Z1068 u5 5) u17 17)⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R Z5985 u68 68) u89 89),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2675,(R (R Z6840 u68 68) u98 98),Z2675,Z2675⟩,⟨Z3519,(R (R Z7475 u55 55) u119 119),Z3519,Z3519⟩⟩,⟨⟨(R u96 Z1242 96),Z5372,Z7847,(R u96 Z1242 96)⟩,⟨Z2084,Z6304,Z2084,Z2084⟩,⟨(R u49 Z2910 49),(R (R Z6958 u70 70) u82 82),(R u49 Z2910 49),(R u49 Z2910 49)⟩,⟨Z3756,(R Z7549 u82 82),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u74 (R u66 Z499 66) 74),Z4822,(R Z7650 u98 98),(R u74 (R u66 Z499 66) 74)⟩,⟨(R u32 Z1522 32),Z5582,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2331,Z6576,Z2331,Z2331⟩,⟨Z3125,(R Z7088 u82 82),Z3125,Z3125⟩⟩,⟨⟨Z774,Z5082,(R Z7721 u89 89),Z774⟩,⟨(R (R Z1733 u33 33) u50 50),Z5773,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2475 112),(R Z6747 u68 68),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3351,Z7421,Z3351,Z3351⟩⟩,⟨⟨Z1105,Z5267,Z7789,Z1105⟩,⟨(R (R Z1972 u70 70) u98 98),(R Z6024 u68 68),(R (R Z1972 u70 70) u98 98),(R (R Z1972 u70 70) u98 98)⟩,⟨(R u113 Z2724 113),(R (R (R Z6859 u55 55) u68 68) u119 119),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3579,(R Z7492 u82 82),Z3579,Z3579⟩⟩,⟨⟨Z1316,Z5399,Z1316,Z1316⟩,⟨Z2136,Z6338,Z2136,Z2136⟩,⟨Z2965,(R (R (R Z6978 u55 55) u70 70) u119 119),Z2965,Z2965⟩,⟨Z3799,Z7573,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3854,Z7599,(R (R Z164 u2 2) u3 3)⟩,⟨(R Z1408 u89 89),Z5458,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2218,Z6424,Z2218,Z2218⟩,⟨Z3015,(R (R Z6998 u70 70) u98 98),Z3015,Z3015⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z4892,Z7671,(R u75 (R u74 Z594 74) 75)⟩,⟨(R u32 Z1575 32),Z5680,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2359 48),Z6647,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3168,(R Z7136 u98 98),Z3168,Z3168⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5151,(R Z7741 u98 98),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1819,Z5826,Z1819,Z1819⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z6807 u68 68) u89 89),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨Z3434,(R Z7444 u98 98),Z3434,Z3434⟩⟩,⟨⟨Z1177,Z5302,Z7809,Z1177⟩,⟨(R Z2024 u119 119),(R Z6078 u70 70),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2776,(R (R Z6890 u70 70) u89 89),Z2776,Z2776⟩,⟨Z3647,(R (R (R (R Z7518 u55 55) u82 82) u89 89) u119 119),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3879,(R (R Z7619 u55 55) u119 119),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1452 96),Z5508,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2253 48),(R Z6508 u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3048,(R Z7016 u70 70),Z3048,Z3048⟩⟩,⟨⟨Z654,Z4992,(R (R Z7692 u89 89) u98 98),Z654⟩,⟨(R u96 Z1607 96),Z5712,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2403 48),Z6702,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R Z3232 u55 55),(R (R Z7167 u55 55) u119 119),(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨Z1005,Z5183,(R Z7758 u98 98),Z1005⟩,⟨Z1879,Z5868,Z1879,Z1879⟩,⟨Z2648,(R Z6827 u68 68),Z2648,Z2648⟩,⟨Z3491,Z7460,Z3491,Z3491⟩⟩,⟨⟨(R u32 Z1212 32),Z5352,(R (R Z7827 u55 55) u119 119),(R u32 Z1212 32)⟩,⟨(R u112 Z2058 112),Z6138,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2887 u119 119),(R Z6943 u70 70),(R Z2887 u119 119),(R Z2887 u119 119)⟩,⟨Z3708,(R Z7537 u82 82),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z379,Z4767,(R Z7638 u89 89),Z379⟩,⟨Z1506,Z5549,Z1506,Z1506⟩,⟨Z2300,(R Z6544 u98 98),Z2300,Z2300⟩,⟨Z3104,(R (R (R Z7033 u55 55) u70 70) u119 119),Z3104,Z3104⟩⟩,⟨⟨(R Z721 u70 70),Z5063,(R (R (R Z7708 u55 55) u89 89) u119 119),(R Z721 u70 70)⟩,⟨(R u96 Z1648 96),Z5752,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2436 112),(R (R Z6728 u68 68) u70 70),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7408 u82 82),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5211,Z7775,(R (R Z1089 u69 69) u81 81)⟩,⟨Z1925,(R Z5994 u68 68),Z1925,Z1925⟩,⟨Z2679,(R (R Z6845 u68 68) u98 98),Z2679,Z2679⟩,⟨Z3528,(R (R Z7479 u55 55) u119 119),Z3528,Z3528⟩⟩,⟨⟨Z1255,Z5376,Z7852,Z1255⟩,⟨(R u9 Z2090 9),Z6318,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨(R u113 Z2924 113),(R Z6962 u70 70),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3761,(R Z7556 u82 82),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u74 Z504 74),Z4847,Z7654,(R u74 Z504 74)⟩,⟨(R u32 Z1532 32),Z5603,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2335,(R (R Z6586 u55 55) u119 119),Z2335,Z2335⟩,⟨Z3138,Z7104,Z3138,Z3138⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5091,(R Z7725 u89 89),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1765,Z5781,Z1765,Z1765⟩,⟨(R u112 Z2479 112),(R (R Z6782 u68 68) u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3372,Z7427,Z3372,Z3372⟩⟩,⟨⟨Z1119,Z5272,(R (R Z7793 u55 55) u119 119),Z1119⟩,⟨(R (R Z1976 u70 70) u98 98),(R (R Z6046 u70 70) u82 82),(R (R Z1976 u70 70) u98 98),(R (R Z1976 u70 70) u98 98)⟩,⟨Z2734,(R Z6864 u68 68),Z2734,Z2734⟩,⟨Z3614,(R (R Z7501 u82 82) u89 89),Z3614,Z3614⟩⟩,⟨⟨(R u74 Z1352 74),Z5406,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R Z2159 u10 10),Z6348,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2984,(R (R (R Z6982 u70 70) u89 89) u98 98),Z2984,Z2984⟩,⟨Z3817,(R Z7579 u89 89),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨Z263,Z3861,Z7606,Z263⟩,⟨(R u32 Z1420 32),Z5462,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u75 Z2225 75),(R Z6452 u89 89),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨(R Z3025 u51 51),(R Z7003 u70 70),(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨(R u9 Z619 9),Z4911,Z7675,(R u9 Z619 9)⟩,⟨(R u32 Z1579 32),Z5686,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2364 48),(R (R Z6660 u55 55) u119 119),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3181,(R (R Z7148 u55 55) u119 119),Z3181,Z3181⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5160,(R Z7745 u98 98),(R (R Z983 u67 67) u81 81)⟩,⟨Z1828,Z5836,Z1828,Z1828⟩,⟨(R (R Z2574 u82 82) u98 98),(R Z6811 u68 68),(R (R Z2574 u82 82) u98 98),(R (R Z2574 u82 82) u98 98)⟩,⟨Z3451,(R Z7448 u98 98),Z3451,Z3451⟩⟩,⟨⟨Z1188,Z5306,(R (R Z7813 u55 55) u119 119),Z1188⟩,⟨(R Z2028 u119 119),(R Z6089 u70 70),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2780,(R Z6899 u70 70),Z2780,Z2780⟩,⟨Z3660,(R (R Z7523 u82 82) u98 98),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z346,Z3883,Z7624,Z346⟩,⟨Z1466,Z5525,Z1466,Z1466⟩,⟨(R u48 Z2260 48),(R Z6516 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3052,(R Z7021 u70 70),Z3052,Z3052⟩⟩,⟨⟨(R Z667 u73 73),Z5012,(R (R Z7696 u89 89) u98 98),(R Z667 u73 73)⟩,⟨(R u32 Z1630 32),Z5716,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2408 48),Z6710,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3249,Z7171,Z3249,Z3249⟩⟩,⟨⟨(R (R Z1036 u68 68) u82 82),Z5188,(R Z7762 u98 98),(R (R Z1036 u68 68) u82 82)⟩,⟨(R (R Z1894 u5 5) u33 33),Z5872,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2662,(R (R Z6832 u68 68) u89 89),Z2662,Z2662⟩,⟨Z3498,Z7465,Z3498,Z3498⟩⟩,⟨⟨(R u32 Z1219 32),Z5360,Z7831,(R u32 Z1219 32)⟩,⟨(R u112 Z2067 112),Z6150,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2893,(R (R (R Z6949 u70 70) u82 82) u98 98),Z2893,Z2893⟩,⟨Z3715,(R Z7541 u82 82),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u70 70),Z4780,(R Z7642 u89 89),(R (R Z405 u68 68) u70 70)⟩,⟨(R Z1513 u89 89),Z5564,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨Z2315,(R (R (R Z6554 u55 55) u98 98) u119 119),Z2315,Z2315⟩,⟨Z3108,(R Z7071 u89 89),Z3108,Z3108⟩⟩,⟨⟨(R Z747 u11 11),Z5068,(R Z7712 u89 89),(R Z747 u11 11)⟩,⟨(R u96 Z1652 96),Z5760,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2460 48),(R (R Z6737 u68 68) u89 89),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3322,(R Z7412 u89 89),Z3322,Z3322⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5242,Z7779,(R (R Z1094 u69 69) u81 81)⟩,⟨Z1932,(R Z6003 u68 68),Z1932,Z1932⟩,⟨(R u49 Z2687 49),(R Z6849 u68 68),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3555,(R (R Z7483 u55 55) u119 119),Z3555,Z3555⟩⟩,⟨⟨(R u9 Z1264 9),Z5389,(R u9 Z1264 9),(R u9 Z1264 9)⟩,⟨(R u9 Z2102 9),Z6326,(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨(R u113 Z2936 113),(R Z6968 u70 70),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3765,(R (R (R Z7561 u55 55) u82 82) u119 119),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u75 Z545 75),Z4859,Z7658,(R u75 Z545 75)⟩,⟨(R u96 Z1546 96),Z5635,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2339,Z6608,Z2339,Z2339⟩,⟨Z3147,(R (R Z7114 u55 55) u119 119),Z3147,Z3147⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5108,(R (R (R Z7729 u55 55) u89 89) u119 119),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5786,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2483 112),(R Z6786 u68 68),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3382,Z7431,Z3382,Z3382⟩⟩,⟨⟨(R Z1143 u82 82),Z5280,Z7797,(R Z1143 u82 82)⟩,⟨Z1988,(R (R Z6057 u70 70) u89 89),Z1988,Z1988⟩,⟨Z2748,(R (R (R Z6870 u55 55) u68 68) u119 119),Z2748,Z2748⟩,⟨Z3618,(R Z7505 u82 82),Z3618,Z3618⟩⟩,⟨⟨Z1369,Z5413,Z1369,Z1369⟩,⟨(R u74 Z2169 74),(R (R Z6362 u82 82) u98 98),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2990,(R (R Z6986 u70 70) u89 89),Z2990,Z2990⟩,⟨Z3828,(R Z7583 u89 89),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3869,Z7611,(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1430 32),Z5471,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u75 Z2231 75),Z6468,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3033,(R Z7007 u70 70),Z3033,Z3033⟩⟩,⟨⟨(R u9 Z625 9),Z4927,(R (R Z7682 u55 55) u119 119),(R u9 Z625 9)⟩,⟨(R u96 Z1599 96),Z5699,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2378 112),(R (R Z6676 u55 55) u119 119),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3191,(R (R Z7154 u55 55) u119 119),Z3191,Z3191⟩⟩,⟨⟨Z989,Z5168,(R Z7749 u98 98),Z989⟩,⟨Z1852,Z5849,Z1852,Z1852⟩,⟨(R u113 Z2615 113),(R (R Z6819 u68 68) u98 98),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3458,(R Z7452 u98 98),Z3458,Z3458⟩⟩,⟨⟨(R Z1197 u119 119),Z5328,Z7817,(R Z1197 u119 119)⟩,⟨(R u48 Z2035 48),(R Z6096 u70 70),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2784,(R (R Z6935 u70 70) u89 89),Z2784,Z2784⟩,⟨Z3668,(R (R Z7528 u82 82) u98 98),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4741,Z7630,(R Z350 u69 69)⟩,⟨Z1483,Z5534,Z1483,Z1483⟩,⟨(R u112 Z2274 112),(R (R (R Z6520 u55 55) u89 89) u119 119),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3078,(R Z7025 u70 70),Z3078,Z3078⟩⟩,⟨⟨Z679,Z5020,(R Z7700 u89 89),Z679⟩,⟨(R u32 Z1639 32),Z5743,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2428 112),(R (R Z6718 u68 68) u70 70),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R Z3261 u119 119),(R (R Z7400 u82 82) u89 89),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z1044,Z5194,(R Z7767 u98 98),Z1044⟩,⟨Z1905,(R (R Z5956 u68 68) u70 70),Z1905,Z1905⟩,⟨Z2671,(R (R Z6836 u68 68) u89 89),Z2671,Z2671⟩,⟨Z3506,Z7471,Z3506,Z3506⟩⟩,⟨⟨(R u96 Z1235 96),Z5368,Z7841,(R u96 Z1235 96)⟩,⟨(R u112 Z2074 112),Z6160,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u49 Z2902 49),(R (R Z6953 u70 70) u82 82),(R u49 Z2902 49),(R u49 Z2902 49)⟩,⟨Z3724,(R Z7545 u82 82),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R (R (R u9 Z429 9) u10 10) u11 11),Z4802,(R Z7646 u98 98),(R (R (R u9 Z429 9) u10 10) u11 11)⟩,⟨(R Z1517 u89 89),Z5574,(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨Z2327,(R Z6564 u98 98),Z2327,Z2327⟩,⟨Z3115,Z7079,Z3115,Z3115⟩⟩,⟨⟨(R u75 Z763 75),Z5076,(R Z7716 u89 89),(R u75 Z763 75)⟩,⟨(R u96 Z1656 96),Z5768,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2471 48),(R Z6743 u68 68),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3333,Z7417,Z3333,Z3333⟩⟩,⟨⟨Z1100,Z5253,Z7784,Z1100⟩,⟨Z1948,(R Z6012 u68 68),Z1948,Z1948⟩,⟨(R u49 Z2700 49),(R Z6855 u68 68),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3568,Z7487,Z3568,Z3568⟩⟩,⟨⟨(R Z1276 u17 17),Z5394,(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R Z6333 u55 55) u119 119),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2956,(R (R Z6972 u70 70) u98 98),Z2956,Z2956⟩,⟨Z3773,(R Z7568 u98 98),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z4864,Z7662,(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u96 Z1556 96),Z5659,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2343,Z6628,Z2343,Z2343⟩,⟨Z3154,(R Z7121 u89 89),Z3154,Z3154⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5132,(R Z7733 u98 98),(R (R Z905 u17 17) u50 50)⟩,⟨Z1797,Z5801,Z1797,Z1797⟩,⟨(R u49 Z2499 49),(R Z6790 u68 68),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3390,(R Z7435 u89 89),Z3390,Z3390⟩⟩,⟨⟨(R (R Z1147 u70 70) u82 82),Z5291,Z7801,(R (R Z1147 u70 70) u82 82)⟩,⟨(R Z2002 u55 55),(R (R Z6062 u70 70) u98 98),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R Z2755 u50 50),(R Z6875 u68 68),(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3633,(R Z7510 u82 82),Z3633,Z3633⟩⟩,⟨⟨Z1378,Z5417,Z1378,Z1378⟩,⟨(R Z2183 u98 98),(R Z6380 u82 82),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2996,(R (R Z6990 u70 70) u89 89),Z2996,Z2996⟩,⟨Z3832,(R Z7588 u98 98),Z3832,Z3832⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,Z3849,(R Z7595 u98 98),Z161⟩,⟨(R u75 Z1403 75),Z5454,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R Z2212 u11 11),(R Z6408 u89 89),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3005,(R (R Z6995 u70 70) u98 98),Z3005,Z3005⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z4881,Z7668,(R (R Z588 u10 10) u11 11)⟩,⟨Z1572,Z5671,Z1572,Z1572⟩,⟨(R u48 Z2349 48),Z6641,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3163,(R Z7130 u98 98),Z3163,Z3163⟩⟩,⟨⟨Z941,Z5146,(R Z7738 u98 98),Z941⟩,⟨(R (R Z1815 u67 67) u97 97),Z5815,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u113 Z2511 113),(R (R Z6799 u68 68) u82 82),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3410,(R Z7441 u89 89),Z3410,Z3410⟩⟩,⟨⟨Z1162,Z5298,Z7806,Z1162⟩,⟨Z2016,(R Z6071 u70 70),Z2016,Z2016⟩,⟨Z2771,(R Z6882 u68 68),Z2771,Z2771⟩,⟨Z3642,(R (R Z7515 u82 82) u89 89),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z310,Z3876,Z7616,Z310⟩,⟨(R u96 Z1446 96),Z5499,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2247 48),Z6492,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3045,(R Z7013 u70 70),Z3045,Z3045⟩⟩,⟨⟨(R u9 Z637 9),Z4955,(R (R Z7689 u89 89) u98 98),(R u9 Z637 9)⟩,⟨(R u96 Z1604 96),Z5706,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2390 112),(R (R Z6696 u55 55) u119 119),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3208,(R (R Z7163 u55 55) u119 119),Z3208,Z3208⟩⟩,⟨⟨Z999,Z5179,(R Z7754 u98 98),Z999⟩,⟨Z1871,Z5864,Z1871,Z1871⟩,⟨Z2645,(R Z6824 u68 68),Z2645,Z2645⟩,⟨Z3467,(R (R Z7457 u55 55) u119 119),Z3467,Z3467⟩⟩,⟨⟨(R u32 Z1206 32),Z5337,(R (R Z7823 u55 55) u119 119),(R u32 Z1206 32)⟩,⟨(R u48 Z2045 48),(R Z6128 u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2865 u55 55),(R Z6940 u70 70),(R Z2865 u55 55),(R Z2865 u55 55)⟩,⟨Z3703,(R Z7534 u82 82),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z359,Z4761,(R Z7635 u89 89),Z359⟩,⟨Z1500,Z5543,Z1500,Z1500⟩,⟨(R u112 Z2286 112),(R Z6536 u98 98),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3099,(R Z7030 u70 70),Z3099,Z3099⟩⟩,⟨⟨(R u74 Z703 74),Z5058,(R Z7705 u89 89),(R u74 Z703 74)⟩,⟨(R u96 Z1645 96),Z5748,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2433 112),(R (R Z6723 u68 68) u70 70),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7405 u82 82),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1070,Z5203,(R (R Z7772 u55 55) u119 119),Z1070⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R Z5987 u68 68) u89 89),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2676,(R (R Z6841 u68 68) u98 98),Z2676,Z2676⟩,⟨Z3521,Z7476,Z3521,Z3521⟩⟩,⟨⟨(R u96 Z1244 96),Z5373,Z7848,(R u96 Z1244 96)⟩,⟨Z2086,(R Z6308 u89 89),Z2086,Z2086⟩,⟨(R u49 Z2911 49),(R Z6959 u70 70),(R u49 Z2911 49),(R u49 Z2911 49)⟩,⟨Z3758,(R Z7550 u82 82),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u74 (R u66 Z500 66) 74),Z4824,(R Z7651 u98 98),(R u74 (R u66 Z500 66) 74)⟩,⟨(R u32 Z1523 32),Z5585,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2332,Z6578,Z2332,Z2332⟩,⟨Z3127,(R (R (R Z7091 u55 55) u82 82) u119 119),Z3127,Z3127⟩⟩,⟨⟨Z777,Z5083,(R Z7722 u89 89),Z777⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5774,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2476 112),(R (R Z6779 u68 68) u82 82),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3352,(R Z7423 u89 89),Z3352,Z3352⟩⟩,⟨⟨Z1107,Z5268,Z7790,Z1107⟩,⟨(R (R Z1973 u70 70) u98 98),(R Z6030 u70 70),(R (R Z1973 u70 70) u98 98),(R (R Z1973 u70 70) u98 98)⟩,⟨(R u113 Z2725 113),(R Z6860 u68 68),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3589,(R Z7494 u82 82),Z3589,Z3589⟩⟩,⟨⟨Z1325,Z5401,Z1325,Z1325⟩,⟨Z2144,Z6341,Z2144,Z2144⟩,⟨(R Z2968 u50 50),(R Z6979 u70 70),(R Z2968 u50 50),(R Z2968 u50 50)⟩,⟨Z3800,(R (R Z7574 u55 55) u119 119),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3856,Z7600,(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1414 32),Z5459,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u75 Z2219 75),(R (R Z6436 u55 55) u119 119),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3018,(R (R Z6999 u70 70) u98 98),Z3018,Z3018⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z4899,Z7672,(R u75 (R u74 Z595 74) 75)⟩,⟨(R u32 Z1576 32),Z5681,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2360 48),Z6648,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3175,Z7140,Z3175,Z3175⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5153,(R Z7742 u98 98),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1820,Z5827,Z1820,Z1820⟩,⟨(R u113 Z2549 113),(R (R Z6808 u68 68) u98 98),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3436,(R Z7445 u98 98),Z3436,Z3436⟩⟩,⟨⟨Z1180,Z5303,Z7810,Z1180⟩,⟨Z2025,(R Z6080 u70 70),Z2025,Z2025⟩,⟨Z2777,(R (R Z6891 u70 70) u98 98),Z2777,Z2777⟩,⟨Z3649,(R (R Z7519 u82 82) u89 89),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3880,Z7620,(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1456 96),Z5521,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2254 48),(R Z6509 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3049,(R Z7017 u70 70),Z3049,Z3049⟩⟩,⟨⟨Z660,Z5001,(R (R (R (R Z7693 u55 55) u89 89) u98 98) u119 119),Z660⟩,⟨(R u96 Z1608 96),Z5713,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2405 48),Z6704,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3234,(R (R Z7168 u55 55) u119 119),Z3234,Z3234⟩⟩,⟨⟨Z1014,Z5184,(R (R (R Z7759 u55 55) u98 98) u119 119),Z1014⟩,⟨Z1885,Z5869,Z1885,Z1885⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6828 u68 68),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3493,Z7461,Z3493,Z3493⟩⟩,⟨⟨(R u32 Z1215 32),Z5353,(R (R Z7828 u55 55) u119 119),(R u32 Z1215 32)⟩,⟨(R u112 Z2061 112),Z6142,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2890 u119 119),(R Z6945 u70 70),(R Z2890 u119 119),(R Z2890 u119 119)⟩,⟨Z3710,(R Z7538 u82 82),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u70 70),Z4768,(R (R (R Z7639 u55 55) u89 89) u119 119),(R (R Z401 u68 68) u70 70)⟩,⟨Z1507,Z5559,Z1507,Z1507⟩,⟨Z2303,(R Z6546 u98 98),Z2303,Z2303⟩,⟨Z3105,(R Z7034 u70 70),Z3105,Z3105⟩⟩,⟨⟨Z724,Z5065,(R Z7709 u89 89),Z724⟩,⟨(R u96 Z1649 96),Z5753,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2437 112),(R (R Z6730 u68 68) u70 70),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7409 u82 82),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z1090 u81 81),Z5217,Z7776,(R Z1090 u81 81)⟩,⟨Z1929,(R Z5996 u68 68),Z1929,Z1929⟩,⟨Z2680,(R (R Z6846 u68 68) u98 98),Z2680,Z2680⟩,⟨Z3533,Z7480,Z3533,Z3533⟩⟩,⟨⟨(R u9 Z1257 9),Z5378,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨(R u9 Z2093 9),Z6321,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨(R u113 Z2927 113),(R Z6964 u70 70),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3762,(R (R (R Z7557 u55 55) u82 82) u119 119),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u74 (R u66 Z505 66) 74),Z4848,Z7655,(R u74 (R u66 Z505 66) 74)⟩,⟨(R u32 Z1533 32),Z5614,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2336,(R (R Z6588 u55 55) u119 119),Z2336,Z2336⟩,⟨Z3139,Z7106,Z3139,Z3139⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5092,(R Z7726 u89 89),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1770,Z5782,Z1770,Z1770⟩,⟨(R u112 Z2480 112),(R (R Z6783 u68 68) u98 98),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3375,Z7428,Z3375,Z3375⟩⟩,⟨⟨Z1125,Z5273,Z7794,Z1125⟩,⟨Z1977,(R (R Z6048 u70 70) u82 82),Z1977,Z1977⟩,⟨Z2742,(R (R (R Z6865 u55 55) u68 68) u119 119),Z2742,Z2742⟩,⟨Z3615,(R (R Z7502 u82 82) u98 98),Z3615,Z3615⟩⟩,⟨⟨(R (R Z1355 u82 82) u89 89),Z5407,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2165,(R (R Z6357 u82 82) u89 89),Z2165,Z2165⟩,⟨Z2985,(R (R Z6983 u70 70) u89 89),Z2985,Z2985⟩,⟨Z3823,(R Z7580 u89 89),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨Z267,Z3863,Z7607,Z267⟩,⟨(R u32 Z1424 32),Z5463,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u75 Z2228 75),(R Z6456 u98 98),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3030,(R Z7004 u70 70),Z3030,Z3030⟩⟩,⟨⟨Z621,Z4916,(R (R Z7678 u55 55) u119 119),Z621⟩,⟨(R u32 Z1580 32),Z5689,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2375 112),Z6664,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3182,Z7150,Z3182,Z3182⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5164,(R Z7746 u98 98),(R (R Z985 u67 67) u81 81)⟩,⟨Z1834,Z5837,Z1834,Z1834⟩,⟨(R u113 Z2603 113),(R (R (R Z6814 u55 55) u68 68) u119 119),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3452,(R (R (R Z7449 u55 55) u98 98) u119 119),Z3452,Z3452⟩⟩,⟨⟨Z1191,Z5308,(R (R Z7814 u55 55) u119 119),Z1191⟩,⟨(R Z2029 u119 119),(R Z6092 u70 70),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z2781,(R (R Z6932 u70 70) u82 82),Z2781,Z2781⟩,⟨Z3661,(R (R Z7524 u82 82) u98 98),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z3884,(R (R Z7627 u55 55) u119 119),(R (R Z347 u67 67) u69 69)⟩,⟨Z1473,Z5526,Z1473,Z1473⟩,⟨(R u48 Z2261 48),(R (R (R Z6517 u55 55) u89 89) u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3054,(R Z7022 u70 70),Z3054,Z3054⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5014,(R Z7697 u89 89),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1635 32),Z5720,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2409 48),Z6712,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3250,Z7172,Z3250,Z3250⟩⟩,⟨⟨(R Z1037 u82 82),Z5189,(R (R (R Z7763 u55 55) u98 98) u119 119),(R Z1037 u82 82)⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z5879 u70 70),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2663,(R (R Z6833 u68 68) u89 89),Z2663,Z2663⟩,⟨Z3500,Z7468,Z3500,Z3500⟩⟩,⟨⟨(R u32 Z1221 32),Z5361,Z7832,(R u32 Z1221 32)⟩,⟨(R u112 Z2070 112),Z6152,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u49 Z2895 49),(R (R Z6950 u70 70) u82 82),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3716,(R (R (R Z7542 u55 55) u82 82) u119 119),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u9 (R u1 Z423 1) 9),Z4789,(R Z7643 u98 98),(R u9 (R u1 Z423 1) 9)⟩,⟨(R Z1514 u89 89),Z5565,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨Z2318,(R (R (R Z6556 u55 55) u98 98) u119 119),Z2318,Z2318⟩,⟨Z3109,(R Z7072 u98 98),Z3109,Z3109⟩⟩,⟨⟨(R Z749 u11 11),Z5069,(R Z7713 u89 89),(R Z749 u11 11)⟩,⟨(R u96 Z1653 96),Z5764,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2461 48),(R (R Z6738 u68 68) u98 98),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3326,(R Z7413 u98 98),Z3326,Z3326⟩⟩,⟨⟨Z1095,Z5248,Z7780,Z1095⟩,⟨Z1933,(R Z6004 u68 68),Z1933,Z1933⟩,⟨(R u49 Z2688 49),(R Z6851 u68 68),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3559,(R (R Z7484 u55 55) u119 119),Z3559,Z3559⟩⟩,⟨⟨(R u9 Z1266 9),Z5390,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨(R Z2104 u33 33),Z6329,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R Z2942 u89 89),(R Z6969 u70 70),(R Z2942 u89 89),(R Z2942 u89 89)⟩,⟨Z3767,(R (R (R Z7562 u55 55) u82 82) u119 119),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u75 Z548 75),Z4860,Z7659,(R u75 Z548 75)⟩,⟨(R u96 Z1547 96),Z5649,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2340,(R (R Z6616 u55 55) u119 119),Z2340,Z2340⟩,⟨Z3150,Z7115,Z3150,Z3150⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5109,(R Z7730 u89 89),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5787,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2484 112),(R Z6787 u68 68),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3384,Z7432,Z3384,Z3384⟩⟩,⟨⟨(R (R Z1144 u70 70) u82 82),Z5286,Z7798,(R (R Z1144 u70 70) u82 82)⟩,⟨Z1990,(R (R Z6058 u70 70) u89 89),Z1990,Z1990⟩,⟨Z2749,(R Z6871 u68 68),Z2749,Z2749⟩,⟨Z3619,(R Z7506 u82 82),Z3619,Z3619⟩⟩,⟨⟨Z1371,Z5414,Z1371,Z1371⟩,⟨(R u74 Z2172 74),(R (R Z6364 u82 82) u98 98),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z2993,(R (R Z6987 u70 70) u89 89),Z2993,Z2993⟩,⟨Z3829,(R (R (R Z7584 u55 55) u89 89) u119 119),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3870,Z7612,(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1432 32),Z5476,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u75 Z2233 75),Z6472,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3034,(R Z7008 u70 70),Z3034,Z3034⟩⟩,⟨⟨Z628,Z4932,(R (R Z7684 u55 55) u119 119),Z628⟩,⟨(R u96 Z1600 96),Z5702,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2385 112),Z6680,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3193,Z7155,Z3193,Z3193⟩⟩,⟨⟨Z990,Z5170,(R (R (R Z7750 u55 55) u98 98) u119 119),Z990⟩,⟨(R Z1865 u98 98),Z5852,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u113 Z2616 113),(R Z6820 u68 68),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3460,Z7453,Z3460,Z3460⟩⟩,⟨⟨(R Z1198 u119 119),Z5330,Z7818,(R Z1198 u119 119)⟩,⟨(R u48 Z2038 48),(R Z6100 u70 70),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2785,(R (R Z6936 u70 70) u98 98),Z2785,Z2785⟩,⟨Z3670,(R (R Z7530 u82 82) u98 98),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4744,Z7631,(R (R Z352 u67 67) u69 69)⟩,⟨Z1484,Z5537,Z1484,Z1484⟩,⟨(R u112 Z2275 112),(R Z6524 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3080,(R Z7026 u70 70),Z3080,Z3080⟩⟩,⟨⟨(R Z692 u10 10),Z5052,(R (R (R Z7701 u55 55) u89 89) u119 119),(R Z692 u10 10)⟩,⟨(R u32 Z1640 32),Z5744,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2429 112),(R (R Z6719 u68 68) u70 70),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨(R Z3262 u119 119),(R (R Z7401 u82 82) u98 98),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5198,(R Z7768 u98 98),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1911,(R Z5958 u68 68),Z1911,Z1911⟩,⟨Z2672,(R (R Z6837 u68 68) u89 89),Z2672,Z2672⟩,⟨Z3510,Z7472,Z3510,Z3510⟩⟩,⟨⟨(R u96 Z1236 96),Z5369,Z7842,(R u96 Z1236 96)⟩,⟨(R u112 Z2076 112),Z6162,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u49 Z2904 49),(R (R Z6954 u70 70) u82 82),(R u49 Z2904 49),(R u49 Z2904 49)⟩,⟨Z3733,(R Z7546 u82 82),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u74 (R u66 Z496 66) 74),Z4803,(R Z7647 u98 98),(R u74 (R u66 Z496 66) 74)⟩,⟨(R Z1518 u89 89),Z5575,(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨Z2328,(R Z6568 u98 98),Z2328,Z2328⟩,⟨Z3119,Z7080,Z3119,Z3119⟩⟩,⟨⟨Z765,Z5078,(R Z7717 u89 89),Z765⟩,⟨(R u96 Z1657 96),Z5770,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2472 112),(R (R (R Z6744 u55 55) u68 68) u119 119),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3335,Z7418,Z3335,Z3335⟩⟩,⟨⟨Z1101,Z5256,Z7786,Z1101⟩,⟨Z1953,(R (R (R Z6014 u55 55) u68 68) u119 119),Z1953,Z1953⟩,⟨(R u113 Z2712 113),(R Z6856 u68 68),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3569,Z7488,Z3569,Z3569⟩⟩,⟨⟨Z1307,Z5395,Z1307,Z1307⟩,⟨(R (R Z2133 u73 73) u97 97),(R (R Z6334 u55 55) u119 119),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2958,(R Z6973 u70 70),Z2958,Z2958⟩,⟨Z3774,Z7569,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u75 (R Z561 u73 73) 75),Z4865,(R (R Z7663 u55 55) u119 119),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1558 96),Z5660,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2344,Z6632,Z2344,Z2344⟩,⟨Z3155,(R (R (R Z7124 u55 55) u89 89) u119 119),Z3155,Z3155⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5134,(R Z7734 u98 98),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1799,Z5807,Z1799,Z1799⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R Z6791 u68 68),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,⟨Z3394,(R Z7437 u89 89),Z3394,Z3394⟩⟩,⟨⟨Z1148,Z5292,Z7802,Z1148⟩,⟨Z2004,(R (R Z6064 u70 70) u98 98),Z2004,Z2004⟩,⟨(R Z2756 u50 50),(R Z6877 u68 68),(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3635,(R Z7511 u82 82),Z3635,Z3635⟩⟩,⟨⟨(R Z1383 u11 11),Z5420,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨Z2189,(R Z6384 u82 82),Z2189,Z2189⟩,⟨Z2997,(R (R Z6991 u70 70) u89 89),Z2997,Z2997⟩,⟨Z3842,(R Z7590 u98 98),Z3842,Z3842⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33152 ok33152)
