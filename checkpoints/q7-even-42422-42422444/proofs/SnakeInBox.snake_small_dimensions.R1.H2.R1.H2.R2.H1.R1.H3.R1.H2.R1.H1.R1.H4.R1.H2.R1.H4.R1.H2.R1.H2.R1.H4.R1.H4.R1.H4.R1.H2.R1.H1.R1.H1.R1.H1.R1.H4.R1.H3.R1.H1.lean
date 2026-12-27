import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s34974 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 9297870665461944008728) (lf 1107970178648277018) (lf 1138823)) (node (lf 61026049810471) (lf 9298086850338686091310) (lf 61026049810471) (lf 61026049810471)) (node (lf 113263389532298) (lf 141303753916452) (lf 113263389532298) (lf 113263389532298)) (node (lf 62129722466349) (lf 8781541968785162420236) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 113811198828687) (lf 9371873814539030609944) (lf 137447141703716) (lf 113811198828687)) (node (lf 11363716799950966136868) (lf 8043708267617806041160) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14027432137) (lf 17247862888) (lf 14027432137) (lf 14027432137)) (node (lf 113643749955258445950812216) (lf 97866601611286) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 31887850700827) (lf 9298122870339612098590) (lf 9224480053213180903534) (lf 31887850700827)) (node (lf 32439015923739) (lf 108856349040648) (lf 32439015923739) (lf 32439015923739)) (node (lf 9076770979996205891734) (lf 1071939182068416520) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3449251) (lf 115462009143366) (lf 3449251) (lf 3449251))) (node (node (lf 30239724216359) (lf 8043564137036567134252) (lf 30239724216359) (lf 30239724216359)) (node (lf 17114325167) (lf 1056876) (lf 17114325167) (lf 17114325167)) (node (lf 8389369941) (lf 1126015363751493640) (lf 8389369941) (lf 8389369941)) (node (lf 3539291) (lf 8781415873493153955862) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2751602697) (lf 9371702677753190219800) (lf 93465468026916) (lf 2751602697)) (node (lf 131403384971407) (lf 9298239976024551850036) (lf 131403384971407) (lf 131403384971407)) (node (lf 1695823) (lf 141298385125414) (lf 1695823) (lf 1695823)) (node (lf 132507191861423) (lf 97866064740366) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 114908697059469) (lf 6862999529118679597084) (lf 909818391979180070) (lf 114908697059469)) (node (lf 65425170161687) (lf 8855419052257054507084) (lf 65425170161687) (lf 65425170161687)) (node (lf 119861130461395) (lf 9395339272) (lf 119861130461395) (lf 119861130461395)) (node (lf 68177976049722) (lf 10335617050) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 120409073868947) (lf 9150368779262130241576) (lf 120409073868947) (lf 120409073868947)) (node (lf 138001528610971) (lf 1157507577001721868) (lf 138001528610971) (lf 138001528610971)) (node (lf 16711885015) (lf 111055640756232) (lf 16711885015) (lf 16711885015)) (node (lf 3440925) (lf 130855977467986) (lf 3440925) (lf 3440925))) (node (node (lf 57727112241161) (lf 7896026213243641315372) (lf 57727112241161) (lf 57727112241161)) (node (lf 1515697) (lf 141297311350806) (lf 1515697) (lf 1515697)) (node (lf 6376087639) (lf 9395535884) (lf 6376087639) (lf 6376087639)) (node (lf 3506553) (lf 945838392368316438) (lf 3506553) (lf 3506553)))) (node (node (node (lf 13624500363) (lf 9297942723055982067736) (lf 945864778902454308) (lf 13624500363)) (node (lf 7583703057) (lf 9150512902146787754038) (lf 7583703057) (lf 7583703057)) (node (lf 114912858300559) (lf 1157560355573907498) (lf 114912858300559) (lf 114912858300559)) (node (lf 1153054011731607728) (lf 693632410356760590) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 47832447049751) (lf 7379472335485979164702) (lf 1107978974741200938) (lf 47832447049751)) (node (lf 7010591510958326464662) (lf 9298239990318203011150) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426915254355) (lf 693632409685573640) (lf 65426915254355) (lf 65426915254355)) (node (lf 140754468946108) (lf 16778215460) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 846764701413228684) (lf 7600959370658021179432) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 4094074925) (lf 1157516373229092878) (lf 4094074925) (lf 4094074925)) (node (lf 67626072694859) (lf 1125991174495322120) (lf 67626072694859) (lf 67626072694859)) (node (lf 3375413) (lf 137455463252086) (lf 3375413) (lf 3375413))) (node (node (lf 3892690987) (lf 7600977387255553949740) (lf 3892690987) (lf 3892690987)) (node (lf 5771952199) (lf 141297579819034) (lf 5771952199) (lf 5771952199)) (node (lf 14967038111) (lf 675616916899020812) (lf 14967038111) (lf 14967038111)) (node (lf 9297915697060171284496) (lf 84669374955546) (lf 9297915697060171284496) (lf 9297915697060171284496)))) (node (node (node (lf 25840603766799) (lf 9371765728147973521432) (lf 1071972167417741348) (lf 25840603766799)) (node (lf 102816619602099) (lf 8043708259921224646714) (lf 102816619602099) (lf 102816619602099)) (node (lf 8781650092016033906830) (lf 1157560357452955718) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69277286588470) (lf 7305658328797149446158) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 7896026205551489900678) (lf 8043618172535514284062) (lf 8781596032871411892274) (lf 7896026205551489900678)) (node (lf 12416639145) (lf 9298276025712291807322) (lf 12416639145) (lf 12416639145)) (node (lf 119311441748119) (lf 14093533192) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204310388927) (lf 11409358890) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 8191210140627843104918) (lf 8855401018067335692328) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4228341815) (lf 1056804) (lf 4228341815) (lf 4228341815)) (node (lf 122610245001371) (lf 945864778902454280) (lf 122610245001371) (lf 122610245001371)) (node (lf 3375433) (lf 82471157006358) (lf 3375433) (lf 3375433))) (node (node (lf 90671650296583557193433100) (lf 9298239971626505338924) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 99135754527527676485877768) (lf 108860308766756) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1810641) (lf 1107962482066227212) (lf 1810641) (lf 1810641)) (node (lf 7379400274593406222360) (lf 765696606296424474) (lf 7379400274593406222360) (lf 7379400274593406222360))))) (node (node (node (node (lf 106505) (lf 6641584554839210524696) (lf 909818389160312868) (lf 106505)) (node (lf 61027123585039) (lf 8855419035764380090414) (lf 61027123585039) (lf 61027123585039)) (node (lf 59928820162635) (lf 765703206922960934) (lf 59928820162635) (lf 59928820162635)) (node (lf 61579966644268) (lf 945832894810177548) (lf 61579966644268) (lf 61579966644268))) (node (node (lf 7600842271574581174406) (lf 9371909843336049639448) (lf 7453286337776762372134) (lf 7600842271574581174406)) (node (lf 12617949362) (lf 9371873840927309676616) (lf 12617949362) (lf 12617949362)) (node (lf 14027399313) (lf 141304022384744) (lf 14027399313) (lf 14027399313)) (node (lf 140754200477912) (lf 10067181590) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 87421711769747) (lf 9150666011339979096094) (lf 87421711769747) (lf 87421711769747)) (node (lf 94905178124558541550665754) (lf 141300800765960) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973401685) (lf 84664811470856) (lf 5973401685) (lf 5973401685)) (node (lf 3547567) (lf 13288505414) (lf 3547567) (lf 3547567))) (node (node (lf 100617059377319) (lf 6715425585324827770924) (lf 100617059377319) (lf 100617059377319)) (node (lf 466993) (lf 1319028) (lf 466993) (lf 466993)) (node (lf 14832853205) (lf 135247849947144) (lf 14832853205) (lf 14832853205)) (node (lf 3473761) (lf 7453286328980669349910) (lf 3473761) (lf 3473761)))) (node (node (node (lf 22541666230281) (lf 7895981166252251250712) (lf 1107978974740693028) (lf 22541666230281)) (node (lf 131404458745999) (lf 8043618185729653817398) (lf 131404458745999) (lf 131404458745999)) (node (lf 44535523106831) (lf 91270270582822) (lf 44535523106831) (lf 44535523106831)) (node (lf 131957436039342) (lf 9530310670) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 936845490254913678) (lf 9371783744745506291740) (lf 945847188998209574) (lf 936845490254913678)) (node (lf 135802102669491) (lf 9372026965513663807564) (lf 135802102669491) (lf 135802102669491)) (node (lf 119861130453138) (lf 747674506507681800) (lf 119861130453138) (lf 119861130453138)) (node (lf 140204578660539) (lf 137449289236506) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 8043618172539944263818) (lf 7379517376979811090472) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 138001260044443) (lf 141296639705100) (lf 138001260044443) (lf 138001260044443)) (node (lf 14564368537) (lf 130849265975304) (lf 14564368537) (lf 14564368537)) (node (lf 3359007) (lf 884840) (lf 3359007) (lf 3359007))) (node (node (lf 57728185999369) (lf 7600896322462261133356) (lf 57728185999369) (lf 57728185999369)) (node (lf 2105521) (lf 1157560354231730198) (lf 2105521) (lf 2105521)) (node (lf 6376054863) (lf 108861046964236) (lf 6376054863) (lf 6376054863)) (node (lf 3473789) (lf 1071939182069121046) (lf 3473789) (lf 3473789)))) (node (node (node (lf 42333143965709) (lf 7600869289869380583448) (lf 108859436351524) (lf 42333143965709)) (node (lf 16174686383) (lf 9298122883533751631926) (lf 16174686383) (lf 16174686383)) (node (lf 131405532717255) (lf 1157540564901183538) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727597867061) (lf 765690004797423630) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 47282624118807) (lf 8855211861385427648542) (lf 9076870034442821681194) (lf 47282624118807)) (node (lf 9076653869361651826838) (lf 9298239993616737894484) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65427317907539) (lf 945833992576417800) (lf 65427317907539) (lf 65427317907539)) (node (lf 2089087) (lf 111061815083046) (lf 2089087) (lf 2089087))) (node (node (lf 1302559) (lf 9150485872852442087464) (lf 1302559) (lf 1302559)) (node (lf 8389107741) (lf 1157536164438687758) (lf 8389107741) (lf 8389107741)) (node (lf 104575551798932480008470554) (lf 93465468026888) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3359035) (lf 6567734527049943171094) (lf 3359035) (lf 3359035))) (node (node (lf 95669055742090) (lf 8043708252224643252268) (lf 95669055742090) (lf 95669055742090)) (node (lf 118210990497927) (lf 1157560354500165658) (lf 118210990497927) (lf 118210990497927)) (node (lf 778333) (lf 6272586616372495335436) (lf 778333) (lf 778333)) (node (lf 7895981161854204739600) (lf 1107970178647621658) (lf 7895981161854204739600) (lf 7895981161854204739600)))) (node (node (node (lf 42882966880271) (lf 9371783742546483036184) (lf 7248609316) (lf 42882966880271)) (node (lf 837769598330101906) (lf 9371873833230728282170) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 7583965263) (lf 141300801044554) (lf 7583965263) (lf 7583965263)) (node (lf 140204310192311) (lf 8781397854696597929998) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 84628054252200188107210760) (lf 9371783745845017919518) (lf 1125997771565629490) (lf 84628054252200188107210760)) (node (lf 12416622745) (lf 9372081028500401651824) (lf 12416622745) (lf 12416622745)) (node (lf 122609976631495) (lf 950280) (lf 122609976631495) (lf 122609976631495)) (node (lf 9445881518900173848766) (lf 135251339690026) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 270365) (lf 9150566937645734903848) (lf 270365) (lf 270365)) (node (lf 4228309039) (lf 11409825834) (lf 4228309039) (lf 4228309039)) (node (lf 138003407790235) (lf 108859436351496) (lf 138003407790235) (lf 138003407790235)) (node (lf 3539273) (lf 6567788570245471715350) (lf 3539273) (lf 3539273))) (node (node (lf 846773498580123788) (lf 9297969756748374245422) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 118761216090310) (lf 115457378631716) (lf 118761216090310) (lf 118761216090310)) (node (lf 2105553) (lf 747674510937079820) (lf 2105553) (lf 2105553)) (node (lf 6420178589958019465240) (lf 9076599809669085937690) (lf 6420178589958019465240) (lf 6420178589958019465240))))) (node (node (node (node (lf 10134610055) (lf 7527028270378879615000) (lf 1071947978161569828) (lf 10134610055)) (node (lf 97318524510351) (lf 9371765743541136310324) (lf 97318524510351) (lf 97318524510351)) (node (lf 12249124504285802504204) (lf 1157533967026012198) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 69826572574767) (lf 1071933684510949388) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 26939175854089) (lf 7526983236581629083676) (lf 8781451911086266007590) (lf 26939175854089)) (node (lf 65424767508531) (lf 8855419050058031251528) (lf 65424767508531) (lf 65424767508531)) (node (lf 50033618231379) (lf 141304022384748) (lf 50033618231379) (lf 50033618231379)) (node (lf 140754200232120) (lf 135249997512726) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 102814874558611) (lf 6641602578033813061672) (lf 102814874558611) (lf 102814874558611)) (node (lf 138001394393267) (lf 17247928328) (lf 138001394393267) (lf 138001394393267)) (node (lf 5973385289) (lf 945840589646282760) (lf 5973385289) (lf 5973385289)) (node (lf 3375385) (lf 13556842570) (lf 3375385) (lf 3375385))) (node (node (lf 100067236446375) (lf 7600869300864496861228) (lf 100067236446375) (lf 100067236446375)) (node (lf 1564857) (lf 17249026170) (lf 1564857) (lf 1564857)) (node (lf 14832804045) (lf 1126035154961088520) (lf 14832804045) (lf 14832804045)) (node (lf 3457393) (lf 9224173760060007530518) (lf 3457393) (lf 3457393)))) (node (node (node (lf 10403029131) (lf 7379481339386699038744) (lf 945853783786012708) (lf 10403029131)) (node (lf 8781505959783715651726) (lf 7896107283534492270646) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 61029271330891) (lf 1157522972178006058) (lf 61029271330891) (lf 61029271330891)) (node (lf 62129856946281) (lf 137448483930126) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14161207443) (lf 6641584558137745408030) (lf 7453286339975785627690) (lf 14161207443)) (node (lf 105015642841255) (lf 9150548944137946316878) (lf 105015642841255) (lf 105015642841255)) (node (lf 1531274456747122770) (lf 76972793364488) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 138555311210682) (lf 13288128548) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 10478020867438799962124) (lf 9371765736944066543656) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 9224227824150619963546) (lf 1157555955514064908) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1794139) (lf 765703198936973320) (lf 1794139) (lf 1794139)) (node (lf 3490079) (lf 16778215528) (lf 3490079) (lf 3490079))) (node (node (lf 12349415590) (lf 9150422824656682041388) (lf 12349415590) (lf 12349415590)) (node (lf 1679561) (lf 1157518573057687578) (lf 1679561) (lf 1679561)) (node (lf 6375989279) (lf 9396125708) (lf 6375989279) (lf 6375989279)) (node (lf 3408255) (lf 9076870023447705403414) (lf 3408255) (lf 3408255)))) (node (node (node (lf 112711552868493) (lf 7379517368183718068248) (lf 111057654333476) (lf 112711552868493)) (node (lf 11879653521) (lf 9372026953419035902006) (lf 11879653521) (lf 11879653521)) (node (lf 131405532717199) (lf 141299190497330) (lf 131405532717199) (lf 131405532717199)) (node (lf 68177774944308) (lf 945833992576598030) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 118209782145171) (lf 7379481342685233922078) (lf 8781541989675883348018) (lf 118209782145171)) (node (lf 3825655833) (lf 9298140915524447191126) (lf 3825655833) (lf 3825655833)) (node (lf 65426781003799) (lf 10066509832) (lf 65426781003799) (lf 65426781003799)) (node (lf 115457138711704186634747998) (lf 130853024677926) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 86441664369572614550798358) (lf 9371864816135868874792) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 16980091067) (lf 1157555955648282638) (lf 16980091067) (lf 16980091067)) (node (lf 138003542139091) (lf 1125993373518610440) (lf 138003542139091) (lf 138003542139091)) (node (lf 3522875) (lf 765694402843934742) (lf 3522875) (lf 3522875))) (node (node (lf 26941055131685) (lf 8855392013067104190508) (lf 26941055131685) (lf 26941055131685)) (node (lf 117661167575174) (lf 91268122460196) (lf 117661167575174) (lf 117661167575174)) (node (lf 761945) (lf 765688905285795852) (lf 761945) (lf 761945)) (node (lf 9297933711458680799248) (lf 7748380193164053757978) (lf 9297933711458680799248) (lf 9297933711458680799248)))) (node (node (node (lf 113809185431687) (lf 9150485864056349065240) (lf 137447141605412) (lf 113809185431687)) (node (lf 102266796662930) (lf 9371909862027747311674) (lf 102266796662930) (lf 102266796662930)) (node (lf 5436448785) (lf 1157562556744679498) (lf 5436448785) (lf 5436448785)) (node (lf 136356019486902) (lf 7748524301755060109326) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 972878685320454294) (lf 9150503881753393463326) (lf 1071967769371410506) (lf 972878685320454294)) (node (lf 16711622809) (lf 141296639508488) (lf 16711622809) (lf 16711622809)) (node (lf 118211661586583) (lf 747680004065902600) (lf 118211661586583) (lf 118211661586583)) (node (lf 1056889) (lf 115460666966066) (lf 1056889) (lf 1056889))) (node (node (lf 1319069) (lf 9298239969427482083368) (lf 1319069) (lf 1319069)) (node (lf 12819325111) (lf 13557309514) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956933029609626) (lf 1071967769371164680) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3359055) (lf 747680008495218710) (lf 3359055) (lf 3359055))) (node (node (lf 103365704237196) (lf 8855274920576303972398) (lf 103365704237196) (lf 103365704237196)) (node (lf 5235114059) (lf 17247862820) (lf 5235114059) (lf 5235114059)) (node (lf 62129453998121) (lf 7748398199865981878284) (lf 62129453998121) (lf 62129453998121)) (node (lf 7379409281792660979736) (lf 945840591391571994) (lf 7379409281792660979736) (lf 7379409281792660979736))))) (node (node (node (node (lf 13355901063) (lf 8043537104443686584344) (lf 801734195516096548) (lf 13355901063)) (node (lf 105015105904807) (lf 9298086853637220974644) (lf 105015105904807) (lf 105015105904807)) (node (lf 13758980237) (lf 91266444738593) (lf 13758980237) (lf 13758980237)) (node (lf 69276749652014) (lf 84671925010446) (lf 69276749652014) (lf 69276749652014))) (node (node (lf 82209907356971112272592904) (lf 6641602571436743295004) (lf 891803992664358950) (lf 82209907356971112272592904)) (node (lf 30239992635415) (lf 9372062992111659581512) (lf 30239992635415) (lf 30239992635415)) (node (lf 120410953392339) (lf 141303753916532) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727731871803) (lf 93468823470106) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 120409073885339) (lf 9297933724652820332584) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911276715) (lf 639588121557712908) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973286937) (lf 91262015537160) (lf 5973286937) (lf 5973286937)) (node (lf 3490073) (lf 135253487173706) (lf 3490073) (lf 3490073))) (node (node (lf 1384489) (lf 8855247897879028072492) (lf 1384489) (lf 1384489)) (node (lf 1548473) (lf 1157522970835828758) (lf 1548473) (lf 1548473)) (node (lf 14832738461) (lf 639588120148426764) (lf 14832738461) (lf 14832738461)) (node (lf 3408249) (lf 8781559988681230073878) (lf 3408249) (lf 3408249)))) (node (node (node (lf 11476787339) (lf 7895990173451506008088) (lf 97864319909924) (lf 11476787339)) (node (lf 3288719377) (lf 9371864823832450269238) (lf 3288719377) (lf 3288719377)) (node (lf 61028197523471) (lf 141298653528106) (lf 61028197523471) (lf 61028197523471)) (node (lf 111225898279995991730552880) (lf 7748308128972945932302) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 945853788618670227) (lf 8043537107742221467678) (lf 8781559999676346351658) (lf 945853788618670227)) (node (lf 105015642742935) (lf 9150566958536455831630) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832804051) (lf 1107962482066030600) (lf 14832804051) (lf 14832804051)) (node (lf 114852675792889672658288700) (lf 884772) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10478164998020239958028) (lf 8855274917277769089064) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 4094124085) (lf 1157507577135939598) (lf 4094124085) (lf 4094124085)) (node (lf 67626341195859) (lf 91266713174024) (lf 67626341195859) (lf 67626341195859)) (node (lf 3440941) (lf 135255903092846) (lf 3440941) (lf 3440941))) (node (node (lf 32438747504683) (lf 8043681230626878980140) (lf 32438747504683) (lf 32438747504683)) (node (lf 1630279) (lf 1157536165243994138) (lf 1630279) (lf 1630279)) (node (lf 17114587355) (lf 137448349712396) (lf 17114587355) (lf 17114587355)) (node (lf 9371648630159615164432) (lf 801725399423025178) (lf 9371648630159615164432) (lf 9371648630159615164432)))) (node (node (node (lf 918828891648401546) (lf 7896026202248525037592) (lf 1107996566926999588) (lf 918828891648401546)) (node (lf 32439284441139) (lf 8043681238323460374586) (lf 32439284441139) (lf 32439284441139)) (node (lf 8191291231262545068174) (lf 1157540566243360838) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69827109511223) (lf 78073110495246) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 6715326495144419672198) (lf 8043591150937750011934) (lf 909824988512075826) (lf 6715326495144419672198)) (node (lf 8120639541) (lf 9298276023513268551766) (lf 8120639541) (lf 8120639541)) (node (lf 103367511432038939215151126) (lf 11408850952) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204578889967) (lf 97867943788586) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 105014032031895) (lf 9150512894450206359592) (lf 105014032031895) (lf 105014032031895)) (node (lf 12684992669) (lf 10335821850) (lf 12684992669) (lf 12684992669)) (node (lf 122610245066955) (lf 97863783038984) (lf 122610245066955) (lf 122610245066955)) (node (lf 3473729) (lf 945838390623109142) (lf 3473729) (lf 3473729))) (node (node (lf 59927477723179) (lf 8855419034664868462636) (lf 59927477723179) (lf 59927477723179)) (node (lf 57730333745223) (lf 97859890610209) (lf 57730333745223) (lf 57730333745223)) (node (lf 1827033) (lf 76972793561100) (lf 1827033) (lf 1827033)) (node (lf 7896044212248988041232) (lf 747682208323780634) (lf 7896044212248988041232) (lf 7896044212248988041232)))) (node (node (node (lf 113810124955787) (lf 7896134288639582126104) (lf 130849669234724) (lf 113810124955787)) (node (lf 64325524299827) (lf 9150666026733141884986) (lf 64325524299827) (lf 64325524299827)) (node (lf 14027448525) (lf 1157555960211685458) (lf 14027448525) (lf 14027448525)) (node (lf 66528440393833) (lf 84672461881366) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 32437673631771) (lf 9298086841542593069086) (lf 9224444004624952574026) (lf 32437673631771)) (node (lf 33539064487963) (lf 82465586855944) (lf 33539064487963) (lf 33539064487963)) (node (lf 135804116066455) (lf 909809593067159560) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105593) (lf 11946328114) (lf 2105593) (lf 2105593))) (node (node (lf 3557105701) (lf 9372080988917983051816) (lf 3557105701) (lf 3557105701)) (node (lf 12819292335) (lf 14093918290) (lf 12819292335) (lf 12819292335)) (node (lf 6241869909) (lf 115455700910088) (lf 6241869909) (lf 6241869909)) (node (lf 3359063) (lf 9224119716864478986262) (lf 3359063) (lf 3359063))) (node (node (lf 26941189349391) (lf 7896134300734210031662) (lf 26941189349391) (lf 26941189349391)) (node (lf 113813212455051) (lf 7784923169) (lf 113813212455051) (lf 113813212455051)) (node (lf 61579698176040) (lf 8781451896792614846476) (lf 61579698176040) (lf 61579698176040)) (node (lf 7895918115857467949080) (lf 9224317877447106904090) (lf 7895918115857467949080) (lf 7895918115857467949080)))))) (node (node (node (node (node (lf 1204359) (lf 9371657641756916432920) (lf 765703198936973348) (lf 1204359)) (node (lf 61027123585067) (lf 9371873826633658515502) (lf 61027123585067) (lf 61027123585067)) (node (lf 119860459298954) (lf 137447141048353) (lf 119860459298954) (lf 119860459298954)) (node (lf 68726792233005) (lf 9076689873965052117004) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 6420178585566483398790) (lf 7896161310237346398232) (lf 1126035154961088548) (lf 6420178585566483398790)) (node (lf 103366442524850) (lf 8855365006862502707272) (lf 103366442524850) (lf 103366442524850)) (node (lf 16174948557) (lf 141303216980072) (lf 16174948557) (lf 16174948557)) (node (lf 113643749955258445145505848) (lf 108861718052886) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 49480036745243) (lf 8855419026968287068190) (lf 49480036745243) (lf 49480036745243)) (node (lf 67623924949035) (lf 108860308766728) (lf 67623924949035) (lf 67623924949035)) (node (lf 9076798002144061472918) (lf 82471156891656) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3482023) (lf 13288407110) (lf 3482023) (lf 3482023))) (node (node (lf 3087335463) (lf 8855220876281263800364) (lf 3087335463) (lf 3087335463)) (node (lf 17114325151) (lf 15972810785) (lf 17114325151) (lf 17114325151)) (node (lf 6241820701) (lf 7248609288) (lf 6241820701) (lf 6241820701)) (node (lf 3375457) (lf 765694407810039830) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4899086345) (lf 6420241640352802766872) (lf 93465736462372) (lf 4899086345)) (node (lf 105015105872015) (lf 9372026952319524274228) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535523139655) (lf 1071947978161569825) (lf 44535523139655) (lf 44535523139655)) (node (lf 140203773255855) (lf 108861181181966) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 114910844559501) (lf 8043591149838238384156) (lf 9224281855247157641254) (lf 114910844559501)) (node (lf 65424633159703) (lf 9150566957436944203852) (lf 65424633159703) (lf 65424633159703)) (node (lf 981902380739747986) (lf 675616911396012040) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 69277487677498) (lf 10335649818) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 6862900449933387776138) (lf 7379508369780556333096) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 102816351084699) (lf 1157509776025010188) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564384921) (lf 115454224138248) (lf 14564384921) (lf 14564384921)) (node (lf 3473693) (lf 14093811794) (lf 3473693) (lf 3473693))) (node (node (lf 57727649128485) (lf 9371765739143089799212) (lf 57727649128485) (lf 57727649128485)) (node (lf 1515681) (lf 141297311383574) (lf 1515681) (lf 1515681)) (node (lf 6376087631) (lf 91268860657676) (lf 6376087631) (lf 6376087631)) (node (lf 3391869) (lf 945838392905187350) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1155085) (lf 9371729699350954491928) (lf 108858631045156) (lf 1155085)) (node (lf 11879702701) (lf 8043744286519220420662) (lf 11879702701) (lf 11879702701)) (node (lf 131405666967751) (lf 1157562554597195818) (lf 131405666967751) (lf 131405666967751)) (node (lf 1153054011731607728) (lf 7748326143371455447054) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 29688827412503) (lf 7600833264370896437278) (lf 1125993373519118378) (lf 29688827412503)) (node (lf 9076653869361651925158) (lf 9372062995410194464846) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106587159) (lf 78067741605896) (lf 48934106587159) (lf 48934106587159)) (node (lf 1153060609606779068) (lf 93469628776486) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 990895282853224602) (lf 7822320299542938452008) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 4094074909) (lf 1157518572252381198) (lf 4094074909) (lf 4094074909)) (node (lf 50033349713947) (lf 801734195516096520) (lf 50033349713947) (lf 50033349713947)) (node (lf 3391797) (lf 693636808403271702) (lf 3391797) (lf 3391797))) (node (node (lf 102816082665643) (lf 7896125292435443646508) (lf 102816082665643) (lf 102816082665643)) (node (lf 5772001351) (lf 1071941381091762202) (lf 5772001351) (lf 5772001351)) (node (lf 17114587343) (lf 675616917167456268) (lf 17114587343) (lf 17114587343)) (node (lf 6641602564839673528336) (lf 84669643391002) (lf 6641602564839673528336) (lf 6641602564839673528336)))) (node (node (node (lf 43432789811215) (lf 7379535382582227583000) (lf 115456506216484) (lf 43432789811215)) (node (lf 100617462112403) (lf 8855364999165921312826) (lf 100617462112403) (lf 100617462112403)) (node (lf 1712209) (lf 1157562556476244038) (lf 1712209) (lf 1712209)) (node (lf 65978684325942) (lf 7453232281387094294542) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 7896026205551422750854) (lf 8855274911780210950174) (lf 9224317890641246437426) (lf 7896026205551422750854)) (node (lf 12416639129) (lf 9372063002007264231514) (lf 12416639129) (lf 12416639129)) (node (lf 135804250415303) (lf 851976) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445881521099734106334) (lf 11409391658) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8191210140627843104910) (lf 9150548923247225389096) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4228341807) (lf 2105380) (lf 4228341807) (lf 4228341807)) (node (lf 138003407855819) (lf 108858631045128) (lf 138003407855819) (lf 138003407855819)) (node (lf 3408201) (lf 1107967979624366102) (lf 3408201) (lf 3408201))) (node (node (lf 90673421238059478307602444) (lf 9372026947921477763116) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12101532535098593320968) (lf 141300532297764) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 2105565) (lf 1125976880844144652) (lf 2105565) (lf 2105565)) (node (lf 7600761203478323494936) (lf 8781415875692177211418) (lf 7600761203478323494936) (lf 7600761203478323494936))))) (node (node (node (node (lf 303113) (lf 6715371531134182948888) (lf 945847186716147748) (lf 303113)) (node (lf 91277957943850287122169870) (lf 9150666020136072118318) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59929625469003) (lf 1157518573862993958) (lf 59929625469003) (lf 59929625469003)) (node (lf 68177036410924) (lf 8781596011980690964492) (lf 68177036410924) (lf 68177036410924))) (node (node (lf 7600842271574514024582) (lf 9372062965723380514840) (lf 7748434242956652068902) (lf 7600842271574514024582)) (node (lf 12617973941) (lf 8855401035659521736776) (lf 12617973941) (lf 12617973941)) (node (lf 16174948497) (lf 141303216980076) (lf 16174948497) (lf 16174948497)) (node (lf 140754200477880) (lf 10067214358) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 87421711769739) (lf 9298239963929923944478) (lf 87421711769739) (lf 87421711769739)) (node (lf 94905178124558541550600218) (lf 17247830024) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973401673) (lf 747682203089190920) (lf 5973401673) (lf 5973401673)) (node (lf 3383707) (lf 135253218738246) (lf 3383707) (lf 3383707))) (node (node (lf 96218610196615) (lf 6862999537914772619308) (lf 96218610196615) (lf 96218610196615)) (node (lf 1056825) (lf 1056884) (lf 1056825) (lf 1056825)) (node (lf 14832853197) (lf 130849669234696) (lf 14832853197) (lf 14832853197)) (node (lf 3490145) (lf 801723204292198422) (lf 3490145) (lf 3490145)))) (node (node (node (lf 40133852274697) (lf 6641611576436974796824) (lf 1125993373518610468) (lf 40133852274697)) (node (lf 7010555477762724118670) (lf 8855274924974350483510) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232104534087) (lf 141298385190950) (lf 52232104534087) (lf 52232104534087)) (node (lf 1144046262788145326) (lf 9530343438) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 936845490254913676) (lf 9371927859933582409756) (lf 91267250618406) (lf 936845490254913676)) (node (lf 101717107859607) (lf 9372062994310682837068) (lf 101717107859607) (lf 101717107859607)) (node (lf 1744981) (lf 765688905285599240) (lf 1744981) (lf 1744981)) (node (lf 139654890217690) (lf 11140382756) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 8043618171440365453450) (lf 7896026211044618059816) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 7010609527555859234970) (lf 1157518572118163468) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16711885001) (lf 7784923144) (lf 16711885001) (lf 16711885001)) (node (lf 3408159) (lf 15972810856) (lf 3408159) (lf 3408159))) (node (node (lf 89464347826477860678582280) (lf 7896044227642150830124) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 2105505) (lf 1157562553255018518) (lf 2105505) (lf 2105505)) (node (lf 8523604055) (lf 111060070252556) (lf 8523604055) (lf 8523604055)) (node (lf 3539325) (lf 82471157596182) (lf 3539325) (lf 3539325)))) (node (node (node (lf 42334217707533) (lf 7896017195049270280216) (lf 1107994367903711268) (lf 42334217707533)) (node (lf 11879686313) (lf 9150566945342316298294) (lf 11879686313) (lf 11879686313)) (node (lf 113813078204559) (lf 141299190399026) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528305913909) (lf 801718802353258510) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 118208171548823) (lf 9150359766565317345310) (lf 9224443987032766529578) (lf 118208171548823)) (node (lf 9076653868811560468630) (lf 9372026969911710318676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232641470487) (lf 78072305008648) (lf 52232641470487) (lf 52232641470487)) (node (lf 69827243729007) (lf 115459861659686) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 17044242358287) (lf 9298059825442386935848) (lf 17044242358287) (lf 17044242358287)) (node (lf 12685107381) (lf 1157540562485264398) (lf 12685107381) (lf 12685107381)) (node (lf 104576584825608357357961242) (lf 1071950177184858120) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3391803) (lf 8781343815899115896854) (lf 3391803) (lf 3391803))) (node (node (lf 102266125508746) (lf 8855364991469339918380) (lf 102266125508746) (lf 102266125508746)) (node (lf 118211393151111) (lf 1157562553523453978) (lf 118211393151111) (lf 118211393151111)) (node (lf 778329) (lf 7748326142271943819276) (lf 778329) (lf 778329)) (node (lf 8043555114444149587984) (lf 1125984577425539098) (lf 8043555114444149587984) (lf 8043555114444149587984)))) (node (node (node (lf 42884040622095) (lf 7600959361861928157208) (lf 130849266532388) (lf 42884040622095)) (node (lf 102266796671155) (lf 8043744288718243676218) (lf 102266796671155) (lf 102266796671155)) (node (lf 5436465169) (lf 1157555959674814538) (lf 5436465169) (lf 5436465169)) (node (lf 139654621749462) (lf 747675611254013966) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 10330573028833030774792) (lf 8043681222930297585694) (lf 1071954575634579506) (lf 10330573028833030774792)) (node (lf 16711622837) (lf 9372081032898448162936) (lf 16711622837) (lf 16711622837)) (node (lf 135804653068499) (lf 16509747208) (lf 135804653068499) (lf 135804653068499)) (node (lf 2105473) (lf 137450362978346) (lf 2105473) (lf 2105473))) (node (node (lf 270361) (lf 9298140890235679752232) (lf 270361) (lf 270361)) (node (lf 8523341879) (lf 17248370730) (lf 8523341879) (lf 8523341879)) (node (lf 9224371956933029675210) (lf 1107994367903711240) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3457357) (lf 7305658333195195957270) (lf 3457357) (lf 3457357))) (node (node (lf 103365905588394) (lf 6863008546213539004462) (lf 103365905588394) (lf 103365905588394)) (node (lf 1663051) (lf 141301337702436) (lf 1663051) (lf 1663051)) (node (lf 9445732885817342951584) (lf 8781397853597086302220) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 6641539518842936737816) (lf 8781541976481743814682) (lf 6641539518842936737816) (lf 6641539518842936737816))))) (node (node (node (node (lf 11208351879) (lf 7600815246673852039192) (lf 91267250044964) (lf 11208351879)) (node (lf 131403519221931) (lf 8043618184630142189620) (lf 131403519221931) (lf 131403519221931)) (node (lf 14027432139) (lf 1157536166049300518) (lf 14027432139) (lf 14027432139)) (node (lf 62129856700463) (lf 1107962482066784268) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 44531361898505) (lf 8043492070646436053020) (lf 9076599816266155704358) (lf 44531361898505)) (node (lf 65424767508519) (lf 9150566955237920948296) (lf 65424767508519) (lf 65424767508519)) (node (lf 5772050515) (lf 141303217029230) (lf 5772050515) (lf 5772050515)) (node (lf 2056315) (lf 137449020801046) (lf 2056315) (lf 2056315))) (node (node (lf 120407060603027) (lf 7895981175048344272936) (lf 120407060603027) (lf 120407060603027)) (node (lf 103916399583387) (lf 141303753916424) (lf 103916399583387) (lf 103916399583387)) (node (lf 8120901717) (lf 84669643309064) (lf 8120901717) (lf 8120901717)) (node (lf 3408153) (lf 13556875338) (lf 3408153) (lf 3408153))) (node (node (lf 95668787273862) (lf 7822230229749414133804) (lf 95668787273862) (lf 95668787273862)) (node (lf 1564849) (lf 82465788272662) (lf 1564849) (lf 1564849)) (node (lf 16980353237) (lf 78074720927756) (lf 16980353237) (lf 16980353237)) (node (lf 3482023) (lf 891795196571336726) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11476770955) (lf 7527055291976643887128) (lf 97863514603556) (lf 11476770955)) (node (lf 8781505959783715618958) (lf 8855337975369133785142) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 52232104534031) (lf 1157533967294447658) (lf 52232104534031) (lf 52232104534031)) (node (lf 62129856946257) (lf 675618011847245838) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12013756563) (lf 6715371534432717832222) (lf 7748434245155675324458) (lf 12013756563)) (node (lf 100617327796375) (lf 9298122896727891165262) (lf 100617327796375) (lf 100617327796375)) (node (lf 1531287651155091538) (lf 76973061799944) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 139654822838458) (lf 13556596772) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 10478164982626875817996) (lf 7379535391378320605224) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 9224218816401005428890) (lf 1157560353560641548) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 51133398278219) (lf 801731996492808200) (lf 51133398278219) (lf 51133398278219)) (node (lf 3522847) (lf 15972810860) (lf 3522847) (lf 3522847))) (node (node (lf 101166882300070) (lf 9297996777246626889772) (lf 101166882300070) (lf 101166882300070)) (node (lf 1745097) (lf 1157522971104264218) (lf 1745097) (lf 1745097)) (node (lf 8523603999) (lf 130851279847436) (lf 8523603999) (lf 8523603999)) (node (lf 3473791) (lf 9224443976037650251798) (lf 3473791) (lf 3473791)))) (node (node (node (lf 112711552966797) (lf 7527091320773662916632) (lf 111057922768932) (lf 112711552966797)) (node (lf 16174686377) (lf 9298276005921082507318) (lf 16174686377) (lf 16174686377)) (node (lf 131406606491847) (lf 1157560356110778418) (lf 131406606491847) (lf 131406606491847)) (node (lf 68177573347380) (lf 78072305188878) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 100615985488007) (lf 8855220868584682405918) (lf 891810590539431986) (lf 100615985488007)) (node (lf 8120639543) (lf 9371927891819419615318) (lf 8120639543) (lf 8120639543)) (node (lf 65427317907527) (lf 10334978056) (lf 65427317907527) (lf 65427317907527)) (node (lf 115457138711704186634616894) (lf 11141021734) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 86441664369572614550798350) (lf 7896134297435675148328) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12685058221) (lf 141296774578190) (lf 12685058221) (lf 12685058221)) (node (lf 121510733439131) (lf 891810587452260360) (lf 121510733439131) (lf 121510733439131)) (node (lf 3375425) (lf 801723200399769622) (lf 3375425) (lf 3375425))) (node (node (lf 59926672416811) (lf 8855401020266358947884) (lf 59926672416811) (lf 59926672416811)) (node (lf 117661570228358) (lf 141298384551972) (lf 117661570228358) (lf 117661570228358)) (node (lf 1056861) (lf 801717702841630732) (lf 1056861) (lf 1056861)) (node (lf 9371720687753653223440) (lf 747682207518474266) (lf 9371720687753653223440) (lf 9371720687753653223440)))) (node (node (node (lf 96217938927759) (lf 9298059816646293913624) (lf 130849266565156) (lf 96217938927759)) (node (lf 1482805) (lf 8855419042361449857082) (lf 1482805) (lf 1482805)) (node (lf 7583965257) (lf 141301337882706) (lf 7583965257) (lf 7583965257)) (node (lf 1144050661371592886) (lf 891790798524825614) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 972878685320454294) (lf 9298077834343338311710) (lf 1126010965705162826) (lf 972878685320454294)) (node (lf 9150418326558640242840) (lf 141296773742600) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 135804116164759) (lf 765694402843820040) (lf 135804116164759) (lf 135804116164759)) (node (lf 1056881) (lf 11946229810) (lf 1056881) (lf 1056881))) (node (node (lf 1319065) (lf 9372026945722454507560) (lf 1319065) (lf 1319065)) (node (lf 12819325103) (lf 13557047370) (lf 12819325103) (lf 12819325103)) (node (lf 9224362949183415074970) (lf 111058459639816) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3375445) (lf 747680008763654166) (lf 3375445) (lf 3375445))) (node (node (lf 103365905588364) (lf 7600959373956556062766) (lf 103365905588364) (lf 103365905588364)) (node (lf 6040420427) (lf 130849265975329) (lf 6040420427) (lf 6040420427)) (node (lf 66527500509225) (lf 9076563773175485513740) (lf 66527500509225) (lf 66527500509225)) (node (lf 7526983234382605828120) (lf 8781596019677272358938) (lf 7526983234382605828120) (lf 7526983234382605828120))))) (node (node (node (node (lf 13356032135) (lf 8855193843688383250456) (lf 891806189405683748) (lf 13356032135)) (node (lf 96218744414351) (lf 8855419039062914973748) (lf 96218744414351) (lf 96218744414351)) (node (lf 121509793849485) (lf 91270270484518) (lf 121509793849485) (lf 121509793849485)) (node (lf 61580100878382) (lf 9529753614) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 82209907429036952849072140) (lf 6862963500321660567580) (lf 891803992932794406) (lf 82209907429036952849072140)) (node (lf 65424633258023) (lf 8855365009061525962828) (lf 65424633258023) (lf 65424633258023)) (node (lf 118211795902611) (lf 141304022384756) (lf 118211795902611) (lf 118211795902611)) (node (lf 69827243499579) (lf 108861986488346) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 102815008776339) (lf 7379481348182792060968) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015911276699) (lf 1157503178955145228) (lf 105015911276699) (lf 105015911276699)) (node (lf 8120901657) (lf 93461307228168) (lf 8120901657) (lf 8120901657)) (node (lf 3522841) (lf 137452510462026) (lf 3522841) (lf 3522841))) (node (node (lf 22542605918217) (lf 9150395803058917769260) (lf 22542605918217) (lf 22542605918217)) (node (lf 1548465) (lf 1157533965952270358) (lf 1548465) (lf 1548465)) (node (lf 16980353181) (lf 8781289767206029213708) (lf 16980353181) (lf 16980353181)) (node (lf 3424633) (lf 9076707893861119770646) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13624270987) (lf 8043564126041450856472) (lf 1107983372787269668) (lf 13624270987)) (node (lf 7583703087) (lf 7896134305132256542774) (lf 7583703087) (lf 7583703087)) (node (lf 100949364644900102929432590) (lf 141298653560874) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507191877809) (lf 675618016410648590) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1237015) (lf 6420241643651337650206) (lf 909820591002435626) (lf 1237015)) (node (lf 135802505322663) (lf 9298140911126400680014) (lf 135802505322663) (lf 135802505322663)) (node (lf 120960776315090) (lf 1125976880843948040) (lf 120960776315090) (lf 120960776315090)) (node (lf 114852675792889672121417788) (lf 15972810788) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 103914386186381) (lf 9150422822457658785832) (lf 103914386186381) (lf 103914386186381)) (node (lf 4094124077) (lf 1157509776159227918) (lf 4094124077) (lf 4094124077)) (node (lf 52232909905947) (lf 1071947978161569800) (lf 52232909905947) (lf 52232909905947)) (node (lf 3506477) (lf 137454926381166) (lf 3506477) (lf 3506477))) (node (node (lf 31888924573739) (lf 8855337969871575646252) (lf 31888924573739) (lf 31888924573739)) (node (lf 47834058006599) (lf 945844442769276954) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967070879) (lf 675616912335618060) (lf 14967070879) (lf 14967070879)) (node (lf 6346391609265000529936) (lf 891797393312612378) (lf 6346391609265000529936) (lf 6346391609265000529936)))) (node (node (node (lf 918828892453707914) (lf 8043600154838469885976) (lf 1126010965704917028) (lf 918828892453707914)) (node (lf 3624304691) (lf 8855337977568157040698) (lf 3624304691) (lf 3624304691)) (node (lf 8781587041621250719886) (lf 141300532576326) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 66528440148023) (lf 1107963581577854990) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 7895918115861830975622) (lf 9297969747952281223198) (lf 8781560004074392862770) (lf 7895918115861830975622)) (node (lf 8120639529) (lf 9372062999808240975958) (lf 8120639529) (lf 8120639529)) (node (lf 103367511432038939215052822) (lf 11945787400) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204578889951) (lf 108863060230186) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 105014031999119) (lf 9298086847040151207976) (lf 105014031999119) (lf 105014031999119)) (node (lf 16980091053) (lf 17248239642) (lf 16980091053) (lf 16980091053)) (node (lf 138003676356819) (lf 1071954575231434760) (lf 138003676356819) (lf 138003676356819)) (node (lf 3506497) (lf 82470351699990) (lf 3506497) (lf 3506497))) (node (node (lf 59926403964941) (lf 9298140892434703007788) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729259986953) (lf 97865192325156) (lf 57729259986953) (lf 57729259986953)) (node (lf 1827025) (lf 76973061996556) (lf 1827025) (lf 1827025)) (node (lf 5829873772398985314328) (lf 9076545766473557393434) (lf 5829873772398985314328) (lf 5829873772398985314328)))) (node (node (node (lf 113811198697611) (lf 8043708241229526974488) (lf 1108016358136594468) (lf 113811198697611)) (node (lf 64324987412517) (lf 9298239979323086733370) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027448521) (lf 141301337981010) (lf 14027448521) (lf 14027448521)) (node (lf 66528440393785) (lf 10066624534) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 50029859676187) (lf 9371873817837565493278) (lf 1126010965705261130) (lf 50029859676187)) (node (lf 33539064422427) (lf 82472029306888) (lf 33539064422427) (lf 33539064422427)) (node (lf 9076798002144061571270) (lf 945838390622994440) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2105585) (lf 135251876560946) (lf 2105585) (lf 2105585))) (node (node (lf 3557138469) (lf 6641611587432091074604) (lf 3557138469) (lf 3557138469)) (node (lf 12819292319) (lf 1319016) (lf 12819292319) (lf 12819292319)) (node (lf 6241869901) (lf 115455969345544) (lf 6241869901) (lf 6241869901)) (node (lf 3424599) (lf 6567806584643981230102) (lf 3424599) (lf 3424599))) (node (node (lf 61026184060971) (lf 8043708253324154880046) (lf 61026184060971) (lf 61026184060971)) (node (lf 120410416439435) (lf 10805477412) (lf 120410416439435) (lf 120410416439435)) (node (lf 65977744687144) (lf 9076599801972504543244) (lf 65977744687144) (lf 65977744687144)) (node (lf 8043492068447412797464) (lf 1071941381092343834) (lf 8043492068447412797464) (lf 8043492068447412797464)))))) (node (node (node (node (node (lf 1204363) (lf 6346436649659320827928) (lf 801731996492808228) (lf 1204363)) (node (lf 61026049810447) (lf 9150548926545760272430) (lf 61026049810447) (lf 61026049810447)) (node (lf 119860593516682) (lf 137449758998564) (lf 119860593516682) (lf 119860593516682)) (node (lf 68177238007884) (lf 9224281840953506480140) (lf 68177238007884) (lf 68177238007884))) (node (node (lf 7600770206283894702214) (lf 8043744270026546003992) (lf 7305676356389798494246) (lf 7600770206283894702214)) (node (lf 103366442524850) (lf 9150512912042392404040) (lf 103366442524850) (lf 103366442524850)) (node (lf 14027432081) (lf 17247928424) (lf 14027432081) (lf 14027432081)) (node (lf 113643749955257345633878072) (lf 111060741341206) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 49481915793435) (lf 9298140884738121613342) (lf 49481915793435) (lf 49481915793435)) (node (lf 67623924949019) (lf 141300532297736) (lf 67623924949019) (lf 67623924949019)) (node (lf 9076798001593970114710) (lf 1107967979624251400) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3514795) (lf 13288439878) (lf 3514795) (lf 3514795))) (node (node (lf 3624206375) (lf 9150368781461153497132) (lf 3624206375) (lf 3624206375)) (node (lf 9371806279240076607646) (lf 17248927854) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8389369933) (lf 130849266532360) (lf 8389369933) (lf 8389369933)) (node (lf 3408225) (lf 9076563778673043652630) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4899151881) (lf 6641602569237720039448) (lf 1071950177184858148) (lf 4899151881)) (node (lf 131404458746023) (lf 9298276004821570879540) (lf 131404458746023) (lf 131404458746023)) (node (lf 61028331806795) (lf 1071947979437228070) (lf 61028331806795) (lf 61028331806795)) (node (lf 139654084813006) (lf 111060204470286) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 936836693155233932) (lf 8855274910680699322396) (lf 945847188192903206) (lf 936836693155233932)) (node (lf 93694038668630720082395158) (lf 9150666036628746534988) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 117661972979858) (lf 693631310173929480) (lf 117661972979858) (lf 117661972979858)) (node (lf 140204713140443) (lf 130852219371546) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 8043492070650799079562) (lf 8855247895680004816936) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 138001260109995) (lf 76968230133772) (lf 138001260109995) (lf 138001260109995)) (node (lf 14564368585) (lf 6979616776) (lf 14564368585) (lf 14564368585)) (node (lf 3490077) (lf 135254024044626) (lf 3490077) (lf 3490077))) (node (node (lf 57728185999397) (lf 7379535393577343860780) (lf 57728185999397) (lf 57728185999397)) (node (lf 2105529) (lf 1157555956185153558) (lf 2105529) (lf 2105529)) (node (lf 8523604059) (lf 93467883945996) (lf 8523604059) (lf 8523604059)) (node (lf 3416479) (lf 9224317875248083648534) (lf 3416479) (lf 3416479)))) (node (node (node (lf 5167521805) (lf 6715425574329711493144) (lf 108858899480612) (lf 5167521805)) (node (lf 11879702697) (lf 8855401025763917086774) (lf 11879702697) (lf 11879702697)) (node (lf 131405666967695) (lf 1157533967831318578) (lf 131405666967695) (lf 131405666967695)) (node (lf 140753663295664) (lf 693632414920163342) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 47281013456919) (lf 7822194193255813709854) (lf 1107978974741233706) (lf 47281013456919)) (node (lf 9076653869361651925142) (lf 9372081009808703979598) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426915254343) (lf 747675606019325960) (lf 65426915254343) (lf 65426915254343)) (node (lf 1153060609606779068) (lf 97867675353126) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 8117414157133615939724) (lf 7896107275837910876200) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8389107765) (lf 1157522970298957838) (lf 8389107765) (lf 8389107765)) (node (lf 67626072694811) (lf 909820588183601160) (lf 67626072694811) (lf 67626072694811)) (node (lf 3424565) (lf 6125012669280108625942) (lf 3424565) (lf 3424565))) (node (node (lf 102816082649227) (lf 8855355984270085161004) (lf 102816082649227) (lf 102816082649227)) (node (lf 118211393167559) (lf 1157555956453589018) (lf 118211393167559) (lf 118211393167559)) (node (lf 14966972575) (lf 8781325796003048243212) (lf 14966972575) (lf 14966972575)) (node (lf 6862963493724590800912) (lf 1071941381091786778) (lf 6862963493724590800912) (lf 6862963493724590800912)))) (node (node (node (lf 43433863553039) (lf 7600896311467144855576) (lf 1108000964973576228) (lf 43433863553039)) (node (lf 102816485367955) (lf 9150512904345811009594) (lf 102816485367955) (lf 102816485367955)) (node (lf 5436465229) (lf 1157540566511796298) (lf 5436465229) (lf 5436465229)) (node (lf 69277219209270) (lf 7748380186566983991310) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 10330573015638421454856) (lf 9150422816960100646942) (lf 1071954575231877170) (lf 10330573015638421454856)) (node (lf 16711622839) (lf 9298276037806919712880) (lf 16711622839) (lf 16711622839)) (node (lf 119311441649815) (lf 884744) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445881521099733975230) (lf 130853293113386) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8191210140627843072142) (lf 9371909852132142661672) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4228341791) (lf 11140382753) (lf 4228341791) (lf 4228341791)) (node (lf 120410684874907) (lf 108858899480584) (lf 120410684874907) (lf 120410684874907)) (node (lf 3424585) (lf 1125982378402283542) (lf 3424585) (lf 3424585))) (node (node (lf 97318390292621) (lf 9298276000423524368428) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027399367) (lf 141300800765988) (lf 14027399367) (lf 14027399367)) (node (lf 1777873) (lf 6567788564747913576460) (lf 1777873) (lf 1777873)) (node (lf 6198817661073102192664) (lf 9076563780872066908186) (lf 6198817661073102192664) (lf 6198817661073102192664))))) (node (node (node (node (lf 303117) (lf 6862945483724127797272) (lf 91266444738596) (lf 303117)) (node (lf 91277957943850287122137102) (lf 9298239972726016966702) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 59928551710733) (lf 801731996492808225) (lf 59928551710733) (lf 59928551710733)) (node (lf 1957999) (lf 945832895347048460) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 6346391615862070296604) (lf 801732000116785190) (lf 1187857)) (node (lf 1499191) (lf 9150548940839411433544) (lf 1499191) (lf 1499191)) (node (lf 8855378520966094717072) (lf 17247928428) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1153058410315055288) (lf 130851950936086) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 102815008792731) (lf 9372026940224896368670) (lf 102815008792731) (lf 102815008792731)) (node (lf 103916399648939) (lf 17247862792) (lf 103916399648939) (lf 103916399648939)) (node (lf 8120901719) (lf 765696601867108360) (lf 8120901719) (lf 8120901719)) (node (lf 3457297) (lf 137452242026566) (lf 3457297) (lf 3457297))) (node (node (lf 100616656707719) (lf 7379508371979579588652) (lf 100616656707719) (lf 100616656707719)) (node (lf 96718788214909369626001440) (lf 2105460) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353243) (lf 1108016358136594440) (lf 16980353243) (lf 16980353243)) (node (lf 3514795) (lf 8781451902290172985366) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40134926082057) (lf 6715398552731947221016) (lf 891810587452260388) (lf 40134926082057)) (node (lf 8781505959783715651750) (lf 9150422830154240180278) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 61028197556295) (lf 1157560355305472038) (lf 61028197556295) (lf 61028197556295)) (node (lf 139654017433774) (lf 130851414065166) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 10403111059) (lf 6346436652957855711262) (lf 1107976775718043686) (lf 10403111059)) (node (lf 135802102669479) (lf 8043744299713359953998) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327403610195) (lf 909804095508938760) (lf 64327403610195) (lf 64327403610195)) (node (lf 139654890217658) (lf 11408850980) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 8043618172539877081226) (lf 8855256902879259574312) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9224227824150620029098) (lf 141296640262156) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14564270233) (lf 135247849357320) (lf 14564270233) (lf 14564270233)) (node (lf 3440927) (lf 950376) (lf 3440927) (lf 3440927))) (node (node (lf 101166882300070) (lf 8043618180232095678508) (lf 101166882300070) (lf 101166882300070)) (node (lf 9445588753034933305504) (lf 141297579229210) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376054815) (lf 115458116829196) (lf 6376054815) (lf 6376054815)) (node (lf 3359103) (lf 1107967979624955926) (lf 3359103) (lf 3359103)))) (node (node (node (lf 42334217805837) (lf 9371756720948718764056) (lf 1126008766681628708) (lf 42334217805837)) (node (lf 11879686289) (lf 9298140897932261146678) (lf 11879686289) (lf 11879686289)) (node (lf 131406606491851) (lf 141299190431794) (lf 131406606491851) (lf 131406606491851)) (node (lf 68727329169461) (lf 891790796242845710) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 100615985488019) (lf 9297933719155262193694) (lf 9224480015829785559082) (lf 100615985488019)) (node (lf 1515577) (lf 8855419057754612645974) (lf 1515577) (lf 1515577)) (node (lf 65426781003847) (lf 1071934784021839880) (lf 65426781003847) (lf 65426781003847)) (node (lf 69826975227999) (lf 11140923430) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 34636696838159) (lf 9371846801737359360040) (lf 34636696838159) (lf 34636696838159)) (node (lf 12685107373) (lf 141296774479886) (lf 12685107373) (lf 12685107373)) (node (lf 104576584825608357357895706) (lf 93466273333256) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3440955) (lf 9076491721079005593622) (lf 3440955) (lf 3440955))) (node (node (lf 102266259726474) (lf 9298086849239174463532) (lf 102266259726474) (lf 102266259726474)) (node (lf 117661570236615) (lf 91262015537185) (lf 117661570236615) (lf 117661570236615)) (node (lf 1056863) (lf 693631315676971020) (lf 1056863) (lf 1056863)) (node (lf 8855211853688846254096) (lf 6567788572444494970906) (lf 8855211853688846254096) (lf 8855211853688846254096)))) (node (node (node (lf 42884040736783) (lf 7822320290746845429784) (lf 7785480228) (lf 42884040736783)) (node (lf 100067639189650) (lf 9150548933142830039098) (lf 100067639189650) (lf 100067639189650)) (node (lf 5436448841) (lf 141300801110090) (lf 5436448841) (lf 5436448841)) (node (lf 139654621749430) (lf 7453250295785603809294) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 101165808427158) (lf 7822338308443889827870) (lf 9076870038840868192306) (lf 101165808427158)) (node (lf 12416524441) (lf 17247862817) (lf 12416524441) (lf 12416524441)) (node (lf 122609976631447) (lf 16778215432) (lf 122609976631447) (lf 122609976631447)) (node (lf 1056895) (lf 108863597101106) (lf 1056895) (lf 1056895))) (node (node (lf 270353) (lf 9371927866530652176424) (lf 270353) (lf 270353)) (node (lf 8523341871) (lf 17248600134) (lf 8523341871) (lf 8523341871)) (node (lf 8191345281055680184474) (lf 945866977925742600) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3490125) (lf 7453232285785140805654) (lf 3490125) (lf 3490125))) (node (node (lf 96768634470540) (lf 7896026214343152943150) (lf 96768634470540) (lf 96768634470540)) (node (lf 50033081294923) (lf 6979616801) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528037642313) (lf 9076545758776975998988) (lf 66528037642313) (lf 66528037642313)) (node (lf 6715326495137909162008) (lf 891797396399898650) (lf 6715326495137909162008) (lf 6715326495137909162008))))) (node (node (node (node (lf 13355835527) (lf 7822176175558769311768) (lf 1107976775717404708) (lf 13355835527)) (node (lf 131403519221927) (lf 8043708256622689763380) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912724082829) (lf 945847186716147745) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826438094895) (lf 9224479999337111142412) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 26939175837705) (lf 9371657643955939688476) (lf 9224173768856100552742) (lf 26939175837705)) (node (lf 34638307680279) (lf 9298239987019668127816) (lf 34638307680279) (lf 34638307680279)) (node (lf 6040485971) (lf 1157560360137310318) (lf 6040485971) (lf 6040485971)) (node (lf 69827377979483) (lf 10335059994) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 102814874558603) (lf 8855211866882985787432) (lf 102814874558603) (lf 102814874558603)) (node (lf 138001394393259) (lf 141304022384648) (lf 138001394393259) (lf 138001394393259)) (node (lf 5973385241) (lf 84670180179976) (lf 5973385241) (lf 5973385241)) (node (lf 3424537) (lf 130855440597066) (lf 3424537) (lf 3424537))) (node (node (lf 100066833784966) (lf 7896017206044386557996) (lf 100066833784966) (lf 100066833784966)) (node (lf 1564833) (lf 1157516373765963798) (lf 1564833) (lf 1564833)) (node (lf 14832803997) (lf 7748272099076415275020) (lf 14832803997) (lf 14832803997)) (node (lf 3506545) (lf 8781541974282720559126) (lf 3506545) (lf 3506545)))) (node (node (node (lf 13624254603) (lf 7600842268271616311320) (lf 97863783039012) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 9150485880549023481910) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 61028197556239) (lf 1157536166317735978) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129722695761) (lf 6272568603073497448462) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14161240211) (lf 6862945487022662680606) (lf 909820590197129258) (lf 14161240211)) (node (lf 135801968418983) (lf 9371909873022863589454) (lf 135801968418983) (lf 135801968418983)) (node (lf 1531287651155116117) (lf 1071933684510195720) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 2072701) (lf 14093533220) (lf 2072701) (lf 2072701))) (node (node (lf 10478164998020239958042) (lf 7600896320263237877800) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 9224227823600260169882) (lf 1157562552583929868) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 51133398212635) (lf 945847186716147720) (lf 51133398212635) (lf 51133398212635)) (node (lf 3424553) (lf 950380) (lf 3424553) (lf 3424553))) (node (node (lf 12349472937) (lf 9371783753541599313964) (lf 12349472937) (lf 12349472937)) (node (lf 1745101) (lf 891797397272313882) (lf 1745101) (lf 1745101)) (node (lf 14967070935) (lf 9396191244) (lf 14967070935) (lf 14967070935)) (node (lf 3506559) (lf 747682203089272858) (lf 3506559) (lf 3506559)))) (node (node (node (lf 774704907479523466) (lf 7600878297068635340824) (lf 1071967769371164708) (lf 774704907479523466)) (node (lf 16174686353) (lf 9372062982216054931510) (lf 16174686353) (lf 16174686353)) (node (lf 131405532684431) (lf 1157562555134066738) (lf 131405532684431) (lf 131405532684431)) (node (lf 2023543) (lf 78072573624334) (lf 2023543) (lf 2023543))) (node (node (lf 118209782210711) (lf 9297942726354516951070) (lf 7748542335944778924082) (lf 118209782210711)) (node (lf 3825639465) (lf 9150666042126304673878) (lf 3825639465) (lf 3825639465)) (node (lf 65427317907479) (lf 294920) (lf 65427317907479) (lf 65427317907479)) (node (lf 115457138711704186097745982) (lf 135251071254566) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 86441664369572614550765582) (lf 8043708250025619996712) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12685058205) (lf 1157560353694859278) (lf 12685058205) (lf 12685058205)) (node (lf 138003542139083) (lf 909824986230177800) (lf 138003542139083) (lf 138003542139083)) (node (lf 3408193) (lf 891795194289356822) (lf 3408193) (lf 3408193))) (node (node (lf 24741897609229) (lf 9150548925446248644652) (lf 24741897609229) (lf 24741897609229)) (node (lf 1646665) (lf 93467145748516) (lf 1646665) (lf 1646665)) (node (lf 106390194915959185433296928) (lf 891789696731217932) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 9297969740255699828752) (lf 747682207786909722) (lf 9297969740255699828752) (lf 9297969740255699828752)))) (node (node (node (lf 113810124972175) (lf 9371846792941266337816) (lf 135247849947172) (lf 113810124972175)) (node (lf 31339638579237) (lf 9150566947541339553850) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436416017) (lf 141301337915474) (lf 5436416017) (lf 5436416017)) (node (lf 139654554370230) (lf 945833994053369870) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 118759605141657) (lf 7896134291938117009438) (lf 1107996566927278154) (lf 118759605141657)) (node (lf 1531963) (lf 1318920) (lf 1531963) (lf 1531963)) (node (lf 135804653068487) (lf 801723200399654920) (lf 135804653068487) (lf 135804653068487)) (node (lf 2105599) (lf 11946262578) (lf 2105599) (lf 2105599))) (node (node (lf 1319057) (lf 9298275998224501112872) (lf 1319057) (lf 1319057)) (node (lf 12819325087) (lf 17248632906) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956382669815962) (lf 1107996566926999560) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3391829) (lf 8781397859094644441110) (lf 3391829) (lf 3391829))) (node (node (lf 1433647) (lf 8855337970971087274030) (lf 1433647) (lf 1433647)) (node (lf 6040436811) (lf 130850541649956) (lf 6040436811) (lf 6040436811)) (node (lf 65978214719560) (lf 7453286323483111211020) (lf 65978214719560) (lf 65978214719560)) (node (lf 7600770210677578252312) (lf 945840591928442906) (lf 7600770210677578252312) (lf 7600770210677578252312))))) (node (node (node (node (lf 891803995751956615) (lf 9150341748868272947224) (lf 909820588183601188) (lf 891803995751956615)) (node (lf 131403384971431) (lf 9371927873127721943092) (lf 131403384971431) (lf 131403384971431)) (node (lf 14027432077) (lf 91268123000870) (lf 14027432077) (lf 14027432077)) (node (lf 69276682272814) (lf 91268994875406) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 82209907429036952849072136) (lf 7600833263271384809500) (lf 8781541983078813581350) (lf 82209907429036952849072136)) (node (lf 65424633258007) (lf 9298086866831360507980) (lf 65424633258007) (lf 65424633258007)) (node (lf 120410819158163) (lf 1157562559697469558) (lf 120410819158163) (lf 120410819158163)) (node (lf 69277555056730) (lf 111061009776666) (lf 69277555056730) (lf 69277555056730))) (node (node (lf 102815008776331) (lf 7600842277067709333544) (lf 102815008776331) (lf 102815008776331)) (node (lf 138001528610995) (lf 9396297740) (lf 138001528610995) (lf 138001528610995)) (node (lf 14564384981) (lf 97859890610184) (lf 14564384981) (lf 14564384981)) (node (lf 3375389) (lf 14093713490) (lf 3375389) (lf 3375389))) (node (node (lf 57727112241189) (lf 9297969755648862617644) (lf 57727112241189) (lf 57727112241189)) (node (lf 1548449) (lf 1157536164975558678) (lf 1548449) (lf 1548449)) (node (lf 9298154428528259072156) (lf 82472767504396) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3449251) (lf 9224281846451064619030) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11476885643) (lf 8855220865286147522584) (lf 1125997771565187108) (lf 11476885643)) (node (lf 3288703017) (lf 8043708257722201391158) (lf 3288703017) (lf 3288703017)) (node (lf 114912858300615) (lf 1157555957527330858) (lf 114912858300615) (lf 114912858300615)) (node (lf 140753663541456) (lf 675618017215954958) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 47830836387863) (lf 6641602572536254922782) (lf 9076707904856236048426) (lf 47830836387863)) (node (lf 135802505322647) (lf 9371927887421373104206) (lf 135802505322647) (lf 135802505322647)) (node (lf 1761367) (lf 9529573384) (lf 1761367) (lf 1761367)) (node (lf 139105067049149) (lf 950308) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 121506572230797) (lf 9297996775047603634216) (lf 121506572230797) (lf 121506572230797)) (node (lf 4094124061) (lf 88520215789582) (lf 4094124061) (lf 4094124061)) (node (lf 67626341195851) (lf 91267250044936) (lf 67626341195851) (lf 67626341195851)) (node (lf 3359023) (lf 16509747316) (lf 3359023) (lf 3359023))) (node (node (lf 3087368235) (lf 9150485875051465343020) (lf 3087368235) (lf 3087368235)) (node (lf 47284235075655) (lf 1157540563290570778) (lf 47284235075655) (lf 47284235075655)) (node (lf 14967038159) (lf 6272568601973985820684) (lf 14967038159) (lf 14967038159)) (node (lf 7526983229984559317008) (lf 909811792090529818) (lf 7526983229984559317008) (lf 7526983229984559317008)))) (node (node (node (lf 918828892453732493) (lf 9150404799263056248856) (lf 115455700910116) (lf 918828892453732493)) (node (lf 3892740147) (lf 8855355991966666555450) (lf 3892740147) (lf 3892740147)) (node (lf 8781650092566125297806) (lf 141300532609094) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826975031351) (lf 1125977980355772430) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7896026205551489900690) (lf 7379535385880762466334) (lf 909824989048946738) (lf 7896026205551489900690)) (node (lf 8120639513) (lf 9150666044325327929434) (lf 8120639513) (lf 8120639513)) (node (lf 119311441748167) (lf 13288128520) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204578824415) (lf 111062083518506) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 7010483411371519295630) (lf 9371873823335123632168) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 16980091037) (lf 294945) (lf 16980091037) (lf 16980091037)) (node (lf 122610245066907) (lf 1107983372787269640) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522881) (lf 82470620135446) (lf 3522881) (lf 3522881))) (node (node (lf 59927477723173) (lf 9371927868729675431980) (lf 59927477723173) (lf 59927477723173)) (node (lf 12101532535098593321030) (lf 141299189956644) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 2105567) (lf 1071933684510392332) (lf 2105567) (lf 2105567)) (node (lf 6198808653873847435288) (lf 7748398207562563272730) (lf 6198808653873847435288) (lf 6198808653873847435288)))) (node (node (node (lf 113810124955783) (lf 9150512885654113337368) (lf 1126030756914511908) (lf 113810124955783)) (node (lf 11363464596172608782372) (lf 9298276008120105762874) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 16174948559) (lf 1157560358258262098) (lf 16174948559) (lf 16174948559)) (node (lf 66528440295513) (lf 91269531746326) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 50031738724379) (lf 8043744273325080887326) (lf 1071972167417921618) (lf 50031738724379)) (node (lf 34638576115755) (lf 91262015512584) (lf 34638576115755) (lf 34638576115755)) (node (lf 8191327264458147414166) (lf 82470351585288) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3375365) (lf 137450899849266) (lf 3375365) (lf 3375365))) (node (node (lf 28590255439909) (lf 6862972516317008347180) (lf 28590255439909) (lf 28590255439909)) (node (lf 17114325175) (lf 2105448) (lf 17114325175) (lf 17114325175)) (node (lf 6241869853) (lf 115456506216456) (lf 6241869853) (lf 6241869853)) (node (lf 3359067) (lf 7305676347593705472022) (lf 3359067) (lf 3359067))) (node (node (lf 34637770743847) (lf 8855364992568851546158) (lf 34637770743847) (lf 34637770743847)) (node (lf 119860593524939) (lf 8657993764) (lf 119860593524939) (lf 119860593524939)) (node (lf 68727060930637) (lf 7748524300655548481548) (lf 68727060930637) (lf 68727060930637)) (node (lf 8855148807692109463576) (lf 1071941381495046170) (lf 8855148807692109463576) (lf 8855148807692109463576)))))) (node (node (node (node (node (lf 9799024774) (lf 6420223625954293252120) (lf 891803990382395428) (lf 9799024774)) (node (lf 61026049777679) (lf 9371909855430677545006) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679437) (lf 141304022384676) (lf 1679437) (lf 1679437)) (node (lf 68177238007852) (lf 945832894541742092) (lf 68177238007852) (lf 68177238007852))) (node (node (lf 7600842263877932630150) (lf 9150548914451132366872) (lf 7453250308979743342630) (lf 7600842263877932630150)) (node (lf 12349513906) (lf 9298086864632337252424) (lf 12349513906) (lf 12349513906)) (node (lf 16174948553) (lf 141303753916520) (lf 16174948553) (lf 16174948553)) (node (lf 136905775325369) (lf 115458787917846) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 49481915809819) (lf 9371927861033094037534) (lf 49481915809819) (lf 49481915809819)) (node (lf 67623924883483) (lf 111055640731656) (lf 67623924883483) (lf 67623924883483)) (node (lf 1777753) (lf 1125982378402168840) (lf 1777753) (lf 1777753)) (node (lf 3522821) (lf 130855172161606) (lf 3522821) (lf 3522821))) (node (node (lf 3624255527) (lf 9371729710346070769708) (lf 3624255527) (lf 3624255527)) (node (lf 499745) (lf 950305) (lf 499745) (lf 499745)) (node (lf 6241755165) (lf 135247849914376) (lf 6241755165) (lf 6241755165)) (node (lf 3440993) (lf 9224137731262988501014) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4899282953) (lf 7600833261072361553944) (lf 93466273333284) (lf 4899282953)) (node (lf 131403384938639) (lf 7896044233139708969014) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535523139599) (lf 1157555957258895398) (lf 44535523139599) (lf 44535523139599)) (node (lf 139654084812974) (lf 115458251046926) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 7674638256168252850316) (lf 9297996768450533867548) (lf 8781596026274342125606) (lf 7674638256168252850316)) (node (lf 101717107957927) (lf 9298239989218691383372) (lf 101717107957927) (lf 101717107957927)) (node (lf 119860996235410) (lf 76968229961736) (lf 119860996235410) (lf 119860996235410)) (node (lf 140204713140411) (lf 10335715354) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 8043618172539944263826) (lf 9297969753449839362088) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 138001260109979) (lf 88520081571852) (lf 138001260109979) (lf 138001260109979)) (node (lf 16711885013) (lf 7248052232) (lf 16711885013) (lf 16711885013)) (node (lf 3522845) (lf 137453047332946) (lf 3522845) (lf 3522845))) (node (node (lf 57727112224777) (lf 7527109346167288709164) (lf 57727112224777) (lf 57727112224777)) (node (lf 1450145) (lf 141297311449110) (lf 1450145) (lf 1450145)) (node (lf 6376087583) (lf 97865930522636) (lf 6376087583) (lf 6376087583)) (node (lf 3441021) (lf 1071939182069088278) (lf 3441021) (lf 3441021)))) (node (node (node (lf 24740957921293) (lf 7379508360984463310872) (lf 1071965570347876388) (lf 24740957921293)) (node (lf 11879702673) (lf 9150548930943806783542) (lf 11879702673) (lf 11879702673)) (node (lf 122609439695047) (lf 1157536166854606898) (lf 122609439695047) (lf 122609439695047)) (node (lf 68727597867093) (lf 747675606019506190) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 47282624069655) (lf 8043555122140730982430) (lf 1071950177588068394) (lf 47282624069655)) (node (lf 9076626847213796245654) (lf 8855419056655101018196) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106488855) (lf 801718802353078280) (lf 48934106488855) (lf 48934106488855)) (node (lf 140754468700348) (lf 108862791794726) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 990895282853224588) (lf 8043681228427855724584) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 8389107757) (lf 1157533965415399438) (lf 8389107757) (lf 8389107757)) (node (lf 67626072629275) (lf 945849385739436040) (lf 67626072629275) (lf 67626072629275)) (node (lf 3506487) (lf 6272586621870053474326) (lf 3506487) (lf 3506487))) (node (node (lf 102266259734699) (lf 9150503889449974857772) (lf 102266259734699) (lf 102266259734699)) (node (lf 113812943986823) (lf 141297579884570) (lf 113812943986823) (lf 113812943986823)) (node (lf 17114587295) (lf 693631310845132812) (lf 17114587295) (lf 17114587295)) (node (lf 7379472327789397770256) (lf 84670180261914) (lf 7379472327789397770256) (lf 7379472327789397770256)))) (node (node (node (lf 43433863667727) (lf 7896044216647034552344) (lf 1126015363751493668) (lf 43433863667727)) (node (lf 102816619585683) (lf 9298086856935755857978) (lf 102816619585683) (lf 102816619585683)) (node (lf 5436465225) (lf 141300801011786) (lf 5436465225) (lf 5436465225)) (node (lf 140204444672215) (lf 747675610448707598) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10330573028833030774806) (lf 9297996769550045495326) (lf 1107983372787712050) (lf 10330573028833030774806)) (node (lf 12416622761) (lf 9372063014101892137072) (lf 12416622761) (lf 12416622761)) (node (lf 135804250415255) (lf 15972810760) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445881521099197104318) (lf 11409457194) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 270367) (lf 8855419032465845207080) (lf 270367) (lf 270367)) (node (lf 8523341883) (lf 11408850977) (lf 8523341883) (lf 8523341883)) (node (lf 138003407855771) (lf 1071965570347876360) (lf 138003407855771) (lf 138003407855771)) (node (lf 3457353) (lf 6272640665065582018582) (lf 3457353) (lf 3457353))) (node (node (lf 103915460059277) (lf 9372080991117006307372) (lf 103915460059277) (lf 103915460059277)) (node (lf 14564270279) (lf 115454224138273) (lf 14564270279) (lf 14564270279)) (node (lf 2105561) (lf 7748380185467472363532) (lf 2105561) (lf 2105561)) (node (lf 6346391613663047041048) (lf 7748434236359582302234) (lf 6346391613663047041048) (lf 6346391613663047041048))))) (node (node (node (node (lf 142938927628296) (lf 7379454317788934766616) (lf 91266713174052) (lf 142938927628296)) (node (lf 97318524510375) (lf 9372062977818008420398) (lf 97318524510375) (lf 97318524510375)) (node (lf 12249052440094493458444) (lf 1157522971909570598) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 69826572574799) (lf 76973062553612) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 9346855575561) (lf 6641539521041959993372) (lf 801732000385220646) (lf 9346855575561)) (node (lf 31339772796951) (lf 9371909869724328706120) (lf 31339772796951) (lf 31339772796951)) (node (lf 1728595) (lf 141303753916524) (lf 1728595) (lf 1728595)) (node (lf 1153058410315055288) (lf 10067279894) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 120407194837147) (lf 9372080983420424912926) (lf 120407194837147) (lf 120407194837147)) (node (lf 103916399648923) (lf 141303216979976) (lf 103916399648923) (lf 103916399648923)) (node (lf 5973401625) (lf 891797393312530440) (lf 5973401625) (lf 5973401625)) (node (lf 3522833) (lf 115462277578826) (lf 3522833) (lf 3522833))) (node (node (lf 100617059360903) (lf 7527082324569524437036) (lf 100617059360903) (lf 100617059360903)) (node (lf 1564861) (lf 17248993398) (lf 1564861) (lf 1564861)) (node (lf 14832853149) (lf 137447141703688) (lf 14832853149) (lf 14832853149)) (node (lf 3539297) (lf 9076599807470062682134) (lf 3539297) (lf 3539297)))) (node (node (node (lf 9597722763) (lf 6862972505321892069400) (lf 909824986230177828) (lf 9597722763)) (node (lf 8781442908838841073806) (lf 9297996782744185028662) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 43435743043599) (lf 1157562554328760358) (lf 43435743043599) (lf 43435743043599)) (node (lf 1974385) (lf 9530408974) (lf 1974385) (lf 1974385))) (node (node (lf 12013723795) (lf 6420223629252828135454) (lf 1125991174495961126) (lf 12013723795)) (node (lf 135802102669463) (lf 8855401038958056620110) (lf 135802102669463) (lf 135802102669463)) (node (lf 64327672045651) (lf 945832893064773640) (lf 64327672045651) (lf 64327672045651)) (node (lf 1144052860663316666) (lf 11945787428) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1286173) (lf 9150404808059149271080) (lf 1286173) (lf 1286173)) (node (lf 9224227824150620029082) (lf 141296640294924) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16711884953) (lf 137447141048328) (lf 16711884953) (lf 16711884953)) (node (lf 3473695) (lf 16509747304) (lf 3473695) (lf 3473695))) (node (node (lf 11812544678) (lf 8855274919476792344620) (lf 11812544678) (lf 11812544678)) (node (lf 14295867593) (lf 1157516374034399258) (lf 14295867593) (lf 14295867593)) (node (lf 8523604047) (lf 9396092940) (lf 8523604047) (lf 8523604047)) (node (lf 3383707) (lf 1071939182471790614) (lf 3383707) (lf 3383707)))) (node (node (node (lf 112710479093899) (lf 6863008534118911098904) (lf 945866977925742628) (lf 112710479093899)) (node (lf 16174686381) (lf 9150666024534118629430) (lf 16174686381) (lf 16174686381)) (node (lf 122609439694991) (lf 1157555958064201778) (lf 122609439694991) (lf 122609439694991)) (node (lf 68177774944340) (lf 909805195020763150) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 118208171532435) (lf 9371720695450234617886) (lf 891810589734125618) (lf 118208171532435)) (node (lf 3825655861) (lf 9150566962934502342742) (lf 3825655861) (lf 3825655861)) (node (lf 47834326425623) (lf 78073110315016) (lf 47834326425623) (lf 47834326425623)) (node (lf 69826975227967) (lf 11140956198) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 52228882882575) (lf 8855355982071061905448) (lf 52228882882575) (lf 52228882882575)) (node (lf 12685107357) (lf 141296774512654) (lf 12685107357) (lf 12685107357)) (node (lf 121510733439179) (lf 1107978974740693000) (lf 121510733439179) (lf 121510733439179)) (node (lf 3506491) (lf 747680004066017302) (lf 3506491) (lf 3506491))) (node (node (lf 1417261) (lf 9371873825534146887724) (lf 1417261) (lf 1417261)) (node (lf 113263121064070) (lf 91270269943844) (lf 113263121064070) (lf 113263121064070)) (node (lf 778273) (lf 747674506507878412) (lf 778273) (lf 778273)) (node (lf 9150359758868735950864) (lf 7305658335394219212826) (lf 9150359758868735950864) (lf 9150359758868735950864)))) (node (node (node (lf 87420906365067) (lf 7896107267041817853976) (lf 135247849914404) (lf 87420906365067)) (node (lf 102266662445202) (lf 9298122885732774887482) (lf 102266662445202) (lf 102266662445202)) (node (lf 7583965261) (lf 1157560357721391178) (lf 7583965261) (lf 7583965261)) (node (lf 1144050661371592886) (lf 7748434229762512535566) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 118757994471574) (lf 8043699237328807100446) (lf 9224480020227832070194) (lf 118757994471574)) (node (lf 16711622825) (lf 76968028635144) (lf 16711622825) (lf 16711622825)) (node (lf 135804116164807) (lf 82465788182536) (lf 135804116164807) (lf 135804116164807)) (node (lf 1056893) (lf 111062620389426) (lf 1056893) (lf 1056893))) (node (node (lf 1319071) (lf 9150666016837537234984) (lf 1319071) (lf 1319071)) (node (lf 8523341855) (lf 13556596769) (lf 8523341855) (lf 8523341855)) (node (lf 9224371956933029675162) (lf 111057654333448) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3539277) (lf 7748380190965030502422) (lf 3539277) (lf 3539277))) (node (node (lf 846773498580123788) (lf 9150404811357684154414) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 49483258363979) (lf 17247830052) (lf 49483258363979) (lf 49483258363979)) (node (lf 66528037642281) (lf 6567806579146423091212) (lf 66528037642281) (lf 66528037642281)) (node (lf 6862900447727854010392) (lf 945840591123136538) (lf 6862900447727854010392) (lf 6862900447727854010392))))) (node (node (node (node (lf 11208417415) (lf 7895963151853741735960) (lf 1125991174495322148) (lf 11208417415)) (node (lf 131403519221903) (lf 8855364995867386429492) (lf 131403519221903) (lf 131403519221903)) (node (lf 14832738507) (lf 1157540564095877158) (lf 14832738507) (lf 14832738507)) (node (lf 69276749652046) (lf 82472901722126) (lf 69276749652046) (lf 69276749652046))) (node (node (lf 44531361882121) (lf 7379454319987958022172) (lf 7748524314949199642662) (lf 44531361882121)) (node (lf 65425170161715) (lf 9372026963314640552008) (lf 65425170161715) (lf 65425170161715)) (node (lf 6040502355) (lf 1157562559160598638) (lf 6040502355) (lf 6040502355)) (node (lf 69827377979451) (lf 91269800181786) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 120407060603019) (lf 9150359772062875484200) (lf 120407060603019) (lf 120407060603019)) (node (lf 138001394393243) (lf 639588115115261964) (lf 138001394393243) (lf 138001394393243)) (node (lf 8120901705) (lf 1107970178647539720) (lf 8120901705) (lf 8120901705)) (node (lf 3473689) (lf 13556940874) (lf 3473689) (lf 3473689))) (node (node (lf 100067236438150) (lf 8043591158634331406380) (lf 100067236438150) (lf 100067236438150)) (node (lf 2105535) (lf 1157518572789252118) (lf 2105535) (lf 2105535)) (node (lf 16980353229) (lf 639588119879991308) (lf 16980353229) (lf 16980353229)) (node (lf 3375481) (lf 891795197376643094) (lf 3375481) (lf 3375481)))) (node (node (node (lf 10403045515) (lf 7822203197156533583896) (lf 1071954575231434788) (lf 10403045515)) (node (lf 3288719401) (lf 9371846809433940754486) (lf 3288719401) (lf 3288719401)) (node (lf 52232104501263) (lf 1157540564364312618) (lf 52232104501263) (lf 52232104501263)) (node (lf 62129722695729) (lf 6567716508253387145230) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14161436819) (lf 7379454321087469649950) (lf 909820590465564714) (lf 14161436819)) (node (lf 135801968418967) (lf 8855419053356566134862) (lf 135801968418967) (lf 135801968418967)) (node (lf 14564368595) (lf 76973598670856) (lf 14564368595) (lf 14564368595)) (node (lf 68727732084845) (lf 852004) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 85837127663781805736280076) (lf 8043618178033072422952) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1548349) (lf 10805690382) (lf 1548349) (lf 1548349)) (node (lf 52232909905995) (lf 91266444738568) (lf 52232909905995) (lf 52232909905995)) (node (lf 3391789) (lf 15972860014) (lf 3391789) (lf 3391789))) (node (node (lf 1400875) (lf 7896107278036934131756) (lf 1400875) (lf 1400875)) (node (lf 14228750536) (lf 1157533966220705818) (lf 14228750536) (lf 14228750536)) (node (lf 14967070927) (lf 135249326424076) (lf 14967070927) (lf 14967070927)) (node (lf 3539327) (lf 765696601867190298) (lf 3539327) (lf 3539327)))) (node (node (node (lf 918820095555379338) (lf 7822239225953552613400) (lf 111058459639844) (lf 918820095555379338)) (node (lf 1466419) (lf 9372080996614564446262) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125297862) (lf 1157536168196784198) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69827109511255) (lf 1071934784022020110) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 118209782145159) (lf 6862999530218191224862) (lf 909824988243640370) (lf 118209782145159)) (node (lf 3825639449) (lf 9298239994716249522262) (lf 3825639449) (lf 3825639449)) (node (lf 65426780905495) (lf 11140382728) (lf 65426780905495) (lf 65426780905495)) (node (lf 115457138711701987074490430) (lf 137450094542886) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 87421577519247) (lf 8855364989270316662824) (lf 87421577519247) (lf 87421577519247)) (node (lf 16980091061) (lf 1157562552718147598) (lf 16980091061) (lf 16980091061)) (node (lf 138003542139035) (lf 97863514603528) (lf 138003542139035) (lf 138003542139035)) (node (lf 3440961) (lf 909809593067274262) (lf 3440961) (lf 3440961))) (node (node (lf 59926403964965) (lf 9298122878036193493036) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729796874311) (lf 141298653020196) (lf 57729796874311) (lf 57729796874311)) (node (lf 1827037) (lf 945832893064970252) (lf 1827037) (lf 1827037)) (node (lf 9371765723749927010320) (lf 8781397861293667696666) (lf 9371765723749927010320) (lf 9371765723749927010320)))) (node (node (node (lf 113811198713999) (lf 7822347312344609701912) (lf 137447141638180) (lf 113811198713999)) (node (lf 64325255864371) (lf 9371927876426256826426) (lf 64325255864371) (lf 64325255864371)) (node (lf 7583965201) (lf 1071972167417741345) (lf 7583965201) (lf 7583965201)) (node (lf 2039929) (lf 1071934784022577166) (lf 2039929) (lf 2039929))) (node (node (lf 1269787) (lf 8043708244528061857822) (lf 1071967769774112842) (lf 1269787)) (node (lf 33539064487979) (lf 1056776) (lf 33539064487979) (lf 33539064487979)) (node (lf 122609976533143) (lf 891795194289242120) (lf 122609976533143) (lf 122609976533143)) (node (lf 2105597) (lf 130853829984306) (lf 2105597) (lf 2105597))) (node (node (lf 3020234789) (lf 9372062974519473537064) (lf 3020234789) (lf 3020234789)) (node (lf 17114325179) (lf 14093533217) (lf 17114325179) (lf 17114325179)) (node (lf 1810525) (lf 1126010965704917000) (lf 1810525) (lf 1810525)) (node (lf 3424597) (lf 747680009300525078) (lf 3424597) (lf 3424597))) (node (node (lf 26941189349415) (lf 9150485876150976970798) (lf 26941189349415) (lf 26941189349415)) (node (lf 120410416455883) (lf 141303216980004) (lf 120410416455883) (lf 120410416455883)) (node (lf 65978214719528) (lf 7748434228663000907788) (lf 65978214719528) (lf 65978214719528)) (node (lf 7822131139562495524888) (lf 9076743924857162055706) (lf 7822131139562495524888) (lf 7822131139562495524888))))) (node (node (node (node (lf 1677860873) (lf 9297915701458217795608) (lf 945849385739436068) (lf 1677860873)) (node (lf 105015105904783) (lf 9150666023434607001652) (lf 105015105904783) (lf 105015105904783)) (node (lf 14832738445) (lf 141298385092646) (lf 14832738445) (lf 14832738445)) (node (lf 140203907735727) (lf 93468018163726) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 82209907429036952849055752) (lf 9371720694350722990108) (lf 8781559997477323096102) (lf 82209907429036952849055752)) (node (lf 65425170161703) (lf 8855392030659290234956) (lf 65425170161703) (lf 65425170161703)) (node (lf 120410953375891) (lf 639588113840177160) (lf 120410953375891) (lf 120410953375891)) (node (lf 69277555056698) (lf 115459056353306) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 120409073901723) (lf 8855220874082240544808) (lf 120409073901723) (lf 120409073901723)) (node (lf 138001528610987) (lf 17248124940) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564384969) (lf 108856349065224) (lf 14564384969) (lf 14564384969)) (node (lf 3391773) (lf 14093746258) (lf 3391773) (lf 3391773))) (node (node (lf 57727649128487) (lf 9371756731943835041836) (lf 57727649128487) (lf 57727649128487)) (node (lf 2105533) (lf 1157540563022135318) (lf 2105533) (lf 2105533)) (node (lf 1826911) (lf 84671790792716) (lf 1826911) (lf 1826911)) (node (lf 3473785) (lf 945838392099880982) (lf 3473785) (lf 3473785)))) (node (node (node (lf 13624369291) (lf 9150368770466037219352) (lf 909835981346619428) (lf 13624369291)) (node (lf 7583703081) (lf 8855364996966898057270) (lf 7583703081) (lf 7583703081)) (node (lf 131405666967755) (lf 141298653626410) (lf 131405666967755) (lf 131405666967755)) (node (lf 140753663541424) (lf 9076473702282449567758) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 47832447000599) (lf 6862963501421172195358) (lf 9224281857446180896810) (lf 47832447000599)) (node (lf 135801968320663) (lf 9150666037728258162766) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106587207) (lf 675618010907656200) (lf 48934106587207) (lf 48934106587207)) (node (lf 140754468946140) (lf 16509747236) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 121508719730829) (lf 9371783751342576058408) (lf 121508719730829) (lf 121508719730829)) (node (lf 8389107771) (lf 141296773922830) (lf 8389107771) (lf 8389107771)) (node (lf 52232909840411) (lf 1107976775717404680) (lf 52232909840411) (lf 52232909840411)) (node (lf 3457327) (lf 16778215540) (lf 3457327) (lf 3457327))) (node (node (lf 3892674603) (lf 9371846803936382615596) (lf 3892674603) (lf 3892674603)) (node (lf 5235081287) (lf 141297579786266) (lf 5235081287) (lf 5235081287)) (node (lf 17114587351) (lf 7748308127873434304524) (lf 17114587351) (lf 17114587351)) (node (lf 9297870661063897497616) (lf 945840589646364698) (lf 9297870661063897497616) (lf 9297870661063897497616)))) (node (node (node (lf 1171471) (lf 9297978751853001097240) (lf 115455969345572) (lf 1171471)) (node (lf 3892756531) (lf 7896134307331279798330) (lf 3892756531) (lf 3892756531)) (node (lf 8781650092566125265038) (lf 1157555959406379078) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69277286588502) (lf 6567788565847425204238) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 7896026202252887867526) (lf 7896044219945569435678) (lf 9224281861844227407922) (lf 7896026202252887867526)) (node (lf 12416639157) (lf 9298239996915272777818) (lf 12416639157) (lf 12416639157)) (node (lf 135804250415315) (lf 13556596744) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204578824383) (lf 115460130095146) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 8191075032088930599054) (lf 8855392010868080934952) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1564735) (lf 1318948) (lf 1564735) (lf 1564735)) (node (lf 138003676356811) (lf 909835981346619400) (lf 138003676356811) (lf 138003676356811)) (node (lf 3547567) (lf 1071939182068531222) (lf 3547567) (lf 3547567))) (node (node (lf 59926403915789) (lf 9150666019036560490540) (lf 59926403915789) (lf 59926403915789)) (node (lf 12101460473106039095304) (lf 108856349065249) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1810649) (lf 76973598867468) (lf 1810649) (lf 1810649)) (node (lf 6420169582758764707864) (lf 765696606027989018) (lf 6420169582758764707864) (lf 6420169582758764707864)))) (node (node (node (lf 113811198697607) (lf 9298086838244058185752) (lf 135247850012708) (lf 113811198697607)) (node (lf 11363716799950966136882) (lf 9372062984415078187066) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14027448465) (lf 1157562557281550418) (lf 14027448465) (lf 14027448465)) (node (lf 66528440295481) (lf 93468555034646) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 50031738740763) (lf 9150548917749667250206) (lf 137447141703784) (lf 50031738740763)) (node (lf 67624193450035) (lf 141298384551944) (lf 67624193450035) (lf 67624193450035)) (node (lf 9076798002144061571222) (lf 82470620020744) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3416479) (lf 111063962566726) (lf 3416479) (lf 3416479))) (node (node (lf 1368103) (lf 7600842279266732589100) (lf 1368103) (lf 1368103)) (node (lf 12819226783) (lf 884769) (lf 12819226783) (lf 12819226783)) (node (lf 6241820749) (lf 1108000964973576200) (lf 6241820749) (lf 6241820749)) (node (lf 3391835) (lf 7453250300183650320406) (lf 3391835) (lf 3391835))) (node (node (lf 25841409253391) (lf 9150512897748741242926) (lf 25841409253391) (lf 25841409253391)) (node (lf 981897982156300426) (lf 17247928356) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 68727060930605) (lf 891789699013197836) (lf 68727060930605) (lf 68727060930605)) (node (lf 9150296712871999160344) (lf 9224443978236673507354) (lf 9150296712871999160344) (lf 9150296712871999160344)))))))
set_option maxRecDepth 524288 in
private def p34974 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f9246ec1b5181121ee07b805f02de057407b919f01fa21ea061c0c3029603dc05d801f004202440b6805f0012002c46e839107324684195919723561f9417382e10fd61fb412c8eaea3570cf416682e905da0b8c45888b3235309641b091a5927609f246ec0c3025e052c07b80bb0046007c010808d00be002c7578ead23460c0446e805d00aa00048d291a1234f0ec43f848dd80be23741c7839303d5463e1a9824b075923768d0918f069a23728d2c3930176468c0a580f7233e1f943f7837106e6065c0d951a382e603b243dc39500be057c1bf85d90b7617148be883b00ca21ea8d0c16f02b9467e1ca805f02be0dd41bf85d90b8a45f48cec86500ca20ba8c7c32b231e057446ec7ef01e623728cdc8b7233314b40775197916a0bb43f75195885e0efa8c9c725071a1c143ad518f82de05cc3f7518d903e03cc4a54c09981205741d687e50bce45f2604c16f02e61f925b5cc0918160eb2468c01b000d132e46880f30fd1030e265812f0296023400580c30066015c7608eab230610640fa821d1d663aec21a806c818704bc0468b6b0186001402b8407001610641f98eb2a30b0a340fa819681872dac0a5801f018609c48b9c2f5020d4596146916496d704bc046800b231a01945b5800500ae101c1f8918496d7463c8c68065099604bc0a59173000207d400f800b0186065c7554b6996d22dac1d6518fa31e00d48c8c00b1d65463e8c684cb025e052c00f808d0016015402b80c304e20d340fa8419201207ac125819081870a34061518d81fa002c0e08eac81e705cc29680f2a2fb05cc079516f82de0dd40ae4bdd899e0f02265c4cb0012002c6d044cb97ba04bc046916f00ca46348be44c38996130c2ea518da2e600cc0058eaca2e702348b9518b89de12a28c3c7af0e9145f6097800b22fa461a8c4c0b71d69461e02b918588323aca8c1c3250399460636c8674a2ff0fb4207517d806600d476e46d78dda16bc36b517b8dda1b5a8bcc7a50e3d45de3798639071a1e443c98758a2eb1bbc3798606a2e7015c8b8c40707e145be0108182a2db00041e947798f5e1de28b5c7af0ee145a6004800b1ba5459e0ff81bca2cb0bd4138516385ea456a5eec02103fe060a562c0b71b5924ee3a187450dfe1c043aa8721071a174c09c49398df61bdc37a8ac50c222b02499c5e30bba02dc059856e80ff17a41d583a900a2029a03dc6fb0df224ec49985ed127101e60bf86fb0dee1bd42f185dd07520e5c03c8bdd0d561ab419286250c4e08ac03d807f08a215b48b0c0b7000d456e0ff81c0a2a710841fa510b8292041a56ac6fb0df22b525eec07902fe1bec37c86f70dea178c2ee8bdd0d561ab48a886250cd619b417a856d084212f4146844904be0f0c6224bdd80f205fc37d86f70dea178c2ee83ab074a0e7c1cb82c30c4a189c35586ad0a620bd4195822102c6442c8a48bb3168a2f742b69137173244e60a58106a217314c37b86f50d5a0bd488551378bd217742b180b108b24496278801901c5447e21783f4949f1bec37c85f10be6293a5eec4210ac611245ee8c4895ab17c42f98ad4a21b02c40034bdd988a249626683c280f31bdc37a86ab00f2454c8b0853102fe1bec37b86f507520e941cf86ad035a44341928c4f17ba0a146288c4b189a18c40ce892522b225c2886c2f5221a320c8888c38a21b0bd488f839f072e0cac0bf83a9045a0bd41d281ad0df61be437a9125187a30fc8868631227219e48ad8c41226e24928b0c17f0df61bdc37a83a9074a0e7c63c8c490d5a0c945f581ad03d631cc63a8c37033a075c3188914947f18543088a3ea2bf12f424b515d899a125a8adc64b092945663268494a2af08040de51538df21bdc37a86ad05ea097c146829b0cda442e64c91471801245e103818680f314c40bf86f70dea0e941cb85630d5a0bd448b832522a20b0c885915300f2097c14d914aa2ab06740c25153a2a64524637515387ea452464a842d18c1442e0bf8397074a4544161853122a601e48855153989e311c2989153188e313c88583f5084210d41e980151689454e29885e70bba127c28183f5086a2d1401c83f5086a44ec5a251518df21bd41d283970cd619b427982c0a29f10341f9514d8536096a8a5c2991751452614d825ea28f09ec12e5145805e021a507c65d141d450e32e91418cb62b0a89ec02f2275245e1cf8397065602dc17a8917227a4444886513f97ca0674633513da2220e941d4817f035a0e7c0f58397045a1bec37a85e90bba30ec5eb8c390c6225cc48a891f03be081c30a8b2b1686255c01784572277005400351398df61be437a897712de1844490513784c219b248bcc6b0a621be437a89170cd644c424c83f30bd2179c203913587d20eda48bcc8b187a05fc37c83a9074a0e7c64a81eb17ee06b46498c8303ae19e40ce8916a2670a340c351318df21bd4277866aa25f0c0412f512d816e09c203cc5e90bba02c400c84f107a6038c22e8079000d44ae1518184a25302bc893c011000d44968889123837e44860eb8bf6a23f30ec8888c8aa23b00bc003511b957a184455b51198cd60adc27e511789e212a288ac42d0785444e37d86f5043a189a888c2010381443e0ce8bf6a21b30e40ce8bd6a217313c6238c45221310b41fa5107856a19b211fc473047e17c431c510587520e94881c1890359) (ReplayFast.packedGroup 6 0x213475f88af10b2195c42e484d909a21a40f08860a34b472c1d083910256470c3408006a32705b445687df0fc621ec1a1836b23264692458c3a302de02ec011801f0042017c458837b06fe47b48f5880f100e019440985c502be042408591e5000e064400e51ef8cda196475f51ed91620e0c1bf837b06ea0e5c1af83a302de030c011801f004202440b6800923d6203c3ee8821101a202c40386ed067a019409888130e3a1c7c2e2847b0e161bfc3a48755071a0b4c147881d061214ac34d86970bd620642c6881ea3d71b1445851d590fa019441f4875a3aa21d28f4c3e708b147261fb91c8a3cb0f1c00351dd8c4e117a8e4c0571b41469e16791a691630e8c0b780bb0046007c0108091012605b4046805f0012002c8d081650bae17642ed85dd0b7617042e285c723920424085810d11620d541d691dd101e208440c881710261bb40ae8065102a201c12187a7028d477605d91dd0d2219ac164818d000d47761aa91d184e20a0a458c16d116220244108813101a001c376806503c2201c405818f23c922c645886ed1116474443a48b182da477445891cf23cf09bc8e951dd82da47448f382450fc646740f0887b04de47728f3c3ad027636828e8c3e90d1e19d48e8801b23cb09bc16051c98176017c0b781650b8e17042dd85dd0bae167c1d180c3003e0084049816d001247248f287dd1042206440b86ed0afa04cc38e871f0e161bfc3be87850986152c349869b0d2a203440f834b0d85479600580090176472402f91a102de05942ee918f011a478e8f08da0a32705b445687df10f604c41b5828f232547860188054a3bf46bc38e51c9803e0e8c005800901260244010802301864722445c6ed0de2222a8eec66b0589476e181825ea3b300148e151d78a1a1ea28e6c7090f1d472605d805f02de05942e385c10b7617742eb859f02da472440487dd1042206440b834302621bb42be871d0e3e1c2c37f877d0f0a130c2a586930d361a54406881f06a21b0a8e4c05f02de05942e385c50b8216ec2ee85db0bb246840b6808d2392473400180b323a222c443a91d323ab1bb48e751d383120b028e8c3d307d1473e428884703c2218a8e6c12b239700c46d051c982de04748e1824b069a0eb28e1c0551b410e8e0b780bb00be0e8c1c881650bb203ba8d5c7010f35302609987a98baa1c7c3d28784874705bc076415d8af21ea2080d1930261030e05d8023003e0084048816d00be002c07b814b018605741c891a107461f9417382e105de1fac3f687ff0de2078408047db8aee163c2ca87fb0fee1ea62d091c88f4f0ebc02c41e186c20782340c1c3031608aa1d1c3a301763022150c6f105021d0c37f87550f320e34150868082bb46ac1c7828b02b912ce0b8859900a605120aed1ab071e052c00f8009012603dc06191a302ba1f6c0b887eb028615dc2c785950b32166c3fd84b30fed1cee39d87f289671fcc40091c30dde193408086990d721e9c3d487010e061ddc3b584b30a86103a8e4c5090922175425891c78f0a47163d287748f171c143c585d4a37f0dcc8df87eea387052c0618339020147062e18384a37f0d7c1bc83810fda200c8dec6ed03c146ae0a5801f001600240498091004203dc06191a302ba1f6c0b887e523560d540a185990b3646dc3f988010fce0d1e1a3876c8e7715fc300873a809f11ec0278007078e0fa420c91bb8bb211628dcc3c700391ce637b86f90df620043ff87fd0b020d1c32385130bfe12d40f187770f3a1ce28dbc24b036946ae005800902da024c0488021003e008c07b814b0186468c0ae87f10fca1f6c3f591ab236e0cdc1ac835d0fce20043b683b10fe546de0b88143075a16642cd824b0fe620043f383450ed946d6283851f0a5614943fc87ff0fee0b643258581025d1db62c286030e77078c208873b0f1a1db28d9c38d22f646c63a991af8f5e1eb28d5c00b0dd61bd437b86f9100620043ff83450c920b6414087430dfe1d541c68367020124ee37586f50dee1be440188010ffe0db445ac34505b21d16324874482bb007c07b80c3234602ec02f816f02ba057c1bf838f0bae17140a187de916320c4032886a915f196432e888684fb419c2a1905a83c30ce41678259071a078413e48ad90860194440487b905a019442a47e39056019442447df8fbe01943f1474585020e340f0c7430f4a1d52097c6f1096a1dd437f87850f32175426a86808187052c07b80bb003e0084048816d00be002400580c30d2604bc16683910732468443d87e505ce0b843f587ed0686469c8cb832f0662095c0db827d0e8a24ec38083690e721fa40f081c30fcd21ee1cc8391059a0ba417682e3235622d445988b1065e0cc41a18257036e09f43a2893b0e020da439c88af03c2070c456412f8012002c6d0801f017621ec0a580c3234604bc00f80210fca1b161c981b4825f007c43d812f003e00843f28693011a002c362839b03691b165af8b63075a092c129805d0fce1ff420f8eb90d8a17fc40051ad84320732061c00b0012030c6d051a9863a0ac413840ed817603b28d1c0bb2345469e1a191a8a33f0dc40e64c05980a301c1d648dd8f3a1d12061c12f029603dc05d8023003e0084046805f018600cc02b88dd072246848d383a318130bb48cd48dd825e0234019805503ce079407b805f10f623741ca80ed036a)) (q (ReplayFast.packedGroup 6 0x11ec0b885950bd6225c8e041e3801600240498091003e008c08480f301da05b402f84cb029a053c03181e30e16141c2f3851f0a56149438084c30fe609140b8828110b2221c44182cf0de2192c0f082a110ce0cdc1ca4281848a05c4060885d10ae1bc416c82810c9605741d6812f10b615fc8ce8852898721e43f984c28e17091439b870b08f61f6c3ee87f302e21d0c42c88870de20784433834f06e60eb437a866f111219645c747438182217414087430dea218433787458cae2e3a3a1c171075a0e041b98861109e195c3f0885b0dff163c8d8428185b21bc419b835d071a217c3aa86490dfe1d0c140470b848a05c43f98855059e1d143ed887d0de20784432834f075a1bdc385887e8e8b0e041b98881237a219239bc8490fba1c0642580c10fe621120f1c06102e202ec0b6805f10ea20ac0f185070bb2177c2f3851f0a56149441c883f106e1bc416c864b02ba04bc41d857f115a20ca0f1c47b00c2053c0a6816d0fb620fc37882d90fba20e4060810b0e02078c37b88410e170d143a241e382e2078c2f547018b1e165441d815d106d078e28682d90de216dc2e1883b1086195c3f0882f10c6092c1298823107a0d041c687530eaa1d5c38586ff0e021eb439b879b22f6078c31886828fc30b6437888688997002c0498091003e008c08480f301da05b43f584cb03ea09148df87f30fda1f843ff88018a561f6a3f0c0f30212007c048816d00161f8403647f3848a440a3f0c2d90de205c40f087ef069e0eb437a86f70df6200c40087fd06d619641a2860f109a1b5a3edc6f90d21132e3f58171017605b402f887509961f6c28385df0a3e14ac29291b50ff21ffc3fb88010de20b64325815d06ba04bc3fd81430afe044c08b87f50fe51f6e3f5893b08f605c43ee87f90fb61a443ff86f10fc11f6e3ee87f90fd61fb434887ff0de207843f787db112f0d3c23d81710286044408a91e507d121ee25987f28fc31f843ed85ea8fc30b64378859f0b6e170c3fd88030cae0db43f088630fde21a619c869b10d1218e0b8834f06e20eb23f0c36d05b21bc412582530fce1ff41a0861123651f7623d83c507d103b60b880ec86870de48f34131894a15b2079c1090186008c00f8021012205b400480f3059a1f741a1880f116e225c17482f1029a248c098894886870b3417382ed05de211c3f887e1068621c241ac47b074a0e8437686f31042206c31186428fd302ec8cc47dd818600240058e951b42023401883b100ad1a061d0839903d50d0e0a6813186861bc4080412980ca018c3f440f38212030c05d8023003e0084049816d001204a4079880f116e225c8be814f0a0e14a429789431292160c3788c0881e704a408480c30176007c010809102da023402f8009001603cc3f28061029a053c0318807026236821cac373075904c600580bb01e61f944098e9508f600c402b813110121a041ca839706e60de4093880b0b6e162c06085eb0a3e205a340d1e106a6090c005883482631f74004800b068604c438e870b0f5a1a041b98379101a469c4054681a3c2090c018805710261f74004800b10f6049c40681230b6e162c1fb91a7016602d422e880b0ad6188431182c50d26206c41086550de61b4a099c24303dd04a608480bb0046007c048816d011a017c004800b234604cc09487f100c220c46d0800b23c21a04059886323861f7a431c7e10012002c8d2919323a6211c43191a710a11a06122803123c2001c091835f86e61a02094c13302120024005835f025236848e1c38f00620a0c18d80b3024546c62db85ea90eb21d41d151a584964692094c35f02660234004800b0252092c8f14129a34a478a093c129000a049a8d2c3531069191637d84870c8946762db847b07ee117411281b2a327092c43d48b18df61912456c3f702190d7e046835f001600248db91d890f7002c43d487580ca018c265435fa34604cc08480c3003e0244004800b10ea0d7c1b991cb02450d7e8e5808d00be0494091837706be11ec8f285b7239211621afc35f0dda22b243ac13302120024005887490f70d3441a4875a396023409191c3069a092c41acb6316be0eb23fac48123ca16dc3f1c3f708b11f7e1c0837306f221d21d1c7f500c220d21afc35f02da1f7c3f183a3068604c4295871f23aa1bfc16c882d8eaa0e3240fc4cf07791a3e318861a8987030442a43a3872e0e4c1af816d0fbe1f8c1a181310e3e1bfc3aa838d059e0b6443d91d50d1e0aec0d941338186002c74a410d88f647a42f5410b8fda01844164109818602ec011801f00420244049816d00be0024005816f074622c41668391234205942cf85bb0b8217142e38133021a042408584c3101e208440c8817101a1bb41b3869b103e0b9416f881d1012195c19c88698da621368d8838c903f2084376881702ba205434d8367101619740f086d310121eb4175870b103a1e0c28683af0baa15ec40844c38bb60e941d0839100be0b9c17082ef1116130c003818b0466191431244c382da1f8c43d81e1233904ce05d805f02de0e440b285c70b8216ec2eb859f074a0e640b6884d0fba208440c88170dda15f4099871d0e3e1c2c37f877d0f0a130c2a586930d2a1b0c40f484d8176017c0b7839102ca171c2e285c10b764684166816d011a0b9c17082ef1116464c17082ef0cde222c17391a50236) (ReplayFast.packedGroup 6 0xeac1d280f484c700f400341e3816a001a0f0c39f072e01e4197418b864e098a0a7cc3b19160804610414d98c610b464b41438df61be455185fd15b904be01b812c82530c9c09141178dee1bd4355856700f1045614c8186822713c41e94109816a03ce01b800681db1bd42e185ea81870dd408e8162812715f42d0804e81230e3434191ab0ead013e3d481388047177437a91dc80430e5c2ee8162803f008c00f80210122024c0b6805f001604240798171009e0b341d280c301da1f944078061029a053c0318807102620d408988150996141c2ec85df0a3e14ac40b881d01820574405881905be20243258642822711ec1d281710176165429285eb072a170c2de88191042205c060880b05ca0b7c40e88090cae1f84406869102220452076c0c3059a02ec0b6808d00be0b9c17082ef01da04a40a6814f00c6044c428886b108e21c406086f110de473c0c58111022a21b4289864b05420d14439859b022d04562ca8116822304540888006822f0e64141411385de0b8417383a5059a045c09781430226130c42c884b110e144c32582a1068220a434083390386219a0a1c2ef05c20b9c1d08399059a212442a887d10ee1bc4289864b03c20a8443283410262209a097c171097a03042618855108a2174289864b025e1bc42bb857f070a214c2db88ac822f0bbc17082e707420e64292814303c61f7442c884b110e1bc40f0811710cd078e17782e105ce0e841cc884910aa21f437881e1022e21920a1c5250b2a0bbc17082e7074a0e841cc817101822154422885d08f60e542f5885b0b86218432b87e1022e213a094c2ef05c20b9c1d08399059a05b43f887eb0fda1ffc37881e1232e04a43fb85130c960a841a087e70263070c0f5412980be0e841cc808d022f16540b88143028e0454088800706be1e9a085c1c503860162076c2e1018604a408583a301da018406088311072044e28f87dc81db030c09483a305c2042c17782e7074a0e64166816d0fe21fac3ff86f103c2465c07687f70a26192c15083410fce044c28f87f902ba04bc3fd857f023221ea089c47b0fba0e543fc815d0ff503b609483a30b2a149444b40c382e202ec17682e301da030c49480c1128a148c07740ed85da05c405d919a818705c43f4404f81e604240618023003e0084048809302da023402f80090016013c07687e5101e01840a68063100e204c0f18b6306aa05c405d834305b2205426585d90bbe147c40b80c102ba202c40c837902260eb41218131022e001c348c18f237104c60b88131028a0fec1fb805885b30d5423d81710b2a14942f58143028e16f401888170182202c1bc83ad04861e9a0f1c0bb1012078c37586f70df2463445a881c83c7202440781710686078c40a84cb0a0e17642ef851f0a56205c40e815d05b2192c40c8643825e15fc45688108997205423d83950fba20640ae881683c7203c29281e2868711ec37686f31042206c31182490c85078e407847b02e202ec2ca85eb0b7a205c060880b06f2078c1d682430b2a05c474a83af028e0a06018805883c7203c19b835906ba20148c6876d075e2042027c0f3021202ec011801f012205b402f800b01da013c3f88061029a20c414081e283170f2c0c5801c850705c40a1428186aa0a2a131c0b304e1078e1228171108e1f7c0f183ad0dd61bdc37c8873116a21c20f1c7df048a0d3c1ac835d10e61bbc8e78189068608ac0c6c0050395013e00580090126024400f8023021203cc0768171018602ec0f18355009e098c2ec85df0bce147c2958525031a09141d6838106f219bc1408859111222bc75f428187020de433780c110c2217432b8ebe831b018405d816d00be21d441c883f106e0304378810b02ba20ec089818c84c7018c0a7814d02da023413182810dd61bdc37c828309961f7443e887f10ee144c38044cb8fe61be437a866f0996216444488af171d132e37c86f5018221843a2885c8987215c060888285070e5c58f84cb16b50a06122835502e20eb41c083790d220a043ee888110aa47bc43e428186aa05c412283ad07020dcc1bc86911116130c23d839505060e1442c88871112219c44188850a2622bc14043858182215c0ae885a85070d540b885950286051c018812d01660a0a131c14f00c202ec0b6805f10ea1f7441c80c10216098c41b8509070a1bac37b86f9108220fc380c6470b021bfe2ea91c709690e1623d8395107605743788691107d013e027824503690a0637685790d36175414086d2867717548bd8281a35e1e0a027c16d011a017c43a82810bb2177c2f3851f0a5614943fc87ff0fee1bc40ae87fb0226013c19d818d831a045c1fd81308677044c3ff87f90fda196c37f8384809f044c3fb835502e20eb48c782530fce1ff40278119022e1fbc3fa833b0e75013e0b88145026200d4027805882270d540b8811302850e16337838502323f2237fc47b0dfe045c8f28ebf0dc2117a37fc47b06aa05c40a28131006a479422f86e11f910a0623d87dd0ff20a043ed87ff0de2098c3fb815d0ff60e5439c91b70fcd098e1aa81710b2a050c0a3803104c606368f28007031a0072131c26305050a063ee87f90fda1f6c3ff865b05021bd43378b8e85031f743fc87db0ffe1bc423d835502e20e543fd815d0fee16541408143028e132e8d280310f4d0e560b886fe8503))) (q (q (ReplayFast.packedGroup 6 0x1e464968b950f220a7460749e798b6321c8ae8c7280f71e9c37d86f910f21a5c03d8a790be6296a43cc6fb0df21bdc43c49db98fa133c5d4496192c22b5454548af8bba179c2818b5716a22d345aa8b4716721b2c26b89648f4f1be437a87550f4e22bc2f88a98938317bc2f889f6923f282c48f85f313e9268e2b284a89307135c1e14979872e0e941618b5116822d545a2870b8d961c2a3eec7dd190d25de056815701c5259637c86f50eaa2b6c2f7896492c7327463186fb0bce17742818bab09ae0a745224959815a055c0964951815a449a4a1c6110381250632c825e927f0a3412f49298df61be44948a4f146617bc51a493b993a21fc62a492f80224432496c79105360a8c5cc480f983e203c0c349298df61be4496892f0bda24a2498cb4716aa1bec37c85e70bba2ce428182a309ae291c52285ef030924ae522892b0bde291a491cc6f18ae1bd42f385dd11162e7428184d7140d243e4f886971419243637b86f51406280434a83f4916b255c4ac85ed128122be37c86f50f4e25da456c29904bd22ae365861c909f1be437a884e91531bec37c89ff13fa17b44f9489f89ae2e823eecc831742312c36587dc912f17742f385030df61bd464b8c9d18c605345d584d7112b2ad43088aae909f213c44a86590cae27b244ac6f50df2213c028865b140d222e0088157011522261d283970586203c02848878bda258a442c29b1891220e568869715a5220617a81c090ff0a6c0c3487da24e0b2243dc4bd078521e657289710be62a5243bc6f700a228a434a8a2e90eb1a6c34c883690e714c41fa487190d62af434b8aba90df322c2168c5c90db0c1c0e0486b8dee1bd45308a690d2a299a434c3d5077d219e4c1860f12fd21964d3889b00921f12430c6951365217e59881db191521764d6869713b5216e59a840d1921216630a86130ea9215e5e28547192d21565e28307192d214e2f68ab89067151c1f9471b8e861bec37b8a9b0c1e27042ff8a9c8e231bb4388871b0f5e1d7c3d6877d0f1e1b542a684250ba90f8607583e110661c6a428c5b90dd1213e4f78a0f1409212e30c85ef0cc1212609684a90b820592423c48b04aa02a23f1c4790fc52116240858b0bd518e63798638908705cc06581648d87164c361414782e2051a420c0b709511aee1a486ba8fd7147c2de847b0bd51e06008808280cf059c23280670baa1fac0aa433d82d20cf407e81348e6705442a587810e65143e28780bd01cd20fe0b680490b0e04e241ec27b1dd91c3616e851b0baa1c3407340f18a4603c241dc21b039920e60198006906f1bdc37a86f915d61d541d483a516fa17bc0da8978906b44c425d48338ebe1da2418c0b50ffd026e1208477013520be37c86f50cd520ae2bd917e90531594201482783ae2fba411c0b3000d1c963c687249043055c11947d38fa622ac45480ff11291f4e3e988e901f629da40ecbc50c622efa40dc6f70dea1ab240cc44b0809205e05891169027204c40b8305060e30c240bcc430602315240ac0ff17951c26384873290272ec45e583031765012e3a1876d009520463aa86f90dea29fc2f7893e8fa703f407c89068f730c1c0df404d8df61bd4312404b8dea0ea41cf8b2f03de012c3dc804d0fa5012e024804b113d203e60f8c870536312a380c1690e012036289816905ba1c0607587010269202e0208006901300e400347558dea1bec3aa835f14451d5637a86f90df62b9c37b875515d1201e5df86791791201637c86f5220d1fa60b587e8900702b43ffc031000d1c563ce87148ffb17a41d583a900ee02a23fccc2b17fe066c58847f78df61bd42f480230c551fd61028c268e331e3438c47f18076190a3f7c6fb0dea089c31347ed98b6319c2168c828f530afc33647058e0a05ac38c80ea8f4f1bec37a87a70bda1ea23d3c6fb0dea1e9c54b47eb8e521e0a386c7150f3a1e1a381c7030e191e0638487808e531ebc39447e981d61c0409c47e78df61bdc37a890f0bfa24323f2c28d0cc91f86182825e8faf1be437a87d68fbf2e8c62683a5072e0b1464787dd853a0142342c685000d1f5e27c866a8f37317463a84cd191d1db637d86f70dea1db43cd8ae88e3f313464783a5072e1c7a3d4c5f312e51e9e2f7894c8f4713f4335479b8c02279a3b6c6fb0dea1db23c8cc53229630b23b6c5fd0c06278a3b3c3a5073e0e5c1628189015a0cbc0e647558c922e323a2c017000d1c3e384870e8e871be437a8aab0df62aa439d89510bde2df239dc3a9074a06d239cc6f70dea0a6c64e87378d5a0ca403c471f98420b0c385c29b00a11c0638f87a50e251a4638187908d0b0ea41cf81f3006607aa340c7930ecd190e009800687c70ea41d281b280a31bd437d8a510df2295437b8a5700a2268c2ff868119190d7e1d2839f0515014637a86f914aa1bdc52b83a5073e190c37a86f914aa0a8443082dd0df629441af8a370bda145c23986f714ae1bac64686850bfa1e7c51c87030ece0f8c37a82a110c20d7c51b802b00a21f5a340c3a5073e190e324828b1421132e05780068987191c64643a3815a001a1afc6f50df2295437d8a5107520e941af85ef036a24c21c2c03f000d0d7e37a86f714ae1bec5288c810bfa0ec451c43458a8e31921a1c7a50f4501462f483ab0752014405543418e121c6a16ccc3b165e07545f842a18bce) (ReplayFast.packedGroup 6 0x25d40fa8bb3110a061a881c6f70dea0ca456e86ae988b0efc1ed8b12910b13344424c318f22061a604c28b04dd25d637a86fb0c4e0a8419181f5016644cc13842a1854217a437a86fb0c4a1774313822108b2010488986f90dee25d48a88c09182e296433586ab181712f45404a59a2a2303c60b8baf183e1be42f185dd073e0e5c1978c2f0ade0c142a28403150e29d42f683b114b1302637a86fb0c4e25d45ffc1f513e9296e13d817c93eb1be437a91330cd925d62f486f50df618942ee862704421164210911313ea30b460886f70dea25d4355856314b527d615086f50df6189c0fa89f5153b318443f8c4493eb17a437a86fb0c4a1774313822108b2444c0fa82a100f210844fa804103c2072c1cb83a505860eac0108bb3097a178c2ee83a9073e07cc20c84030ade02c454e4bb38dea1bec5d0c62514a710841e149f583c201e43c88ba113ea31846318c45176e0c1451349f5872e0e94161879100a2078403c86f90dee27d4513865709ae294c34b8baa85431bd437d86250c4e07d421091130df20a84336866b051a12f45d0c18707863042150c6f50df6189c0fa9113054230b46438b8d98022a5e0ce818285431bd437d8625145a108488982a112eb30446178901983e1bec37c86f707520e9461581ad184219e435b8ae512ea17c41df42a18bd21bd437d86250bba189c1108459152e2e8402081f512022e342018499016e0eac01082a1226603725d0c6f50df6189c1108625152e2e345cdc5e90bce44d25c6c0b70bba1f8c498c3b5094d240637a86fb0bba189c1108a97016e28b488985e7074a0e5c28182c909521294138853105ea0eac010893107660f8c4808bc922722ea2480c5dd0bce140c58886f718b632245df8ba1190a32040a584d70d6e2402498c3a5072e0b245a0893116992a5e37c86f50bce177454b8b63a23219b254bd1130dea1bec31284210c4e28b42ee85e30ade2a5c63e8c9d179215146438c2d0bd2179c1d483a503660fa458981a1128d2a5e2f385dd09f62a5c5ad8a5b18212d6e1468a04952f17a42f383a9074a06cc1f48a8d13fb27f43d34a2d8dee1bd4551492b874a0e5c16485e30bba15bc4418c9d19122a5c4954a27872e0e9416186f90bce17743c8850300a2289c32b8a2c94831be437a8a4122820142520c6570cba2902597cc5f0c62317255fc9f309ae18c45d14a858df21bd48a183c2950719e433148b58df622d454285f30bde2a0a542c6fb0df22afc2f88a8496231e9c2f385dd074a0e5c28182c913fb27f44434aeb8aca1012573c019000d2b8e37b86f513ff158c35549fd8cba24a248ec6fb0df224744ff85ef13f92b762b4807895ab0e8c2b7493580f61e9c307893495a31bec37c86f70dea297c5578ab515622acc4a985ef0d2e32224fbc9f715692ab600b83a292c3258464a4a298dee1bd455a8ab3112a31e45148c969553184464a4a99912a2aec64b491b8df2246a45ac6fb0df222d2532c05f072e0ea411985dd0bd2117c2f384fb0e1628bc21c8894928b2514620492b8df61be4495495b8ad21aaa49ac07b0df21bdc4ad8697126a17bc5324a9398c62a6464e49c1955a30b239cc73918a925a662d8c87099a31ca4a3c6f9128d248634a8c9a923f2aa45498c5e9237247c4e089210bda246a4a3ca3512d217b44a34abb8dee1bd42f185dd156a2acc53586970ade0c8c52f47f58fea07fc1038c3c8feb1fd46054aad9822133460b4945986e133461948878df2221c4a24aab8d6e20da554c4350872315a551c3250d592a7615080dc9537034c0034a99899a31fa54bcc2f05462eaa4b0cc5f099a31e2443c6f912c22b544434a93885e31aa546cc5b124a31ca4a2c961151a17bc4a24a4b8d96309c6278c7918d60a6c5254a918d9601443d38c1f05462e821a2ca91068a2ef2548c5450a822ee24b6c6f90dea1d5457185ef12d92a3e2f88a92948731e464a8c270bce17741d28397059213fc5218ba4949b178c2ee8571016a15aa4bcc97916ad21de43b88750dee014443b86971499292e02886f90a82292c32b8496950f1bec37b875515be1a5c5394a818a62125a4adc95b0be22a1a429c7a7176e318c62f86f90bd2178c2ee857108ae315c2a38a350c1e214c5404a8b8c8e257a53fc6b70d4129e65fb800d166129c650281cc94df18440c34a6b8dee1bd45598ab50d2a2ab2441c6f70dea220c43a8a710d2a29ba534c5431559290e15184d11485299e145826c94771bec37a8c9518de31f421685411475295e52b814d18e1296e4928c1694af32744928c7e94ab1b2c3514a51a24e140a524c5fd0e8528fe2a383f49477446c4fd48838dee1bd44418a6a9473125c63c4a378a8a125a51ac6fb0df22a4456e85f312cd247e37d86f9123d28ce0088976945f0e5c1d282c30dee325c6138c95189e31e414d84cd00a22924514c695092d288e1cb83a505861e4464a8a071859284649787908e170e5c1d282c318be318c6308c110e1631124fac187185927ce64a84d71749276e4ed89f518c1276e4f989da941f24fc3374a078df6281a505c611157d225637d86f5112a27e2503c187147e0142502c1f5030d280e37c86f50eaa2b6c2f68a8e93ef28ec32c8ab093eb31642688b9a93e7133426b8b9e92c31bec4b049ef8566038a4f6c1f5038124b663387ed07e918ae21081f50c55)) (q (ReplayFast.packedGroup 6 0x1f7464148538df21bd43f6866d0cd612f414688530fbb1f741e148538fda0a84429487d9262100a429c6f90dea19b41468a108fdb01ec02087ed10a60bd48968b5b0399214e3f680b7104214c4150885310fa320c52a8c8690fb05fc1f187ed016e2084150887d097a126448e87a712761b2c1e18859171924ee1e083db161d24761d88b9a90fb05fc03d804107c61fb405b84a507661e9c443891d0d9621f421c912716a924763d382a10df2325432b887d0776443c4a4487d854217a42ee8b2f1169214e3f680b7104214c40bf82a10bce17741d283970a060b2425283b307c6214c6418a91190d214e5888c9914fe323a410c07b00820a842f485e70bba10142548a5108bd1fb603d804102fe0a841d483a5072e1fb419180b3039a09c443e82328fdb179c2ee84fb00f6010434982a10bd2178c2b784050806108422f83b11042279c3f64821951a321a3f6c17f07520e9406bc1ad110d01ee0bf86f90dea035c62b82630cd612f403d915118b21c2e2a0849680f71be437a80d704c619b4146866b02fe179c2ee82b709fa02dc38583e300f600f4538470b8bce1be437a80d704c619ac2ee866d056e13f405b82a118b61a4c0bf85e307520e941918571094e0ecc0d6885284c70a84349891c81af1a4c0bf82a10df21bd42f185dd0e1619ac25e87ed22a219cc2b580d710e2208463c8c6b10ae125a06bc6f90dea19ac336817f22a219cc06b80d104c607823f6c6f90dea1c2c336828d0fda00f41918a708fdb179c37c86f50e1619ac2ee866d056e13f405b84bd051a0a84349817f0bc615c425383b307861fb44a387dd90b2061a385c93b12b21c2c4ac82a1127605fc1cb83a5058617a42ee84570d260ea405a87dd14460f0c1df84bd14820f545198c95190e08cc4bc82071151288e01e85e90542177422b817f123e25e443b81f51115256649d869302fe0a842f385e30bba13ec2b58a2f1202220c43889da927705fc51a8959016e44b414683e300f624ec2988a2880f717a415085dd08ae1a4c0bf85e30ae221ac25387ed076601ec4a349598d2605fc2f185dd0ad624ec4ac47dd872e0e9416185e90bba115c37d86f90bce1e442818a230fba014425286cb076627cc5188a450bda291a480c1e1054222144804a3585421774349817f0bc60c8c2b88a43015e256425384a9076612f41e187ed128e10b463786cb07c61e9a4a3c5e30bba15c437c8c6b10ae0f8c4a38a350bde2a3a4acc2a102fe290c05785e30d2617742b8834512b2247c3f68acd085a31bc36583e312d92b361508a8516a125662f385dd09f617a415084570d262aec4b0895912d1290e2f186930bba15c42f38503108217742f385030bc61a4c2b885e908ae1bec37a834513b6290c5358ad30c1e2b32597d12708bd2af603c8a9d8652206a410c3a9072e00f4056812d104207324acc6fb0df21bd455e8ab9156e17bc308818290e3178c2ee86930ad617a4150845710d6247c2168c47169200e44ac85e30bba1a4c2b586f5068a2ee454383050c1e29da435c86b10ea21c2531c7550df61bdc531407b8f4e183c03d4a9b8d6e3212438c6f70dea21c2444c755111218c438f4a298bd20a842ee84570df61bdc5148a9b190e31bc647842d0c621d54531ca630d2e2b0254dc5e90bba115c36588370eaa2a6c63387ed190217f41f74a9b8eaa1be437a863118d210b45618679191928a66418a11a21e061243bc17f1422061a385c17f054201e43858397074a0b0c2f485dd08ae21dc6388c9d029a29041e148778bc601e42ee8571054205fc0f08397074a0b0c1d488770f2202c45148233150b00e48934a29854205fc1cb83a5058607842f180790bba15c443b8a9b0bd2115c38581cd007225e4514891f15092a6e627829b192928ee01c808a9453178c03c85dd0ae217a422b8bc916aa31bc48f82070a8e27ea49dc03d074a0e5c19180b304e204b454d82c8923b317c6308c5b18c62cbc3658754910b05fc1cb83a50586179c2ee84fb075207d41198a3302fe30c2407c17f0bce177427d82a100f21c2c48e81f5101e24ec2ee85e300f215bc0bf8397074a0b0c37d86f9110621dc4428bc918fa314c182854514ea29cc2f7818293cf44a44ed491d8bba178c2b785e709f60a8437a83ab0bd20e7c0e68039008200cc22f802114ae051451d888312c2133436587d3177924060bf82a103c20ca42f385dd09f61c2c517803d072e0e941618901153a101429889e7123a10e44bc8a33140f1e44503491d82fe1c2c2f385dd09f628bc54e83a5075228a44ed888b12f2081c0d9891c953b05fc1cb83a50586179c2ee84fb0df617a40118a3314971e444ed8c3100a21844522490182fe179c2ee84fb0e1628bc1cb83a5058617a422b890118aa327414d8a069203178c2ee856b02fe28bc1cb83a5058628ec525884f00a221644428a2885432404150495b8dee1bd44ad42a1a226304437a86fb0542189421086f912eb21ec33549018dea1bec3138bff054119ce37c86f50bce17741d28397058213f433942a18dea1bec3138221222625d46088c2d054217a431285dd08b2108437b89a30aca24043558c2e934730444e083c292eb1bd437d862712ea07d454e85e90dea1bec31285dd0c4e088422c82a1176612f488380b51345441e37a86fb0c4a10848838c45190d441e37a86fb0c4e) (q (ReplayFast.packedGroup 6 0x177427d85e90542115c01c821b230631c4549814d153121ce03d80210e8a17a415085dd08ae1bdc37a8c9718d628b43558531019a447c5a8474585421bdc37a8c27182630bc216873990e61aaa03fca410df21bd44fb4021854217a42ee839f072e1a4c010807f0e7201043a288830ecf1d9c19781cd0396086c22f840110a70ea41cf8852910701fc39c87450082008415085e90bce177405b864308be100444180b7076a1292435c01713dd1f6637c86f50eaa2b0c2f68a888e8b01ec60f8c2d0d961d543188c208e7301fc03d82a10bd2177422b87390fb2033442b887b0bc61a4c2ee88850bd20a8422b807f004201ec39c87d9019a215c4358571007a29343a240cd874a0e5c01c821b00260d1451d8643019a0b12442c7d900f6008403f85e90542177422b87390d26179c1cf8397065e00f405a8883054201fc03d80210bd2177422b87390fb21a4c1cf8397065e203c42b80b5007a1d163a283c3074a0e5c1628a4118de0fd429884a88fb301ec010807f0bd20a842ee84570e721a4c2f385e3016e0e8c13882b30a0612a42b8803d0c86215c53187d9110a227c64348858c622afc647487796aa135c59c4857923e10b45a447d98dee1bd45598a5f0d2e2ad239cc6f90dea307c6168c130d9610b45618679185501fe010869300f60a842f485e70bba0e7c1cb8c270e72215c0208767065e073410d845f080a01fc281849f0e8901fe03d82a1184e008439c885700821a4c1cf83970ece0cbc0e6821b039617742f4845f080201fc1d5816316a2313c5e283050fb227cc00b910c8fb3237c52f80630fb11d9e02082a10bd21774575876708bd215e1508c4f192a1a4c37c86f50bc617741cf839718d621dc2b8832f178a215c1828a77128229d243bc2a10bd2177422b803d016a203c5a8891f07861d144f9480f874a0e5c1a2880f05891ce60108739008202dc03d82a1184e179c2ee887711071d142814877816e129402082a100f6309c2f485dd0c86117c3f6c3b508011ce601080b7054201ec61386930bce178c2ee83a304e20acc28184a9094a15c401e89f30542320c03d8c27039a0ecc0c48886874702dc2f385e30bba0c8c2b884a90a06005c15980d7832e0714003402181ae008434982a10bd2178c2ee873900821fb443b89db002e0e8c0e6821b08be2b5420243a38042035c3f6887713b6005c39c80410d260e7c1cb83a3065d21de01080d70fda1ce402085e70bba13ec15085e91106073410d845f080221dc37a8ab508722d341d88a02910701042ee8693054217a417a876708be101429886a310ef1b2c5aa882188720f0a3b3c21b00260d140c98767000d1fb603d8c2d0d96222239cc0d70042179c2ee84fb0d2601ec15085e90bc6115c2b587390fda25a441086cb099a1d543188c74904331bc2168c44901f00f410d888a8fdb17a415085dd08ae1a4c1cf839714d6220c48f8859085a0cbc5a48c6f007a086c36589228e73178c2ee86930ad6179c27d89c1182610b453540d78042179c2ee84fb0d2601ec1508c2718f2258406b8739110614c451c473980820e941cf8397065e1ce455682c48e73010415085e90bba0d1422f84cb9502101206bcc790e1631aa010c0d70e72008402087ed13b6005c26547ed81ae1ce401080410bce177427d8693054217a43f68883039a24cc10d827108be06241598abb087222ba3f6c0410d260a842f485e30bba0c8c2b7840508be086c00981c9032e099c34243458436004c0cb40218bce177427d82a1075617a422b834513b6005c15980af032e038c10d80210f4f0c8c13843458bc61774349856b0dea29ac441842d064631bc1a286cb15a51ce62f385dd09f601ec1d483a5183e30b44e086cb035a259206bc5e70bba13ec1508c83192a258406b87378cf2324a06bc6930df21bdc37a85e30bba2b6456d86970d2a29b456783230add01ee37b86f500f6035c39b8c6281af035c03d8abd0df21bd4336828d0cd612f415087dd192d035e03d817f05420e941cb80d705861e9c08b8c9d192e315439c87ed0162203c25e87dc901f01ec08b8c8902fe0ea41d284a5076606b44fe47ed80a229bc4b147a78fda1e9c88180788f4f0a8406b87a71042179c2ee84fb02fe0e5c1d282c300f621dc5198901101d20862f385dd09f605fc1cb83a505861bec52547ed8f4e179c2ee84fb02fe0e5c1d280d7058601ec15085e908ae1fb44108885146621dc48ec03d0652073243bca9314ca25e2410c07914ad1fb60bf8397074a0b0c50347a781ae01ec15086f70dea325c48086ac81af01ec5168c8901ae12f41e083db1629035e0bf80d7016e01ec5168c9d07c6322425283b3110e1e9c32e818503422c5206bc07b145a05fc15085e70bba0ea41d2839709f62a4c3f6804101ae0734119882122520b22410c271015e02cc1f1892a81af010403d8a2d191205fc2f185dd07520e94191856f08060ec406b47ed8542295a131c25f10ea125a03dc6f90dea01ec131866d051a316c0c281a1160901ee0bf82a10df21bd43f6807b0cda19ac8a8828d097a1f7441088751471208637c86f500f619b414687ed0542078612f8c4e80f71fb403d804102fe0a841d4839703c207340fa823310ee0a84442880e83c31fb403d81e1120202d42b2882090a710640f947ed8df21bd43f6866b0cda12f414682a110a6) (ReplayFast.packedGroup 6 0x182c3af87ab0d711f6624a83f30fb215fc0fc87a282f30bd40fa81d70ec212f426484cd098213443a481790a6214cc35986c90cc21bc473581f90f4618241f8862f084218a23d1c4090eeb2d943b1c38d0baa47343ae417983ea0fcc1fa87a3081210843ba87a5001605e43b183df0bf21dc631786288e93017c3ec85310e92222c7b54749825e004442b8fce8e831d04777887f113e07fc14d9055209e393c8a482f50e921d8633284970d9214c43594749897a1334445903e8e831bf477a8ef10e821d243a9c1d703791d265ec8bdb037a07040e981d9030e0a7c149838d0ea61d743d7875f0e921e3c1848543092e12541f984c9098215fc20485d48e8307f40ff883b03ae06fc4548293030205f40058ef306721d8424b85370a860c243a887490ebe1ebc3db874104fe19e42fb865f0de61b523b0c4c9099a130432d85fb0bee11cc1ef87610f5e1dc43a4843b110a0c22454d155030a066c6ab483b83fe07f40fb81f5206640dc725883b092e150c7dc88a9051a0a8c7a98011015a055c4bb846101b2148c2de845509f522a65ed8bd90cca198c33f87ad8d9214c429b86b30daa0bd43d681bf0f5e076444bc753071920ee25e84cd09a240b444b8f528dfb1bf441d889f853620ba41dc29b20be20ec0c348978032215a41dc1ff1caa07d414d914905ea0c047e1883b0a6204bc7ae84d10cca222636486b29077125c1fa84d1084211847ae46fd853620bc41d86fd111122560ab80849117115400a83d2911306140d08d228dfb0a6c8a486fd0372061a37ed14905ea0a6c41781bd0dfa14c435986c90cc206142f788878c0e220e35a86b090e718bc31348719eaa3eec097c0ad02ae04ba37ec1ff092e0fcc1fa84c9099a1194206843b0ee21ebc37e81850342003a42bc45507a520ee14d8eb7105f06140bc825a8fb30fcc24b83f50f46119426484cd087645ac3b947a387e6125c24a840b098212d2230c0371115116e1038205210908d623085db08b508be117839304691cf60c780068ce707d40e642a18f5e1cf2133d15f105d035e1338006819b035c336402180422db203dc54107e9008606680210df21bd433584f3097a0a8437b83ab0bd217741cb807b145a206c35591510652158c0b0845703c61e8c5a8891f0785078e01c821b0026022a03dc021019a1be437a866b097a01ec8a8867303c61f644108b4c8fb317742f482a1019a008403d915103c6117c33986f90dea19ac25e866d073e0e5c41d804115d6100419783b1039a062449a87d9116920ee15087a390ae0f0a0f1c39f072e00e4009876703c60cba339c021019a01ec8a886f90dea19b414682a10bd2177464b8c4f0ce61d9c22f8b510f46010457587e117891e8e635891f04be21d41fa4767807220ea339cc4f0c870bd412f407b8042201403d43e3807a0c8c0e6407b80421be437a866b00f6307c25e83c107b62bfa066c02100f61be437b86f50bce177406686ab0cda19ac29884bd09fa0afc32140cd80421be437a85e70bba03341f1882f00410f8e3d484fc819b0a84066802100fe01ec1d48397184e30bc607867304662d0421c83e305ea21ec37c86f5141d0f8e438826380820732066c02100fe0e7c1cb8039019a098c10d8013068a073415f82f5065e1d9c21083e28ecf101408f808a87c70a3412f8c4917320e8e26783c284c7033401c802100fe01ec52c89510ce5053637c86f50cda0a3413140cd80421be437a85e70bba03341a280d7857e1e8a066c5e30bba15ac2f482a108ae01ec37d86f9184e307c6178c17182615042168ab7157217bc1f1895480ff1be437a85e70bba2d8a010c6f70dea053403f89ff00fe035c0a68041004201ec15085e90bba0e7c1cb8767185d01fe0a6804105420e8c20080cd101e01fc6438c73169a1d1621c892480ff0a840a68041074610042028531019a203c03f8439169645745aa407f8542053402083a308021d1440785dd0bce13ec5c7804108020ec403f480f883229e23ecc43916ad03361d180d7019a1d160a6804107461014298807b1382190e24b8c1687470a842ee85e908be10841d1821b00261cec0c943a380f6268a06bc14d0082008403d82a10bd2179c2ee8a2d193a325c6448c2f074602dc321845f16ae100421c83b100fe140c15980d704e10e8e03d8021145a30bc1508c97029a17a42ee83a308be2d5c21c880e8747010410d8345039a099c321414d804201ec15086f70dea17a42ee84570e8a21cc1d1814d019a215c44186ab0a620fd45ba40d7802e035a03fc07f0df61be445a87d90312225445486571415220e64e8c7107ea14c443d83a5072e01fc25480b1058905361d1887300f600843a285e90542177422b86f70dea053442b880f11060ca435648858a860fd2441c0210bd20a842ee845700f61d1443983a3029a215c40786f50dee178c2b686aa901f179c2ee84fb0df61be464e8c89152601fc5588895155e17bc0c48952829b17a415085dd08ae1bdc37a85e3101e15b435585e90bba115c638814d11090e8e03d80210e8a17a415085dd08ae179c5168c9d18e2220c0a680b7074609c415985031756225c26b89f903122b42441c021145a3274439807b0e8a17a415085dd08ae179c27d888310ae2a4c54c888500fe06241918ad0910b17742f1856d0bce13ec6388c7f152629a45e548838bce))))) (q (q (q (ReplayFast.packedGroup 6 0x1994364862c92b3198c1468195033217ec2fb83d50c021d341e747b183b625622e7c6650cc61bb41b3867f0612461c3a588970f62173c36a495992b202cc0568eaf12ef3af433c8663053a39ea4acc7ff12aa19e4331828d031606546e9819904b219462fb85ff0ca1254e12988b08edb06fc0de82f503ea254a310c83d099a13443108f5512b2076c6ea876d03ea070417a88031f760c04457902c8edb20f426686210ed925660de81f50edb065c0c9828d0332258c33c90488c43134425e883d07a20f4c1ea84210886114c1fa83f10a8612442068959039e180430185f50bf219e432b81990eda064c311862115962ba4292859317f617aa4acc655037e06f417a81f5032e064c3c9828d05c21b2436f86610cf23f1c4ac896992aa3d84057903892b3095c16280ad12ab1ffc6ef483d83ae06fc0de82f503ea002c41e829712a62554009801712ca2564687496587861084217862d0d92197c33c8cce92b333dc3b0828d053a062c6a9495583ae25024a9c01b0f26065c4a8c6c90fc920f60eb800b037e06f40fa84bd099a134441e895112a6065c0c9828d0332258c33c895512b1258e33088738bee1b244394959a1a60acc7cb49558602296c7f649518016006c1e883d303260f5421081990bf60fd433c85431a2920f626884cd0016254441e8953802e33da41ec193033205f41398653107a3c224a8c2f50caa006c3c9819703261b2436f828d03320b84330800d02fa19e400582730ca60b141488cb69293006c1e94941837e06f417a81f51281251e1468196928b215c75b4941854a065a49dc4cd09a23e4a49cc28d04b206440cc817c926b0a5c499c3f5125712f43d74923844e064a48fc35b0d8d24061ea8421079d1dc60fa877091bf101c46ec4ab076d22be05788a9856609c2444cf5b10a240ca42bc00b19c52146159818a909306640fa8192908f3d6c1488dd88e231c4407548438c6e074c304483b8f161ed2406c2f50ec11cfe230812f03ea2202383c73f0e0d1f8e35a86ae8fb3197c2fa86c90c5e18923d7c42107a51e960ed840d0c151e7633c864f0bfa17d20bcc1791d551d461e9874d88420fc2329c327070f02cc137427f806e25420fcc40d07e105e60bc81f9211e09fc14b8fd506d30c9c0c582a5851a1d8213fc4bd099a134484d8f73015e00641e9842107ea14c42a184911faa0c9c13786b104e61ad432990aa83f305e40eb8387051a06f40df917503ea0da415282970ea207e413f45f18be218220fcc2f503ea1a4c3c981f90d92197a13fd09103163f5a0fcc2970cf219fc13f867f02fa08dc24b853703f109fe19c83090e9a237413f4751a11a062c7e942a585ea0a3426684c109a2132432d8ecd1d8e0a948488f750e8f02bc13842a5897a09d4210875107ea0fc40be8533081206945b2878b0e8e0a921c3c1d702f206fc17a8ecd070e1d823c9c6b30c5a1ae62989152870f13347638ed10992134426084bd03ae06f40df836303ea45d4349875102fa08dc0d281f904ea198435c8421070e1eb41fa41f983f217bc19f86068ea30bd4349827306721d441378003015e02cc1e98f45084222123a8cf69181a00641e9842107ea0fc42a1853308120c243a885d4852f150c24b42918032200a0bcc1791d9d06ae21783c282f3075c0de817905220a5c0eb81f5037e45d417a825905ee05f411b800b03561e4c24b85310a6e222432f81f9a2ea17bc33e81f90c111e4e26684c10992196c7688ec70d7312f413a84210d7105e60eb869302f206f2388c5af0e211e3e05a884887c314641f0473382ce1cca027c169009d04060b48100812705a4049470d82d61c323c6c58310191e2601f8aea8f0f00844a2450f82d6143a35dc6ef0d751d7e173918e8d071bc4341413782d204da09ac169026904e60b481388da71bb436946d58dda1b52368c6ed0da102660b68098813f05b404f40eb82d603aa072c16b01c9039e0b580e681d305ac074400f8ebe003a3a8c75f0ea11c9e3af87268e631e34398476b8f261daa39fc7930e7d1dee3ce877a8eef1e743bb47658f3a1d923bfc7a50efd1d2e3d2874a8efb1ebc3be45d58f1e17523c2c7890ba91e0e3c385d48eb71e142ea47598f0617521c6c75b07191c1e3ac838c801f1c1c007415182ce05420a9c16702a502760b6809c82ab059c0aa47ab8b82210a3d1c5b70fc51b0e37a885082e71bdc36140f182e603c204dc16d01350cf62be833c8227006408940c382de030a3aec859127102ae0ba80aa814b05d405240a982ea02a2053c175014d05060b88140828b05c40a2416582de05920b0c16f02c1190637d86408c7f1bec31f463d8df618f211fc6f3047d03d60b980f481df05cc07746c78dee1b1a374c6f50dd11a3637c868c8d171be434546898df21a220afc16f02bd058e0b781628dcf1bd437346e58dea1b92371c6f50dc51b0637b86c08d7f1bdc35f475782ea211a259c35909651d2602084048e6b008461946b983f20fc213ac629079a18bc1ea85f48357306460e81ab071a1d5c3ce873483f3102c3d1417983ae097c17a82f705fa0c0412d827504f61ae43b08179097a132426684c109a2307484c8f710e92006473387d907a607e429984210f460fc235cc25f06020bf417b82f51fae1d846128c23099213042688f750fb214c4299812f1cd207e41c687a30eba) (ReplayFast.packedGroup 6 0x75c0de81bf05ea18dc10281f503f6125c88a85310d621d8435a828d0c0e065c31880131ce507ee00581d7037a06fc17a863714a213342609175160207ec6b1463783ea006c0c9819703320a3431b84bd0cca125c36486110e2314c435786b50c0d18de1e883d510ae0db631885f8854b002c31b4293853a1eb20fec36d02f106a60058d5282f30a940bc81a9052607f237ec3f107e6070421a85310a860bd44388e4c8c6718c430c83f303821814364853105ea1f8a2e7c2dd0ec50bee1f283ce85270a4c100829703820bd417d83f107e610d429885cf0c62183c33282a30a65173e30286190d6a1b2435745339f823d6c0978e5285f708040de860113b6186a149c201037a074c0ec84c909820a4c37986310c6618045f68a3107e50a4e30c865d030d07f60d486930526411c2668497099a0f0c2178e57052e3f1421083c117e614c4299873f1ebe0a8c06381870cca198c0c284930a2a00b40fe82db0e210a4e14981a9091e0a5c17d80150032395c5178f5e85f73f141f586930caa41ac3a086fd0166062c3ff828d1bba076c20687a5037e210c2e7429383522fcc5fa848f07d61a4c32a84c109a213247af80190e8202bc4fb8ddd052244747e28e570a8607fc8ad83f30306061c0de82fb0816102411e82928d9f27e43a041a9891e075c0de820107d61a4c32a874113f23caa0bcc2a5035205e48088a290d9e445480346cf802a00647238f4f1a32116e21a8205003e01aa0bcc1b703ae1b3c0de8179099a134484e845b1ed6004473046cf802a3b440058cc5084b08140de41a9854a290c80881a9200e1334216898307e20a5c7a7840d1f6a02b43ff8dce83530a9452190110d9e0ee480682a5202229445e88bcd0c620cfc52581fb0cfe074c0ec83f107e6109429981a894a314dc21883f4949719f42fa851109251b3e1dc8bd1179a130426884c91e9e4034367867f8c6207ec19f81d303b219fa367c3f107e6108421a85310a86391c39f8fb48cff102c33f433f84061b3c30c41fb8c6206fc0de86070c120d8c0fd8585067e19fe20481a98ec61e1433f86810bea17dc0d483de948f002c654417982f244547634a439486291a309c3f10c261822523c17903ae06fc17a84970a62002c69b8631110d220e0eb8882948b19e42fa4a43899a3b1c26884bd03ae0f4c0bc842107ea06fc0de85310a860bd41028a39148204bc0058cf09483002c6854a398016331251ac015003238ca518c5330526061a517c1ff144528a626684d1200e00647a74a238546061a508c747205925e64bc83c2941f1cc43a7429f83fe061a149c29f05261d8a4edc3ed092d20ee290868c8f5b09ec12d45f39ed20c047a242a58c1a123c1f586930caa05e43a0883b00060a944fc8a0f052e1eb450585f3051a062c4ed80111e8517ce5058a0f030e061433181ff0be60f047aa80111c991eb630686930546032406387ad030d283e26684d114161ec40088e4d1276347a505c015003238cc677893b83fe0da60d08182854b24ec14b82a506d23f02152c1d7037e0bd415282708f5b1994331849702ce0dbc16e81f70dda1eb249dc4cd09a225a449d90430022075c8b38e7292d3005400c8f5b1c7633f40ff89558336060a41dc83b0c1a0fac24786550d261d0437e89f913ee25a414b8954940f198c2f9818492ab25547e38dc70cf2198c14682a31e8602bc88e827122c639024aac18b01660a34541895492d327e44fb84cd12d21ec46ea80af223a3934501c1ff22b627fe8b2818693f306740eb915502fa06fc146827305ea09aa4b4c4d1097a0f441e983d508420fd41f8854309221e744b48fc7001634524b4c0b30ffe25a44f9c00b196d20ee41d860d07d6123c32a86930e8227cc266893b208602bc0eb81bd13ee07fc6ff911d1ce520ee30683eb091e19543498741107627ce14b89f293ef076c2068883910614c41f949f386d23a8241dc4bd09a20f4c210845507ea0fc42a1840d10763f04722884783ae459a41dc857108d0dae331865f0dda0dac41d86d493cf0f6c1e04883837e182c17a88828b9f0cfc2e749c18cc627041468977833206524a2c42f07e12506188826e90e70b8416243218a860fca18bc317064120f60fa81bc8ee71214054432186420eb2310c37b02c90db61b686210026006c00b86370016395c82387b1035518de6668d011ace18d621789828c433cac75d869303ae45d40df81bd03ea0d8c3108637032e0a3431a463783ea13342688f95032e0acc868800d060238044018fea8c43065c0c9828d033205f419c86210c6b19943318493092e19e433e85370a6612d436a91af0ee5188625e84c109920f441e983d5084217ec2fc83f50cfe18dc31a853317061d8a1b6c945107a1884009801b002e1ec414b89db06da063c0c58977205a06ac725436d90e6074c41e87b1128220341b681c092831ec41468191033225044e0436d8d26199433186c90dda0db433f862d08420f0c1fa8bdf0f5921ce41e81bf037a0bd40fa887293b739040d58fba90e71ec43b0828d0322066443989418cf241240d58e5890e721cc32f47b1899a13447aa4621928a20f431082971282268c0fa81c1101a0a340ca8199138219e43d88fc69383197c2fb86c90c5e18043a6c74d0c49268e0cb8193051a1994364862d0c4e254e23e8952928318844a049798842)) (q (ReplayFast.packedGroup 6 0x10841e283f50a621b3a37ec1790dfa005400c8e51145e3d6237ec17920c21bf41f88421079e0f4c1ea84bd20ba1f6433c90628dfb05e42068dd7080e41841f586930caa41743a090630cf21bf430086030bea193c1ea88dc8dfb06fc0de82f503ea07fc3c98e510dba1b7c22a802f223a022c1e980b3019e05821cec0671d5507ee1e78453076e0f3c25c84b7088617aa033c06703f60e7444181d7037a07d400588870022222448988c10df9244e005915513f20a8c14d8cf4918333f415184d712f122260058cf7067e358a443c1d7037a07fc0058ccb22aa27e414d8cc691070e7444184090816000c3498ec71086002c69b8afd198a004467884d713060f0421583d906d619e469e4843885e447c1e187518a6212f4254439d802a00640eb81d3037a002c0ff8cbf067e332a0e9c00b19ad05760058cc880cf05740eb81b70caa07ec0e981bf037a45d400582f506c60e7400687510a6215441f983f5080e102c44384b70932127478386890856210c1d980669087195442186ad0d8e0e3c1cd839906ae0d6c0d6826f12260b0c0c089a080cf19541dd84d7098a019c44486ad0d8e0d6c4de8657137d2226361838f07260e0c0f588c0910f0edc1ea8887094a3c1c05883c109ae3a32443c3d5097a0f046b348438caa1b2435286c30cbe19941c7839107260df40c0829b03d606b4138817d12321924875475183ae06f40ff865503ae06f40fa81bf05ea0fac44186b30d62101c1d3875109721b1c1c7835d06b61ba42df85c709520014045805b1b351d4625384a1016216fc1db851f0a050e9e2e186e908ae0e3c2f086c6873b075c0de81ff037e0bd444189f7080e045c0fa800b073a14c41fa84210c520e9c1db849d0d5f32f488e8ca0874f15442b38645090e0e6c1d38255077a12dc28f84a50506001402b8087193d0e7635986b10d6a181c31786c90d6207d4005862908420e7425e8665051a060414d83c302fa09cc1358eec873b12a42508005097212dc363839d06ba0d6c076805b088a327a0e9c1d31da10ef62a8855b0bd507f625c84a683a705740fd81d713ee220c20381bd03ea06fc17a81fd076e12e425b87510d661ac41de86f50d921b7435a86c7097a181c1ce835d06b6197c332862f0bd61abc314844508fe17bc02e81d28ea314c424e83f51d8e10bc51c911d148d0ef617a86b109521b1c002835d06b6016c5234171874e0e740b8817503d601720fec1d7037e06f40fa82f503fa0134314862d0c5e191424386dd0c0e0e9c12a86b50d6214c42b385510bd612dc28f8ec71482129488f8301000a02dc0438e5e83fb0f5421083f50a621b3c25e83bd1d8d07ee0bc83eb0d2619542998741001627e46bc415d83f605740fe84f10dfa3b4239fc6b10d8e0e3c37446fd801634046c2833f854645520aec1fb02ba0cfc1e7851f009a075c0df81bd05ea07d4314862d0c5e191424386c90dba0e9c2f586fd0aa2221a37ec51f02f20fac349865509fe199414687470e8214ce0058d34867f115422185bd078a108419f84dd09e2075c0df82f5037a0fc41fa84070a621acc35886f50d921ad430386650cbe14cc0ff82a3053638ec4fc8e368a671abc2f78c1b0a651abe14682f502fa09cc12c826b1d8914ce2f584b9076d0cfe0eb81bd03ea06fc17a817907d61a4c32a87930d92197c35790a50cf242a20fdc3d107aa0f4c210815d07e20fd429881fb03fa128437e833e83f710841fa853103ae06f40df82f50d661b2432f86cf08aa0bd40bc81fb0cf239d40ff90a482bb12f43a884bd07a605741e8445b9fa20c04845415d88420fd429883d50812075c8ba84bd02f2116c299815d09421bf6255879d1e55057687e8c7702b914ce29883d5097a115429986cf87661282299c1d7081206f40bc83eb0d26195429986af83fe1d044fc8e748a67429460a815d82ba1e7222dc1d7037e0bd40de817903f60cfe0058d8a83fb05e41f586930caa429c36790fc83f710841fa853103ea0fac3c9845308aa1bd40fd800b03fe333a0fdcc292152128425c810c83a7365c0ff8de882f307f40fd817903a60cfc22d81fb03fa074c19f86fd052e05e435781db0a660fc4319861503ea251c33246fd83f607f40e9833f02f21bf422dc013002e44547268f5508b6347a37ec40d03f607f40e9833f02f21c4430082970a66101c249849709560fb430d81f5032606641b6867b87aa0eda299d0431f823764216898310063d6a19fc4cd0982134426487b120862f7c5f0867f0dfa08141f883f31c9a108429885430e7e3eea0e9c1d302f2006c0fe81fb07e210841e783d51d6e18c431988490bf1074e2998179003607f40fd871103a607643008a51067e210c52886010812102c00d867a90e3006c33c89588cf7124c24b84ad07da185c30d86ed03ea065c14686630cf619e45f687629087006c1dc876120da19f44ac4711837a06fc0fa82f5032e0a3433286c90c2a184438883f48a6705e400d84bd07a610841f88179003612f41e883d507a6108426881fd03f614cc30083f50c36185c2a181b90cba195c12f85f511123f02299c01b097a0f441ea83d30842134400d81bd037e0fd40fa820505ea14c42a181930a661f8e0cc836c8ec341b45fc8bfd0cfd1abe1f981bd037e182c29881f505ea1ad40cb89510d5d07ee0bc81fb03f918de0058cdc83f7) (ReplayFast.packedGroup 6 0x2dc16545f39ca644746ec42a580ce05c435781c105ea0a94319900d030e0a34151829b1eb61d1c81942a580ce1abc0de81db074e05c430681b70c02186c30c8421086210d41f686ed0be61ae415280b5016202dc511879c854b05c488e8dd902e20e9c88e8b29164a2c9c03383b90cfe141c17d82a48d7308bc59e8b3f079e0f9c1f2863d077a2822152c88309720a922f9c0670d5e06f4300861b086a0e9c0b88e470dfa17ca357c067074e05c40fa8201040a391c5e98bcf0dfa17cc1f883f30c26108429881db094e373c25c84b7228a028415245f3881a44746e743a782e205e475a427587aa0db2139c747206105c6033817903ae06f4100820502e2000c1398275098a3b1c0098e2284eb006c00a8e1c84e709cc13a8013002e39c42998e3884eb09cc7329097002210b44c18f6e84e7006c00a8e6482e305c403381d7037a08040df827304ea02d405880b70be60e9c31b45f38be63b1c299c42d130509d60eb82750379131621683f50a6212a422dc4bd222909d60eb8613081a081400586ae84e705c403381d7037a08040fa81bf0caa09cc05a80b1016e09d41cec193032e0b84165c6c5058909d60058d0b060234ca139c1d7037a08040e98711097a1ae41e9417182e2019c0eb81bd040206fc0bc827304ea0e9c1ce4275a12e10b44c18f6f015e02b422d427380ce075c0de820103ea05e4139853282e3019c0eb81bd0c261034102820102f209d40b882cb074f10b41fa853103ae06f43098409081a101c0fa81bf05ea45d430683eb0caa1c440c984c5033205f41df833907aa024c1db86b10d66164c363835d074e0d6c44e42cb9ce244746fe427580ce075c0de8613081a081410081f502f205c4139c711032612f40cc800b07a20f541b68d7882e3399488e8de680cf019c1398eba80cf09cc13a806702e2000c009801b1d62210c70d41fb85963d520b8c06704ea09cc0b881fb016a02c405b8e7b0596135c4c189a3085e07d41138e4b03820c0472042cb9f761b3c81641fb82e209d413989f71d623684421911d1c3505c613a89f704e606dc0b88887016a02c405b8e7b1d2a1b3c7574171897212dc1da83b305960f3c0b881fa910f0b1c253853107e60fd42038421009a220c0b8c171164d220e25384a509ba0ef2163c44305f50a961de85eb09d212a2139c2c700ce09cc009801b002e0a92139c2c703ae09d403381bf037a0bd40fa8193033205f413987411dee296c79b47af8d621ab41be86c28f271acc35583510d8d1b7e1ab86c6859714c424c87af07e90b1e0338275058e000c009801b001632f44218cdc858f019c13a81d70dbe06f40fa89a3037e0bd40de81f5032606640be82730e82003416382cb0cf23c246da8ef909ae0c0474788031d4d0b1e79682c71de51db60588e888dbf019c13a81d70caa06fc0de876d05ea07d425e8193032e1e4c1e9819905c21b7c210817d07ea09cc2988741102e0b120fdc44303f603b437b86aa8e8302dc137427580ce05e413a906102f2418c4fb8dd720ba18d433c87408c6b004c00d80171ca2410431a8f588e830b2c0fa8227038206f472889c1097a1d0482084d7085e447c7ac806d100603fc7df474187a60f4421083d507e218042fa42759e42075c13a81bd03ea060478e867900160b2c009801719f6135c4b242cb8326065c0cc828d12c50b1e13d893904b509d60c082cb073a14c40eb82c70cf206f41fa876d03ea108425e827485970604165839d80163582165c1d700360b1c33c81bf037a0bd40fa86b3032e1b241468660858f002c6bc4181801635f208bc2cb07220b1a033c741073a045c03381811d76000c443884311060a8c44480111eb63d8467786791225222672988891986244e1ed88c1834217ea441c003030e220c0fa84bd09ae12a429883f5084218b43648661111200447ad86791ec1222672986791cb1221e821888905463d5400888871c9906061ce80670302230405a80b1016e3f147af8913206d23060c08067022e411c4218e5713ee44746ee4181873a019c0c088c08f3b3d0c7a98651853644ba0c0c181016239ec15184d7110506064fb86511bb21e74146829b1ba609c413682f504e606046ef479d830a068465346519086251c3ce828d05362544138826d223a0bd41398e59030306fc0e08679030219424a8d11d1c951e764218947030a220c0d084bd094a12a4255853107e60fd41dd879d1a55220e4418186928f44747294913854644ba460c11700ce3ac2444c1850342347a443c1ff22b6061c17a828d053628423a0c11700ce05e482089f71bae1d044438d2307b64172443c3c1077e135c2178f59002239423a0c067073a045c0bc9041110e0fac349865520ba1d0483180af0cf23d6415184d70cc5221e3ff911d1f7e39440ff842f223e456c07f806c910707d44bc46fd816a02c405b86fd1f691f6614e825e8dfb3d3c80286cf853a44ba08bc067073a045c367801514160a8c0c28187034207fc66146cf802a25a45178e528d731ae425441178dfa3aec08b83f108420f3c1e983d5097a3adc3ec86791d7918be0d08184822f045c2038eb70c5e0f4427886cf03fe060c0c381a1054633ba367c3cf08aa2cf40fd462f9d6e0f5436783d3097a1f6433c862f0c0217e40d08d2a8c5f06fc0de82f503ea1e4c36486290c5e19940c085f88d9f))) (q (q (ReplayFast.packedGroup 6 0xe7c0f78ae3072e0eac3c783310df61bdc37a8a7103c228c43138c8b187a217c3c841e18df21bd4336828d15c60eac3c78a710df62014429862703c1214e37c86f50cda20a4335849f009a0fec39e482987561e3c026804b15c61be437a85e70bba0ea41cf83970806001401d8035008212a40f78331105211243fb850303ea28c43368a710312070452048298bba0e5c0b08ba5178a2d440a588e68f1f00fc41443ab809a0fdc42980b5126104462f4804d07ee02d425483f900961bec37c86f50756179c2ee839702ca1e3c09281110796008428180230cda063c5184853809a0fdc0258ae30df61bdc37a85e90bba0e7c1cb816110a600841988a2b14e229bc02f802303ea07046218bb1172e052c4704a718df61bd440988051462189c42a8c3c94df28ac5718397073e214c01083310dee0ea45378c8b192e30f420c81eb1926217c35b89b294df1be437a866d051a008402684510fee28c4402825f168928ae429804b0bba01341fb85e70a060ed42504853809617741cb8161009a0fe41fb8ae3073e28a42258ba5178a2d440a5885311ce0cc419781c9016e28aa473cc970dee1bd45138c3d10aa238647088e70d2a23a2324c39f072e0cbc05b84a907961a12026cae3073e0e5c3c4864906620cbc020840110a6008405b804d039228ae50880068c931e240268ae307520e941cf813303e61924513c04103951f7637c86f507520e941cf8397187a204c896828d144e44c433588050e6a12f43ee8b6a944f26d461d49eb806a001a4dacc4313422aac61f49b1a246322a4d3c1d7037d226e01d91268f2326bc4d985fd134d012e571839700961e241cf811300420cc402683a50266192616c86490e670a2c3a04649873e0ea40f5839706621bec37c86f70dea0e944098285135226d44d789b11366262c3078648826700d420c8400809702c405d8ae3091e1bec37b85e90bc617741d4839f072e289c27884f3004227ac3c8832d000e00fc01d803507f20fec409802302c6029c099814500960b644d389b3113626b445f85850b4a1a5407d836f0e65289e05886f90dea19ac25483fb000e27ae37d85e90032014400b80211462008a3c8c35f09e200840588ae3073e0e5c3a08385066101460018ae300421bec37a85e70bba0e941cf83970026004451882c90a06189c2548565066244b43c88813144e01445158aa913d529b621688590e6a29ae3a98be294d301fc3cd4a65899a124a531c805056631bc4c18b9c94bf006c1e84a59853a198a52bc3a9074a0e7c1cb8c91180a075c62142d985b2295c5eb81db1651295e0eb81df165529462f485dd2226086c22e4a4ba35e1b4a522c015079d268e365865e8c57268c37d86f5037a18ac1fa4a438606070239cc6f70dea1ce2520cc391022310a51cc0212262178c2ee856b153a15b2494c3a5072e0b0c1e380190f2224a249ecb97056644da49bc67918dd204649b881092334794003804d14212046408887512d917be37d86f7123217bc4f049378df61be437b893710ea1a5453d8a7d0bde24f249bc6f7150e28e42f7896b0d2e24da51cc6f90dee2b8434b8a74946b0ea41cb8231045a004c0ca49a1934230f2518c6fb0dea0ea41cb822d04561144312481b873e0e5c40d895b065528be0a5806c94531bec37a84490c4928461d48397002a006c1194a0d840e060a505c1210ffd27e60e0885907e9243e37d86f7121d27de00a810881e702cc07949db8402061a4e0c60f1419268e43a81be9343310c3658c40930f32243658c8692f310b41df48678df61bd443347b38d221eca433c96910ce261a4b4c8590df61bd44e58611139d246e48d8859116925964b28b0b033a2bfa4b2c19b034e307a324c649192505b60b687850f061c0c38a809d071203aa4b1c5890ae1256601d800692a3006c0cb4947845e08c400d8245032924e61bf8162926b0bb407a49138a4a14741e646098c62182244ec567016a129a444c6c90c2d221e33c85f690e3022c042884d848e02aa357c1f503721aba3cec63114891d861ea83d08e23148c07a46fd8402060a36fc4350d9b0814218c43103791b160ed81be8d730a6c0c246af927e065a33fc4bd108119f62b38635816a12a2319c421022518560b0808a8c270d4c12183ac8be71acc356858d0dbd0e9e5de8bbb07590b2e33c85fa854b120c4584273899a0f020fdc47d079d05e642686d482e3150c49a406783f6000c0b8806702f209cc26282cb037a10c421a82a51c9a004c008900714463d52152c2a5144628d2165c201040a0a947268013200d0a9600d80151c8d09ce31a900b0402061c0e0828d05460a6c17a82731eb107ee03382a5074e05c416581bd03b607ec218c3f10c02186a0fdc42d086a07ea165c067054a0e9c0b8820505960fc4309842d03b607ee7268dd5223a02d405880b703f50b2e03382a5074e05c416580b5016202dc0fd842d130639ea165c40d00ce081415283a702e20b2c88e84c51ba90b2e2628e4c854b05c403382cb054a18cc75b42a580ce0b2c0de82a5077205c4300861b084210c41e783d307aa12f475b85f510e219f43b042cb80ce0a940fa8197051a0b2c1f884210c2a0f4c25e8664859719541d382a500ce07d40c981970596066410283b902e210342f9863106da17dc1ea85170cf20f3c21086170d9a1d82165c2e10162) (ReplayFast.packedGroup 6 0xea41d2839f10360b040268111092e2d2c89c83a68223112c0f1404d892e2e7a025c7d70222008440d40238df21bdc37a804b1746008c64886ab15ba30843d4801f004632444ad804b17461bd437b86ab0d5a0bd463a8c8f19222f0456e8c21002e14c42ee8397092e12f43cd83d3009a112c32e816304be313405789ee809b20dc3aa853115da1bac24b8495097a1304264858107a60fdc3a1846f0eb604141a186ba8047012c5d1801f18ea178c2ee8693009a2f042b78545004630ec01087490fae108464786cb14aa0bd413181f50c39013600f8c7500962e8c01f80ad009a31340a2818f029a323a0c7c6cb106e063c32f41458df21bd425e866b15ce1e6a026c04b174602b401f801f009a2b9c534404d80962e8c02681118df21bd415b866c809b012c5d180ad191e1b2c02687e504e101362ee85e7003e012c5d18693191e1b2c02684fb007e0bd419186a3187614c42028421089618741028144809b323c056860d07520e5c332828d04e228cc1918231028a30ec102884e8097007c63a86f90dea179c2ee80bb009601345e0811109fe323c4ad8c910d9620dc56d818f8986124a088c04d178200fc00f8c7500961be437a866d12b60a346488111029a3132088c60d100a30840648497030e0524298814f01660c8c096404d803e31d402586f70dea0134648805195021aaa026ca3718e9012e37c86f5097a13443358c8e804706dc07b86f50bc617741cf83970d261514183856f066229dc4a18a86803f1bd42ee839f072e2b8c025804d0046007c0288c3b17463244308816106622f0418381112262112c64781450d96052c4744111809601445d186111782007c61d8ae319220c1c011860d009a108462e8bf1191a451c4c181c1189a323c402814e80a3184401180510c62044400f8ae3073e0e5c198818f19122efc3188c85073e1bdc2f186b714fe03ec14188a683c308140e0418f95c60e5c00f839f0662008c30687dd00a218c46448307177d01460888023003e1834026842115c61be437a839f072e1d543088331031e0fec1fb81e110261f7405b912d075601443658307176e25d45e440518c2201340c783fb15c60e5c00f839f0662204c05b912d0756108437c86f518c625d401185dd0bd20134306845f00a2001a1d5c39700960e9489888d10591078637d86f707520e7c53d8a5d0c0607ac4d7418f95c60e5c00f839f0c220cc43aa86fb0dee178c0f0818f016e204c1418a7b14e6229434a80fb179507865718397003e0e7c30883310eaa008c306804d0df60ea4898844b134208c40a28205121e27c440a8a08831f129c011860d009a17a42ee845f00760ed42014111809a012c2ee8397031e078432484b3003e008c026842100962b8c37d86f70bce17741cf839712161cf401f8565016a04b4088890309520cb422586950a0620146318bab188630bc10083aa8e7b1bec37b890b073e0e5c1988bcb0d2e238a324c18f0046183440e86118aca02d4498878e83c3007c026804b0bba0e5c0f084b382ca058403e810883c31d5441b85ff0dea0ea41cf81e0831f007c02586f50bba0ea41cf839701ee05840c78755106e17fc0f0c1eb119d063e5718397003e0e7c07b8331009617740b080230c1a013421086fb0dee0ea40c781e11216238c40986970fba318c5d583ab037207ac46443ab8df6234c1e18a3109ae201464e41e18c2218c4644886d1871063e5718397003e03dc02585dd02c2008c306804d08421bec1d49131089626841188145040a063c469401f80460134210804b15c61bec37c85dd072e0084898844b02ca0514088801f175632745e5814b03c2063c48486590cae03220f0cae300460084898804d08960514025801f175604445e5814b192217741cb81650dea1d5441b87e70bfe1d0c46783f7096619243e9401f809a0084225811115c6008c8988145009610840f08ba31782052c034801f1619078602680210896044457180232262051402585dd072e059437a81e10d961d5441b85fd0bfe1adc3a18ba7178e0fdc0a58907119e21d432488e883c30134010844b02222b8c0119131028a012c2ee839702ca108437d86f717522f240a58c990d6e20dc485818f8c2201b2088c1110f1d05165a78b5716aa1b2c3aa86311699008e02680230f220514026882907f60eac3c783a9073e063a011c145009a20a41fd83ab0f1e0ea41cf8023031f07ac2f1839f0506016a011c023105214c41d5878f009600845148ba522722f12011c05f07561e3c57182f50046008451382631452284464b8bc5060a313c05b868480470bd4026882907f60eac3c7804b15c61bec2f483a5072e204c53880b7225a0b24003818f0036008a0a2c04d10520fec29883ab0f1e012c571839f072e078402f88530662215422487f71462051440980b70e7a44b20a2c3a9073e07bc2f4805f014e178c0a2886522722f04591885f176121961d4839f03de2e8c5cb8b2110bf076c432485587520e7c0f78397066217740b08ba5178a30f442f814b10aa22fa429c1e1105214c41d5878f009600845148ba5178a052c8b983a9073e07cc51341e1809a07843c8c0211452112c5a841e187561e3c026804b15c6179c2ee83a9073e0e5c19881ef03c21e44228844916762d0c5a38b4f16ae2c6c281830710ee076c4d54791987a21544d841e18752)) (q (ReplayFast.packedGroup 6 0x3132028cc3b03ea08140a78b4f0026064a026cb8500a2323c03f804d192101fe5c28051191e007c63485e30bba1a4c365807f01ae04142b5896d190104160288c8f003e31a406b8a5505ea1b2c1d2839f0e6631343ef871f06060064089819314a230ea06bc5310a82151c63a8635178101fe5c28051191e007c63486cb097a1994146807f0a82151c63a8bc109e202d45d187df054609c41918c21146a033600d819280ff323c36584bd0cca0a3452a82f5092e31d4278912d0fbd014600f8c690df21bd43359131097a31d4028870b1921014663a86f70dea0142026c01f18d21bdc37a85e30bba1aac356853105ea27e461d8a2d065231342b687d9174618cc1fa404b80360652011c6fb0df22a943238a9e803f007c0108a2900462e1200fc01f07520e7c0f5401f803e1bec37a804d009628a4312862700421cd42108a31019a1e1c1e1404b809a008c61e8c8b0df61be437b83a5073e2fdc649804b00fe325c5168c4f050a09ec5128a1f0bfe266a03fc04b0046324c5fb804d187a322c37c86f70d6e27940ef836f08322cc2025c0231926320c5fb804d187a008402081c91422072c645801f0df21bd42f185dd0cf2325433691050096325c35b85ef03be2cc420c83a70805012e37b86f500961aaa026c02300fe28a40268c9501ae1cdc64140d780fe28a40118c8b020a1be437d89df0dee035c4f2404d80fe04140118a2919161bec37c86f7009a27944ef80d78bfa203c4e3404d80fe28a40118c83009a01fc514802301ae041464984930dee0ea41d2839f0c8e192c2f7899d03de06b2082c0231452041206bc02300fe28a4645912100fe28a401184bd009a1bd437c866b192a13445d2801907a6322c37b80d70cae04443a183f70d5627740df8875192d035e03f8a2907520e5c0db84bd0046013437a86f90cd632542688ba500320f4c225823116a20f441ea89850fea064c0cc85fb190501fe03f86fb0dea008c62f862703ea29ac62e407f836e0134011801f0df61be437a80d70c4e0514335807f103612f4627814d192d051601186fb0dea035c3138c8b003e05142f385dd09f6258408289d30bfa270c37c89d50df6274c64183b10bda26da06bc1b7009a007c51880cd107a0eac3cd84cd01ad0eae01186fb0dea0eac5d08c8a875720f437d81d70dea2e840118bf6828b008c00f86fb0dea05141fd83ab0c4d0fee0db86f7073e0e5c1fd807f1036313c1968c97060626ca1fdc6f70bce177427d896113ad0eae0a2883c819b1be437a85e70bba0332101c827190105160db86fb0dea0514312862705b200d420c87fd00b105160118105a242322a06bc1d71801013600f802318f228a437a86fb18ea008461b862703ea080c0de4023803e008c0268105028a0414011801f01ae18c463940d7809a041400f80d7039e008c302840706de30dc101c1d717d50416011804d01ae073c10181050c621814203836f07560b6401a84030a62099a1b7c04106dd0eae0118203020a18c40268605080e1d5436580d7039e1a4c306801f0bc6177460081d703be26d459980210082072c0e4840314220e9e505856e86df072c201834385ea14c43504203809a008c08286310eaa1b2c35b8c990c621d5434a826683df201414241d9906e1bec37b89c11401063e02081c8820b0134011801f0df21bd464286b7020a1b2c643866b0cda12f4146814d1896201403f8c1f122e061c5a6844b0eb9035e0268023020a007c011804d01ae31cc3188607028b1adc63d40d781ae0514026802304ce1a543054145809a1bd437c80d70cd612f42038a810d261bdc1d4839f072e100c01f803500820cc40f7885d10ea218206bc04d0046035c08886cb19321adc64386310c0d04463aa85fd106d035e06b86cb020b1d5441b86311535035e3048c86809b008c37b86f5009a1aac08280d7188618342ee83a9073e0e5c01f803b006a2f2c0b1833116ae08c459a81ef040a076c45d897d01fe260206bc403080e295c06b4105809a1bd437b86ab180e01340208403080e1bd437b86ab0046035c0ef84191669035e3048c88809b04440a2804d0a62008c00f86f70dea178c2ee856f0d5a2b745168105186e305c17a801f038207d41028b4b0076004c06b8196820b0bd4082818e82ab0acc4a8410585ea18341a18105177e20745e38807110e17d40cc83d50dee1be437d8ae5092e456425e8a1f04c227f2082c497038212540df8107020a134426482050406160c0ec81db02aa1cac8bc813886871bec37c86f7187e30e431886790eaa2b948ac8a1f110e17d424b82610cba293a0c7cbc91882326464386310eaa041c0828495037e0dbc2d984af03b2076c36991df0271051602685310046007c37b86f50bc617741cf8397022215bc3568add05ea0cac010814504be0974146818f18fa305c6398c7b003606543188199110d063e37d86f90dee125c24a818f0c621d5432e8c9922b2192c572418f990a321c8ac865d106d05166078c531892312c628801b092e18c433c84bd0ec217d2088c04d0a62007c01f895b18fe327424b8a9309a22eac0568ae6809b14c400f86f90dea19ac25e804b092e31fa025c6f90dea19b433584bd0a62007c37b85e70bba0e5c3568add12b60bd402584fd02c20134516880514622ebc5ca91391682112c01d8015011501362ee839702c2) (q (ReplayFast.packedGroup 6 0x8ac40291db188d041600f802101ae31bc37d86f50046189c0fa86250bd2177422c87ef13ea304a06bc01f0042008c37a86fb01ae444c61a8c690c4e07d40de81d717c9035e00f802100461bd437d862703ea304c06b887f188d035e00f80211826008c37a86fb0dee01e43568c710c4e07d42f185dd01ae15ac0c181991022319a06bc01f0042304c01186f50df6189c03c81f5226644b203cc01f0042035c03c8c350dea0bd437d802313da189a06bc01f004231a401186f90dee0ea41cf839718e22f946338c6d0d6e035c8898c35065a07ac0eb8805126e279206bc01f00421bec37a80230c4e07d4609913f0305008606b80210dea1bdc3568c8900421bec37a80230c4e04848898c2f07520e941cf8397180a07d454b40d780421bec37a80230c4e048488981f507520e941cf839700f230bc6448a97180901e60db832900f1008606b81210046008437a86fb0c4a1be42f385e3020a19ac89883c50221041606b814f0046048488983a9074a06b437d86f50c4e07d40828c1f17de25940c141058d26008c09091130042041437a86fb0c4a007c2f185dd074a0e5c4088a4d0ae205141488929059209c20a7c10502421bec37a80230c4e18940e187fd00fd035e20380d682871adc4b541218df61bd40118625084245c437a86fb00461894210873917221bd437d80230c4a10840a18a3f020a04845e08bad03ae18aa0a2c01f0bc6177452687ff0ae1050e1d2839f07520e5c5b44121873e0ea40f586fb0dea008c31386250ffa0a02088c4bb076d041637d86f5004618942108739020901e637a86f70d5a0bd435585310df6008c312801f0bc617741d483a5073e0e5c03c856d02222ec41958b6b0fde058c5a19139127904462f186f50dee1aac00f85dd0ada01e435682f50a621bec01186270c4a0e941cb9113044228b451c8baf1682058c1619139226e2e52082c0d710b604145f88c81022230ec16c862b0045044637d86f50046189c0fa9113152e3082082c40d163d035e37a86fb0e9a008a03fc03300b1008e39d802280a300e40e4404d8a861252011c04d00462e143188b7c804701fc011805107721bec37c86f70dea2b94560897105b6041432a866b078a2a5443c85170d061e7c340811101ae2a9a088c46d07b904162f4801f0bba1bdc37d807f00462b0422e8051009a2e1400f86fb0dee0ea41cf80d7154e0414021840d03e62f940ef89e0820b1bdc37d89710df22b9441b810507660f145648ad7029e195c60081a71625041600a88370dee1bd443c83d1165a261c88e81210d55035e37d86f707620ed443c814f159101fe028804d003e1bec37c807f01ae2f946338c6d0d6e31c40828c6f0cf205144b741058dea1bdc3558531003e1be43359131097a125c63240d780fe1d540118051170a035c0828739193504163658695193244c41338c7a81af2e140268051004601fc06b801f0df617a42ee86b70e72301c3478105003600544b2845d12ad04160fa86fb0df2179c2f18193185e06744b788870c8e327441a895e81af007c37d86f70dea0e941cf8bef190a1adc64486ad01ae30e4516832918960a1403c827b183e285c00d8a510325035e37a86f70d5a0bd4355853113f101fe011804d003e2e1437b86f50c6217f46338c850d6e3224355853107dd008e028804d170a1084088843503b2008c318807f169a0ec4522402383b204445c288590842014402680d7002a0f4c1e783b1076604140a18121223a06ec6428b2d081a008a0a1c6fb0dee1bd41d4839f0d5607bc1f6860313b2050c50481eb04361fe43238ac683df1d5437d802312422a820ddc6fb000e1a1488e803903760b6420689c4820b1bec4a783ed0c06259c48a81210d09035e0ec8b85022210d421080510df61be459f8b4d16a6035c1d9810515e507665c2811110b21084028804d0df61bdc1d48397106e07643078a1112e20f4c1e783b107662a9c564840d07da2b7c0a78121123206ec019802f046106ee59481a715e1048600f86f70dea178c2ee849f149a15b409086ac829f1bdc37c86fb15ca3214325835f144105368d5878282232e1400f86fb0dee2f9408888370c1e25c40a2c01f18ce069c5844111803e2f942108051009a2e1437d86f918ce31b431880d707662c24082c1a7151625ba06bc3cf1422246a03fc60f14910146026801f170a1bdc37a80510d5a0bd403f885901ae04140eb81ba820b008461a842d0e69035e5f2842d17c501fe1cf83a9004207ac00f85e90bba115c0268b850df61bdc03f89cd158218c406b407f873e0ea401081eb003e17a42ee8457009a2e1403f86030e360ec445a80d7840630e203fc6f50dee01443558531073e0ea401081eb003e17a42ee8457009a2e1437d89cb0c6224b2028c39f075200840f5801f0bd2177422b804d170a1bdc37a839700a22f9462b8c3518e2075c4338a35045a01fc4e689cf14c61a5c19689a880ff013400f802100a230d45f281d718e20e7c1d481eb170a01fc35b8c6c80ff1bec37b807e80a301345c28a6d00a101fe41b860f13c101461cf83a9004207ac00f85e90bba115c0268b8500a225a43ae8a570c061adc38d83b1116a3212028c021009a2e14218868f1871013600f8b850bd217741d4839718d20134010845710de30ec02887391922243451a822d051a22ac647880523b6) (ReplayFast.packedGroup 6 0xc8c1c3496589f200641e849618606451a4afc25f12b7061c339c2f50ce5255e0e582f5228d0c560f3831492a710840fa862c929f106c160491b860a0972452c695080922362ec856e8427079410981c88b9f05ac2e7409182d602421f0c16b07c105360b5814c8f3f119c44642cf86720b3a386c0410f3d197e1f2865e877b01041de46358c6a2542126c6f10e19044623c811080a30934028465d8cba25421d2c017074920ae232882a8df3146c48d41b1802622920d7c1b1074206ba2fec6f90ea912ce2da84b282df00e42fe40c382de030a4a1c21d0c5924b600b892c925702bc495492186ee248206ac37b01a9221e2938886910700e44414175807605d242ac38310a90eae24583aa837700f40dd493d816e1292264c4c90bf524de0208402822317842f2847b022115d6057826c8ae715d42eb857283d30d341c9831903d124d600b8215032d24c626b83c0925b0afc0cb492b856e09b2494c5170bda1a0a491c23b0c71248635485b90dcd246e16e86828e2703ac25a91c50e25246634d83670da5228e07c88a2921f00d4201490d88a210122e7c51b0b9d24263658664920f00ac4d24903839e072a048c2dd0a360242474c6550d1913663c1877b09b1053637882dd0a36053434148e3856a1b6433688e904da000c0ca82ef11c523a615a88e78db219b48c0873b85d61cea471c2b50db219b439d918091c30b7c16448d3848607ca467c58f0505130e2c784c291930a2c135418d861a063413748bf8b6a13f245ac16b02ce133c06242e985d2229e29480f4914b086c0c94411801a104206ac0d5112b17040b0488d8a1616a42ea488785d61f6a126c24d0155220e11081cc90f30f4423d83d290ef100c23c8404843f1eac29180cb072245f2108c21f04220a222f3c0b304de0b7c138439f88f20e7c25485e7094d21d618f88050d6521be1b2830b141e054a094c0b30251219e36c862490cb08743144863899e125a0bac17502de0054225808490c31adc305485f86c60e3242ec2e705be06520e1c5890b6a070a42dc03702ae04bc05688598246163c0a341f1869644b20f6c1ed073607c2282c24108ee18e2280c5050bb214023f9c2e10fe521562e3816490a702dc42a827109db45bc1ba816309da214a42ac0b706f618ac0b188538b7612a2427c5250a3a0f42422c5d70bc2117241ec58f0add20de1be85bf0cd21ba20b9c35702e520d601d844b080107ee32281fb116120b600989229053114420048278a421a2240ec0170572065a40dc4cf0925205624480a8902716dc22f463d88fa18f2408c2e30329203e1728288900f14ac335480587020ddc13147fd86f20dc413147f986a2072a3fbc5c30feb0df437247ef8c4a1fae3168249849222c23f3c74d0e921f961e783d30d2b16d434a47df8b8224e23eec03d03951f5e2a084948fa707d40e447a9865204aa3cfca2703920dcc12282888f3716640a347918b2a051a3c3c51d0a051d8635b869e8ebf006c1e7475d890e19023aac013044e065a3a6c04108011d0e23c845c8e7b19b433a873b8a421f6a39cc5c30dcd1cde23f80a88e6b0bb406c471f8a5a24d238dc5b70df716f425446f98072086c324c0130c921d9a37bc56309511bd60e6834d03911bae1078253049e064c00081c88d7708740e446958a3e0cca342c21d123918d600d8634862b0c540e54635832618d40e64681869e0464141465f882e0f9c160465d8082006c1318649832618d60e4837105c2184a319c1cd0c260722315c37b01aa18762e081648bdf10d41fa40c3843a18ac2f78375018605940e48017032e064c15586128bdf087431585ef039a0dec30e462b8b8a171c316461d807a058a309c24b069a0a222ffc3c508b117f60ba816f0436020a2f7c21d039a00040cb45eb890e18f22f4c5c102bd179e28e85e38b7a0b022eec6d90cd51606313862d12a6064a2b5c563080513ee1ba85bb023e0582264c3c10cb60612261c3590505014605580a5048e0142259c51d093213fa237c353069a0e641c782c50e8213fa1fdc0b109e612921f7c2ef0fb50b3e1b082cf10590f762df83dc8113022404385c101aa0dec01b816087bb0df433486e4877b07340e4834d049a07ca1d6c52f05e203d21d5c25501550ea629785230cdd038600c84f907a5037606e800301c10e9e01981c906e6072a1d2c5e10bbe175c00080030026006c27e839f072e163c2ca84a6873f162c2c884a6872f016c02b824d01510e56036892b0191007e00f861286bf007c4414335803e0ef218bc01f062d0cce00f8844865b007c3f542db803e0e5216cc01f0ebd0b0e00f8862821b007c08642c1803e17aa144c01f07590a1e199838f06690a161448399050d099e0eb8a5a845b18240e781c9040707d434741efa35e1b520ecc88d118e03f445f41c3893215b20ddc329039506b62688492829f04dc0a2c09b0e061c8a090c2dd0a361a0c31c86910f3d04160fa836881af0fd4210915f07a501e60df86030d41008e14c825a804300dc44a401f8df61be437b86f50bc617741d28397003e008c3128627084207d401080790d5a035c637866d020a115489887d7169215ac0b28b9d024230d488982c1028a28bc5dc4145807a02cc09641218042007c37a86f700f21ab463880d718de041401186fb0c4a115437c866d051a189c1d48397036e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2aa65548f2d0dde3c8a555c9dd22de292e42a86b28c7f1bac31f42099e5a2aa43778a911dce3c8c5c48b8b170e2aac76980b5085e447c0d583f111463a9c51f89830a6a14fc26384091e6e1d64318868f0412292c30b46ef899e2b6437986ef0c0a125c1f683a29553011478b48a391462aa256cc4cf092622d424b8bdd0746168c2bc83d907ae1bfa56bc42f11092b5675080b51e392b4e78780b51d392b4673d80b11d692b3e14c8eaa959b3c7c0588e8a959302d475a4ab99e3e02d475146738ce62b240588e788ce703dc05a8ac88c333a740568e84893b2e2c5c3875a845b39e45488618808b08b405b86731d5e08b405a8673093a011474a8ab91b4101163398eb90ce608b40588e7b1d5a2a74339822d093a3adc6d080b11cf602d474a8005156e3aac0a58aa9008a3aea550d031015e3d62265c14b154108b626586731d69011621c822d008a01a2557d01f201629b472849f39d0e02bc778467389961274339800d155d19ce339849d13e6003456680b513ca367a566c4cb093a36b24f9c49d001a27ca564ce87015a3a7a339c00d0ce6132c24e8dad01623672339c00d0ce6132c24e8aaf955e02dc6d34abb8b8a0582557cac51bed19ce0068ac9093a00144f989671b4a2abc55d86731b612b2e210887a9593003424e8dae8ce710e48a386730d1d2b0e76f8e2714da3b2a30cce191d3229b474b44cb89962b0c05786191cf52af636c86b28c33127430c84cb001a2af2561cac30c323aba563c4170f252b0e24e8619158300346d34abf83760ca448e856911a60d6c3584abd9b4e02bc6ce4abb9b4a368c5548db295730c043628eb8828305041a7835986b2072a30ccab90012186466a49818a8a2602554c003000a2aa255cc49d0c32368255bceab14da386a559c24f11611866006849d1b6a36bc6d886191b4a27942658ab28c3312746da827b000a132c5598971123612f42668db91b6e09ec002914704b60bd414681cd230219d40fa8db30d9218c430c4ab5815a3a5a559cd9d015a367a558c27b1dcd2abe6c98a6d1b452ab67668a6d1c512aae7178a6d1da52aa610e89c70392064c12581f2954f3bc40598e9e893b106424e4aa589ae0a74064411583fe045254ec29915392a8626b80c8953f18c42fcc1a10bf12a76002895e953715a4202488988422222536c003000a29b254cc1d7150d2a56088845e9527157c22f48dd8266106446e4a91833a29ea451c00311460874547c19705c2064a265c4cf000a132c1d14a8d84a221a2545c43907452a2636c8626950f0c040df493f927e065253ece7b015a3a5253dc299030929e674780ad1d4d29de18181be94eb0ab40cb42d1818a032416880ea94d729ac7dc4a739d4602b47454a719d1202b47504a6f9d1a02b47524a6d82de192610d8649068929ae0568f5294c7086c49648698326065c17081b4893b298c434800b000a243c2008421093a28ac82e4869921e0014200842119c2127624e886894d3002c6724a63800a100446ec421121e14c446e486990d20eda46ec3bf07aa237424a4a57860a451a528c15d12db18dc758415d94a205744b680b3015e295c52e8a350016133c14b8cd28cf7101c33d4a5d8016337a52bc0b3015e3acc73d84cf052e3a52529c52301dd29465249188949f0c940e54a4d87b60efa50fc5d70bc2115a4b6c96d143e292605b8a418016338251cc2b506891fae36c87eb10cd25b6057896d083204cc22884410842243c2988e831e063c1c7828631092a125c25584bd09a2185c1db8f0b07d21b24403496d943e02bc4b68a3580163342518c221039128b62678970943f02dc50f9041016e4174099842114570efc1ed8d2294530dfc0b04a1f9d6202bc4b68e7a82bb02dc70d815d1c4602bc0598a1f1c4a386470b8a25899e0a5a510c21d032d287e05b80af143e04cc20c890f0a62108405b815d092a12ac1db83d5077e388a50fce511c9a38cc4b6c419099e25b20c6c1e7031916662eb85df09f9015602a80590b320a0a509c1e5039528462db8962941f12f44a44a0b87aa12f452f4265800a0992504c4f107a1228601a88a1058210f42004255849e095402c4a01863209c41bc81cc93fb0c341a981ca93f3101420085b50b1615ba4fac44711411dce02a877300b5253e153819091b30ad40c84265850a000c132885d03960d4c14548d786f2007a451c003000a271c10e8213032e07341b88288914310544a7488f86e227d207fc67914b103ee07d80ff111e03f446c40ff81fe228a07dc8a1142603ec46b49f586e625424f8c34f050527be26e884f0949279618091468bc7101443b85e28e6b005c15587350329278636c86aa93bb16ec0af49d785c645f24eac05706b201624e9c42d147d273e1bf8164939b0d3402e431580660c524e5c58d0d7d271e10e86f4936702dc4d949c5839e0bd451349c387aa297a4e0c6d90cd926d610e819293670ad413649b1889210143f284009357005c15f86d92302065433684e707dd15d6159857493530ad4059826c934b080454b49a1816e09b24cec3072221261e1218232930b16242c8840293031adc18286a092fb14c44874975806a10fc20a840092e30f0c265c421099525be192874092db00d452984008fa7073c3e9496b8ac615ac1cf840492d31624160480f8066460418a880f0bb9259e13d8022870f) (ReplayFast.packedGroup 6 0x14d62b4840280d3000c00280688347000c0028b7b0345131e103868e882310442af8555114112d675780b31d2902264458455044e1d544168a8d0111046e00188830442115408d8a3a893b28140e4442986024442208c40513ea100a204c67909a22962034c835089605d403443d9800624fa185c299122d0bf600182f986022a1c35781c085ef000c00284551106222c110808b06ea2252168c29912bd0b0e338837d0e71092e27183d0834738a441a844b00d31f94202404580d23bd2007c00f008a3ae2062c9f3016e068a007c0c5008a003c0578e8a818b0114168800f00d302dc78f400f801e3bd2022c00f008a0ee4034824b016e02bc05980c515423d5c7a1854307ea0fcc217840d14a236ea062c24b00d2462406282c3049601a41dc84cf035629442a182e5a29e3682161c24b016601a474a40c580d20312125c069001e3aba034c00f00d2092c16180b713e50b0e00781a2849701a412582c3015e01141dc8e850a86447c0068a511b390b0e05980af1cf105760058cda80d3092c16182d105ca02dc1dc8b7916ee00340058ac500d20572172c2d1049602dc0228f0e85a30b0c26782970586092c02283b91e2e2dbc5b9800d001636ac0ae814b099e124c25784ad05a2125c1d187150a7610a43c142c3849602dc0078aa70496003c0228023099e02cc1dc800d1b3e06ac0ae429585ca1f6a147c37502c101a60a5842f223e0fc429a853f081206ac034806d098e08e404f870f0ba9092e005800f19b5068e4f980b11d01008e77780b31d39003e007802303462b420eec1dd016a02c47a141dd9f7e02b47ac41a38046068c0ee80031d5a0c0454381c104be1abc56741dd8046077405a8e9483bb003c01181dc8347008c14781a3153a3aac1258ab6851f0a3c05a80231d290a3e0db800f004601148278a9d20162abc12581dd95923efa007c0231d72008c022800f1d66150c24a83f307ea12ac2038421085a0a5c1db84cd1d763af44c08ebf1d82069643387eb0c761912007c28f008a008c0d28eb3099e124c1d18bdd222a22d424b8423085615e42a0851104ae3adc37783db1d5a3aec5b082851d8217543c58067001e1ed475f804303b61e9436886d903da19344cf41a583460694011828f0a860fd488f8421085a3aec70d822103b90a3e0118a7c834b133c01181a3153a06ac55b41a3804603160228eb28047008c0628acd004603145398f35008a2e045bf8f130a8612541fa83f3095e12b4211842b08221dac3c240c5804603140d181a50ce627940e8ce7f01623b7a0d2c1a3004606940d18023018a09ec0018005228e096c17a828d039607340e781f514b62a5c0cc81951cfa02c476541a58eda3c720d1c1d1018a09ec02281a3034a150c54c898104b60fd4146842d052e12f42668ee91dd6460477241a593ca3b720d1c1d1018a09ec0018005051e150c14a914704b612541fa82f506c20be414684af095a108c21581cb039a073c0fa8a5b22ea2a5c0cc81a3034a06543ba429583a20a3c2a180c5228e447c1fa82f51c5210b44418f2a851f031413d8257008a0a14788828f04123b22147c0451e222dc41dc817f14da228c31f8ad88413067410481cf14b50826002895683a30824062827b004629c412d828d03a2099c116ce7f015a3a620e8c003033206740e84209818a09ec0118003000a29c48a3825b05ea0a340e581cd039e07d452d8a97033207460ca8ab51cf903160118045018a3c5c53c854307ea0fcc24a84230856102c14b84bf096a471424e40c59d1e02c4791402383a2008c11680c5041108b679a8ab913ca3b8a062c1d1018a008c55c8a6d049638aa0e8c1d10046082676789671e69074610480231e6a3ca4771827b099e031400191470926096c1b082f7095e12b4146828f116a125c1d18197032a14dc21181f5033206f40e887630de61bc42fb42098046082454e8ece8413133c0629115035629b459b88a31c5907760018005039a28ec17a910a818b01147898023818a2a640058cd90412002c8a382f504f6096c1468023000600140e581cf14b606640ca8cd6818b0bf4104827b0586096c1468023000603140ee82670332065476580b51d2d077614a820905fa0b0c062827b04b6008c05d822d051a000c0ee81f5032e3b0a14ac20905fa0b0c062914705ea09ec12d8023017600140db81cd03ea0774116cac3016a08b20eec42f0356030403640c584f6096c1478295228e133c5ee8497074606ac1ec83db0a8214dc1f685f103ae0774185886f0e9e1c1406245f18be2296a161c2c3103e2a64770481f841209ec0118ad51d9a207c26782c305fa000c7709115092e15047148f2b1e62089c03385810db23cba40fc2fd103710bc40f83f11036285e1ea88de85872a747668a1715aa0bf454e8aad0497000c002842f02960fc4034806d080e02340fa81c9039a1bd40cb8193049607cc17082c300ad285e54e8ecd099e0bf45369115103612ac50b8b37114639da50bc42f103e19ec1f842fd841209ec0228aa9142e075c4f2914704b62b4c17e82f7051e133c24988b504ce125c8ba8bdd074612bc25681a30b460f5c3b14a17808a3b74554820912ce09ec0228ec9008a099456c8a6d008a0ee45b888a30c7f08d478a863f0c6210e450b4ad99d9229b47124aa9808a3c42104c20903ae2aa405a8a871d4d)) (q (ReplayFast.packedGroup 6 0x22ea0ecc8c300e625fa0b5c23b10bd024e28385e507c2076404989d9136e1bcc05480ab0086013c2d685a9118e01d44e440938a0e17940b585a105ae024c2ea80430e4e02ac19e89070f890b5e2f286f3135e277c4dd80fd0a4e00b401589d1122a1f345ac849104a200c45bc80b502550766283816b03b2168416b85d50de60e2c4d780fd0e010b5e3938341067a03ac16b898a83b3141c2ec816b135a265c4dc89d905ae1bcc38080eb01ee03e438b834103b21c0c3cf81631392017c03a87cb013b090404e43e18a0e05ac37882dd0f8e03ac38c87150f421e0c2d089b913b217b449484d307c11f1e3788677097a141c2ec85e50f8e010c02780930b5a16a446389b7139201d405447c782d602ac3e487c7136e15f42d087cf0de21d6c8bc824d017602f409a80f702c207623e7c9bd00561f3a4dbc9b900561f2a3e3c9b7137611dc3e349b7805611cc3e647c9936e00ac3e44b4f929221e42db82c0966b036c071852916692d3617484f31672047c4204a09803228221acc5bb0b822102189c31306b12d2e66d827b19d128462528a1109512d26217807a968f11ec2438866968b25d45a1c55505812c16138826d111e0d2c1444af595ea2c1255ccaf51571178e57a85e291af2bd446b4ab795ea2ada208caf5082125ae57a896a901f2bd440749b195ea26c2108caf504211a5657a8694873f2bd41cf463395ea18ca386caf50e19184e57a86128cbf2bd432f47e795ea1f9a32ecaf50cb918d657a8634803f2bd400f435f95ea0d7a19acaf506690c5e57a831686672bd4199432d95ea0cb2076caf501d90b6657a82d8821b2bd408642c195ea0b02144caf505112d062f9826e92d32bd41e985b710f212944f7896885df005c15f81950ce20bbc59fc5270fb52cf657a8b3b080210141d78ab707992cee1f28413080200041e74b39856e09c2486c03b12192cde06d8b3585c603d2599c4ef0cf92cc636c89c10312189a597c4ef12911d7e3af822a905300ec4144b2d86621d02595c32504e12ca6192912c82fb06740be4b27886a2212592c531223d2c8e00b880a95eb2bd40058b5e96430bd453f4b1f85ea097258dc20511552c5620383f294eb006c53a40d78006035a589c37706612c463658616961f14a407747118e222b922fdc3db0bf507c615a81f113652c362dc884096172104571851d0b7a140a56fc6c10d8e15442c98ae2848b065412281968d871ba436185bf10811cee336873b15bd094612880aa96130c1c1818fb8960b14742c982c086f30de41b98391071e47421bdc37b01be057a3bfc3ed0af61d6c3bf854c95ff003c00347b38c1e18e43d986d495fb12442a5459b8b361b1a579c379233d040e2a1810295e30d540a3479186aa1e42503c1a12255235e16f8a4f11ae460a4fec4cd0536281c139418d806627f40c6481d844a2072576c2bf002e0652067c039019e001a575c6eb0c4d09f613e8fcb1f7e15047de427d84fa151c2a2904e95d31ec4267904a95cf010418c91ac95cb005c06c4ae3816e129a55cc98515710fde2c583f70ae10ba61fd84f3056e24ac17480dc95772aec2b94ae1815e1cd256fc2b50ce921ae057886a91c344b4470874091930e3c1c8837911910d6601e835902452b767e486cb1f8922362c4888d09752b6e28084ff0a3e0f3a55dc56f0b161d32041c0831576021a56ac33915a92b6605980af23412b5616a8896959f0e6c1414823807a208a566c319064a1b92562c05708fe01c41cb4ac38bba0a548c04ab98a3a178a55bc5890a3a16d41604a9b8a821a7203ec07d0259088e01c8222942700cc50942138066084a29ac03f0a6917f601f8a9a82df17f4009816e92b300544ac4ab583fe395a557c12d06fe08ca404c01310112ab6009911c90e70d140d8876704460dc44394aa985321d8a129c25303f5046e00d816f0072046a53ac449079d088e009821b02de29d4111424f8082088422881c90c521d3412782a48ec71d8c12f4aa788920f4a3b1c763030d1926009816f00721922111c1b10436088c31941758076112c00a81749543408c35b902687570eac0434a998d9219ba546c54122b9088e15d8223032d29c674d80ad1d0529b6267911494d710b44424a5b885a2492528c4cd146d28ee2df86e292b7256c8a44a058536245a14fc29b053d0e560a5839493eb000c0b849338a8224ca4f9c29913b51de63bc84da926724cc38540e1800602b40704981860e456a4afc5bf0dcd1dd614e8774927f0c1c52a4835906a3b12480ce210166386245acea101663bca437c0bb10dd229618287d891473c9c05a8ea891433c8405a8ea482eb0f3c0ba83d285870b0c33548959d8a02bc73e486f84ae02e241ac0b31d2d1e963d28ef6905b0804511481f89a228da3f2cfb7015a3d423d2c0b31d4905d60ba844b114a20d23b1c1f505ea098a382c3770dd1046e10d8634819f033c08d40e18e0a24b43b180e10b8a24e23c2c30522911dd67a682991fb51db6180830520551d8e0708705010224b23a7ce7b015e3aba39cca6b015e3d0c0598a6a819f000c0674705857e13e43828964819f1154110888b019e28ea382c1950e3e0372377c435098d1b460ed8de08d5f081434746738fde1fac2df84fe85ef10d4347411b82360bda31fc90106d917c654e81151d5914fe0ff8a9689eb13d429dc45307a5) (ReplayFast.packedGroup 6 0x26e44c885d500be1c9c3848469026e22f402480750f8502761cd88b0812f0d5c1ad839b0de602fa031c35706b60d444c5835d113211c42ec859f0bae00a44c68169066e0e6c03187c3012e22f41b2809d0f6e029c07385d508ce11cc4c8899901da16dc4cf89970c821a6c1c540e786ae0d6c1a8898b06ba226423885d90bae2634376899f01da16e42df8991024e26541dd83cd1769029e2ec859f06b60d441ab898b0732145c285899b132a1a342da85bf0caa265c4cf869b0da5027619b839b0e4e1c2409b84690086017c053409788e205a42e385c50b82267c4c889950dda1e7c393813480c70d5c1ad835113160d7444c84710052263419b813508ea262c44c84710bb2167c2eb81690e3a1c9c04b91af0efa027445e8063132203b42de899f132a1bb428585d480bb00ac41d4029866e0d5c1ad835113160d7444c805d01d21f0c01482c108e204d44c58899058211c42cf871d235e1ca43be8097013a22f41b2806302a2264419680ed0b6e26544cf89970d361b4c268854a813b167c2dd85c70b8a265c4cf899106ce153204bc71d0efa1ca48d7872713162264238859f02d203ec4ca8469117a16ec2e385c5132e267c4c886ed06ce1a6c369846b0a9613042ea402986ae0d6c07487c306ba22641a8898b066e0e6c1c785d90a0e14ac28f852d1336265441282dd012e017c01480eb0e2e1c0c04e80bf9162266204bc095026a1c8438a80e70a1e02ec0b288bc812b03dc4e6402986ae0d6c29688250a56266c16e86f10a3e26541ae88990a0e17640b4835113160e6419b839b071e017c0148049012a025c4c780bf026a0cf407b80f9132e22f40b080bb049a16a42d58991133e1a941fb40bf8e421c948bc8715071a1d6c28783630b5222f44bd8081132100a6296882500522444295899b05ba147c4ca850702721c74390872305421c5438180e7013602fc4cc89890fe606cc3ae897b02fe18341b18239041903a61ae835b06ae22640b4835113160cdc1cd80e9104a054c283852b0a3e266c4ca86f105ba02ac054804302721c8439287270e2a143c45e807300ea25ec4c8816b0b5226642ea8465054a263a0a9c39b02a602aa238c0f901fa22f42dd899682a703a41cd80a900ba0b04017805f0086167c1ab835b104a0d7444c835113160cdc02d83af1326145409c871d0e421ca43bb80fb132a12c424886bf132e1a942dd899f117a0d9c07c815281f7167c4c585c10b6a22f407d846986ca054a074c3990a5a03d202ec35d06b60d5c44c835113160e6419b839b0bbe165c35e85930b1a265c07e813522f2017405580a9005e016a02ec899131e262c4cb80fd132605a402e87c3009211c407a88251b3e36e458e85150eb614e429e8dad0f1e36aa05ec35b06ae0ccc234899106a2262c1b2835d113203e43788169066e0e6c2bb85d10b06161c2be8993131e265c2db8ab7058226542948525104a263405e82dd02a21cb43948715112e03a401587c3015201dc4bd823b13750cce1ad835106ae262c1b2835d113203e41c785db0bca136c2c3857d131e265c1998485090611e44c687c3133226442f6806302a61cbc34885050c1a183c4cf86a50dcd136e231835b06a20d5c4c5835d113203e4378816907321b5426d87290eb2145c286851b131a2654412848101e21cac4c744db88c617844c5836501f21bc40b4815309b645e43ad85170a1a26344ca832d0912264403187c289b7136c4c546d5931603e43788169066e264c289875b22f204d2234c35b06a20d5c4c5836506ba226407c839b08d21dec38e87290e61153634d86d5086a1532234c35706b611a44ca835d1132160c36b851d13251dee1ab835b06a2262c1ae889909b703e419b813488d30d6c1a8835713160d941ae889901f21bc40b4839b0a1a1cc439484db0eb211a423289bc89b70e6c1ab835b06ba22641a8898b01f20d94398872d0ef614341c785830afa264c4cb86d70bb214a42928825131a02f41dd84db0caa195c4cf86a50dc91b5e1ad835706ba22642be89970aee1b5c160473182a6017c03180a90f851b5e1ad835106ae262c1b2835d113203e42da85b9132a267c32b89d10dae1ed439881510176030405e898913ae20924e8c35b06ae0e6c306860f0c82266241dc0f510491cae05d835b06a20d5c4c5836502a21cac8bc87090e52179423185e106ba22640b483370b0e04dc02487c30916122423f8999131a2644379879f0eb2265428b85191336209441d84f30975273607c80fd117a265c4e4c5bb02c526f64c789bb854a26624dcc46d0eb645e409b80430092029c3e143418682371c7db81db1f8526de07a82c105c616f407149af86ea05924d6c5c702c125fe1a789cc907714bc178868c88ef199c41d409d88ee0272074c0bd01d1245627584a8920f0d2c1b98288918f097424a864d0d41230e25b82c0878f0f1c23d83e882b700e40ad81570102073437a832e82630e641d08130917714ac23d82c08f9f1f3c699485f82ae03623e7cd3d04f634623e6c29d053234fa3e5ceab03423ada3e4c19d19ad1f1e0068df28f8b110c160437b86f6058a3bfceb903b6368238ccebd0d6e3ae2380c555080516b6796827b1de5134e77a827b1e690f8613d8f3e8717183436a43418682077c0ea8fe0868337340eb8dc885af168c232877e83b302a40ec807500ee))) (q (q (ReplayFast.packedGroup 6 0x24a202ec33706ba0d6c1ab807506a200a41c7898b073200ac23e89910b5e168c031899e809f0e3c19b839906ba0d5c1ad8351131600a403a802b0b9a176c23185e1113205a402f804f132216bc2d485a3133e26544cb86a508ee0f74373899b13121834169836100ba2664241861f131e20a44bd80490ae208e407b810080bb09042f69176809f11e423e898f133201240a2883e8057226403b89930b06179407a8825009e1bcc57b89990056121c4c6404f8bca118c0b4804f0baa0124393898f026a120404a898d00be01740b640779326160c2f285cb0a22144c28a8509131a266c412899508f6121c23b89911332267c1b3860f00ee04d407c80bf117901de38e91af11d245ea03ac02906b60d5c03a8999090e263403b85170a32266c1d6882480ef0d741ad8357113200a403a89990906263c2c3848b0f86012423e8991090e26342f284630bc20d444c58399066e0e3c02e80770ede1da41ef882b0776025c4cb40778e4e1c3c09b809900be025203ac0290bca118c1ae835b06ae22640b483990de601dc4cb857d00ea121424084790f8626344c885a30122265428583bb0f061d9402e83de81230d6c1a8835713160d7444c8077132e0cf41ad835700ee265c014807508f226442d18481131a0d7444c857d0de61794231816906a2262c1cc871d22f246bc3ad851713361a3423b86551232267a03ac35b06a20d5c4c5835d113201dc4cb80fd0afa00a42318337071e263c03a85a10b46169c4ca8991117a11fc23d87c3131a01241208137029e1c8c02f87030f56027c015882480eb0d6c1ab898f06a2262c1ae889900ee265c07e857d0de600a42318169066e01d44cd8333117a02443e18049012604dc8eb899481230d5c1ad835113160d7444c802908c617943798077132e03f42be85e102d2122423f898d1322145c1f687590efa02442a440938de605a40248137029e45e402f875b043e146c4124091891e12ea03bc0290bca17841ae835b06ae22641a8898b00ea266c03b86930d4a267c1b38093131e161c0488097932a126425d409388c6121424084790f8626344c882410bda16bc3d940918a1a1bcc01484630bc20d741ad8357113205a41a8898b06ce03c203bc0290bc21afa03ac0290bca0e643ed402986ae0d6c1ae8899073200a42c1899300ea2cfc4cd407586b60d441ab8075133e0d7444c80290afa265c2c18993156e161c4c785d30b9215dc19b839b071e02f445e85bb05821494294882513760b744c689950cae262c1b385ed125202443cb8241047646bc3e1897b22f601cc30682310fba058a03ac02906b60d5c1ae88990afa018e4cb86a5139500a61ae835b06ae22641a8898b07320cdc1c78029131a018c04b809d133201d44cf807705821af42c9858d0dce1f6c4cb860d133617b407480cb132101de1ad835700ea267c014898d013a2664239835d11320d4419b839b071e177c03b85210a5e265441280a7012501de1ad835700ee264c2838075133e00a44c6809d133211cc031809706ba22640b4838f133617b406a878b0baa1d643d087950e4e1df4072899501ce1b9c372860d0caa18e41c4868281cf0d741ad835711320d444c586930d4a265c07e8afc81cb0d741ad835711320d444c58337071e148c412833d01ca1a944cb40d586b60d5c014898d013a26644cd85ed00ea267c031835d06a20e3c06a860d0dce1ba435289970b42168c2d38995132222f427384e308ae117c0b08f030076003c09540d586b60d5c014898d013a26644cd85ed00ea267c031809706ba22641a8898b066e0e6c1c780d5132a148c41280e50d4a265c2d180e681cb1b941ee8f310caa1be413587991de645e4182813481ab0d6c1ab85df0b42265c053c6a50d7d01de1ad835700ea267c014898d013a26642398063071e2bd429380d50a5226544cd86a5104a17b437386e50c1a1954090814d047616a44bd8623132101d6031807705820d6c1ab8029131a02744cc8473012e0d7444c835113160cdc1cd838f014e266c2f68074814f141c0b485210a5e265441285ab0f06175402787150e4e010c09a80f701f222f40b080bb01ca00ac07d4077812e0d6c1ab8029131a0d7444c835113160cdc1cd85970b2616344c78993132e1444053407586b60d5c014898d0a2e018c04b835d11320d444c58337073601d416085970b1a263c053899680eb0d6c1ab80eb13260d444c583670052263428b809d133211cc04b835d113205a419b839b071e177c07889950a46209409c85af0b66264445e80751312196404886f9048208ec3cc87c312f645e403b8095026904e62e7804f0482010c07dc0ab0f8503c62d586570f161ed436986930d7d03ae1ad83570052263404e899908e6018c2c98af50582265429485ab0cae053441240e98c1a0d6c1ab8029131a02744cc847300c6025c1ae889906a2262c19b839b0582165c2c9898f13261444053899f0c4625ec49187950e4a0cf2073c507131622644cb898d133211cc0b4833d0e4645e4348875b0a0a248c2d381d90f8503561ad83570052263404e899908e6018c1ae889906a20cdc1cd838f15ea265429480931049032e4c9851108e605a407e85a30f1617543ca8727047e141409b89110f86010c12840bf819603c203ac62b01aa01d407b87c300561e32053c46d02d203f434d82d70b4a) (ReplayFast.packedGroup 6 0x279400581d714ee16cc2e3cced042a334a2e0c005000626c40278f111e263c5c76e81d713ca18645698e9d08123c6453b82151e3516ce2d8806714d116c60058cea8b5f13e44b291810bba0abc40042158db20854271880714bd155e0fa84f580061a3c1ca8421051a0f3c0ca83d50fc511ae0eb84248713000c24984bd07a20f4c1ea842107120db21f7c1db08d50f66100868e842b000c27a82150aae0b042218b47079d085636c8003157a160417a821507b207ec1f78b308b4f0a6c4ad45a585361eb22d1c8050dcd13ee00183cf000600141e984050d2a10020f1c74903c613ec3b341f387420e640f980770395167e2a782c08b2f0ad42c3c38104e113261ed81a10991160e2de85fe8afb163c34045398b12213c29c454982220bea287c5490a1d15de15a873a819f0054067456d80022b122a6c0bb15d1152e01c88728a9302ec3ba453d8426203a0a7c0b5029d14e600d8b4e8a5f157c5a2452d81661e9a295c20f15d514a622a8a44874f02c4073416f815e2ce2061c16f0185091e1ef8ab6805b00b41e04169800600140b48870809f000c0028a21043a1aec0c98a8f009e0732016c0c7005a0612117c22f048e0e9c11942f3850a0bca293c3010381146e2de85bf0c59145e8399053085a411228ac5bd0b7e189223ec47d0c59144e14d829d1ee911e623c845f09c60b02179c1af05e5144622885fc86c31dfc0ea81d71b6105b61b0816c8a1f3d1414d8f4c86570cd4254416186e60584195450d8ef21d621bac5bb06ea047c0b144638b7e1c12207c40f08c61f2a283c58b0b6a0b02282c439163513f627783cc89b70d44261c55d0581130605b82b7167213cc4908674871b26cc15a838c89631b6458944a18b6a140c2ef857089172ca446b896e813300f419183e30132072a244c01910f10aee15d82ad051111de1038a2288eb36d413d8da088e713bc223843d058222ec29383d100060542238c03b002a26c2235c40d0c1111a6318860488cf02cc191801e8823176c2084087864a460c002826e810b0214514808686ff0dfc30e44638336069c766446181ba037c056816288bb0ff4200803f0add1166112862c88a700346cf433b8dda0cea208c44d0fdd103e67187c919a900ae236857f005505e6376817887f7066c0ce8d4883df1bb41b381ef15a90fde058801705660e3413643df8bb6179427e43bb88260b02167c019059d0eb64d0838d870244b21c5c43d16750e26424868e870719c4336837712bd0e06122819710ba241a1b2c6470d390d6e01d896a86a312a4253833d89d212e416040898026022219bc3b307990cce20b8413088e197c12582c080b3015c2618058865f227405a814f0a690c2628a871283b3001425284e9094e00044f781d90a9e0bbe1f282c082d311ec244808482cf1104200410382d2059c08142d780224472169c4530f890b3e27c8aa685431b8415d873c84c346140e04251885e1b32126c53114fd09062308acb146508fe10089ff038108ee018812c847317948dd421f829212f4071420d807620620ecc001076e0fe41e741b389de03a20b6c33904b20b3c3a5830882d700d42084165806a25aa0b0c38f073608aa0a9c325003f09bc00f827082a3129c252854f09be0b020a7c5650832104c20b803f096e0b0409285c50f1104960968125069e1e6a00fc2df04c6289c3fe801e829b09843d741458db2219c3f7863b054904e649c80e2826f01044b54135824a26bc09541218c5201cc312410180320f3a07ec329110503ee01f85690f5103e62b485350db22b1a078c4f305de0fea075c0a100ad039e27880e681d325a425440e7895200644b440e587a621e407640d58ac6129a065c0010832100a05fc5b700061e8c1db847b08b202f6252854f0659029e2ee85271585027e4208ab915c502762108132813702bc5a6885305d10266059826f0bce007a04bc03d0316235c1c34095870626b2049c38f073608c2048c5b708b901de197828706e6072203ac6c106b61fe2039c3810dc901be1c986e480c712e425083b7078a2b8c2f085df0bae129c00280030162003c2018503143e11640318ec71d063c2475889671dd9018e3aa82270cd2160202ec449167612e425b8b3d058200042748aa6809f0dc4309404986a20a22015c5110dfd00a61ad8357005200ac3e180751326121424589990de611fc1c7833707320d444c5835d113201dc2c185db08c617840b480490baa1e0c3938777026a0cf425880f701f202544cb848f117a01bc200856c80930d6c1ab802900561f0c23f899109122634245899906ba226403a89930b06176c231816906a2262c1cc8337071e16bc2d485a30b62267c4ca8997117a1a9423b83dd0dce1b944cd89890c1a195416985ed06c224a48bb8799047645e44bd813500e60252015c07500520d5c1ad835d11320d444c58399066e0e3c01585cd009e2634240847b090e263c4c88999009220fc2d785a90b460904391899f132a265c38186a508ee026c1ee899b00be2624169809506c20402027c38f066e0e641ae835706b60d444c5802900ea00ac44c80771326160c231804f012a04d4390872323561ddc3b5805d1332018c4c88479131e0124258840f0a6e0fd2031c0290bb60d5c1ad8399071e16bc2d485a30b62267c4ca8997117a1a9423b862b0dca266c4c4865505a6)) (q (ReplayFast.packedGroup 6 0xa2435e813f0b3901160d680e500060b1c02a84550fde1b2429483d50112033c00289b101760624011804504061adc104901f203a400c8108d1b0a821f5c1b288c084130c0c34f4203a02e07ce697907103970a6431741ad80463af202ac1ad00aa02d40728023009e3a5417e8eac80ab01540d6c0231d5617c470d405590de008c564805500460394002800313623aca02ac02301ca013c7568189004621bc0728055042a019c75f40558312008c75e8ec1060601520d1c299053a4052072c1cb035a062407280231592068c00180051d2a0be475686490c6a155c70d41ad80463ada072c0230346072c0d680e51d6e06060c482090c620e24325864d095617d433d846881cb000c0728023031241b43188181051a0ab40f987db092e12f41e988890cd507ce011818920da18c4002825f05ea07cc84091db0d32409c481860683e714c431886b10d661ad436484690c2e101c1f6840320ad06b612b80230312072c0d18003040606b483f829d1212097c4069080835b000c011818904ae068c0e5820303e606b2101c0bb097a13441e9906f0842080c1ce41f38046072c0d1818900060a3414e819520de066410486310712192c2fb41ad80463afc0d68a590c96096a0e5c0231d75068e0118ebb00463aac14c8023153a276c75641899d72008e01185ca82bf1adc4664141883220a2098c44d0581008e01184f9016602b60058cd28047050401185c10016000c0568a69000600144d8806919ce11ac65e40b989a22a0a02ac54114fd008e01184f8808b0b1c1e983cf07ce19ca011c0b70166001400180231362002c05c8ce08047000c0a08131008a067401180b30016015403480b999a602b60b88cde80ab32f45068ce6804705040118131008a067405680030016015405c83cf0842388477b84c71de902e66ad82751ab1015603480b900aa0f541b68d5a80ab01a400183d1079e12f421084f71aa9008e056805500463bd202ac0ad0f49008e0a08131008a0674056800306da0f541e883cf141a240425e842100d213dc0114045808a02b441a8045015a3b140228ecf000601140a0805502e23b2202ac0451da60014022806900aa01d400180f7015e038409885c7015a22547688e1d1dae18c40a586b7121504c60228ecd1e5208b40af84fb084202b477980af03463cac103813082bf3c440a080ad000605c445a4141949213e2072c3e7049503862f4815f0b8a0f4a02ac0052306293c1928243119208ca022c0050c6a19242d9826703ea015471380ad1e42031402284f51e39015600282650c6a083c10c805504d601d42d9864915b202bc13381f501c2039425d84fb084204c45178e8a82631a3c5178e8881cb13ec21083eb03ea1024715868f0345038607b857313ea389478d8f171d0a052c2a289050d6e3c4a068c2ed102102e6001804502e2436202ac6490006173c02a8a5f09360f3a02ac5cf000616cc2a48649000a18d4107826701ee02e405480e10432099405683d507620f9c1d980d1033206240da871f073201540a081f311a6072c77880e50a863bba072c5c702623bdc072837522be0372072c0e50d4e1b1c4228a1d1436183c50a413189a616b41b68ef681cb1aac2ce846301c901561cc80f7017202b4001800500aa015c02c813106ba0a0c35885d708c212f42e684971cde43842f790d48b9b1734871854721a917362a1854521bd034600185b304ce03dc05c819501a20f4c21080050c6a07d405685cc8b9f001431a81f5015a13ec21085cd9de63bdc3478ef48b6702dc27cc0ad02b909ae527832504d60a9c15a87af05121af448f426789f208b4002863503ea1924056890104ce3bd227cc22d000a18d40fa8649015a02cc4808ea304cf1e943478421086a13ec011422d815a22d2049c09310d1082600181d184b60a340c0c197032a07d40cc863f0d1d02b60078181015a259c0e8820914e2279476d420990ae02b4104818083a3215c056818104f616cc001800503a226c403484fb084208b454b81f5163e0732116c967045a3b944f28a6e845b1a3c10382011c3d07460e88857015a06740c0827b0b6600140be8267039e255c76e41d190ae02b40ce818112ce16cc0018005228e060c17a81f504ce0734116817103a113de24988df07e1107e20f83b68347003c0d18f0283033cb40568181152229e20c0c4f715223a3c058818089ef123c07b82570172003c78485b3033a13dc00183d107aa0db400180051e6e05c42e644f7891e003c001800509f20a6c3f08f3f1e12152427b84e5058205c478b84170e0117364d88f1689f3003c78484f91e7916ce79a8f29015a09ec4b3817d039e0974539800505ea0c040e58ee2815b074c2d980ac89370f1424d85bd0e8502b653485c1015a12ec2e580050c6a07d432488570d1e108400584fb19be10d465e45cb801e18da25dc00b19cd126e0018005076e0f3c52f884f093612ec4c288448b370e440da435d86ba166a2e3c5eb0c7a0f3a2d9c1d314d216cc001827b04b60a344bb82668813003c78a8f0700d238b2056c04f001e000c0568f031e123c1476d89e514e23a6c05a8f0108123c2c2e485c71e1917260eb8a768b8f1b642c081f50ea502b6056804f0b83002c66c40ad815a16ce0058ce8815b29a44f281d7001629dc2e385b31e823cc44518ea9081202b474945b38b82) (q (ReplayFast.packedGroup 6 0xa6467b44ff8eda3eda27dce351efa10bc7bf437b86f6036a1c0c2b5002e15d41c0874686b30d644b144f98d7e272c25c8ae2852b19ac14a8674890f13c4058801909010b8e07a80ef05c6121a27ac371066110fe1cd823282a305442ac84a687fb00d402c437786ee1b9a098c3fd087e04c2271c0350c22138c224805908fe1002271c4b70972178c42040bd876e11ec05e413f888204fa261c02322390f9e1f38207040a421a1f3ce63040239b2152c3e7054912d601180e8893f02dc0fd405d88aa14a400a805d0c51121e05891248907149428f893c82031004201843f0201107e0588019166a16ec40b432b89720cf419584db14220f321f3c4b707ce0eda152c38b083e040422382a489032cdc0714471816a11c424083af07ce130c25144738046462a010c011004111c62c585910945118e420893d0aba230a22ec0b7003d112625b8100888711cc161443d843a06421e2c4dd09d20d2c20f84e909ba0d2c21e83c5067a0eda20fc38b02020ff2196c0350046001c1e58132814b029470481d520bd02960ed80a51bad091e2cc84190266243c1968247076d104601189ea861b007c104830d0632184c38643ed85820fa41e7c4b9083d0eee18e83bb11c2006c16343bb88861aa419286250c5a121c31d85290ebd0ec63c984630e7d00a601486c6815707b446981cc810b0214055884d072618521a5c41707750b3e18181e082cf00ec0b342a580c60b02124ca471b9d08ae21c83be83f712941f684a880df462c27783ed0949017624381fb00de1fba002c005089210140008aa7079e09241fe4005800a112455380010802019420b805c800b302c0024203801a002466a405d88920e2c32f82c1079a138c02e41d984e20d2c13640a583be075c6f8405d8762112402e84830241023e1b487710bf101761d884490c52189424f8072808f1b94115862c800b011c02e83b1089200142ed808f079e13f400080a50801023e2ed83b10892120424384010c5218948b684ef00e500160478005094d04062ac859e811f00142ac854f03b1011e224808f07fa0ec42008001154e16d422e85e1008e0b3c22483fd0802000455385b5079e0ec43f780730dca18a41c98644808f011c67d800b1eb1023e224808f154e0f340008481080a197c2dc87ee811f011c1d8844908e204047d28e391f4204cc1248f9f1b7e29d41e78f6f000210141018cfb035e3e8c4e5808f03421adc3e041018892092408041d98582137425240478892011c1c581d90002101420085590a9e197c16084dd0799076602e81d91361057e0a8812182be1fba052c4830241011e2248047014a101400083cf154e092632f85bf0821029602383b10892162c05285610716197c16087ef079a138c0afc0730dca18a41c982a4814b011c2c583b10ade01962dc8410808f12d422483fd076210040008aa70b6a11742c685890b1e178405d8adb007e11c44ee80350e9a1fbc052866703da011c6c08cc91a2232bc6a38d7d0296076c0af4047808e00246ca404783da011c0a58ff91b963fd41a0808f0d6e1f42023c24900ca1ef4476889111e623c402386471c19092646288cb119a1eec323808f1c190196300860311f21efc48580650492235225ac449026638240048d7a876311241d88001080a157c20084b50cbe0f3225ac4490762000420285550abe0064002896b080212d4160801b09c604cc20784d309ea44ac27bcceb00163afa27acd9d001a39ea269ceab001a368a25ac5e50906120443384ff07990ec622483cf154e147c1c583b10fde0ff436e8b42800b001400189b0893f112428a85b9154e000420244578596282c541437d800a00042cb425d883a0a020bdc17b04b90c7618e912d0e820df42f940bd804612d422b849f017a129a25ac0230e35127e4c2852505810a3e1ac828e8937008c3fa8acd04e11216313862908c3170c372444f8a8e29fa204c20f061a0a221f6c01b0a710b7e011826f04e2238416f838f05150f762ac854f118624f20d3c1a70bf50f46020809e87130bb4355437585d60a2a1b2c5470d450d760008357804606ca176c0b715be0d5c4a0427587ba09d2156c21d00460ad446c8a2104da09c41738001063218ca13ac7f707a504ae57180b50e821e44095426b885e2492133c023000d099600b82b304510266011803d14020262125c92b056e239a116c41d076d08a601182158b0e09b2024c3730091022e008808a84130b8417389a08407121405241e385ea14c489c41ad8fd617945614181856a06020c4c6790cc1060600d824500462c1442e826c82d310e44c1413f889e0b02072c1e300d310844c1405580123762022d037015e3d7a011c0450046003c001800515a229f475880551d7626c40b88eb280ab01140118ad10e9e3af40078eb114fa3adc0c48003030205c47558eb300d213ec21084c71c35011602a8023008a3acc27d842100d204fc75b8189000a3aec70d868f098e07d41028eab0c6a3ab2022c045004612d402a800301ca01140118eae827f01140118eaf008a008c02a8005000626c475984b501cb05c48c4409587ce13741e8408983421bf202ac023001e3ac2022c023001e3ac412b80bb0006001407282c700aa022444584550a521fbc1d883e7076616fc1608045016a127c277809501de045c344808b02d20bcc114821700e6) (ReplayFast.packedGroup 6 0x2c6a5853f1b0905960068164845f002c6a2416d801a05b4117826f000205c413780331bfe06742a5422f82da002c11782830a7e361a141c16d045e002c033853f1b0508be774800b0a860fec6a48d4d07e6125450b82ca82db0034029816582ca014c5018edc82d709bc0198db282cb09bc0198daa80ff08bc03f4081851a0abc15e849d03ca0a22029c08102ca014c101412787b62a7a040c1271d6a014e141808100a60a0c2b485fd0a6a05ac0b684210a22049c0068e0b1c0e0f647044053850614d420c816d050617f402985690a6a05ac09385f880a715a429a85fd00a62afa141c16d0506008c1ad428382da187c093800d00e2372a0b6c28302da05960118164850705b430f8127050602047214283824e187c0b6808105063fc409984211fde3fd426385a50f5a3fcc20d8ff685070a0c72180d31cdd0a0e1418081108e3fc2141c17f05063f9c3008fdc8507034c14190b282db049c0b685fd0a6a15a40b5839f001a36521cfc12702da2afc1cf85690bfa14d40b581ff001a1d4c704439f8ad217f429a816b0bf105b630f845282d702d41cf412782da05ac040c4190a69014e194891d037602040298126850715a42fe8329123a21d450986b30c4608ca07dc53501f6014c0dd416b82da01c430a816d050605fc720816b1f761064099890f08423f0c7e0813107463f147a1852f1a120da41ed81ff04e63edc7e484e70a41106e146841a82d705ac0b6461582da01c41418615001633044238d128c2b0a0c0b68615026610640bf800b084224941dc8d0d1a2e21ec290461580e205ac74d46038cee19ba0b6c20302da18542fe85350a2201f4203860304fe18ac210800d1b4e18cc0eb83a31b8a18246e046339c1e2a446e1462b82da185413f86030bfa108455f800d074636f2301c16d02ea17fa03ec0b30ad217f401d832700fa03ca0b6c283001a185455f8da50d26180c58c8b171b3205b46cb4603908e36c2069c03f0ad217f405980d30c05185614184528c0702cc19386030b861aca301c18b064e188409640d38ad2062c193800701a604b2141c2830c5618ca2f1c29b0ec50a0e30a861f050618cc0998421124a0f0c25e85e31ca6293466145e38c3e18fc20c81331d7e00d41dc817f0a42408468d902306d204c40fa9025151225d412a88b08abf3d740988f5a8a43180c2af441b806a46044e085210a5e243c20d85e28c5f010431e42838c2a187c07b8633026610840b58e4d050618bc31fc30122b50a0e3198419121e187c07b816b0266108431f904712ea0c5420c8035119e0e5a0b5c419006a0e2c0b5839b015227520b5c035050605aa31fce4d208a131c821462f8c5e408472484c7204518ce30f82028c5f406c00290248c2b187c75780f70c6601c4319862f00461852101c2031b41185601d91290c3e08fc1018dd9194e37746dd8a070c2a378231ec4cd12e118be317861f001e054c756462f8c5e18ca31dcd1f0112406a317c1750c5d18ce30f8eaf0c3e386c31986398046280a319c6010c3e3ab2317ceb10c3f184c315862f0bbe187c520462f8046184c30f81651dbe389c0ff87531e3d157e487855f006a117c2f2847f052a01fc40286a903ca08cc0e641638722058a30fc6130c3e18ae07b8071806a1064099890f00e2130a313c299105d187e2478613006a03dc20c81330222187648787010c2e0ff230cc30102f5185e1cb8acf0151185641484510289177e01181368ac700346c941318872131a06ac563063a0e2437b80d50d861474098417782ee455a141c5e50bbe10641418396845f08bc0e44613801a002c650460f801a3692302cef31c523b8414f8f2e8c0714f43fe918080e301c402c46018046054a2ffc00d1b5117ee0068dac8bf300346f845f581aa1bdc28e856302630ed425c81308be700e451845f1880e18222a5c59d165514ae05882d6868b008c18cc2b50a5209b4138838300020bac18c82e1881218cc46c42c5885e06ac1fa80230ea103b600d8649012a01bc2778b2f009e21e414a884501d906c60d8834500720b841624191836a0642230c017043a207443486eb0a56118443242c595e60b12242c6eb09090ae606881b4855706c42a58345043600e415582b90c65074600d81d08bdb133c3854261860609848ed45e9803611ca2f0c30302f5177626b8908898301ec260870a8bab0ad40f8912d0ba7174c198417b82f606fa2e9c3910ba30e4c1b985cf836a236216cc2b51655094e00d89b51442087412982750c4d071e16c81c6829b0bb44b7814d165109be1378b2a8b9b1b640c28183051a07d48c08acb0c59172e216807a8b8f06941db45bf840210c621684308b67008c2d6c4ef2316129425b859712c511ce277809510f20cd4239459f815a3a522cec28d0309165e2dc82948b230f6c4bc458b814e24f22a4d11f0a9206aa1c1c38304e113ce0198213031a2804144416d833a075c0c1818503ee05f40b681be85d313cc174458785da2a8a2abc00d1b6115560ec833107220a2a2a4c5310cfd09be19288d704dd14e6192831d11c1066e0118b2a81bf066c0c240d981b21f7c06f4529856a0852260c421141d03360cc80cd009607d4146884a86b3210449e912d0cea16e449086d912c50ba6420893d09820adc174918106b1039e05b80e68a4b0efc210808e8a3f0c0c8ad45159aa6))))) (q (q (q (ReplayFast.packedGroup 6 0x34f2077c03d0b4d018e27880190a76018a06dc019016213c4244811300c6025442285c501de036a105c23706c60ce416a820a86f713bc05342e3816e16b427782ee82c7439c874846121c9018e0898a09003202c4278809500c60dec171816301e9118621a82071155110e83f86b720e90eee76089091d750d9e6a589091aa10a0e141836715063d8c7d8846b1f090d9e7d78f6108d63e0a049c39b012505f6163817c86bf3eb45418faa81cf039c05b8ae307760d7a177c841127a0bbc2c484b705a50bbe420893d079a16242ae891305dd0666278893d102e0d9c4b141938036065c0c9828d0332115a215c1f505ed107e1638023096a0a841af42cb85960bdc74642cb9eba002c67f40cd8cf21b2c4d180cd097a270c165441b80360982204cd0119fe10d43188b108123044c27884890162118404884a8814f029c01184a4857b13c4058867d05790f6685688a5215d0cb60028442821b175c08640d5816e0352123c32d048d02960db80a486cf13c420f433d8b7a11e2186c01b02e10bb601184f285d30bb427c421984321022150c4b7067909e605b830c84ef11ec2c140d38046280203ec07d01a503be4db80ee84970e44150417d816a05f2076c0ed04a506a62a3893e821b02dc2a9810d15c5067e7958f2f12123cc20bec4db0aa60d42031c01909e2025423884870b8a018a0bcc2c1016a154c251810d8b2a04d2031c10d0aa6018a09ec031016a175c09e8553026905de0048dd682cb0a6c12d825f150606240c2827904ee0d9c2d5819f02f1042e543859e818b3ad4015c8570046002c006802b02162a4465082d719a100ae011815d018a042c015800d0016338c0b289a519ce328419f8ceb0b161b6426f8389066a12645a3822c82cb06e466c402b80562902062c02b018a05947408165001a042c008911d1b4d059651a805302ca042c0bb800d0496042c16b8053063e0ba46db82d7097d05de08581b9001a0b5c6d2416580563a1c015810b001a0b5c6d64129805e44a2015c023021604a40bb803902ca0f640d4819d001605f4003801115222be46808afb0442220c48e82f50056167a0d4c10b02ee00e4094800b000e00440d443d9821605dc01c812904ae002c003801500221454417424b9b560b5c74241778252002c125817719b1092e00581290216352430c859f04fe06a63138cfc8057150c8a3802a82fb44240c1854303ea0f620bbc19d02f904a60858053025205dc0dc800b15823bbc89e81a9099e29b46ad8221123a092a1ecc91d0b3d05de094810b001605dc6a1848b1aae067437e912b1ab617346ae4177801604a402983d910ae06740bb8cdf030a0a34512818b0b3d05de42b819d0016042c0bb913d0856061414682a304da239c6b5417780a6042c42b841b033a05dc273c01501e612760b8859e82ef00340bb81851c020a34151826d11ce380a20dc00b08fa00bc20d447d80160034656424b852e167a094c10b025206e4740810b025206e416b8ac0825300340b2849d0496067423e8129134a3a0408582d71bf212fc2e68dfa893b11f40b2812902163dec16b800d1bdd092e23e81651de604a6094819d0016336424e800b033a167c2a189a5049634042e68497099a3412125c9a50016003408582d7097e042c16b8db70496339a25fc0671b6104a608584bf0b3e04a427344bf801a042c53584bf09cf002c67e44bf8a860b5c708824b22ba384a24ec59d0315122e0d48015223a2b0223ec637021644f430944538a86167a105c707041510ae00581771acd04a616b8128883744ec6af4129864e194c01b815710b60d54094440b801a37d21fdcd4700ce35fa0bbc1770df90f66085800b19b2336c0dcc03904dd042e005810b197905f60bd8183030a09640dc817c821705ac085859f0b8224740fa817f06bb103c0c1435b881e29ea121c03d065224740dd8243221214c4557431f8ace0c9c17686b08217008c005810a857b006440b84f10ab612941bd8b35114e0e444e4410b821632f2141ce3b1c7e2a0c71e410b8506002c08580531086337a141c10b001a002c6508cdd0506336c0b58cd90066001c00c8cd112ce33a2141c00b001a32841418033091506b6245835d0a71069636c847d1511042e085800b197900ae1f983f5092a1194215857f00560f0425f86fe8217002c0858ce082db052c552410b82162b5c0b2c05314b9058656182390359042e0b2816d057a150c0b081a502ba0d6c2d886d90b5e0e7c18a80330386001c18f853d0796219c0a2862d0eae042a1cfc00b001a328c4b38cb686b7002c24b84d106b600cc00380190b4a340a1adc00b001a169465b41a5857a150c0b6816500160e7c32a86d906b635a45818b011aca259c0d2435ba19e06741ad439f801606a46b5800b0b4a35a21adc3f512a6060a0e1c6d9157a1ab42c686c6834b150c1f9849507ea119420584ad0866143424b4161857a05b40b2800b00a60d6c36c80f702fe0c844428407084218b40d281ad02c20edc0e18abc86b70d6c1cf853f0c090e7e6a785a51a990d6e6a1853f1aad0af60b681650016014c77f82bd0b5e35546b9896719f10af60058d551aea16946b9416d801605b45938ce682db014c78a800b040e2a5c6b7416582da059436c8283064a2d02141c5c102d7002c4238ce482cb00340298165164e05ac0298165164e) (ReplayFast.packedGroup 6 0x18c013818d00de024684490a314ae4282037c0270caa006c048839d03ea3bbc1698e8480c7008c0378095004e036c03180e102fa4224851908712c24282070c0ff1d91036e0378655004e436c84f90b921e2045c87c8303014643da037c60d012a1954013811701c2036c037908881b71834013801b01b61ffc0c982cf0815064e85890bb05263dfa070d0a3217e006c21287ff03aa381204ac59f03260664013819f00c6025418380e12112451c85040e1860e178486b80a321b9025634982870caa009c8589087216a42ec7bf8305003619e40a5809501c21a24472419fa1b6178485c4199804e03348588a572175064e2cf8655004e064c0cc90df21f20a1c85190bf0602018c00d80e11f3a43ec04a814b0d1243cc33c88e48333009c15e80ff2112012c367908681ff006c0fd841f097a43dc86d90f101fe3e620c9c59f004e064c86f90a3217e006c17c41938c1a063632a8117804e0af40068ec91b56045c0fd40d388ba034c1e840e994fe4002073ca3b161a1b8a04fc565007e027a069c2f50a622952066c20510d9028e4f68192812712f4251406fa13e421c1f38a4280b7002c6bb40579cc600ac727404b9eae00ac7b64047848a012c2cd8946804f0a541f5802700c6033405b805b05c601bc16f805706360c3c191883105de03a427483cb0742011a02bc0cd07d6009c031805b016e015c49e8a11066d015e06680b707d6009c031805b05c601bc16f80d30066001c27483cb0792126c3f78625079e10743ab89f100ad01be01380cd07d60b8c05b801b093e085413a82c7012a0d441508507076e09dc3f7405b816e107c18f837b063a000400d80e7035a238425c84b707660ed44f883110656016c0518056804f024c1f580cd00de05e40b18027106200c4148810d01320b7c17a818d1082118c2be83e5083a15b41e6418d833e0a4425e818d1d1206cc749418d833e06640c6419f80163aec0f08eac833309541518d4f02d634b20c6c18d00160eec75f418d84aa456c1b38ee881d30b24533402787d60334049806f02f202dc0cc8027108224f4298858912c6176c16f89f101a600cc58a839681a703a41b882c907320cc2013c4e909ba0fac2cf80cd00de05e40cc885302c6024c02180b7033e00cc00382e907920f3c1608571083a0b7c0c680d313e2016c0f28289059a009c7448e930366002c73d41b388123412013ca53097a06bc0a580c9004e151c0d982a31b22002c841402791d624143fd88ef1172224c01385190b0a0d243f441b39a82002c80b419f89d213741f580cd00de05e40cc8093016e067c00083c9079e0b0420e82df13e203a402d805708de028e05181ea833f13741f580cd00de05e40cc8163012602dc0cf8351083a0bec23f82df12fe13d4074419f897a167c05b853105be0bd4074828d033e44e4141835e81d315541364093819a01bc00d9161106200cc05b8215054e0ac4049828b165901be06680b700de13bc0d9918b166624f4000833880df033415e806f016e0e5408b8841127a156c2a884b705820f9420e80e9079a0b7c4f8856c822f1374274811703fa0ec2037c0b7003601bc24f8215012a20dc1c4811789660cd41f2822c819b0a540668117166613bc23980010006462c25283398ab6154425b82c107ca107427e831788fe016208bc1170597336c0058eae822f033415e81171d12058c18b801b073a107c0fa82ca862f39ec0158e7c822f045c14a42f39b66002467342958c26080a12acd391a761b7c6984117819a0af414a811706c6107c011800108ae0ce444e85670cfa04f425b8b0f07660ed41a887930796209c1798855025a0c5c12a80a30919115e14c829d0f9a002c80a4363857a0e541b184f6872b0af42b3867d027a13a41d84363853a0ce60b181af0b3e052c2078aab11650bde755827b1da50a5606682bd0036107c418801b0b3e0e740fa8163052a33ac169c01b053a0e5214ac00b1d763adc17b8eb884cf00cc13340cd87d603340bcc5b309de0e9c05a81b32316129400085530aba12dc0bc829507ca13f416986e705860e443ed40cd874e03340b1ccbd0016386a089c5631c3503be8b48cda819b03bc74080cd1cf6227c74840cd87d628d47a78f651ec6006c7ad8f6104c23d4407680cd1ebd03be07781130672058c81b84772075058e19c8efb054645540b143398c4e0a6416ac9171d75044e077811305aa401481b903d207610d481988ab207207d40c942d582ba044e07781131d82080c16a907b202a006c41885ef0a8e167a16ac29d0fc2167c418824980363aaa089c113047b002c6764113801a002c65085b1053a1f842cf883100361f3c12d40ef822603bc11e903b20660a8c0c281a11a3908f60058d5d067e355a077c60d0c4e03bc60190832102059483841899bc6002469740ef853204543f0859f1d5a03bc75f411382260574802903d207640cc81c801b04a6064c80c81f503822c2441882028227183416a81130492405c601902b21064204838829d08ae064c07f818904be096c0fa84d503de08f40de42499d7e0a743f0859f040620c400d91db2005044e00581131b220a743d68d8e8227003400581131daa006c6db88310b3e052c1828547020d044e14e87e10b3e02d412487ff0036044a124c24902fb006c04a817c85ab0fac0768eab00163b54089c29d0f5a)) (q (ReplayFast.packedGroup 6 0x156029906b20e20104692808322523d6c1d1842102660152041cfc10a8a394c21c8745074641bc7ad816f05ea41b453f9068808b3abc0608eab0112020c8238045204a34a41ed8bdd1ebe04fc01a80091bb904fe1b491291569011669483db17ba0114694804106d207d437a8d290012377420c813313d604c649b88cf0ad9020e0608eab00a602240418fbb209a04c44ce901a8263347c7dd90450342014c82685450c62060c0c281f5051a28dc2fb8263097a19dc32d82f520962a6435141279a4e06a472a4083824e3aaa01dc03b031e098c1de81e90105049e66a83db03420db409384211499049e09980091bb5030675580891d5e030409380992041049e059823f20d503060609047024e026481241279a520f6c0d0836903ea07fc72b8185051a2f741208f5e8183030404c8eac818302cc11f40899d5603040448127205e41540988099203904c605a823e824f03047558089013e40b481990371a3a049c81a40d38aca2b8c420851d007e12e40a7813e811340c4830905d1a46022404c901e81833acc75580c1205a411c8208fbb0262393405b80d32096026c7aa891714060a3480d81ad2259034e029904d133a034c80d41318076347c05e80091ba902f620c84e3017a04ca060ceab0182418482e8d2307b606841b6905e81833aac7578053016e0304098819f1cae3f1483e800700822604812419f816e030440580b7047e3ab20ccce5d035234ba098c199018302dc02980c10262395c83e907920e61adc50181b1204904c602981311f8241c47298439040e22ac8378a2f01363d6a098c053035e007404d819f198604c4693419f81ce0f6c0d0819f129a120c1e385eb12ba25cc21c86311ca903060d78ebb00a603047e0907120da41a435b899d204206c622e834307a1030602980c11a1234bc6958d270c621adc2348607080e073c4ce836f1a35030600883db036606c404481a107b60ba44a580531d822a840d083db08ba0a3c45b81850182279a0d9c1a100220db47ae41b189060fa42098166835b078c1e8419f833e06a61038368833f39743658e5a827f04fc1ff4199807645820c9c3db04550236046828081ff064c00d80ff0529064e08b818d861a167a0bec5b1113e05e600581790036335a0bcc023022e001c0bc8cd9007a12720bcc61902cb167c08dc7ff0529045e0138eb50016009c67040ff80461ffa077c3f1081a417a076c2f92039013e027883881c308dc0f7405d81620b5c14a4027874e009c00a835700ba02dc0138015012b447414a40858546242202ec027002a017426180ee80e70054261405d80e63a4404a8073004e017408d8ed480e701740398084812b0174013803905a10216013805d036239f402e829d004e046c03bc2f704b501ce01380390b4d017603b8085004e222c2748455002a0b1c3f7807300b902160138015083d01de01380150212038404a8077010a03b407f81171f1a439487682a3030a06846ad4117822e20b47a4899d1f2103fe84890931f9a42240d4909481db01dc04a80ed212200ac81b40ed80ee0254762802b1ea6025403b80e11d8a00ac416903a81c33b6403bc027002a04240bc809500ee038407f80ed1f62440414c91da81db144c07640ff82f201dc070802b20f61a4c3288bc31ff605947fe40e1a1923f8c070878521950386015902480ef05e403b820101c227cc2938f4c81c319442cf4077810a05e403b80ff02fa038207fc0ff1e8d021601380150076112c1c5820d08221564042417d82fa430c4528fde82fb0a6c3ec8185033a1db42cf407782f200ac81480771cfd05e60138015021202540bc8f451ece3ddc18091471e9d05e604a8ec302f23f6c85689e5202905e63678e96822f3fa44ce90ee81db476c8a483011ffd03867f290cd01470a643f04095812a009c00a84550eaa107c11382750c59025604a8ef7012a009c0708f811f623e9c7d780a3060227dc7a540e1812a0384013848f05e644f417e88a081c34324863829d04b609ec8124095804e0054084859f01c203b404a80ff022e3e247c781a91f21045e013801505f103fe7bf8f7b1f0a3e1c18286cb06c903b60708095004e005473f82f91f123e3c0338f8a81c305d40134095804e005404a82f90595025676c8077205243048628ab103a101de14e825b15623ab2037c01b0821018e020818f144e0dcc21f8076804f018c01382a50832044a013c0271c4a018e03180ed012a0014070806f01fe045c7b1907b061640ea08bc1171ea628147af411785460b5204ac09501db018c07682a501c203fc20c839f1581018e0138063022e03fc759411780c603b407fc38b078a0f7442040ed804e2972031c06301da0f1415280911d5503b60318095804e3aca031c063012a0f141528419012203b4037c3c5054a01bc20b838b065a008c27e83af02a103b60068dec812b018c04a802702f23c6204ac0271d9217a478c406380c6184400283c5054a101c20c806f0122038404a800d1bd5025604a908d1bca423c0ef8608812b02547bc8f4514ae3dda070c2a5078a006405883d314120fe48f240958caa0a4c1ec8fd88123297c4a484470cbd01be01186f680c7018c03780271d9200f405a88d080df008c037859f00c6009c04a80e101da0242070c02701b7002c6b84095804e063420f801b1d9101be011860d0b3e) (q (ReplayFast.packedGroup 6 0x2ec832900b1f7e03940b68e50804b014c26781e50346031c5ee80251a310796317880b002604ba0c7c057031e068c0f290670bba41920f2c1a3006e097c17a826303ea061c0779014831f00dc05d818f20ca260c07284391ca1063e3f880ef025f133c4108e5a81df18bc01b4057806e063c0f280ef00ae167c097819f818a402a097c1e7033e00e40978ebe833f07ec893812f94d6393c502900880af00dc0f2832900ae41947ac900b025e07b202bcebf006e24740fa8329033e04bc3a28925085a015a0cfc87f1e9d04be01e82d702ae04bc189885881df00dc0c781e5033e3d648278017085a001c01980ef1bad067e0f2819f0b3e07a426681fb94d641620f4d1151d65079e5358f56833f079401e81e71eb2348c00b819e83cf001c00b81fa83cb014c0f290150c5e402a0f2c0411016005c0f28f5881f703ec55f418f806e07a40f381fd044e08b4008818e845b089c003822b8072063a113d06713a6413a0f3c037044e3ad2098c4190266079c098420d9016005c0098f591ec61d1471941e9806e07a42cf81fd007a09fc0038017031e41940f6900a831f07bc0c7908283df133441081ee83d300dc0f48fbf0c5e3f220f4c0371016083411581e91eb108ae01b83b904fe04440898ebf044e2814805411184fe106409989370222204a113c0410c7a3afa106c0171cf507f67ac81fb9ec6296c7ab41ef94b6393a0f6ca051ca107a602081e58c7a3d8a0f1cae30f0e2102091c355024501f6159807d2259029627080f4806f3aec01b8eac80fb0bd40f0403780fa00dc05281df885a0fd4298845b108100de01b82ca83a30dd41c1407d804601f475a412b8b22417203ec07d025504b6535859e80fb029403e8a6d1cf503c61c08a5b1d7d01f601b8eaf00fa0acc13882f503bd01f621681b10566055c5198ae10e2101765368f52806f01f401b805d0046131480e405d80ba167c01180f1024f10a475540f18b3e0c0404a81de80bb0174052803701e239ec4f98eaa81e302d404a8e1b0bde046c298800103be0bd4181812d14963b0204ac0130129017601b80a501e2017409340f1885a074407841df83c2058a0e8c0b1002e1ffc6d08eb707de3ae20d9c67d1d8103c62cf80f1147e3b040d6cebf00ce3ae2084c013021100de75a803700fa06cc80e900314da3d440d68e4900fa40742169023098e40820d6c1ad203906ce01b80a514da074401b81b3014907467a785bf1eb906ce0d6812783660944807812720d106ce72385bf1ca906b6884854304fe167a0cfc7ff02ed029603e8eb2806f01f401b901d2046407c2168a6d1ea207e453580171ba23edc3f287fe806f01f40cf80a500fa00dc03e90530772145c0d99075035a074400b892d057e2bb4122859b046106b682981ad03a329b47ae41b394b6414a01bc0371d6506c622983f4806f10c40fa825100ce06c4496803714da38ca01bc42d002622142cf803715fd06c66968e5b0026008c004911d1bc106b613f88851f85029603e80a5033f413c82f8d2304a200247288023155a375a052c0a50b963aca0c7c5cb20b1029682d9077086207d45368a5b1eca24b4841407d9d763ae40528ead00fa0ee40c7819f083204cc29a890f022201c4549419f833e0c0475b83611d2a17c429a418f9d5a01f40c78ec1059e386c0d0c0230fe102960528eb8833f0d840df40a59d5a01f40c7819f006a10642b581a1014a0b3c70d40a5a0e2029472e41a1806a06820cfcead00fa3adc75e83610c622a1c0cf8e95065e3b0203ec07d1d5d06860098afe833f1adc303418f9d5a3aec095ceab081e1bf203ec12b077201f2095c25707d6034e1dc8054814b10e4357407d814a01f475f8023056a14a4069826d04e2000400985770d521b6c202887708bd034e15a81d90ba609c203ec0b300fa0294069407d80fa02cc15a89a9070607641ba40a59d6e029409541479c6608ac7af412b99aa0f6c139906120be1e7483140d3a0de41ec3f88e5b032634b2052c0bd014a034c09580d5031104ae05b838d0baa00044b540d39d721a4c2ea80d31d5a3adc183812b0f72076c0a340bd806a02f20a3cddd1bbe1b2c3b0412b860e02dc83d86310886078472d86070026447436840d39f863f047e286311f6e1a4c05b80e715ba3f242828e410026447468481ed06820f6c4f185eb137d029605b803f0aca034c05e83f715c62104095810d029e0c3c0a383ff0b7a04d202cc059111a20541db405580aa3ac2041c2f50499015602a8eb31d5e3aac0418023014a063c756824f1c35063e0298e1b1d823ae475e882902821adc20383610c15057e84183071f91029605280c194063ab2052c0531d82119c74a85451d72007c5908ebc8107020c75740938aca1e243c78421029e024c1e140839d6e3aac052818f0106014c06090671f7e348c183915b1ca205040bb40c180a602dc060819f121a20a42288559082611240af419f827e330a060c0b714050296052813f1a450296020805308ba0f4417a8531014a067c1ed80c0833f34bc53f8d26814b093c02080a520fe1324695418f9a3604fe1ed852481830f041df84bd08421fb449e40a5813600748b04083813e348c04f8467203e014c833836903fe39444148141080e417c052886120c50156759804581123aac02980c1008a40cc7e0904320d641c402a899d2041) (ReplayFast.packedGroup 6 0x1760d0827f05963aac73d803b13e6005480d403b88220a52012cebb0043008400981df004900de2f78162804b004c01080b7006e00940a98eb2804b008412b83b900aa0094010801300d202dc01b83b9007601747ab8e4f02d24162012c021002601a401b8099004a3aca034c013004200dc03480990b3e02dc0dc89d31d8101a6009802107723acc05e829480bb02dc18c4057816e15d4159912d0a5a07642768ae1051500860108eba807701043f8803a80970ff449b4045882a059a010c0370026008401184c50bbe3aca010c0130042008c26240218042011475980370072004c24783b90112021411180550146024c02583051236097c73d829905ed012e0ee8aa91f69008601080459d66004c01b83b9008200ee02e8041052a1064099893707fa11fc2a78616804b01a414a4021802600dc01c80250042416c8179059060a1f644978f568043009401b8013010a008401d903d207601147a9403b81ee00ea012c013004a167c82d810900ae4022012c013006e008404280252076012c7dc4025855600942878762811300f404440a3810a022443e85310126028c18280ab016222b47ae40b194fe22b47b040aba01e29fc80940a39a123d0c7e081cb1f69024e80b81f31ec9022605a856510f90216058889a80d302c420c813313d624dc00b856d03d2233a02ec0b50aca1e2443b86fb08bd015e8179059053609fc2ee8f56809702d444d878900d23d4a01dc5e321063f240518f62804b02d40494021806e0aac75540139d76008c75a8021004a00dc00981b91656025c0a9828d0b3e00ec26791150192052c727403b82a6025c2cf8b2b051a06e401d8a6b1c9e245c804403b82a6025c2cf8325115e079a009c03700420094009902f00ba008401b80250076392c0259005206606a468e404b802640bc52d80ab207500ee01b8025002640bc02b805c802700ec7a980131516392a009c053200a004c405403b80a62c8c8024025807640c4012804a80ef02642cf404ba09e419c02589d30b3d012e04c8036804b00ec81883b907d600940258089006e0c64728843913064192025c03707d600ec1dc86490111011626b808480770114267911501a600ec0228077006e012c51c80c480ef29b4817404b808a00ec01b880903de0392022c03b0226011401b803b009601dc1dc82b702de14b417a859f04fa038c0008055222a087c08340e3a252051a03bd03d0b9640ba022c03b006e07f4022822b00ee416484185412252447c72d4077a25207ba025c03b006e012c1a2903d1ea640bc53185410bde392a025c1fd008a03c47594045a076296c817403b87720fac012803b00aa00dc111804a80770fac1dc8055006e009407780bb207604bc55687670436004c191803a804b0fac1dc8055004a00dc0c783191ea5009601b83eb077208340224021804600940108e511a46064c82e4021804a008403b80c5899e29b4071407780ee0e8a025c157074500960108025006e012c69180c50256413a062c2231552402a025c04b14da3aca025c04b08420e8a025c037099e2a043a440218042009407d804b025a3d648278e5120ba0314805892d0856417a096c12d02273d6c0898f56825b00dc055803702b2090c09641599a42056480440e39042393a055c017057e091457680e3036a06ec01e83290ffe0e64055404b806e03ec1118037150a012c7ad81138b2233ba07dc11301f63ad40d183b9046a00dc0bb803d0066167c13e857303ca06241828a61038a27ec0cc82070b96393a0f2c257057e24b451e81c514c20a1412c8a1482ef001c00b8147828e05dc0cc85cb02b106668048b491c8d05de80b819920e1056672781a920a1051e68c8cc31a42349c3778d248227015c07dcf591eca172c7ab4057950a00da010c025004200dc0298057006e03ec02981131eb633bc1ed8146822701dc07181119a32293480640e3857e24b45768017048a0ae406c4077884210e4099811280af088c44d8f4e804300dc01280571eb2348c0108e5100ee402c0d4905c80ef005c4f5817680430104691825704460b5c80580210882056c028878103ea0da482e402180220b5c01081e480af009402b807701c638cc2af8f4e81c700dc0f482570222018c0e781590a62038c098c13113d507a6020838f073608cc37a4159926e101c20c8ebd0312218475c4111806e0ee40f4853102b20c4c08880e39d7a062475c80e314fe1adc20382f506de234c13141e9806e01040ab83b9126e1d2443b8407082e106419e845f0b863af41e181891d563ae407186b709221d8c327828d0c0505660ac811f04c6261c5134157884210e43a687491cba101c2988e551cb2038e53f89c510c101de02b8e7b006e095c008815703ca10840ad83c3097a038c146876300ed0796020874913f22aec2ec85bb0901055e16b804102ae0c4c0108421088201443c08211055e21ec51940218e9a0084209805080af00dc02b8e7b04460afc496801701b2034407a85d90b460ea202bc057006e063c7b28cef1ec2208425e81e50a6215842d181e905ea231a0f4c22304c6083c4e78313057619d20f2c937083200246dd418f964600da02bc0370446386a012c03700ae00940c780e5074610b40d180391012169c80441a3885a10e4727418fa0ca14cc82740e594da4162012c057006e063c02980fb004a)))) (q (q (ReplayFast.packedGroup 6 0xc1dc8419006a008c099805d121e27ac2108531002e02d40618ec11d7a3ae41818a7e809f000c75a8029052a02b403f80850b3e000c00b804f012203b203fc0290006009414a80ad0772038c03f842f124a3afa03fd05720b23d5c14e807e809f00a414a80ad000600941dc804f0d0a038c00b859f15ae41640b68f568187293481040b5945a33ba056c0290006009420c803512ea14d430e4091885e008c3ff81b080df29941398925099a19e425784ad07ae10dc1b54061885e07e2001c1630596000c03780b5001600a41dc80ad085e0a540428b4b050a04f42628ce7012233b46748ce50d7e172435b8a1919b2030c10e821311b627a403087370fa902b63088a5c80df02b4037802901e2002c5208b4919d903c600183eb00520ee434280e30016339466c80670b6102b6014806f0006002c14a80851482339c5368cd080df01bc0018029015a03c40058ce519b2172467640f180160ee407c847d01c6021407840f98016003401f853501f210642fd863d197102b634280ff14b901be001806f001602b466c80fb19d902b6014800b000601bc07f847d015a35b207fc3b900ba0a52037c00b19ce01bc102875319c901be07f800b00de351207fc00b14ba06dc03740fb86060b3c4d38f3281ef017470a40f593c2164c3c940ad8052000c042800b1ae22a2c67c406f8a6a106455f800d1955000e16580ad000618642e04069801e17d2001c06f002e000c00080290016058c6688cd300d2339c10e81cd05ea03ce8a38ce880d3002c21c83a3148233a452b84c519da01a452e40c5885e28fa037c267052901a6007813680b7065c06c80d101ea176429181388053016c758805b005201a408b84c11d6501a602d80688053016c0148ec080b7016c31b405d806a1064099802313d60174487878f017e0c5c224405d883204cc01189eb00de243c2b685b70232017410e826280df1064099802313d6243c2b685b71079016e02d80271de2002c062805b01e601bc00d89331aa903ce02d8ac0818b00a477e805b818a106c02d80291c61016e062802901e6106c07f805a81e7031401480f3003609840028f3a81e7006c212841106c10316062801b0822155c006800b003610440028cab196a006c32e87e703ea10843478ce2805300a41654085802e200a014c029010a3ac2071c6d9135605842cc83df0f261fac11c88be8053021471180230051024633e8567113a04f428e87930dba1b64281402981c6021404880f701e6002c30c859f0ffe005c67b8d691aca0a4c13d81d71ad606fc0b086d905ea0e9401486ac81e7002c07940f7810a17fa048c08501223ac2079cd6708d63592048c0e3010a02442ff84190a6a3a6a048c9e51e110216011811701c6006c0428091061a0592048c0c51d6502160db801b000a10440488047051a03cc042800905f2371a079c00b01e5021600d808481e7097c180800d1949011e00d804712a1038e165802301c503c66ba8d73052633e2071c0e31d5a3ac400d88390529038e2e086370036202c31b80c594ba05fc0bc40b183aa075c6e140a393a63b9204bc0151d750256364866480ff1334532825b0c96198a009c013002a411a036c01520c100ee0068db2806f008c04a40318bda39ea010c25b04be0f841818ab0802b0054013860d00423ac200aceb50c1a00c400a803b012e01b42cf8093006d01b63068031002a180401dc03b0c1a01b201dceb300fe000c01d407f8c1a005407180a302fe03c414a804100fd028e30680f700db03c407940158146183400a819f1d5a183401880a30162005475580c5052a058c011843504020fd4298854300da167c0a48327047503160628eb28163183405840a3818a183405580a31d6a03ec2cf80379d66150c01b40fb8036183401880b30235028e30680ab0036028a062c60d002a014c755860d018903de75980ab049200ea03fc131083201fa078c0ab002a022601c808881c7005404c8030819b0c8c05988a8802b3ad47568ec10062038c00a80f1019a18e44ce8e40819b405c7da80cd1c8d03ce7608541006d03c675680e3002a3aac01880b31406058a00ac0e3002a3ab42cf8ec1133a3aaa00ac0ab002a03cc01840e38156038c0c6803101df02cc00d811a81c7038c07780c51c9e416c80e80cd0b3d03be7598031016602ac00d838481cb0acc0aa8947111e0de413440e3815600c40718023003614a44ac905b203a41642cf827d127d038e00d80f28127008c0dc4031816200c470d8eab040e0d72018c0ab0062024c0588e1b052a00cc75b8eb9085618d2049cead016200c40b186df1d71021617c8d08806300c4012808501c5024600d803f0bfa008c2b485350822111c0488333024a024c1bf839c81c73aac069c0531d6500c6012803100c7009c75840318596018c018827d016200dc7594063806202ac05880d301ca018c071829481cb006c208820281c7008c09840d380623a5406281271d5903160128068816302ac00a80a389860a52018c031014602ac76081170a8200dc01e80888157009475840a3804a3acc16582951d620a440348e7b02ea3aac185816281270244272834a80bb2a540994031804a017476082951d62045c2a08031006e0226011913a80bb0094759805d01120b2c0b182951d563ac4148830b1cf5022601280859d6601a601d801b1d61) (ReplayFast.packedGroup 6 0xa5401a877280af000c0238057056a44b417a803b055a03fc47189b301f615dc3648083035612f4051c93d110e19c2041d0bf216e1d8485d407d855a019e15a912d136607c425883750cd9015e001804700760fdc07d80b700ae18440728067000600ec02b80e5008e184407d807d097a135c4208b25217901f6001803b00ae0394023861101f606ac85e8931216a0f6c6a240578006011c01d83f7004e015c041807d0b3e027c7c384fb147e3dfa04fc3f7016e009c10e809b094224f450889630b72250a04dc0271082146c0f1408380ae00ec07d8003008e02dc03e8083097a135c49e88411422258c2dc89431dd1020e04181ab045d020e0d5821d01f20bb423e407d80ae00ec0018047015e170202bc003008e00ec1fb80fb016e021c078805700cf210c7bf4057810e015c26b8ee880af06ac0788087217a42ec85a8679034e351201dc003008e0fdc03e80470006015c18f803b01f6019c15a912d05ea020a033c0b70136019c05b84c51f3614147ce409b804e159401f8ae31616053c1ff407d8006011c07d8057013e01f4066809b097a06ac084409b856644b4420811f10d501f6001803b00ae01f404c8f8080fb00ec07d80470006015c04f8821097a2104298807d22123dfa03ec0031082157405b83230a5a0e1c01e85e70c42048c14540578076000c023805701360ad489682f500fa020e0f08e8c80fb000c0238057056a26cc05b81f1013600ec07d81d101a239fa02bc0fb00fa015c00180470076020c13280b700cd020e06380b7098a3a1203ec0570006011c01d80d500fa03b47d98f4b060e269c7d4407d80fa009c05e80b10849019e4218f9880af000c02380fb0076019c2cf808300ae02947bf80a31f0d015e00180470076015c51a408381b20fdc73f40678006011c01d80d5010600ec001804710a6019c25e886b108214c406a8027015a02f430740ad88ba0bd47498a551d21019e001804701aa00ec02380670107000c04180ed1f01020e05683d108ba3ecc7d780831f51019e41080fa8077000c023803b00ce0ad489682f503c212ea01dc03b00ce03ec023800301b612f426b88410a623ce410285ef0ea643d206dc0fb007620840238003016e210c78a403b81f6000c023803b09ae03da01dc821004e02f401d406781b6019c001804713660ad405b831f07060bac0f8828a80cf011c033800301b60ad41ac85c109d60ad489680b713660b641bb857680cf000c02380db017603ec03380b713660df40138565021a245409a80bd15e1019e4d982b5016e0df44b5838305d6019c89681f10ba20cc206dc0fb0006011c05b80db01d2039c04c88432179039e023802701d208d406d80fb0006214c2cf8ee9029605340738113097a24f4420853100163d046ba842f020e23ec17a86970e8205cc47c4113829602ec013800b1e8235d4217854711ea128447b40e9808e000c04f80e881ef009c006800b017a32e2074c003008e036c06a802701d202f43e340e981d2002c6c440e9808e000c22e82f507a214c407b913901d103de013800d01ed036e07d84d70356036a084c8212171036e08480fb02d2036a084c0fb0006011c01380bd09ae208401d40ff856a44b40f889b30c2212c439d40fb81ea011a07cc209129d03d6005802719b902be13c80af087903c605b85f4814b000c42980b7014903b61fb8002814b0acc4358ae1014a2b9206cc0b723521b0c2c340d1801e0b62057c21d0082271c57382a7090a0a22056c0af019a0acc00b819701b2034405640e5843a0f8a033c2b500822b9c007838304da09c417582e0808f011c52081630016003400180e50702019c47180ed14ba10bc1d1807b1a0d03b647182ad056a003c125822904e2076400082f5066202fc65589a71965019e00180e500ce002c1c080ed19ce10e410283a30c3633f43188cfe81db352c5458cf281cb03940768003001603c407a8d751692364207ac26b14b903c6306869304ca03c46ba881b1a0903c61358b071ae601bc6b740ed81ca002c00680ed0b62133431e8035007e32ec51b8ca481db18343498ceb0c7a00d46718aef00de32da072c00b19d613344108ce6818f081444088ae816b10644be4065880a100403284130241011e023863680cf0ad4156819b0689011e0b1804700ce031c5204067800602d400281810016019c6bd83fb1ad9031e002801b001629744998cec80cf000c00d80b5000a0604005800d04ca08a414685b1018e33cc67c806719fd02d60c0808704a5011e520801b0006060407280b5008e0a34006800b01da336407880c71a0233e436f8cfe81e336342358d88818f134424986630192031c24b814b05ba15e42cf830901661ffc33c8cb081db10446588ca3197202e465b40e58036000c005800d104603942cf817114b903962088ca081c7008c13740bf883225d42018119072d02d600180af01c902b610c827080b7006c05782b300b5021e011826f0002008c8d4821d064a26d40e3808680070b2c00181628123113441e405d8db203d4253404fa03a40ac5a4901e80533f0c7e58dc716121b12001c00300ba013c01482c51d6501866f1905b00c241da02ec04f0052000c01283b9052a106401a8975004604cc4878007089202fa027c0031d6a000c027805d005202140018eb2810b10bc03fc07b1d81017602782950052)) (q (ReplayFast.packedGroup 6 0x1e0423f80508077137c19a8445168e05141db400787ea0fcc2108407076e0f541e090431a3e18ec0478006806f088400d81c8806b00bc20e80ea80372a240d28ab28033009c1f6401788fa3aca004c60f1d59001e0129046800300dc000400382c6005c0008eab000e3ac400180531d660a5404b800300320c5401980e300120b2c2d38ebe8013070c19480088033006c01a80190522127201ac2cb1d5a045473d401b80460302004c59f0a860fd41f984950842101c25585c68007000c004902b1a5e24ec83840098036000c004854101ae3ab428f8a030595000e76080971d7a006c001803b007e00cc1f58eaf1d72335401a81051d6d00fe00d854105ca3ae201dc295006618342a0807b092a10cc21385a7118e2d7438c84ad095e0bfc19d8a9a806b0f8c0e6827d164100a600280968037025c759800500133ac4003c007000600040cf800900023aaa004c00701a6014c01283b9035609ac25e919502c241bc1ed8d2c800f002400380030002006c80590670a3e407a00dc009000e000c000801b0052405c5a49008805300d4014902b20b607fc8b3842f07ea251403581cf04fa101c046403580c200a628f8b492039006e0008eab11ba001c0048ead0a3e0622004c0090006000400b829502661084088813308420f0c25e8925004a10644878133089a10444ba821300820ee4000856d003a02a416d858f13aa15bc05f810f1d7e098c04086230752037200bc0031d69002675980850002000c00380090caa402c5f48be7209e10bc01483f103560fd401e857b0b424654236850b05a21362004c0170012402482c89fd20a10026217826b0011005e827905d085e28aa003c0070772000400d8017006a40f45a4902e806b00d48048639203900d6217807b0746221480b902b0e72280a00dc0070006000400d900a800f0ee40018001006a005c1dc8055085e01ec1fa8007207900d61dc903120ce026402a80c51f7d00a6827827d223d006e8188639203d005e1f58054801301ec8414007813209f2001c0630002001c00180531d55000e0018025000e00240078611001a010401a82571d5a00a4009c361150d003600681510bca104c080400d896e0ed4080400980023aac0048003001a40a428f9082801b001c0018611053e13fc8a4400980023aac75f80070bc6000a003c001058a40248288025027e3482001c001058a009c02a4001801a386c00680030002001c0c080130006000400382b503020e0400688e3055a002480f901b1ea200fc02740098002001c00180090046006a004c00d0002001c00181811d62000c0008007056a02cc13882f513520df40068381002e02fc0048f5d0d8a36ea004c003000e02cc4d4837d056a09c417a88e3145a002200bc8e31d6610bc03f8eb48003003401380ab004e00340018017008e01f401d901b008e0fdc01d90291ea2015c034800080af40a426b81ab2039011e01380e50c22406c80e842f0186346a00bc00307ee02dc247800d00de005c0238f5d1e86015c7ab80691eca3d8418386c514fe02d46dd4057891e210c0234017800606dc0378067004e0034758806f000602dc006808300ae17d48289059002e348202bc1b707ee3acc00090831f92057c83a907f10da016c53f4001816e135c02b89831f8e3f042108a8300ca0a34000822881071524001406f801a018c001800d0c221524759405b83ea14c404d40579306132c210828d04e2076458984590661011e7ac80271ea900fe11480011459006e15a81d904e20ab4471833107220e4c11285ce800f001c0068e1a800f001c0068eb48013003483390631a46417c0048a7f016a375a00bc4d713cd001e003800d0036000c82582651ec634b4837854d13cd001e00d8047001a000c02d803f00ae02cc0378087002e0acc49a8195036a0b9c39a8269023a001a037c54d00de09ac759406fa09a1c2c81f403f8036016c01f800d0c7a3ac202bc0b310a2062c19387b100ad016e00d8047001a000c02d806f000600341328082810f3d541358f5681073d547a18a511ec901be306869304ca3d847aa8b9300de3d6a02dc05b003602ec280800d0a9a011c00180830b3e09f42b9814b11fa46841c8839305620292041c05b008e00340418419082204cc2b68091121d020e0c4881f1d29016e00d80bb0a02008c001800d01762aac041805b0b3e2b5c759405b8006003405d8aab0106153402d80010c79020e2a68fbb208641240a580b90cf20a3447f826d05d61a2a02dc00d000608541468eb715063af200dc00d1d6a003475f800301de006a02bc28d012a2d0200dc00d0006016c73d859f003613440a58023018e0852023c097001b00340b1403b810e03940578087013d00360018047001a26cc15a803b00ae06dc07f80a3097a02b407d400d8006011c006861101f602dc4218a5c801b020c02b8003008e00ec1fb80fb001a02dc4218e84801b0fdc034800d097a24f44208449096e0ed42ac8975020202c400081bd075a07d43fa8580801b003400583c3013a328a041c0fb010602f2063c28d019102f605684d70b6102b60d58a5c8107000c023803b01f601a402b81b7016e020c89681d906620e441c980a5844a0642041c003014a02b41cd835506a6020a056c2a70515029602380030e8203ec01d806900ae06dc4d082b106620d3c1a6839b0107) (q (ReplayFast.packedGroup 6 0x25b2008c007001e000c012806500223ad400480311d810026007800300123aca002c00d002e3bec00280170b610046007800d00210016002896d0036005c006800f0006005483d8fc9001203f482c90830a82218c7b1801180460042002c017001e00140018015019e41ea002c00f000a005c0be8f188037005c0038f24802f001c00680171de2006c44f804e8037001c007804f0536005c001805f00d9005e007804f0032227c00b4019801a0b2a00bc04f0006005c759805b0036033c7608a8d12d9005e002862f12d90036007805b001e003400b8099009e033c001803b000e013c0028045008e15cc067800302fe06bc207800b052a33a401980750286339200bc00f001a016c00380cf1482000a006c007001e0064001896d003a007c0068ce10082016c001863d002e33aa006c00712da013c02d80471e1e3c6c04c8e9d14a2003478c401f803a003c027801912da011c03b8007197a10bc06288851e4d0076025801992da003c00c804f003a0c8c1f1888303ea2554012401d80124644005804f008e00942cf888305ea00e200cc96d001e013c0238019000e0a5402c80090046010c6904019800e003c0278295008e0fac02c8023008600c4697401787d600340274005800a016a007c5c11d590026127805a800f001c0168008800f003c00e8009000e006400b802e803b001c0b1801d1dc6005e007816b0011003e00b80098006001e00e8007001e002200cc5c90051003e007801f003200ac0148021000e17246dc4019803e00a4010800700320c0c3628da08033007c0148007001e378c23a8019229a3782007c02103b6007c014800f04fe042a010ceb9000e155a00fc0070002134a003c0070002008400f8ec48043001c00e852b001e0142003c0010042095c00e8027006a001c8034035802e008602b801d0042095c0008007003a015c2e0402d803a1702010c027003a3b6a003c0071d55007e295800f8002003c013896c801f00fc016801f003a0a64756800f004100b6016803f003e0a6466a87ad23b6455401a403f99ae00b600f802d00163aaa016c00b003a0a6401f8ead115a00b418084bd0366167a01fd1db01be3ab200fc01f003a39fa00fc01f1cf600ac2f08e92803f00040e980528023088401f8010803b017400e800b19a2012403082c5003e058a030c0f500b9017e3218882803b017400580bb009e01240bf80270076016c14a8ce904ce339400e86b711060bd44b386a10596151c03b405d809e000c031802511060bd402e801f115a39ea02ec2cb004e02ac02480990b3e000c44182f5012600e675e8ec1089e3ae2008c221007200441d586288093017402d80490529017652e8eb2807f056c01f405b80b6215c04b405b809e025c005819d052a00ec673803319d2339435b81830c621f4c303404f8002074c75540498c220122003c3b9000d00de0278e308037006c01b405994823ad200cc0270031015e12b802880ab017c001405380023d3a028c0291db1006600c804f8056000a025c00b00050126127897504261064054804a808f00ac0498002801f00ac029901d008e006c015804f203e00945ea8b670c1a000c02f869300aa40a436c85cd001e01441468299230219b47a884bd00220f0c14b84970842167c298862d10be2af44f0821705e20122028c25f00a2096a02ac29b22ba13348a486b9229a061c29b80e10cc9013e015804700362f545b380250c1a000c02f804f20520a6c8a4825b030a01461058186809f011c01583b90032000a00dc02b004a000c2f98221003600ac012800311060bd48a484f68047008c16b4047808e00de0158003011200ac055802b0006220c17a80cf007200dc8a4904a808f00ac756403b805608f2003c0071d5900d6836802b21fd007e0118a84802f00040e9400d801a005c020848f013200ac12782950426106402c8936801b00ac01180170082007c00682f50bf6202c78f8f231e4e09340654017804600ac00b82ed055209c413682f505d619b43648f131e361d8478b4029800e00a414a8073006900a675780070052001c01d8eb309ce000a01dc007004e3ad2003c007000600d60b58162805f00ac71840078046001c0ae8eaf000f001c01d8035052a290402386370016050416b802f00be013c02b882d19cd013e5168d04808f017c31b800b0056015c0288cde808b150402d40358076001c14a817f006a06b402a40358156050416b80348077001c01d8053052a050420c911d05ae01c412380450266243c2b682c3027615f416d8687181100ee003829505ae00ec31b802b1482010e0058a5d00a2334201dc17f015600d4758840f0b9900d67588eb51d8200c47594007800e00d40058295006a017c0308ceb067e338a01ac2950a563ac427b8035009e39ea01acd2b19de135c1518a831a490036011800c800f001c00cc02b0156008c02e80a7093200ea003c2cb000e29a40eb817f037e0bd4896840f0b39001e14a80070b3e3b04021830702fe015441981c1037e151c03c81f707ea1a848228423068d001e05b81b702fe011c02a8007096e006401a80a1027609740e781eb037e0e8417a8732800f2b8c49e8531097a001a032c039006d018665e852b19a1016e2a28e9c80af33440948cbc80a317b46764047808e2452027c2a309ae00b2023c5d90b6a165a01fc0390116) (ReplayFast.packedGroup 3 0xa54001804f000a0004004817b060605ac00340098006013c3138000800f013c003803700463a4a003c04f00560002001c04f00520012000c0050006001c014800106b639ea001c005000e00a4001802304fe004c2cf400780023aaa002c00f001601540018007000a0054004854306420fd40818297009a11942bf85a90a1200344b6843b019e45ac5fa8758801b001400380090a86002c008915d09ed0026004800b809e002c00c800500760c140794007800e0162002c00f0b3e00f4002800f009e0034142817f035e00ac01d800b00ea33945a5840f19d21adc4934005800a003c00180110112)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34974 : (runProg 6 (evenMask 217) (s34974,get4 s34974 0) p34974).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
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
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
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
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [15] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 10] [15] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 10] [63] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [15] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [63] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6213 := (m.poolC false [9, 53] [15] 0 0 (by decide))
  have Z6215 := (m.poolC false [9, 53] [63] 0 0 (by decide))
  have Z6217 := (m.poolC false [9, 54] [15] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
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
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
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
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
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
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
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
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h50 h51 h53 h57 h68 h74 h98 h114
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u116 := (R u114 (R u113 (R u98 Z2551 98) 113) 114)
  have u118 := (R u114 (R u113 (R u98 Z2554 98) 113) 114)
  have u122 := (R u114 (R u113 (R u98 Z2556 98) 113) 114)
  have u82 := (R u114 (R u113 (R u98 Z2558 98) 113) 114)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s34974 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z4935,(R Z7486 u122 122),(R u65 Z24 65)⟩,⟨Z1161,Z5564,Z1161,Z1161⟩,⟨(R (R Z1920 u97 97) u117 117),(R Z6396 u82 82),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨Z2750,Z7005,Z2750,Z2750⟩⟩,⟨⟨Z346,Z5035,(R (R Z7565 u82 82) u122 122),Z346⟩,⟨(R Z1333 u10 10),Z5763,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u112 Z2067 112),(R (R Z6656 u116 116) u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3075,(R (R Z7177 u10 10) u74 74),Z3075,Z3075⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5301,Z7851,(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨Z1483,(R Z5993 u68 68),Z1483,Z1483⟩,⟨Z2239,(R Z6775 u68 68),Z2239,Z2239⟩,⟨Z3333,(R (R Z7258 u10 10) u74 74),Z3333,Z3333⟩⟩,⟨⟨Z941,Z5426,Z941,Z941⟩,⟨(R u96 Z1607 96),(R (R (R Z6215 u10 10) u74 74) u118 118),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2360 48),(R Z6868 u68 68),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3741,Z7339,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u2 Z153 2),Z4951,(R (R Z7506 u82 82) u116 116),(R u2 Z153 2)⟩,⟨Z1190,Z5648,Z1190,Z1190⟩,⟨Z1977,(R Z6432 u118 118),Z1977,Z1977⟩,⟨Z2823,(R (R Z7042 u10 10) u74 74),Z2823,Z2823⟩⟩,⟨⟨Z383,Z5116,(R Z7609 u122 122),Z383⟩,⟨Z1379,Z5807,Z1379,Z1379⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R (R Z6714 u10 10) u68 68) u74 74),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z7196 u10 10) u74 74) u116 116),(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z663,Z5337,Z663,Z663⟩,⟨Z1508,Z6040,Z1508,Z1508⟩,⟨(R u112 Z2274 112),(R (R Z6798 u68 68) u82 82),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3454,(R (R Z7274 u10 10) u74 74),Z3454,Z3454⟩⟩,⟨⟨Z999,Z5448,Z999,Z999⟩,⟨(R u96 Z1652 96),(R Z6272 u116 116),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2402 48),(R (R (R Z6903 u10 10) u74 74) u82 82),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3863,(R Z7378 u118 118),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4977,(R Z7532 u82 82),(R u65 Z239 65)⟩,⟨(R u32 Z1221 32),Z5684,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2007,Z6488,Z2007,Z2007⟩,⟨(R Z2890 u118 118),(R Z7068 u82 82),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z531,Z5212,(R Z7676 u116 116),Z531⟩,⟨Z1407,Z5833,Z1407,Z1407⟩,⟨Z2192,(R Z6733 u68 68),Z2192,Z2192⟩,⟨(R (R Z3206 u118 118) u122 122),(R (R (R Z7214 u10 10) u74 74) u82 82),(R (R Z3206 u118 118) u122 122),(R (R Z3206 u118 118) u122 122)⟩⟩,⟨⟨(R Z718 u74 74),Z5374,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u32 Z1530 32),Z6120,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2312,(R Z6817 u68 68),Z2312,Z2312⟩,⟨Z3563,(R (R Z7292 u10 10) u74 74),Z3563,Z3563⟩⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z5473,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R Z6332 u118 118),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2434 112),(R Z6926 u116 116),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z4797,(R (R Z7405 u82 82) u116 116),Z4797,Z4797⟩⟩⟩,⟨⟨⟨Z308,Z5001,(R Z7548 u82 82),Z308⟩,⟨Z1281,Z5727,Z1281,Z1281⟩,⟨Z2029,Z6596,Z2029,Z2029⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),Z7098,(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z563,Z5263,Z7714,Z563⟩,⟨(R u96 Z1444 96),Z5866,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2219,(R (R (R Z6757 u10 10) u68 68) u74 74),Z2219,Z2219⟩,⟨Z3255,(R (R (R Z7232 u10 10) u74 74) u116 116),Z3255,Z3255⟩⟩,⟨⟨Z773,Z5404,Z773,Z773⟩,⟨(R u32 Z1573 32),(R (R (R Z6179 u10 10) u74 74) u82 82),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2336,(R Z6849 u68 68),Z2336,Z2336⟩,⟨Z3652,(R (R Z7317 u82 82) u122 122),Z3652,Z3652⟩⟩,⟨⟨Z1116,Z5504,Z1116,Z1116⟩,⟨Z1843,(R Z6367 u82 82),Z1843,Z1843⟩,⟨(R u112 Z2478 112),(R Z6957 u82 82),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z4911,(R Z7429 u118 118),Z4911,Z4911⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z4939,(R Z7493 u82 82),(R u2 (R u1 Z36 1) 2)⟩,⟨Z1168,Z5577,Z1168,Z1168⟩,⟨Z1927,Z6402,Z1927,Z1927⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),(R Z7017 u118 118),(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z351,Z5046,Z7580,Z351⟩,⟨(R (R (R Z1358 u74 74) u82 82) u122 122),Z5767,(R (R (R Z1358 u74 74) u82 82) u122 122),(R (R (R Z1358 u74 74) u82 82) u122 122)⟩,⟨(R u112 Z2074 112),(R Z6672 u116 116),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3099 u116 116) u122 122),(R (R (R Z7182 u10 10) u74 74) u116 116),(R (R Z3099 u116 116) u122 122),(R (R Z3099 u116 116) u122 122)⟩⟩,⟨⟨Z645,Z5307,Z645,Z645⟩,⟨Z1489,(R Z6000 u68 68),Z1489,Z1489⟩,⟨(R u48 Z2243 48),(R (R Z6779 u68 68) u82 82),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3339,(R (R (R Z7262 u10 10) u74 74) u122 122),Z3339,Z3339⟩⟩,⟨⟨Z967,Z5431,Z967,Z967⟩,⟨(R u32 Z1636 32),(R (R (R Z6222 u10 10) u74 74) u122 122),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2375 112),(R (R Z6876 u68 68) u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3761,Z7345,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z158,Z4960,(R Z7510 u82 82),Z158⟩,⟨Z1194,Z5658,Z1194,Z1194⟩,⟨Z1984,(R Z6438 u122 122),Z1984,Z1984⟩,⟨(R (R Z2836 u115 115) u117 117),(R (R (R Z7047 u10 10) u74 74) u116 116),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨(R Z404 u68 68),Z5147,(R Z7615 u122 122),(R Z404 u68 68)⟩,⟨Z1390,Z5813,Z1390,Z1390⟩,⟨(R (R Z2135 u97 97) u121 121),(R Z6718 u68 68),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨Z3147,(R (R Z7201 u10 10) u74 74),Z3147,Z3147⟩⟩,⟨⟨Z668,Z5353,Z668,Z668⟩,⟨Z1512,(R Z6048 u82 82),Z1512,Z1512⟩,⟨(R u112 Z2281 112),(R (R Z6802 u68 68) u82 82),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3460,(R (R (R (R Z7278 u10 10) u74 74) u116 116) u118 118),Z3460,Z3460⟩⟩,⟨⟨Z1009,Z5456,Z1009,Z1009⟩,⟨(R u96 Z1656 96),Z6288,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2406 48),(R (R Z6908 u10 10) u74 74),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3877,(R Z7388 u118 118),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z262,Z4983,(R (R Z7536 u82 82) u122 122),Z262⟩,⟨(R u96 Z1236 96),Z5696,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2015,Z6508,Z2015,Z2015⟩,⟨Z2959,(R Z7083 u82 82),Z2959,Z2959⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5218,Z7683,(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨Z1411,Z5848,Z1411,Z1411⟩,⟨Z2201,(R Z6741 u68 68),Z2201,Z2201⟩,⟨Z3211,(R (R Z7219 u10 10) u74 74),Z3211,Z3211⟩⟩,⟨⟨Z724,Z5379,Z724,Z724⟩,⟨(R u32 Z1535 32),Z6140,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2317,(R (R Z6823 u68 68) u116 116),Z2317,Z2317⟩,⟨Z3589,Z7296,Z3589,Z3589⟩⟩,⟨⟨(R (R Z1091 u81 81) u117 117),Z5483,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨Z1800,Z6344,Z1800,Z1800⟩,⟨(R u48 Z2456 48),Z6934,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z4807,(R Z7409 u82 82),Z4807,Z4807⟩⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),Z5011,(R (R (R Z7552 u82 82) u116 116) u118 118),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨(R Z1301 u81 81),Z5731,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R u48 Z2038 48),(R Z6612 u118 118),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3044,Z7103,Z3044,Z3044⟩⟩,⟨⟨Z590,Z5267,(R Z7722 u116 116),Z590⟩,⟨(R u96 Z1451 96),Z5871,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2226,(R (R (R (R Z6761 u10 10) u68 68) u74 74) u122 122),Z2226,Z2226⟩,⟨Z3262,(R (R Z7236 u10 10) u74 74),Z3262,Z3262⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5409,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1577 32),(R (R Z6186 u10 10) u74 74),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2341,(R (R Z6853 u68 68) u122 122),Z2341,Z2341⟩,⟨Z3660,Z7321,Z3660,Z3660⟩⟩,⟨⟨(R Z1142 u82 82),Z5519,(R Z1142 u82 82),(R Z1142 u82 82)⟩,⟨(R (R Z1869 u68 68) u116 116),(R Z6375 u82 82),(R (R Z1869 u68 68) u116 116),(R (R Z1869 u68 68) u116 116)⟩,⟨(R u112 Z2484 112),(R Z6965 u116 116),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z4923,Z7442,Z4923,Z4923⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4943,(R Z7497 u82 82),(R u65 Z125 65)⟩,⟨Z1177,Z5597,Z1177,Z1177⟩,⟨(R Z1950 u34 34),Z6416,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2796,(R Z7023 u116 116),Z2796,Z2796⟩⟩,⟨⟨Z359,Z5064,Z7584,Z359⟩,⟨Z1364,Z5779,Z1364,Z1364⟩,⟨Z2084,(R Z6688 u118 118),Z2084,Z2084⟩,⟨(R (R Z3104 u116 116) u122 122),(R (R Z7186 u10 10) u74 74),(R (R Z3104 u116 116) u122 122),(R (R Z3104 u116 116) u122 122)⟩⟩,⟨⟨Z650,Z5314,Z650,Z650⟩,⟨Z1499,(R (R Z6020 u68 68) u122 122),Z1499,Z1499⟩,⟨(R u48 Z2253 48),(R Z6786 u68 68),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3432,(R (R (R Z7266 u10 10) u74 74) u116 116),Z3432,Z3432⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5435,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u96 Z1644 96),(R (R Z6232 u10 10) u74 74),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2385 112),(R Z6883 u68 68),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3829,Z7352,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4969,(R Z7515 u82 82),(R u65 Z225 65)⟩,⟨Z1198,Z5666,Z1198,Z1198⟩,⟨Z1991,Z6452,Z1991,Z1991⟩,⟨Z2841,(R (R Z7052 u10 10) u74 74),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z447 65),Z5195,Z7635,(R u65 Z447 65)⟩,⟨Z1397,Z5825,Z1397,Z1397⟩,⟨(R (R Z2158 u10 10) u34 34),(R (R Z6725 u68 68) u116 116),(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,⟨(R (R Z3156 u117 117) u121 121),(R (R (R Z7206 u10 10) u74 74) u82 82),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨(R Z692 u10 10),Z5362,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1516,Z6088,Z1516,Z1516⟩,⟨Z2295,(R Z6806 u68 68),Z2295,Z2295⟩,⟨Z3465,(R (R (R Z7282 u10 10) u74 74) u116 116),Z3465,Z3465⟩⟩,⟨⟨(R (R (R Z1039 u68 68) u82 82) u116 116),Z5461,(R (R (R Z1039 u68 68) u82 82) u116 116),(R (R (R Z1039 u68 68) u82 82) u116 116)⟩,⟨(R u114 (R u98 Z1750 98) 114),Z6304,(R u114 (R u98 Z1750 98) 114),(R u114 (R u98 Z1750 98) 114)⟩,⟨(R u48 Z2410 48),(R (R (R Z6912 u10 10) u74 74) u118 118),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3882,Z7393,Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z289,Z4992,(R (R Z7540 u82 82) u116 116),Z289⟩,⟨(R u96 Z1244 96),Z5704,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2019,(R Z6524 u122 122),Z2019,Z2019⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),(R Z7088 u82 82),(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z554,Z5225,Z7701,Z554⟩,⟨(R u32 Z1419 32),Z5855,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2205,(R (R (R Z6748 u10 10) u68 68) u74 74),Z2205,Z2205⟩,⟨Z3232,(R (R Z7223 u10 10) u74 74),Z3232,Z3232⟩⟩,⟨⟨Z747,Z5389,Z747,Z747⟩,⟨(R u96 Z1549 96),Z6156,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2327,(R Z6828 u68 68),Z2327,Z2327⟩,⟨Z3596,(R Z7308 u82 82),Z3596,Z3596⟩⟩,⟨⟨Z1096,Z5490,Z1096,Z1096⟩,⟨(R (R Z1815 u97 97) u115 115),(R Z6351 u82 82),(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨(R u48 Z2461 48),(R Z6947 u82 82),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z4811,Z7416,Z4811,Z4811⟩⟩⟩,⟨⟨⟨Z333,Z5018,(R (R Z7556 u82 82) u116 116),Z333⟩,⟨(R (R Z1306 u81 81) u121 121),Z5742,(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨(R u48 Z2045 48),Z6628,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z3049 u115 115) u121 121),Z7138,(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨(R Z614 u74 74),Z5282,(R Z7804 u116 116),(R Z614 u74 74)⟩,⟨(R u96 Z1458 96),(R Z5956 u68 68),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2230,(R Z6766 u68 68),Z2230,Z2230⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7241 u10 10) u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5413,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1599 96),(R (R Z6202 u10 10) u74 74),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2345,(R Z6859 u68 68),Z2345,Z2345⟩,⟨Z3680,(R Z7326 u116 116),Z3680,Z3680⟩⟩,⟨⟨(R (R Z1146 u82 82) u118 118),Z5538,(R (R Z1146 u82 82) u118 118),(R (R Z1146 u82 82) u118 118)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R Z6384 u82 82) u118 118),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2647,Z6975,Z2647,Z2647⟩,⟨Z4927,(R Z7469 u118 118),Z4927,Z4927⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z4947,(R Z7501 u82 82),(R u65 Z129 65)⟩,⟨Z1185,Z5630,Z1185,Z1185⟩,⟨(R u98 Z1957 98),(R Z6425 u116 116),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R Z7038 u10 10) u74 74),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z375,Z5089,(R Z7599 u116 116),Z375⟩,⟨Z1374,Z5787,Z1374,Z1374⟩,⟨Z2110,(R Z6704 u122 122),Z2110,Z2110⟩,⟨Z3115,(R (R Z7190 u10 10) u74 74),Z3115,Z3115⟩⟩,⟨⟨Z654,Z5325,Z654,Z654⟩,⟨Z1503,Z6031,Z1503,Z1503⟩,⟨(R u48 Z2260 48),(R (R Z6793 u68 68) u82 82),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3437,(R (R Z7270 u10 10) u74 74),Z3437,Z3437⟩⟩,⟨⟨Z989,Z5439,Z989,Z989⟩,⟨(R u96 Z1648 96),Z6252,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2389 112),(R Z6896 u118 118),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3859,Z7373,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4973,(R (R Z7519 u82 82) u122 122),(R u65 Z232 65)⟩,⟨(R u32 Z1209 32),Z5679,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1996,(R Z6472 u116 116),Z1996,Z1996⟩,⟨Z2865,Z7061,Z2865,Z2865⟩⟩,⟨⟨(R Z455 u74 74),Z5203,Z7663,(R Z455 u74 74)⟩,⟨Z1403,Z5829,Z1403,Z1403⟩,⟨(R u98 Z2167 98),(R Z6729 u68 68),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3181,(R (R (R (R Z7210 u10 10) u74 74) u82 82) u118 118),Z3181,Z3181⟩⟩,⟨⟨(R Z697 u10 10),Z5369,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1520 32),Z6108,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2307,(R (R Z6813 u68 68) u118 118),Z2307,Z2307⟩,⟨Z3530,(R (R Z7288 u10 10) u74 74),Z3530,Z3530⟩⟩,⟨⟨Z1044,Z5468,Z1044,Z1044⟩,⟨Z1765,Z6320,Z1765,Z1765⟩,⟨(R u112 Z2430 112),(R (R Z6916 u10 10) u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z4767,(R Z7400 u82 82),Z4767,Z4767⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4996,(R Z7544 u82 82),(R Z296 u66 66)⟩,⟨Z1255,Z5712,Z1255,Z1255⟩,⟨Z2025,Z6576,Z2025,Z2025⟩,⟨Z3006,(R (R Z7092 u82 82) u122 122),Z3006,Z3006⟩⟩,⟨⟨Z559,Z5242,(R Z7707 u118 118),Z559⟩,⟨(R u32 Z1426 32),Z5860,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2212,(R (R (R Z6752 u10 10) u68 68) u74 74),Z2212,Z2212⟩,⟨Z3248,(R (R Z7227 u10 10) u74 74),Z3248,Z3248⟩⟩,⟨⟨Z762,Z5394,Z762,Z762⟩,⟨(R u96 Z1559 96),(R (R Z6175 u10 10) u74 74),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2332,(R (R Z6834 u68 68) u118 118),Z2332,Z2332⟩,⟨Z3617,(R Z7313 u82 82),Z3617,Z3617⟩⟩,⟨⟨Z1104,Z5499,Z1104,Z1104⟩,⟨Z1826,(R Z6357 u82 82),Z1826,Z1826⟩,⟨(R u112 Z2473 112),(R (R Z6953 u82 82) u116 116),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z4853,(R Z7420 u122 122),Z4853,Z4853⟩⟩⟩,⟨⟨⟨Z341,Z5030,(R (R Z7561 u82 82) u122 122),Z341⟩,⟨Z1314,Z5747,Z1314,Z1314⟩,⟨(R u112 Z2058 112),Z6640,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3054,(R (R Z7173 u10 10) u74 74),Z3054,Z3054⟩⟩,⟨⟨Z621,Z5290,Z7814,Z621⟩,⟨Z1472,(R Z5965 u68 68),Z1472,Z1472⟩,⟨Z2235,(R Z6771 u68 68),Z2235,Z2235⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R (R Z7245 u10 10) u74 74) u122 122),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u2 Z897 2),Z5417,(R u2 Z897 2),(R u2 Z897 2)⟩,⟨(R u96 Z1603 96),(R (R Z6207 u10 10) u74 74),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2349 48),(R (R Z6863 u68 68) u116 116),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3716,Z7331,Z3716,Z3716⟩⟩,⟨⟨Z1151,Z5560,Z1151,Z1151⟩,⟨Z1901,(R (R Z6389 u82 82) u122 122),Z1901,Z1901⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z6988,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,⟨Z4931,Z7473,Z4931,Z4931⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4936,(R Z7489 u82 82),(R u65 Z25 65)⟩,⟨Z1163,Z5565,Z1163,Z1163⟩,⟨(R (R Z1922 u97 97) u117 117),(R Z6397 u82 82),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨Z2754,Z7007,Z2754,Z2754⟩⟩,⟨⟨Z347,Z5036,(R Z7566 u82 82),Z347⟩,⟨(R (R Z1354 u74 74) u82 82),Z5764,(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,⟨(R u112 Z2070 112),(R Z6660 u116 116),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3077,(R (R Z7179 u10 10) u74 74),Z3077,Z3077⟩⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z5303,(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨Z1484,(R Z5995 u68 68),Z1484,Z1484⟩,⟨Z2240,(R (R Z6776 u68 68) u122 122),Z2240,Z2240⟩,⟨Z3335,(R (R (R Z7259 u10 10) u74 74) u116 116),Z3335,Z3335⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5427,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1608 96),(R (R Z6217 u10 10) u74 74),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2361 48),(R (R (R Z6869 u68 68) u116 116) u118 118),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3758,(R Z7340 u122 122),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u2 Z154 2),Z4952,(R (R Z7507 u82 82) u118 118),(R u2 Z154 2)⟩,⟨Z1191,Z5649,Z1191,Z1191⟩,⟨Z1978,Z6433,Z1978,Z1978⟩,⟨Z2833,(R (R Z7044 u10 10) u74 74),Z2833,Z2833⟩⟩,⟨⟨Z395,Z5122,Z7611,Z395⟩,⟨Z1380,Z5808,Z1380,Z1380⟩,⟨(R Z2131 u97 97),(R Z6715 u68 68),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z7197 u10 10) u74 74) u118 118),(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z665,Z5342,Z665,Z665⟩,⟨Z1509,Z6044,Z1509,Z1509⟩,⟨(R u112 Z2275 112),(R (R Z6799 u68 68) u82 82),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3455,(R (R (R Z7275 u10 10) u74 74) u122 122),Z3455,Z3455⟩⟩,⟨⟨Z1002,Z5453,Z1002,Z1002⟩,⟨(R u96 Z1653 96),(R Z6276 u118 118),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2403 48),(R (R Z6904 u10 10) u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3874,(R Z7380 u122 122),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z247,Z4978,(R (R Z7533 u82 82) u116 116),Z247⟩,⟨(R u96 Z1229 96),Z5693,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2009,Z6492,Z2009,Z2009⟩,⟨(R Z2891 u116 116),Z7075,(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z5214,(R Z7677 u116 116),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨Z1408,Z5836,Z1408,Z1408⟩,⟨Z2193,(R (R Z6734 u68 68) u82 82),Z2193,Z2193⟩,⟨(R Z3207 u122 122),(R (R Z7215 u10 10) u74 74),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R Z720 u74 74),Z5375,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1531 32),Z6124,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2313,(R Z6818 u68 68),Z2313,Z2313⟩,⟨Z3564,(R Z7293 u82 82),Z3564,Z3564⟩⟩,⟨⟨Z1070,Z5475,Z1070,Z1070⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z6333,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2435 112),(R Z6927 u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z4800,(R (R Z7406 u82 82) u118 118),Z4800,Z4800⟩⟩⟩,⟨⟨⟨Z309,Z5002,(R (R Z7549 u82 82) u122 122),Z309⟩,⟨Z1283,Z5728,Z1283,Z1283⟩,⟨Z2030,Z6600,Z2030,Z2030⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z7099,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z564,Z5264,Z7717,Z564⟩,⟨(R u96 Z1445 96),Z5867,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2223,(R (R (R (R Z6758 u10 10) u68 68) u74 74) u116 116),Z2223,Z2223⟩,⟨Z3258,(R (R (R Z7233 u10 10) u74 74) u118 118),Z3258,Z3258⟩⟩,⟨⟨Z774,Z5405,Z774,Z774⟩,⟨(R u32 Z1574 32),(R (R (R Z6180 u10 10) u74 74) u82 82),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2338,(R (R Z6850 u68 68) u116 116),Z2338,Z2338⟩,⟨Z3653,(R Z7318 u82 82),Z3653,Z3653⟩⟩,⟨⟨Z1121,Z5505,Z1121,Z1121⟩,⟨(R Z1844 u34 34),(R Z6368 u82 82),(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u112 Z2479 112),(R Z6958 u82 82),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z4913,Z7430,Z4913,Z4913⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z4940,(R Z7494 u82 82),(R u2 (R u1 Z38 1) 2)⟩,⟨Z1172,Z5581,Z1172,Z1172⟩,⟨Z1932,Z6404,Z1932,Z1932⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),Z7018,(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z352,Z5055,Z7581,Z352⟩,⟨(R (R (R Z1359 u74 74) u82 82) u122 122),Z5775,(R (R (R Z1359 u74 74) u82 82) u122 122),(R (R (R Z1359 u74 74) u82 82) u122 122)⟩,⟨(R u112 Z2076 112),(R Z6676 u118 118),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z3100 u116 116) u122 122),(R (R (R Z7183 u10 10) u74 74) u118 118),(R (R Z3100 u116 116) u122 122),(R (R Z3100 u116 116) u122 122)⟩⟩,⟨⟨Z646,Z5308,Z646,Z646⟩,⟨Z1490,(R (R Z6008 u68 68) u116 116),Z1490,Z1490⟩,⟨(R u48 Z2247 48),(R Z6780 u68 68),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3341,(R (R Z7263 u10 10) u74 74),Z3341,Z3341⟩⟩,⟨⟨Z968,Z5432,Z968,Z968⟩,⟨(R u32 Z1638 32),(R (R (R Z6223 u10 10) u74 74) u122 122),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2376 112),(R (R Z6878 u68 68) u122 122),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3762,(R Z7348 u118 118),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z159,Z4966,(R Z7511 u82 82),Z159⟩,⟨Z1195,Z5659,Z1195,Z1195⟩,⟨Z1988,(R Z6440 u122 122),Z1988,Z1988⟩,⟨(R Z2838 u115 115),(R (R (R Z7048 u10 10) u74 74) u118 118),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R Z405 u68 68),Z5186,(R (R Z7624 u118 118) u122 122),(R Z405 u68 68)⟩,⟨Z1394,Z5815,Z1394,Z1394⟩,⟨Z2136,(R Z6719 u68 68),Z2136,Z2136⟩,⟨(R (R Z3152 u117 117) u121 121),(R (R (R Z7202 u10 10) u74 74) u82 82),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z669,Z5357,Z669,Z669⟩,⟨Z1513,Z6056,Z1513,Z1513⟩,⟨(R u112 Z2285 112),(R (R (R Z6803 u68 68) u82 82) u122 122),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3462,(R (R (R Z7279 u10 10) u74 74) u116 116),Z3462,Z3462⟩⟩,⟨⟨Z1014,Z5458,Z1014,Z1014⟩,⟨(R u96 Z1657 96),Z6292,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2407 48),(R (R Z6909 u10 10) u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3879,(R (R Z7389 u118 118) u122 122),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z263,Z4985,(R Z7537 u82 82),Z263⟩,⟨(R u96 Z1238 96),Z5699,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2016,(R Z6512 u116 116),Z2016,Z2016⟩,⟨Z2962,(R Z7084 u82 82),Z2962,Z2962⟩⟩,⟨⟨Z545,Z5219,Z7684,Z545⟩,⟨Z1412,Z5849,Z1412,Z1412⟩,⟨Z2202,(R (R Z6742 u68 68) u116 116),Z2202,Z2202⟩,⟨Z3222,(R (R Z7220 u10 10) u74 74),Z3222,Z3222⟩⟩,⟨⟨Z735,Z5380,Z735,Z735⟩,⟨(R u96 Z1546 96),Z6144,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2318,(R Z6825 u68 68),Z2318,Z2318⟩,⟨Z3591,Z7303,Z3591,Z3591⟩⟩,⟨⟨(R (R Z1093 u81 81) u117 117),Z5484,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨Z1809,Z6348,Z1809,Z1809⟩,⟨(R u48 Z2457 48),Z6939,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z4808,(R Z7410 u82 82),Z4808,Z4808⟩⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z5013,(R (R Z7553 u82 82) u116 116),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨(R (R Z1302 u81 81) u121 121),Z5738,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R u48 Z2039 48),Z6616,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z3046 u115 115) u121 121),(R Z7104 u122 122),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨(R Z591 u10 10),Z5272,(R Z7727 u122 122),(R Z591 u10 10)⟩,⟨(R u96 Z1452 96),Z5872,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2227,(R (R (R Z6762 u10 10) u68 68) u74 74),Z2227,Z2227⟩,⟨Z3264,(R (R Z7237 u10 10) u74 74),Z3264,Z3264⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5410,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1579 32),(R (R Z6188 u10 10) u74 74),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2342,(R Z6854 u68 68),Z2342,Z2342⟩,⟨Z3675,Z7323,Z3675,Z3675⟩⟩,⟨⟨(R (R Z1143 u82 82) u118 118),Z5521,(R (R Z1143 u82 82) u118 118),(R (R Z1143 u82 82) u118 118)⟩,⟨Z1871,(R Z6376 u82 82),Z1871,Z1871⟩,⟨(R u112 Z2487 112),Z6967,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z4924,Z7457,Z4924,Z4924⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4944,(R (R Z7498 u82 82) u122 122),(R u65 Z126 65)⟩,⟨Z1178,Z5603,Z1178,Z1178⟩,⟨(R u98 Z1951 98),Z6420,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2797,(R Z7025 u116 116),Z2797,Z2797⟩⟩,⟨⟨Z360,Z5068,Z7586,Z360⟩,⟨Z1369,Z5780,Z1369,Z1369⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z6692 u122 122),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3105,(R (R Z7187 u10 10) u74 74),Z3105,Z3105⟩⟩,⟨⟨Z651,Z5321,Z651,Z651⟩,⟨Z1500,(R Z6024 u68 68),Z1500,Z1500⟩,⟨(R u48 Z2254 48),(R (R Z6788 u68 68) u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3433,(R (R (R Z7267 u10 10) u74 74) u118 118),Z3433,Z3433⟩⟩,⟨⟨(R (R Z985 u81 81) u115 115),Z5436,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨(R u96 Z1645 96),(R Z6237 u82 82),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2386 112),(R (R Z6884 u10 10) u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3830,(R Z7364 u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4970,(R (R Z7516 u82 82) u116 116),(R u65 Z226 65)⟩,⟨Z1199,Z5668,Z1199,Z1199⟩,⟨Z1992,Z6460,Z1992,Z1992⟩,⟨Z2843,(R Z7054 u82 82),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z449 65),Z5196,Z7636,(R u65 Z449 65)⟩,⟨Z1400,Z5826,Z1400,Z1400⟩,⟨(R (R Z2161 u10 10) u34 34),(R (R Z6726 u68 68) u118 118),(R (R Z2161 u10 10) u34 34),(R (R Z2161 u10 10) u34 34)⟩,⟨(R (R Z3157 u117 117) u121 121),(R (R (R Z7207 u10 10) u74 74) u82 82),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨(R Z693 u10 10),Z5363,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1517,Z6096,Z1517,Z1517⟩,⟨Z2300,(R Z6807 u68 68),Z2300,Z2300⟩,⟨Z3467,(R (R (R Z7283 u10 10) u74 74) u118 118),Z3467,Z3467⟩⟩,⟨⟨(R (R Z1040 u68 68) u116 116),Z5462,(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,⟨(R u114 (R u98 Z1752 98) 114),Z6308,(R u114 (R u98 Z1752 98) 114),(R u114 (R u98 Z1752 98) 114)⟩,⟨(R u48 Z2411 48),(R (R Z6913 u10 10) u74 74),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3884,Z7394,Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z293,Z4993,(R (R Z7541 u82 82) u118 118),Z293⟩,⟨(R u96 Z1245 96),Z5705,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2020,Z6528,Z2020,Z2020⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R Z7089 u82 82) u116 116),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z555,Z5231,(R Z7702 u122 122),Z555⟩,⟨(R u32 Z1420 32),Z5856,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2206,(R (R (R Z6749 u10 10) u68 68) u74 74),Z2206,Z2206⟩,⟨Z3234,(R (R (R Z7224 u10 10) u74 74) u122 122),Z3234,Z3234⟩⟩,⟨⟨Z748,Z5391,Z748,Z748⟩,⟨(R u96 Z1556 96),(R Z6160 u122 122),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2328,(R Z6830 u68 68),Z2328,Z2328⟩,⟨Z3614,(R Z7309 u82 82),Z3614,Z3614⟩⟩,⟨⟨Z1099,Z5495,Z1099,Z1099⟩,⟨(R (R Z1817 u97 97) u115 115),(R Z6352 u82 82),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨(R u48 Z2463 48),(R Z6948 u82 82),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z4812,(R Z7417 u116 116),Z4812,Z4812⟩⟩⟩,⟨⟨⟨Z334,Z5019,(R (R Z7557 u82 82) u118 118),Z334⟩,⟨Z1307,Z5743,Z1307,Z1307⟩,⟨(R u48 Z2047 48),(R Z6632 u116 116),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z3050 u115 115),(R Z7139 u116 116),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R Z616 u68 68),Z5283,(R Z7807 u116 116),(R Z616 u68 68)⟩,⟨Z1463,(R Z5960 u68 68),Z1463,Z1463⟩,⟨Z2231,(R Z6767 u68 68),Z2231,Z2231⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R (R Z7242 u10 10) u74 74) u116 116),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5414,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1600 96),(R (R Z6203 u10 10) u74 74),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2346,(R (R Z6860 u68 68) u122 122),Z2346,Z2346⟩,⟨Z3707,(R Z7327 u118 118),Z3707,Z3707⟩⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z5543,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z6385 u82 82),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2648,Z6980,Z2648,Z2648⟩,⟨Z4928,Z7470,Z4928,Z4928⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z4948,(R Z7503 u82 82),(R u65 Z130 65)⟩,⟨Z1186,Z5643,Z1186,Z1186⟩,⟨Z1959,(R Z6426 u116 116),Z1959,Z1959⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z7039 u10 10) u74 74) u82 82),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z377,Z5091,(R Z7600 u118 118),Z377⟩,⟨Z1375,Z5792,Z1375,Z1375⟩,⟨Z2113,(R Z6708 u122 122),Z2113,Z2113⟩,⟨Z3121,(R (R Z7193 u10 10) u74 74),Z3121,Z3121⟩⟩,⟨⟨Z656,Z5330,Z656,Z656⟩,⟨Z1504,Z6032,Z1504,Z1504⟩,⟨(R u48 Z2261 48),(R (R Z6794 u68 68) u82 82),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3439,(R (R Z7271 u10 10) u74 74),Z3439,Z3439⟩⟩,⟨⟨Z992,Z5440,Z992,Z992⟩,⟨(R u96 Z1649 96),Z6260,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2390 112),Z6897,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3860,Z7375,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4974,(R Z7520 u82 82),(R u65 Z233 65)⟩,⟨(R u32 Z1210 32),Z5681,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2002,(R Z6476 u118 118),Z2002,Z2002⟩,⟨Z2876,(R Z7062 u116 116),Z2876,Z2876⟩⟩,⟨⟨Z512,Z5208,(R Z7664 u122 122),Z512⟩,⟨Z1404,Z5830,Z1404,Z1404⟩,⟨(R (R Z2185 u74 74) u122 122),(R Z6730 u68 68),(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨Z3182,(R (R (R Z7211 u10 10) u74 74) u82 82),Z3182,Z3182⟩⟩,⟨⟨Z705,Z5370,Z705,Z705⟩,⟨(R u32 Z1521 32),Z6112,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2308,(R Z6814 u68 68),Z2308,Z2308⟩,⟨Z3533,(R (R Z7289 u10 10) u74 74),Z3533,Z3533⟩⟩,⟨⟨(R (R (R Z1064 u17 17) u53 53) u149 149),Z5469,(R (R (R Z1064 u17 17) u53 53) u149 149),(R (R (R Z1064 u17 17) u53 53) u149 149)⟩,⟨Z1770,Z6322,Z1770,Z1770⟩,⟨(R u112 Z2431 112),(R Z6918 u82 82),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z4769,(R Z7402 u82 82),Z4769,Z4769⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4997,(R Z7545 u82 82),(R Z298 u66 66)⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5713,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2026,(R Z6580 u116 116),Z2026,Z2026⟩,⟨Z3009,(R Z7093 u82 82),Z3009,Z3009⟩⟩,⟨⟨Z560,Z5245,Z7708,Z560⟩,⟨(R u32 Z1431 32),Z5861,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2214,(R (R (R Z6753 u10 10) u68 68) u74 74),Z2214,Z2214⟩,⟨Z3249,(R (R Z7229 u10 10) u74 74),Z3249,Z3249⟩⟩,⟨⟨Z767,Z5395,Z767,Z767⟩,⟨(R u96 Z1560 96),(R (R Z6176 u10 10) u74 74),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2333,(R Z6835 u68 68),Z2333,Z2333⟩,⟨Z3618,(R (R Z7314 u82 82) u116 116),Z3618,Z3618⟩⟩,⟨⟨Z1105,Z5501,Z1105,Z1105⟩,⟨Z1828,(R Z6359 u82 82),Z1828,Z1828⟩,⟨(R u112 Z2474 112),(R (R Z6954 u82 82) u118 118),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z4904,Z7421,Z4904,Z4904⟩⟩⟩,⟨⟨⟨Z342,Z5031,(R Z7562 u82 82),Z342⟩,⟨Z1316,Z5748,Z1316,Z1316⟩,⟨(R u112 Z2061 112),(R Z6644 u122 122),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3056,(R (R (R Z7174 u10 10) u74 74) u82 82),Z3056,Z3056⟩⟩,⟨⟨Z622,Z5291,(R Z7816 u122 122),Z622⟩,⟨Z1474,(R Z5967 u68 68),Z1474,Z1474⟩,⟨Z2236,(R Z6772 u68 68),Z2236,Z2236⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7246 u10 10) u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u2 Z900 2),Z5418,(R u2 Z900 2),(R u2 Z900 2)⟩,⟨(R u96 Z1604 96),(R (R (R Z6210 u10 10) u74 74) u116 116),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2350 48),(R (R Z6864 u68 68) u118 118),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3719,Z7332,Z3719,Z3719⟩⟩,⟨⟨Z1152,Z5561,Z1152,Z1152⟩,⟨Z1912,(R (R Z6390 u82 82) u122 122),Z1912,Z1912⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z6990,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,⟨Z4932,(R Z7475 u116 116),Z4932,Z4932⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4937,(R Z7490 u82 82),(R u65 Z28 65)⟩,⟨Z1164,Z5574,Z1164,Z1164⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z6398 u82 82),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),Z7015,(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z348,Z5042,Z7569,Z348⟩,⟨(R (R Z1355 u82 82) u122 122),Z5765,(R (R Z1355 u82 82) u122 122),(R (R Z1355 u82 82) u122 122)⟩,⟨(R u112 Z2071 112),(R (R Z6664 u116 116) u122 122),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3078,(R (R Z7180 u10 10) u74 74),Z3078,Z3078⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5305,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨Z1485,(R Z5996 u68 68),Z1485,Z1485⟩,⟨Z2241,(R Z6777 u68 68),Z2241,Z2241⟩,⟨Z3337,(R (R (R Z7260 u10 10) u74 74) u118 118),Z3337,Z3337⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5428,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1624,(R (R Z6220 u10 10) u74 74),Z1624,Z1624⟩,⟨(R u48 Z2362 48),(R (R Z6870 u68 68) u116 116),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3759,Z7341,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u2 Z156 2),Z4953,(R Z7508 u82 82),(R u2 Z156 2)⟩,⟨Z1192,Z5650,Z1192,Z1192⟩,⟨Z1980,Z6435,Z1980,Z1980⟩,⟨(R (R Z2834 u115 115) u117 117),(R (R Z7045 u10 10) u74 74),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨(R Z401 u68 68),Z5144,(R Z7612 u116 116),(R Z401 u68 68)⟩,⟨Z1381,Z5811,Z1381,Z1381⟩,⟨(R (R Z2133 u97 97) u121 121),(R Z6716 u68 68),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨Z3134,(R (R Z7198 u10 10) u74 74),Z3134,Z3134⟩⟩,⟨⟨Z666,Z5348,Z666,Z666⟩,⟨Z1510,(R Z6045 u82 82),Z1510,Z1510⟩,⟨(R u112 Z2279 112),(R (R (R Z6800 u68 68) u82 82) u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3456,(R (R Z7276 u10 10) u74 74),Z3456,Z3456⟩⟩,⟨⟨Z1004,Z5454,Z1004,Z1004⟩,⟨(R u96 Z1654 96),Z6280,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2404 48),(R (R Z6905 u10 10) u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3875,Z7382,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u2 Z260 2),Z4979,(R (R Z7534 u82 82) u118 118),(R u2 Z260 2)⟩,⟨(R u96 Z1232 96),Z5694,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2013,Z6500,Z2013,Z2013⟩,⟨(R (R Z2892 u116 116) u118 118),(R Z7076 u116 116),(R (R Z2892 u116 116) u118 118),(R (R Z2892 u116 116) u118 118)⟩⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z5215,(R Z7680 u118 118),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨Z1409,Z5837,Z1409,Z1409⟩,⟨Z2197,(R Z6735 u68 68),Z2197,Z2197⟩,⟨(R Z3208 u118 118),(R (R Z7216 u10 10) u74 74),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z721,Z5376,Z721,Z721⟩,⟨(R u32 Z1532 32),Z6128,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2314,(R Z6821 u68 68),Z2314,Z2314⟩,⟨Z3566,Z7294,Z3566,Z3566⟩⟩,⟨⟨Z1082,Z5477,Z1082,Z1082⟩,⟨Z1796,Z6336,Z1796,Z1796⟩,⟨(R u112 Z2436 112),Z6928,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z4802,(R Z7407 u82 82),Z4802,Z4802⟩⟩⟩,⟨⟨⟨Z310,Z5004,(R Z7550 u82 82),Z310⟩,⟨Z1286,Z5729,Z1286,Z1286⟩,⟨(R u48 Z2032 48),Z6604,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z7100,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R Z587 u10 10),Z5265,(R Z7719 u116 116),(R Z587 u10 10)⟩,⟨(R u96 Z1446 96),Z5869,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2224,(R (R (R (R Z6759 u10 10) u68 68) u74 74) u118 118),Z2224,Z2224⟩,⟨Z3260,(R (R Z7234 u10 10) u74 74),Z3260,Z3260⟩⟩,⟨⟨Z775,Z5407,Z775,Z775⟩,⟨(R u32 Z1575 32),(R (R Z6181 u10 10) u74 74),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2339,(R (R Z6851 u68 68) u118 118),Z2339,Z2339⟩,⟨Z3654,(R Z7319 u82 82),Z3654,Z3654⟩⟩,⟨⟨Z1124,Z5506,Z1124,Z1124⟩,⟨(R u98 Z1845 98),(R Z6372 u82 82),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u112 Z2481 112),Z6960,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z4921,Z7432,Z4921,Z4921⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z4941,(R (R Z7495 u82 82) u116 116),(R u2 (R u1 Z41 1) 2)⟩,⟨Z1173,Z5582,Z1173,Z1173⟩,⟨Z1934,Z6405,Z1934,Z1934⟩,⟨Z2787,(R Z7019 u122 122),Z2787,Z2787⟩⟩,⟨⟨Z353,Z5058,(R Z7582 u116 116),Z353⟩,⟨Z1360,Z5776,Z1360,Z1360⟩,⟨Z2079,(R (R Z6680 u118 118) u122 122),Z2079,Z2079⟩,⟨(R Z3101 u122 122),(R (R Z7184 u10 10) u74 74),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z647,Z5309,Z647,Z647⟩,⟨Z1497,(R (R Z6012 u68 68) u118 118),Z1497,Z1497⟩,⟨(R u48 Z2248 48),(R Z6781 u68 68),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3395,(R (R Z7264 u10 10) u74 74),Z3395,Z3395⟩⟩,⟨⟨Z970,Z5433,Z970,Z970⟩,⟨(R u32 Z1642 32),(R (R (R Z6224 u10 10) u74 74) u122 122),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2377 112),(R Z6879 u68 68),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3763,Z7349,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z161,Z4967,(R Z7513 u82 82),Z161⟩,⟨Z1196,Z5660,Z1196,Z1196⟩,⟨Z1989,Z6444,Z1989,Z1989⟩,⟨(R (R Z2839 u115 115) u117 117),(R (R Z7049 u10 10) u74 74),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨(R u65 Z443 65),Z5193,(R Z7630 u122 122),(R u65 Z443 65)⟩,⟨Z1395,Z5823,Z1395,Z1395⟩,⟨Z2139,(R Z6723 u68 68),Z2139,Z2139⟩,⟨(R (R Z3153 u117 117) u121 121),(R (R (R Z7203 u10 10) u74 74) u82 82),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z670,Z5359,Z670,Z670⟩,⟨Z1514,(R Z6080 u116 116),Z1514,Z1514⟩,⟨(R u112 Z2286 112),(R (R Z6804 u68 68) u82 82),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3463,(R (R (R (R Z7280 u10 10) u74 74) u116 116) u122 122),Z3463,Z3463⟩⟩,⟨⟨(R (R Z1037 u82 82) u116 116),Z5459,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R u96 Z1658 96),(R Z6296 u82 82),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2408 48),(R (R Z6910 u10 10) u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3880,(R Z7390 u118 118),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z267,Z4990,(R Z7538 u82 82),Z267⟩,⟨(R u96 Z1241 96),Z5700,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2017,(R Z6516 u118 118),Z2017,Z2017⟩,⟨Z2965,(R Z7086 u82 82),Z2965,Z2965⟩⟩,⟨⟨Z550,Z5220,Z7687,Z550⟩,⟨Z1413,Z5853,Z1413,Z1413⟩,⟨Z2203,(R Z6744 u68 68),Z2203,Z2203⟩,⟨Z3228,(R (R (R Z7221 u10 10) u74 74) u116 116),Z3228,Z3228⟩⟩,⟨⟨Z741,Z5381,Z741,Z741⟩,⟨(R u96 Z1547 96),(R Z6148 u116 116),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2319,(R (R Z6826 u68 68) u122 122),Z2319,Z2319⟩,⟨Z3593,Z7305,Z3593,Z3593⟩⟩,⟨⟨(R (R Z1094 u81 81) u117 117),Z5486,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z6349 u82 82),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u48 Z2459 48),(R Z6941 u118 118),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z4809,Z7412,Z4809,Z4809⟩⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z5014,(R (R (R Z7554 u82 82) u116 116) u122 122),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R (R Z1304 u81 81) u121 121),Z5740,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨(R u48 Z2041 48),(R Z6620 u122 122),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z3047 u115 115) u121 121),Z7110,(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z5278,Z7728,(R (R Z612 u68 68) u74 74)⟩,⟨(R u96 Z1456 96),(R Z5934 u118 118),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2228,(R (R (R Z6763 u10 10) u68 68) u74 74),Z2228,Z2228⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7239 u10 10) u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5411,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1581 32),(R (R Z6200 u10 10) u74 74),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2343,(R Z6856 u68 68),Z2343,Z2343⟩,⟨Z3677,Z7324,Z3677,Z3677⟩⟩,⟨⟨(R (R Z1144 u82 82) u118 118),Z5526,(R (R Z1144 u82 82) u118 118),(R (R Z1144 u82 82) u118 118)⟩,⟨Z1873,(R (R Z6377 u82 82) u116 116),Z1873,Z1873⟩,⟨Z2645,Z6969,Z2645,Z2645⟩,⟨Z4925,(R Z7458 u122 122),Z4925,Z4925⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4945,(R Z7499 u82 82),(R u65 Z127 65)⟩,⟨Z1181,Z5627,Z1181,Z1181⟩,⟨Z1954,Z6421,Z1954,Z1954⟩,⟨Z2807,Z7036,Z2807,Z2807⟩⟩,⟨⟨Z365,Z5072,Z7587,Z365⟩,⟨Z1372,Z5784,Z1372,Z1372⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z6696,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3108,(R (R (R Z7188 u10 10) u74 74) u82 82),Z3108,Z3108⟩⟩,⟨⟨Z652,Z5323,Z652,Z652⟩,⟨Z1501,(R Z6028 u68 68),Z1501,Z1501⟩,⟨(R u48 Z2255 48),(R (R Z6790 u68 68) u122 122),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3434,(R (R Z7268 u10 10) u74 74),Z3434,Z3434⟩⟩,⟨⟨(R (R Z986 u81 81) u115 115),Z5437,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨(R u96 Z1646 96),Z6244,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2387 112),Z6894,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3831,Z7366,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4971,(R (R Z7517 u82 82) u118 118),(R u65 Z227 65)⟩,⟨Z1200,Z5669,Z1200,Z1200⟩,⟨Z1993,Z6464,Z1993,Z1993⟩,⟨Z2852,Z7056,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z450 65),Z5197,(R Z7661 u116 116),(R u65 Z450 65)⟩,⟨Z1401,Z5827,Z1401,Z1401⟩,⟨(R (R Z2162 u10 10) u34 34),(R Z6727 u68 68),(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,⟨Z3158,(R (R (R Z7208 u10 10) u74 74) u82 82),Z3158,Z3158⟩⟩,⟨⟨(R Z694 u10 10),Z5365,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1518,Z6100,Z1518,Z1518⟩,⟨Z2304,(R Z6811 u68 68),Z2304,Z2304⟩,⟨Z3510,(R (R (R (R Z7284 u10 10) u74 74) u118 118) u122 122),Z3510,Z3510⟩⟩,⟨⟨(R (R (R Z1041 u68 68) u82 82) u116 116),Z5463,(R (R (R Z1041 u68 68) u82 82) u116 116),(R (R (R Z1041 u68 68) u82 82) u116 116)⟩,⟨(R u114 (R u98 Z1755 98) 114),Z6315,(R u114 (R u98 Z1755 98) 114),(R u114 (R u98 Z1755 98) 114)⟩,⟨(R u112 Z2428 112),(R (R (R Z6914 u10 10) u74 74) u122 122),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3885,(R Z7398 u82 82),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4994,(R Z7542 u82 82),(R Z294 u66 66)⟩,⟨(R u96 Z1247 96),Z5706,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2022,Z6532,Z2022,Z2022⟩,⟨Z2999,(R (R Z7090 u82 82) u118 118),Z2999,Z2999⟩⟩,⟨⟨Z557,Z5233,Z7705,Z557⟩,⟨(R u32 Z1424 32),Z5857,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2208,(R (R (R (R Z6750 u10 10) u68 68) u74 74) u82 82),Z2208,Z2208⟩,⟨Z3235,(R (R Z7225 u10 10) u74 74),Z3235,Z3235⟩⟩,⟨⟨Z749,Z5392,Z749,Z749⟩,⟨(R u96 Z1557 96),Z6164,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2329,(R Z6831 u68 68),Z2329,Z2329⟩,⟨Z3615,(R Z7311 u82 82),Z3615,Z3615⟩⟩,⟨⟨Z1101,Z5496,Z1101,Z1101⟩,⟨Z1818,(R Z6355 u82 82),Z1818,Z1818⟩,⟨(R u48 Z2471 48),(R Z6950 u82 82),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z4836,(R Z7418 u118 118),Z4836,Z4836⟩⟩⟩,⟨⟨⟨Z335,Z5020,(R (R Z7559 u82 82) u118 118),Z335⟩,⟨Z1309,Z5744,Z1309,Z1309⟩,⟨(R u48 Z2048 48),(R Z6636 u118 118),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z3051 u115 115) u121 121),(R Z7152 u116 116),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨(R (R Z617 u68 68) u74 74),Z5286,(R Z7810 u118 118),(R (R Z617 u68 68) u74 74)⟩,⟨Z1466,(R (R (R Z5962 u10 10) u68 68) u74 74),Z1466,Z1466⟩,⟨Z2232,(R Z6768 u68 68),Z2232,Z2232⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R Z7243 u10 10) u74 74) u118 118),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5415,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1601 96),(R (R Z6204 u10 10) u74 74),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2347,(R Z6861 u68 68),Z2347,Z2347⟩,⟨Z3708,Z7328,Z3708,Z3708⟩⟩,⟨⟨Z1148,Z5547,Z1148,Z1148⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R Z6387 u82 82),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z6984,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,⟨Z4929,(R Z7471 u122 122),Z4929,Z4929⟩⟩⟩⟩,⟨⟨⟨⟨(R Z139 u68 68),Z4949,(R Z7504 u82 82),(R Z139 u68 68)⟩,⟨Z1187,Z5646,Z1187,Z1187⟩,⟨(R u98 Z1963 98),(R Z6427 u116 116),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R Z7040 u10 10) u74 74),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z378,Z5094,Z7601,Z378⟩,⟨Z1376,Z5794,Z1376,Z1376⟩,⟨Z2116,Z6712,Z2116,Z2116⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R Z7194 u10 10) u74 74),(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z658,Z5332,Z658,Z658⟩,⟨Z1505,(R (R Z6035 u10 10) u74 74),Z1505,Z1505⟩,⟨(R u112 Z2269 112),(R (R Z6795 u68 68) u82 82),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3451,(R (R (R Z7272 u10 10) u74 74) u116 116),Z3451,Z3451⟩⟩,⟨⟨Z993,Z5441,Z993,Z993⟩,⟨(R u96 Z1650 96),Z6264,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2399,(R (R Z6901 u10 10) u74 74),Z2399,Z2399⟩,⟨Z3861,Z7376,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4975,(R Z7521 u82 82),(R u65 Z237 65)⟩,⟨(R u32 Z1212 32),Z5682,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2004,Z6480,Z2004,Z2004⟩,⟨(R (R Z2887 u116 116) u118 118),(R Z7065 u122 122),(R (R Z2887 u116 116) u118 118),(R (R Z2887 u116 116) u118 118)⟩⟩,⟨⟨Z519,Z5209,Z7665,Z519⟩,⟨Z1405,Z5831,Z1405,Z1405⟩,⟨Z2189,(R (R (R Z6731 u10 10) u68 68) u74 74),Z2189,Z2189⟩,⟨Z3194,(R (R (R (R Z7212 u10 10) u74 74) u82 82) u122 122),Z3194,Z3194⟩⟩,⟨⟨Z706,Z5371,Z706,Z706⟩,⟨(R u32 Z1522 32),(R Z6114 u82 82),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2309,(R (R Z6815 u68 68) u122 122),Z2309,Z2309⟩,⟨Z3536,(R (R (R Z7290 u10 10) u74 74) u122 122),Z3536,Z3536⟩⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z5470,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),Z6324,(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,⟨(R u112 Z2432 112),Z6920,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z4775,(R Z7403 u82 82),Z4775,Z4775⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4999,(R (R Z7546 u82 82) u116 116),(R Z299 u66 66)⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5721,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2027,(R Z6584 u118 118),Z2027,Z2027⟩,⟨Z3018,(R Z7094 u82 82),Z3018,Z3018⟩⟩,⟨⟨Z561,Z5258,(R Z7709 u122 122),Z561⟩,⟨(R u32 Z1432 32),Z5863,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2217,(R (R (R Z6755 u10 10) u68 68) u74 74),Z2217,Z2217⟩,⟨Z3251,(R (R Z7230 u10 10) u74 74),Z3251,Z3251⟩⟩,⟨⟨Z771,Z5396,Z771,Z771⟩,⟨(R u96 Z1561 96),(R (R (R Z6177 u10 10) u74 74) u82 82),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2334,(R Z6837 u68 68),Z2334,Z2334⟩,⟨Z3619,(R (R Z7315 u82 82) u118 118),Z3619,Z3619⟩⟩,⟨⟨Z1113,Z5502,Z1113,Z1113⟩,⟨(R Z1839 u34 34),(R Z6360 u82 82),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u112 Z2475 112),(R Z6955 u82 82),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z4905,Z7427,Z4905,Z4905⟩⟩⟩,⟨⟨⟨Z344,Z5033,(R Z7563 u82 82),Z344⟩,⟨(R Z1328 u10 10),Z5750,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u112 Z2064 112),Z6648,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3060,(R (R Z7175 u10 10) u74 74),Z3060,Z3060⟩⟩,⟨⟨Z628,Z5298,(R Z7819 u116 116),Z628⟩,⟨Z1477,(R Z5977 u68 68),Z1477,Z1477⟩,⟨Z2237,(R (R Z6773 u68 68) u116 116),Z2237,Z2237⟩,⟨Z3329,(R (R Z7247 u10 10) u74 74),Z3329,Z3329⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5420,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1605 96),(R (R (R Z6212 u10 10) u74 74) u116 116),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2352 48),(R (R Z6866 u68 68) u122 122),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3733,Z7334,Z3733,Z3733⟩⟩,⟨⟨Z1159,Z5562,Z1159,Z1159⟩,⟨(R (R Z1918 u97 97) u117 117),(R (R Z6391 u82 82) u122 122),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2748,Z7002,Z2748,Z2748⟩,⟨Z4933,(R Z7483 u122 122),Z4933,Z4933⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4938,(R Z7492 u82 82),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z1167,Z5576,Z1167,Z1167⟩,⟨Z1924,(R Z6400 u82 82),Z1924,Z1924⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),(R Z7016 u116 116),(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z349,Z5044,Z7570,Z349⟩,⟨(R (R (R Z1357 u74 74) u82 82) u122 122),Z5766,(R (R (R Z1357 u74 74) u82 82) u122 122),(R (R (R Z1357 u74 74) u82 82) u122 122)⟩,⟨(R u112 Z2073 112),(R Z6668 u116 116),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3088,(R (R Z7181 u10 10) u74 74),Z3088,Z3088⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5306,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨Z1486,(R Z5997 u68 68),Z1486,Z1486⟩,⟨Z2242,(R Z6778 u68 68),Z2242,Z2242⟩,⟨Z3338,(R (R Z7261 u10 10) u74 74),Z3338,Z3338⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5430,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u32 Z1634 32),(R (R (R Z6221 u10 10) u74 74) u122 122),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2363 48),(R (R Z6872 u68 68) u116 116),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3760,Z7342,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u2 Z157 2),Z4958,(R (R Z7509 u82 82) u122 122),(R u2 Z157 2)⟩,⟨Z1193,Z5657,Z1193,Z1193⟩,⟨Z1981,Z6436,Z1981,Z1981⟩,⟨(R (R Z2835 u115 115) u117 117),(R (R Z7046 u10 10) u74 74),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨Z403,Z5146,Z7614,Z403⟩,⟨Z1388,Z5812,Z1388,Z1388⟩,⟨(R (R Z2134 u97 97) u121 121),(R (R Z6717 u68 68) u82 82),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨Z3135,(R (R (R Z7199 u10 10) u74 74) u122 122),Z3135,Z3135⟩⟩,⟨⟨Z667,Z5350,Z667,Z667⟩,⟨Z1511,(R Z6046 u82 82),Z1511,Z1511⟩,⟨(R u112 Z2280 112),(R (R (R Z6801 u68 68) u82 82) u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3458,(R (R Z7277 u10 10) u74 74),Z3458,Z3458⟩⟩,⟨⟨Z1005,Z5455,Z1005,Z1005⟩,⟨(R u96 Z1655 96),(R Z6284 u122 122),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2405 48),(R (R Z6906 u10 10) u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3876,(R Z7384 u116 116),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z261,Z4981,(R Z7535 u82 82),Z261⟩,⟨(R u96 Z1235 96),Z5695,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2014,Z6504,Z2014,Z2014⟩,⟨Z2958,(R Z7082 u82 82),Z2958,Z2958⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z5217,(R Z7682 u122 122),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨Z1410,Z5843,Z1410,Z1410⟩,⟨Z2198,(R Z6737 u68 68),Z2198,Z2198⟩,⟨(R (R Z3210 u118 118) u122 122),(R (R Z7218 u10 10) u74 74),(R (R Z3210 u118 118) u122 122),(R (R Z3210 u118 118) u122 122)⟩⟩,⟨⟨(R Z723 u74 74),Z5377,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1534 32),Z6136,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2315,(R Z6822 u68 68),Z2315,Z2315⟩,⟨Z3578,Z7295,Z3578,Z3578⟩⟩,⟨⟨(R (R Z1090 u81 81) u117 117),Z5478,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨Z1798,(R Z6340 u122 122),Z1798,Z1798⟩,⟨(R u112 Z2437 112),(R Z6932 u82 82),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z4803,(R (R Z7408 u82 82) u122 122),Z4803,Z4803⟩⟩⟩,⟨⟨⟨Z320,Z5006,(R Z7551 u82 82),Z320⟩,⟨Z1292,Z5730,Z1292,Z1292⟩,⟨(R u48 Z2035 48),(R Z6608 u116 116),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3031,(R Z7101 u116 116),Z3031,Z3031⟩⟩,⟨⟨(R Z588 u10 10),Z5266,(R Z7721 u116 116),(R Z588 u10 10)⟩,⟨(R u96 Z1450 96),Z5870,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2225,(R (R (R Z6760 u10 10) u68 68) u74 74),Z2225,Z2225⟩,⟨Z3261,(R (R (R Z7235 u10 10) u74 74) u122 122),Z3261,Z3261⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5408,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1576 32),(R (R Z6185 u10 10) u74 74),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2340,(R Z6852 u68 68),Z2340,Z2340⟩,⟨Z3656,Z7320,Z3656,Z3656⟩⟩,⟨⟨Z1129,Z5508,Z1129,Z1129⟩,⟨(R u98 Z1846 98),(R Z6373 u82 82),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u112 Z2482 112),Z6964,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z4922,Z7437,Z4922,Z4922⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u2 Z61 2) u10 10) u34 34),Z4942,(R (R Z7496 u82 82) u118 118),(R (R (R u2 Z61 2) u10 10) u34 34)⟩,⟨Z1175,Z5585,Z1175,Z1175⟩,⟨(R Z1946 u34 34),Z6408,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2795,(R (R Z7022 u116 116) u118 118),Z2795,Z2795⟩⟩,⟨⟨Z354,Z5060,(R Z7583 u118 118),Z354⟩,⟨Z1363,Z5778,Z1363,Z1363⟩,⟨Z2083,(R Z6684 u118 118),Z2083,Z2083⟩,⟨(R Z3103 u116 116),(R (R (R Z7185 u10 10) u74 74) u122 122),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z648,Z5312,Z648,Z648⟩,⟨Z1498,(R Z6016 u68 68),Z1498,Z1498⟩,⟨(R u48 Z2249 48),(R Z6784 u68 68),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3399,(R (R Z7265 u10 10) u74 74),Z3399,Z3399⟩⟩,⟨⟨Z979,Z5434,Z979,Z979⟩,⟨(R u96 Z1643 96),(R (R Z6228 u10 10) u74 74),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2378 112),(R (R Z6882 u68 68) u122 122),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3764,Z7351,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4968,(R Z7514 u82 82),(R u65 Z221 65)⟩,⟨Z1197,Z5661,Z1197,Z1197⟩,⟨Z1990,Z6448,Z1990,Z1990⟩,⟨Z2840,(R (R (R Z7050 u10 10) u74 74) u122 122),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z446 65),Z5194,(R Z7631 u122 122),(R u65 Z446 65)⟩,⟨Z1396,Z5824,Z1396,Z1396⟩,⟨Z2142,(R Z6724 u68 68),Z2142,Z2142⟩,⟨(R Z3155 u117 117),(R (R (R Z7204 u10 10) u74 74) u82 82),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z671,Z5360,Z671,Z671⟩,⟨Z1515,(R Z6084 u118 118),Z1515,Z1515⟩,⟨(R u112 Z2287 112),(R (R Z6805 u68 68) u82 82),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3464,(R (R (R Z7281 u10 10) u74 74) u116 116),Z3464,Z3464⟩⟩,⟨⟨(R (R (R Z1038 u68 68) u82 82) u116 116),Z5460,(R (R (R Z1038 u68 68) u82 82) u116 116),(R (R (R Z1038 u68 68) u82 82) u116 116)⟩,⟨(R u98 Z1749 98),Z6300,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u48 Z2409 48),(R (R (R Z6911 u10 10) u74 74) u116 116),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3881,(R Z7392 u122 122),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z282,Z4991,(R Z7539 u82 82),Z282⟩,⟨(R u96 Z1242 96),Z5702,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2018,Z6520,Z2018,Z2018⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R Z7087 u82 82),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z551,Z5221,(R Z7699 u116 116),Z551⟩,⟨(R u32 Z1414 32),Z5854,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2204,(R (R Z6745 u68 68) u122 122),Z2204,Z2204⟩,⟨Z3229,(R (R (R Z7222 u10 10) u74 74) u118 118),Z3229,Z3229⟩⟩,⟨⟨Z742,Z5386,Z742,Z742⟩,⟨(R u96 Z1548 96),(R Z6152 u118 118),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2326,(R Z6827 u68 68),Z2326,Z2326⟩,⟨Z3595,(R Z7307 u82 82),Z3595,Z3595⟩⟩,⟨⟨Z1095,Z5487,Z1095,Z1095⟩,⟨(R (R Z1814 u97 97) u115 115),(R Z6350 u82 82),(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨(R u48 Z2460 48),(R Z6946 u82 82),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z4810,Z7414,Z4810,Z4810⟩⟩⟩,⟨⟨⟨Z328,Z5015,(R (R Z7555 u82 82) u116 116),Z328⟩,⟨(R (R Z1305 u81 81) u121 121),Z5741,(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨(R u48 Z2044 48),Z6624,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z3048 u121 121),Z7121,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R (R Z613 u68 68) u74 74),Z5280,Z7732,(R (R Z613 u68 68) u74 74)⟩,⟨(R u96 Z1457 96),(R Z5953 u68 68),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2229,(R (R Z6765 u68 68) u82 82),Z2229,Z2229⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7240 u10 10) u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5412,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1582 32),(R (R Z6201 u10 10) u74 74),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2344,(R (R Z6857 u68 68) u116 116),Z2344,Z2344⟩,⟨Z3679,Z7325,Z3679,Z3679⟩⟩,⟨⟨(R Z1145 u118 118),Z5529,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R Z6380 u82 82) u116 116),(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨Z2646,Z6971,Z2646,Z2646⟩,⟨Z4926,(R Z7468 u116 116),Z4926,Z4926⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z4946,(R Z7500 u82 82),(R u65 Z128 65)⟩,⟨Z1184,Z5628,Z1184,Z1184⟩,⟨(R u98 Z1955 98),Z6424,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R Z7037 u10 10) u74 74),(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z366,Z5078,Z7598,Z366⟩,⟨Z1373,Z5785,Z1373,Z1373⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z6700,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3109,(R (R Z7189 u10 10) u74 74),Z3109,Z3109⟩⟩,⟨⟨Z653,Z5324,Z653,Z653⟩,⟨Z1502,Z6029,Z1502,Z1502⟩,⟨(R u48 Z2259 48),(R Z6791 u68 68),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3436,(R (R (R Z7269 u10 10) u74 74) u122 122),Z3436,Z3436⟩⟩,⟨⟨(R (R Z988 u81 81) u115 115),Z5438,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨(R u96 Z1647 96),Z6248,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2388 112),(R Z6895 u116 116),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3858,(R Z7367 u122 122),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4972,(R Z7518 u82 82),(R u65 Z231 65)⟩,⟨(R u32 Z1206 32),Z5671,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1995,Z6468,Z1995,Z1995⟩,⟨Z2853,Z7057,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z452 65),Z5198,(R Z7662 u118 118),(R u65 Z452 65)⟩,⟨Z1402,Z5828,Z1402,Z1402⟩,⟨(R u98 Z2164 98),(R (R Z6728 u68 68) u122 122),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3163,(R (R (R (R Z7209 u10 10) u74 74) u82 82) u116 116),Z3163,Z3163⟩⟩,⟨⟨Z695,Z5368,Z695,Z695⟩,⟨Z1519,(R (R Z6102 u10 10) u74 74),Z1519,Z1519⟩,⟨Z2306,(R (R Z6812 u68 68) u116 116),Z2306,Z2306⟩,⟨Z3528,(R (R (R Z7287 u10 10) u74 74) u122 122),Z3528,Z3528⟩⟩,⟨⟨Z1042,Z5467,Z1042,Z1042⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z6316,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u112 Z2429 112),(R (R Z6915 u10 10) u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3886,(R Z7399 u82 82),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4995,(R (R Z7543 u82 82) u122 122),(R Z295 u66 66)⟩,⟨Z1254,Z5707,Z1254,Z1254⟩,⟨Z2024,Z6572,Z2024,Z2024⟩,⟨Z3005,(R Z7091 u82 82),Z3005,Z3005⟩⟩,⟨⟨Z558,Z5236,(R Z7706 u116 116),Z558⟩,⟨(R u32 Z1425 32),Z5858,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2209,(R (R (R Z6751 u10 10) u68 68) u74 74),Z2209,Z2209⟩,⟨Z3236,(R (R Z7226 u10 10) u74 74),Z3236,Z3236⟩⟩,⟨⟨Z761,Z5393,Z761,Z761⟩,⟨(R u96 Z1558 96),Z6168,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2331,(R (R Z6833 u68 68) u116 116),Z2331,Z2331⟩,⟨Z3616,(R Z7312 u82 82),Z3616,Z3616⟩⟩,⟨⟨Z1102,Z5497,Z1102,Z1102⟩,⟨Z1824,(R Z6356 u82 82),Z1824,Z1824⟩,⟨(R u112 Z2472 112),(R Z6952 u82 82),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z4848,Z7419,Z4848,Z4848⟩⟩⟩,⟨⟨⟨Z336,Z5029,(R (R Z7560 u82 82) u118 118),Z336⟩,⟨Z1311,Z5746,Z1311,Z1311⟩,⟨(R u48 Z2050 48),Z6637,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3052,(R Z7159 u116 116),Z3052,Z3052⟩⟩,⟨⟨Z618,Z5287,(R Z7812 u122 122),Z618⟩,⟨Z1471,(R (R (R Z5963 u10 10) u68 68) u74 74),Z1471,Z1471⟩,⟨Z2233,(R Z6770 u68 68),Z2233,Z2233⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7244 u10 10) u74 74),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u2 Z895 2),Z5416,(R u2 Z895 2),(R u2 Z895 2)⟩,⟨(R u96 Z1602 96),(R (R Z6205 u10 10) u74 74),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2348,(R Z6862 u68 68),Z2348,Z2348⟩,⟨Z3710,(R Z7329 u122 122),Z3710,Z3710⟩⟩,⟨⟨Z1149,Z5548,Z1149,Z1149⟩,⟨Z1899,(R Z6388 u82 82),Z1899,Z1899⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),Z6985,(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,⟨Z4930,Z7472,Z4930,Z4930⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 Z152 2),Z4950,(R Z7505 u82 82),(R u2 Z152 2)⟩,⟨Z1188,Z5647,Z1188,Z1188⟩,⟨(R u98 Z1968 98),(R Z6428 u116 116),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2822,(R (R Z7041 u10 10) u74 74),Z2822,Z2822⟩⟩,⟨⟨Z379,Z5101,Z7608,Z379⟩,⟨Z1378,Z5798,Z1378,Z1378⟩,⟨Z2122,(R Z6713 u68 68),Z2122,Z2122⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R Z7195 u10 10) u74 74),(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z660,Z5336,Z660,Z660⟩,⟨Z1507,(R (R Z6036 u10 10) u74 74),Z1507,Z1507⟩,⟨(R u112 Z2273 112),(R (R Z6797 u68 68) u82 82),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3452,(R (R (R Z7273 u10 10) u74 74) u118 118),Z3452,Z3452⟩⟩,⟨⟨Z996,Z5442,Z996,Z996⟩,⟨(R u96 Z1651 96),Z6268,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2401,(R (R Z6902 u10 10) u74 74),Z2401,Z2401⟩,⟨Z3862,(R Z7377 u116 116),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4976,(R Z7531 u82 82),(R u65 Z238 65)⟩,⟨(R u32 Z1219 32),Z5683,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2006,(R Z6484 u122 122),Z2006,Z2006⟩,⟨(R (R Z2888 u116 116) u118 118),Z7066,(R (R Z2888 u116 116) u118 118),(R (R Z2888 u116 116) u118 118)⟩⟩,⟨⟨Z522,Z5211,Z7666,Z522⟩,⟨Z1406,Z5832,Z1406,Z1406⟩,⟨Z2191,(R Z6732 u68 68),Z2191,Z2191⟩,⟨(R (R Z3205 u118 118) u122 122),(R (R (R Z7213 u10 10) u74 74) u82 82),(R (R Z3205 u118 118) u122 122),(R (R Z3205 u118 118) u122 122)⟩⟩,⟨⟨Z717,Z5372,Z717,Z717⟩,⟨(R u32 Z1523 32),(R Z6116 u82 82),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2310,(R Z6816 u68 68),Z2310,Z2310⟩,⟨Z3540,(R (R (R Z7291 u10 10) u74 74) u122 122),Z3540,Z3540⟩⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z5472,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R Z6328 u116 116),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2433 112),Z6925,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z4782,(R Z7404 u82 82),Z4782,Z4782⟩⟩⟩,⟨⟨⟨Z300,Z5000,(R (R Z7547 u82 82) u118 118),Z300⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5726,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2028,Z6588,Z2028,Z2028⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),Z7096,(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z562,Z5262,Z7711,Z562⟩,⟨(R u96 Z1440 96),Z5864,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2218,(R (R (R Z6756 u10 10) u68 68) u74 74),Z2218,Z2218⟩,⟨Z3252,(R (R Z7231 u10 10) u74 74),Z3252,Z3252⟩⟩,⟨⟨Z772,Z5399,Z772,Z772⟩,⟨Z1572,(R (R (R Z6178 u10 10) u74 74) u82 82),Z1572,Z1572⟩,⟨Z2335,(R Z6848 u68 68),Z2335,Z2335⟩,⟨Z3620,(R Z7316 u82 82),Z3620,Z3620⟩⟩,⟨⟨Z1114,Z5503,Z1114,Z1114⟩,⟨(R Z1840 u34 34),(R Z6365 u82 82),(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u112 Z2477 112),(R (R Z6956 u82 82) u122 122),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z4907,(R Z7428 u116 116),Z4907,Z4907⟩⟩⟩,⟨⟨⟨Z345,Z5034,(R (R Z7564 u82 82) u122 122),Z345⟩,⟨(R Z1330 u10 10),Z5751,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u112 Z2065 112),Z6652,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3061,(R (R Z7176 u10 10) u74 74),Z3061,Z3061⟩⟩,⟨⟨Z634,Z5300,(R (R Z7841 u116 116) u122 122),Z634⟩,⟨Z1479,(R Z5980 u68 68),Z1479,Z1479⟩,⟨Z2238,(R (R Z6774 u68 68) u118 118),Z2238,Z2238⟩,⟨Z3331,(R (R Z7257 u10 10) u74 74),Z3331,Z3331⟩⟩,⟨⟨Z936,Z5423,Z936,Z936⟩,⟨(R u96 Z1606 96),(R (R (R Z6213 u10 10) u74 74) u118 118),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2359 48),(R Z6867 u68 68),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3735,Z7335,Z3735,Z3735⟩⟩,⟨⟨Z1160,Z5563,Z1160,Z1160⟩,⟨(R Z1919 u97 97),(R (R Z6392 u82 82) u122 122),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2749,(R Z7003 u116 116),Z2749,Z2749⟩,⟨Z4934,Z7485,Z4934,Z4934⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34974 ok34974)
