import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s10485 : Store4 := (node (node (node (node (node (lf 90117) (lf 140203907735783) (lf 90117) (lf 90117)) (node (lf 29139809902597) (lf 3293467) (lf 29139809902597) (lf 29139809902597)) (node (lf 138001528610987) (lf 9127100424) (lf 138001528610987) (lf 138001528610987)) (node (lf 65426781003799) (lf 294938) (lf 65426781003799) (lf 65426781003799))) (node (node (lf 1630359) (lf 140204444672231) (lf 1630359) (lf 1630359)) (node (lf 101166882300040) (lf 3211591) (lf 101166882300040) (lf 101166882300040)) (node (lf 1564849) (lf 76972793561100) (lf 1564849) (lf 1564849)) (node (lf 138003542139091) (lf 16375513124) (lf 138003542139091) (lf 138003542139091))) (node (node (lf 9961593105864873598986) (lf 115457138711704186097745982) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 61026049777679) (lf 3457393) (lf 61026049777679) (lf 61026049777679)) (node (lf 1810637) (lf 78072305303566) (lf 1810637) (lf 1810637)) (node (lf 106390194915959185433296928) (lf 135251339690026) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 13745439023113) (lf 3260675) (lf 13745439023113) (lf 13745439023113)) (node (lf 103366442524820) (lf 2105380) (lf 103366442524820) (lf 103366442524820)) (node (lf 133055269994707) (lf 9932963860) (lf 133055269994707) (lf 133055269994707)) (node (lf 2056427) (lf 137453047332946) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2483101701) (lf 16175194289) (lf 2483101701) (lf 2483101701)) (node (lf 3020201989) (lf 3309863) (lf 3020201989) (lf 3020201989)) (node (lf 12685107381) (lf 108860778528776) (lf 12685107381) (lf 12685107381)) (node (lf 135804116164759) (lf 11408850980) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 9740205152083657170948) (lf 1153058410315055288) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1342104577880973322) (lf 3342663) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 1736904) (lf 9396092940) (lf 1736904) (lf 1736904)) (node (lf 137453719216338) (lf 1098993765584617508) (lf 137453719216338) (lf 137453719216338))) (node (node (lf 46732801187861) (lf 9445881518900173848766) (lf 46732801187861) (lf 46732801187861)) (node (lf 131403384971407) (lf 3309943) (lf 131403384971407) (lf 131403384971407)) (node (lf 61028331806791) (lf 134149948997646) (lf 61028331806791) (lf 61028331806791)) (node (lf 16242262246) (lf 852018) (lf 16242262246) (lf 16242262246))) (node (node (lf 50031738707979) (lf 3350935) (lf 50031738707979) (lf 50031738707979)) (node (lf 65424633258007) (lf 5460866824533992112136) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327135158293) (lf 10066624534) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846250155) (lf 16778215528) (lf 16846250155) (lf 16846250155)))) (node (node (node (lf 1171593) (lf 16443662547) (lf 1171593) (lf 1171593)) (node (lf 161631833489447) (lf 3260715) (lf 161631833489447) (lf 161631833489447)) (node (lf 12684992669) (lf 134149546344456) (lf 12684992669) (lf 12684992669)) (node (lf 14564384969) (lf 13288128548) (lf 14564384969) (lf 14564384969))) (node (node (lf 2885787659) (lf 9372081034555501134010) (lf 2885787659) (lf 2885787659)) (node (lf 24741897609229) (lf 3293523) (lf 24741897609229) (lf 24741897609229)) (node (lf 179226167279687) (lf 1098955282677825548) (lf 179226167279687) (lf 179226167279687)) (node (lf 14832853197) (lf 115459861659686) (lf 14832853197) (lf 14832853197))) (node (node (lf 116558702772373) (lf 2105597) (lf 116558702772373) (lf 116558702772373)) (node (lf 168228903354419) (lf 3416479) (lf 168228903354419) (lf 168228903354419)) (node (lf 14027432137) (lf 9224443971639603740686) (lf 14027432137) (lf 14027432137)) (node (lf 16577847527) (lf 16778215474) (lf 16577847527) (lf 16577847527))) (node (node (lf 15944730714125) (lf 3211535) (lf 15944730714125) (lf 15944730714125)) (node (lf 3825639465) (lf 78074452492296) (lf 3825639465) (lf 3825639465)) (node (lf 14295916693) (lf 108861718052886) (lf 14295916693) (lf 14295916693)) (node (lf 138554573144268) (lf 135256305746036) (lf 138554573144268) (lf 138554573144268)))) (node (node (node (lf 1237135) (lf 1135043461982863572) (lf 1237135) (lf 1237135)) (node (lf 26940786663461) (lf 3309875) (lf 26940786663461) (lf 26940786663461)) (node (lf 12819325111) (lf 666609713080860684) (lf 12819325111) (lf 12819325111)) (node (lf 1794139) (lf 1098987168514752548) (lf 1794139) (lf 1794139))) (node (node (lf 112711552966797) (lf 9445872513900345000124) (lf 112711552966797) (lf 112711552966797)) (node (lf 1433647) (lf 3408225) (lf 1433647) (lf 1433647)) (node (lf 13490512009) (lf 9529753614) (lf 13490512009) (lf 13490512009)) (node (lf 14832738461) (lf 115460130095146) (lf 14832738461) (lf 14832738461))) (node (node (lf 1237015) (lf 3195139) (lf 1237015) (lf 1237015)) (node (lf 29140480991253) (lf 8043744286519220420662) (lf 29140480991253) (lf 29140480991253)) (node (lf 185823237144659) (lf 9932406804) (lf 185823237144659) (lf 185823237144659)) (node (lf 16577781927) (lf 130855172161606) (lf 16577781927) (lf 16577781927))) (node (node (lf 1319069) (lf 3277079) (lf 1319069) (lf 1319069)) (node (lf 32439015923739) (lf 7748299118475156291592) (lf 32439015923739) (lf 32439015923739)) (node (lf 16443416725) (lf 134150485868566) (lf 16443416725) (lf 16443416725)) (lf 1957999)))) (node (node (node (node (lf 17314168836) (lf 9372022478413690945710) (lf 17314168836) (lf 17314168836)) (node (lf 3557105701) (lf 3211559) (lf 3557105701) (lf 3557105701)) (node (lf 104466222637226) (lf 945830694041714696) (lf 104466222637226) (lf 104466222637226)) (node (lf 65426780905495) (lf 6979731482) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 1630375) (lf 9372058511608756486326) (lf 1630375) (lf 1630375)) (node (lf 1400875) (lf 3227975) (lf 1400875) (lf 1400875)) (node (lf 1548465) (lf 9395650572) (lf 1548465) (lf 1548465)) (node (lf 138003676356819) (lf 16509747236) (lf 138003676356819) (lf 138003676356819))) (node (node (lf 1187857) (lf 140204578889967) (lf 1187857) (lf 1187857)) (node (lf 97318524510375) (lf 3211639) (lf 97318524510375) (lf 97318524510375)) (node (lf 14832738445) (lf 115458251046926) (lf 14832738445) (lf 14832738445)) (node (lf 1827037) (lf 137450362978346) (lf 1827037) (lf 1827037))) (node (node (lf 7969822190145161576584) (lf 3293443) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1499191) (lf 852001) (lf 1499191) (lf 1499191)) (node (lf 133055538430163) (lf 134150351650836) (lf 133055538430163) (lf 133055538430163)) (node (lf 1925291) (lf 15972810856) (lf 1925291) (lf 1925291)))) (node (node (node (lf 1409392645) (lf 1153054011731607728) (lf 1409392645) (lf 1409392645)) (node (lf 3557072901) (lf 3326247) (lf 3557072901) (lf 3557072901)) (node (lf 12685107373) (lf 115457848393736) (lf 12685107373) (lf 12685107373)) (node (lf 9076770979996205891734) (lf 1125993373518610468) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 13490069641) (lf 2056315) (lf 13490069641) (lf 13490069641)) (node (lf 128654538801323) (lf 3195219) (lf 128654538801323) (lf 128654538801323)) (node (lf 1736908) (lf 130851279847436) (lf 1736908) (lf 1736908)) (node (lf 137453853434066) (lf 1108000964973576228) (lf 137453853434066) (lf 137453853434066))) (node (node (lf 46732801122309) (lf 1056895) (lf 46732801122309) (lf 46732801122309)) (node (lf 7583703085) (lf 3342711) (lf 7583703085) (lf 7583703085)) (node (lf 61029271330887) (lf 135249460641806) (lf 61029271330887) (lf 61029271330887)) (node (lf 958569) (lf 15972810802) (lf 958569) (lf 958569))) (node (node (lf 10404369013426366930954) (lf 3482023) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 65424633159703) (lf 630578717038575624) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564368595) (lf 945838390623109142) (lf 14564368595) (lf 14564368595)) (node (lf 16980467917) (lf 134156391448686) (lf 16980467917) (lf 16980467917)))) (node (node (node (lf 1237129) (lf 16846348531) (lf 1237129) (lf 1237129)) (node (lf 161631833538599) (lf 3309867) (lf 161631833538599) (lf 161631833538599)) (node (lf 16980091053) (lf 135249057988616) (lf 16980091053) (lf 16980091053)) (node (lf 16711885015) (lf 945864778902454308) (lf 16711885015) (lf 16711885015))) (node (node (lf 1812062219) (lf 9298289549712696230074) (lf 1812062219) (lf 1812062219)) (node (lf 11879686315) (lf 3342675) (lf 11879686315) (lf 11879686315)) (node (lf 179226167328839) (lf 81373390077966) (lf 179226167328839) (lf 179226167328839)) (node (lf 14832853149) (lf 11140923430) (lf 14832853149) (lf 14832853149))) (node (node (lf 116560313385109) (lf 2105593) (lf 116560313385109) (lf 116560313385109)) (node (lf 168229171789875) (lf 3359103) (lf 168229171789875) (lf 168229171789875)) (node (lf 16174948557) (lf 675621310382129172) (lf 16174948557) (lf 16174948557)) (node (lf 16040911047) (lf 115455700910130) (lf 16040911047) (lf 16040911047))) (node (node (lf 990895282853224596) (lf 3244303) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 12416622745) (lf 666607514057605128) (lf 12416622745) (lf 12416622745)) (node (lf 16443449557) (lf 115458787917846) (lf 16443449557) (lf 16443449557)) (node (lf 138554573144236) (lf 137455329034356) (lf 138554573144236) (lf 138554573144236)))) (node (node (node (lf 1368207) (lf 1135041812513849524) (lf 1368207) (lf 1368207)) (node (lf 22542605918217) (lf 3326259) (lf 22542605918217) (lf 22542605918217)) (node (lf 17114325179) (lf 7748299120674179547148) (lf 17114325179) (lf 17114325179)) (node (lf 52232909905947) (lf 14093533220) (lf 52232909905947) (lf 52232909905947))) (node (node (lf 112161729937549) (lf 2089087) (lf 112161729937549) (lf 112161729937549)) (node (lf 25841409253391) (lf 3244399) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027399305) (lf 91268994875406) (lf 14027399305) (lf 14027399305)) (node (lf 8523603999) (lf 11409358890) (lf 8523603999) (lf 8523603999))) (node (node (lf 1252047979033067543) (lf 3219847) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 64324987412517) (lf 294945) (lf 64324987412517) (lf 64324987412517)) (node (lf 185823505580115) (lf 945837291111481364) (lf 185823505580115) (lf 185823505580115)) (node (lf 15503777959) (lf 135253218738246) (lf 15503777959) (lf 15503777959))) (node (node (lf 1319065) (lf 3326231) (lf 1319065) (lf 1319065)) (node (lf 67623924949035) (lf 9002677715489687502856) (lf 67623924949035) (lf 67623924949035)) (node (lf 1761367) (lf 135249997512726) (lf 1761367) (lf 1761367)) (lf 69826438094895)))) (node (node (node (node (lf 872488965) (lf 13577380161131920359472) (lf 872488965) (lf 872488965)) (node (lf 2751766533) (lf 3227943) (lf 2751766533) (lf 2751766533)) (node (lf 137451705696443) (lf 93467615510536) (lf 137451705696443) (lf 137451705696443)) (node (lf 135804653068499) (lf 851994) (lf 135804653068499) (lf 135804653068499))) (node (node (lf 40133852209157) (lf 66528440393833) (lf 40133852209157) (lf 40133852209157)) (node (lf 1342097980676988938) (lf 3260743) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 9445588753034933305504) (lf 108861046964236) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 122060556427474) (lf 16778215460) (lf 122060556427474) (lf 122060556427474))) (node (node (lf 7674638256168252850312) (lf 140204578889951) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 96218744414351) (lf 3252619) (lf 96218744414351) (lf 96218744414351)) (node (lf 1679501) (lf 9530310670) (lf 1679501) (lf 1679501)) (node (lf 1827033) (lf 13288128562) (lf 1827033) (lf 1827033))) (node (node (lf 50031738724379) (lf 3318163) (lf 50031738724379) (lf 50031738724379)) (node (lf 30239992635415) (lf 1319016) (lf 30239992635415) (lf 30239992635415)) (node (lf 133055538446547) (lf 135249863294996) (lf 133055538446547) (lf 133055538446547)) (node (lf 16846282987) (lf 16375513192) (lf 16846282987) (lf 16846282987)))) (node (node (node (lf 2483134469) (lf 16577896691) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 3195179) (lf 1368103) (lf 1368103)) (node (lf 12685107357) (lf 9127657480) (lf 12685107357) (lf 12685107357)) (node (lf 9076798001593970114710) (lf 409636) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 1006739467) (lf 139105067229371) (lf 1006739467) (lf 1006739467)) (node (lf 128655344107691) (lf 3227987) (lf 128655344107691) (lf 128655344107691)) (node (lf 1630279) (lf 134149814779916) (lf 1630279) (lf 1630279)) (node (lf 6241869909) (lf 135247849914404) (lf 6241869909) (lf 6241869909))) (node (node (lf 10182981059645284720644) (lf 1056881) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 11879702673) (lf 3187075) (lf 11879702673) (lf 11879702673)) (node (lf 61028197523471) (lf 137448483930126) (lf 61028197523471) (lf 61028197523471)) (node (lf 860197) (lf 16375513138) (lf 860197) (lf 860197))) (node (node (lf 10404369013426501148682) (lf 3178761) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1107986675685179542) (lf 630578717978099720) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14832804051) (lf 93468555034646) (lf 14832804051) (lf 14832804051)) (node (lf 16174915757) (lf 135255903092846) (lf 16174915757) (lf 16174915757)))) (node (node (node (lf 1368201) (lf 16577880275) (lf 1368201) (lf 1368201)) (node (lf 15503581351) (lf 3195187) (lf 15503581351) (lf 15503581351)) (node (lf 8523341883) (lf 78074720927756) (lf 8523341883) (lf 8523341883)) (node (lf 14564384921) (lf 108858631045156) (lf 14564384921) (lf 14564384921))) (node (node (lf 2885804043) (lf 9372076526007534436538) (lf 2885804043) (lf 2885804043)) (node (lf 11611234445) (lf 3391835) (lf 11611234445) (lf 11611234445)) (node (lf 1646665) (lf 82472901722126) (lf 1646665) (lf 1646665)) (node (lf 16980353237) (lf 11408916522) (lf 16980353237) (lf 16980353237))) (node (node (lf 116560313417877) (lf 2105585) (lf 116560313417877) (lf 116560313417877)) (node (lf 168229171806259) (lf 3383707) (lf 168229171806259) (lf 168229171806259)) (node (lf 14027399313) (lf 82473304375316) (lf 14027399313) (lf 14027399313)) (node (lf 16040911015) (lf 134148204068914) (lf 16040911015) (lf 16040911015))) (node (node (lf 990895282853224588) (lf 3277077) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 16711622837) (lf 666607514997129224) (lf 16711622837) (lf 16711622837)) (node (lf 14564368533) (lf 10067181590) (lf 14564368533) (lf 14564368533)) (node (lf 131957100478636) (lf 137455463252086) (lf 131957100478636) (lf 131957100478636)))) (node (node (node (lf 1630351) (lf 1684412239320891446) (lf 1630351) (lf 1630351)) (node (lf 57727112241189) (lf 3350935) (lf 57727112241189) (lf 57727112241189)) (node (lf 96718788214909369626001440) (lf 82472767504396) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 67626072694811) (lf 852004) (lf 67626072694811) (lf 67626072694811))) (node (node (lf 112161730035853) (lf 69827243729007) (lf 112161730035853) (lf 112161730035853)) (node (lf 61026049810471) (lf 3285391) (lf 61026049810471) (lf 61026049810471)) (node (lf 972891882211819656) (lf 93468018163726) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 14967070935) (lf 130853293113386) (lf 14967070935) (lf 14967070935))) (node (node (lf 1252047979033116695) (lf 3227907) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 64324987412501) (lf 1318948) (lf 64324987412501) (lf 64324987412501)) (node (lf 185823505596499) (lf 93468420816916) (lf 185823505596499) (lf 185823505596499)) (node (lf 66527500509225) (lf 14093713490) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1319057) (lf 3244315) (lf 1319057) (lf 1319057)) (node (lf 67623924949019) (lf 675614713312362504) (lf 67623924949019) (lf 67623924949019)) (node (lf 65426781003847) (lf 9003083047152732979222) (lf 65426781003847) (lf 65426781003847)) (lf 1648379043718479918)))) (node (node (node (node (lf 1409359877) (lf 16175194321) (lf 1409359877) (lf 1409359877)) (node (lf 3557138469) (lf 3260711) (lf 3557138469) (lf 3557138469)) (node (lf 4094124085) (lf 9127215112) (lf 4094124085) (lf 4094124085)) (node (lf 122609976631447) (lf 11140382756) (lf 122609976631447) (lf 122609976631447))) (node (node (lf 40134926082057) (lf 136905775554777) (lf 40134926082057) (lf 40134926082057)) (node (lf 1342104577746755594) (lf 3293511) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 1671368) (lf 115458116829196) (lf 1671368) (lf 1671368)) (node (lf 137453853442267) (lf 115455700910116) (lf 137453853442267) (lf 137453853442267))) (node (node (lf 46731190509573) (lf 140204578889919) (lf 46731190509573) (lf 46731190509573)) (node (lf 131403384971431) (lf 3277175) (lf 131403384971431) (lf 131403384971431)) (node (lf 1695823) (lf 130851414065166) (lf 1695823) (lf 1695823)) (node (lf 9445732885817342951584) (lf 14093533234) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 50031738740763) (lf 3326211) (lf 50031738740763) (lf 50031738740763)) (node (lf 65424633258023) (lf 2105448) (lf 65424633258023) (lf 65424633258023)) (node (lf 1744981) (lf 137448886583316) (lf 1744981) (lf 1744981)) (node (lf 16040943787) (lf 16509747304) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 2483200005) (lf 16846332147) (lf 2483200005) (lf 2483200005)) (node (lf 161631296618535) (lf 3244331) (lf 161631296618535) (lf 161631296618535)) (node (lf 12685058221) (lf 130851011411976) (lf 12685058221) (lf 12685058221)) (node (lf 8120901705) (lf 115454224252964) (lf 8120901705) (lf 8120901705))) (node (node (lf 1812045835) (lf 9372081034555501134042) (lf 1812045835) (lf 1812045835)) (node (lf 128655344124075) (lf 3277139) (lf 128655344124075) (lf 128655344124075)) (node (lf 179225630408775) (lf 135249326424076) (lf 179225630408775) (lf 179225630408775)) (node (lf 14832853205) (lf 1108019656671526948) (lf 14832853205) (lf 14832853205))) (node (node (lf 10182981059645553156100) (lf 2105599) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 16174686383) (lf 3219847) (lf 16174686383) (lf 16174686383)) (node (lf 7583965257) (lf 1098956382189453326) (lf 7583965257) (lf 7583965257)) (node (lf 958501) (lf 16509747250) (lf 958501) (lf 958501))) (node (node (lf 1286173) (lf 3293449) (lf 1286173) (lf 1286173)) (node (lf 1107989974220062870) (lf 76974940848136) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16443416787) (lf 10066739222) (lf 16443416787) (lf 16443416787)) (node (lf 16980222125) (lf 137454926381166) (lf 16980222125) (lf 16980222125)))) (node (node (node (lf 1630345) (lf 16846315731) (lf 1630345) (lf 1630345)) (node (lf 1035927981531660455) (lf 3277107) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8523341855) (lf 639588119879991308) (lf 8523341855) (lf 8523341855)) (node (lf 16711885001) (lf 1071965570347876388) (lf 16711885001) (lf 16711885001))) (node (node (lf 2885902347) (lf 16980599029) (lf 2885902347) (lf 2885902347)) (node (lf 846773498580123788) (lf 3318163) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 57729259986953) (lf 78072305106958) (lf 57729259986953) (lf 57729259986953)) (node (lf 14832803997) (lf 108863060230186) (lf 14832803997) (lf 14832803997))) (node (node (lf 954862087519273109) (lf 3162371) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1482805) (lf 3473791) (lf 1482805) (lf 1482805)) (node (lf 50033618231379) (lf 81367216193556) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577781959) (lf 13288407110) (lf 16577781959) (lf 16577781959))) (node (node (lf 17044242358287) (lf 3211543) (lf 17044242358287) (lf 17044242358287)) (node (lf 1531963) (lf 81372987424776) (lf 1531963) (lf 1531963)) (node (lf 16443482325) (lf 130851950936086) (lf 16443482325) (lf 16443482325)) (lf 138554170245292))) (node (node (node (lf 1368215) (lf 1684415537855774774) (lf 1368215) (lf 1368215)) (node (lf 57727112241161) (lf 3375425) (lf 57727112241161) (lf 57727112241161)) (node (lf 1564857) (lf 9395535884) (lf 1564857) (lf 1564857)) (node (lf 12765696389844770185242) (lf 15972810788) (lf 12765696389844770185242) (lf 12765696389844770185242))) (node (node (lf 9961593105863934074890) (lf 115457138711704186634616894) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 61026049810447) (lf 3309935) (lf 61026049810447) (lf 61026049810447)) (node (lf 1712333) (lf 9529868302) (lf 1712333) (lf 1712333)) (node (lf 17114587355) (lf 134151828045866) (lf 17114587355) (lf 17114587355))) (node (node (lf 1253401) (lf 3252619) (lf 1253401) (lf 1253401)) (node (lf 134702859460757) (lf 1056804) (lf 134702859460757) (lf 134702859460757)) (node (lf 1089990970954121427) (lf 115458653700116) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 1958123) (lf 134154512400466) (lf 1958123) (lf 1958123))) (node (node (lf 24741763391493) (lf 3277083) (lf 24741763391493) (lf 24741763391493)) (node (lf 67623924883483) (lf 74770146426888) (lf 67623924883483) (lf 67623924883483)) (node (lf 47834326425623) (lf 9224443976037650251798) (lf 47834326425623) (lf 47834326425623)) (lf 1648386740299874350)))))
set_option maxRecDepth 524288 in
private def p10485 : Prog := (q (q (ReplayFast.packedGroup 6 0x5820c8c13708bd058e094812b0322058a21fc1e7087d0a5e05d829685ab083c16a410b8216040a117c237045d01be03780d700a910e611b8438881b083c20642d383b20b4a24ec1e3076d10c6106843088f7083423d447781d211da20ac28908c102b620a8158815702ac056449b806e03e40c64437841e10da054c0bf0151103611b821a845b039c20641f7845a07da207c1e3081d12660198342831b03940c6425b81ca03ec12d40a9806e02a2212c0ff084911660f28458891300d4244406d833a03f4019807700da098224bc1e9015d12560758090871703e407e838a87fb03e407283fc889303942244493813a124a06ac0f701a9111e16b84470589034606e80d08927098c2304315805e0c52244c265091101b6128806c815702ac223c0f7088d113e0c080e9089e056415882c887f303e41fc449181ca1032245c2890532122c049425b817a096a247c46f012509fe074827e891b027c0474485806e1212150c2a10329112e03b848c880b112c15d4147828e1012234c02d04c9102e234840b08c511b60c180e908d909ce0a680c104e512360c1805c891711bc06a4489852607f2243c03304c9118e0728462890b03e4053441982fe10640ca42cd81d20b32241c17f026506560bf813081e705f4099406381e60654031448180de01aa20dc17f083510fe063843e81b7036c22d446981b611a2204c03701f203bc204446f81ee02e4057441181fa0674208429d806e0a72215c1e5085511060bc81288447084c11141c383ce11ba0d5c14d018211020d4c1ab038606a215dc18302610a1615d828488ff083422842e5839a0b9223ec17d04f511ee0ec81c888f30744207445183a2119a13fc23d043d07f601a827e82ef02fc0fe40038066000a0b9c17302ee071a064c1e7019202ba156c451033a0ab2119c1e1041e08dc119406580ca034a23bc181082111d60bf80e502d111ce0bf80e5082111c60a28470831b03bc06a418b831a07140c5415582fe0562022c155008906f61e5814d078906460de8190887f02bc08580aa8323064421f4471816a00ea237c0c7015d11b602e813304cf099c1544189831208540b0442b842610aa170c145024d068617081a0887f0b8421f41c785c2071a092c2e10249033e10580cf08d702cc05542d3842610da120c2d3048102a607f80a888d3039406842e7813a023a170c2e105cd119e0ef81c885c30734170446580ee0102231c09d01211186060808e85af078c05a80aa84d709ac16b429f806203ec14f445f854204ba14ec0f9053907ee0fd821e8847108c053445d81d2035222dc0e701a110ee0c080eb00b9105e0be813084f30604074827881df101c130407b80f6034a076c0ef023e03b20d1c16f025106860d081a3038d0b460b7812a857b001c13042b983ca09da15bc25702b1029605f80a4856b0024132429d81ce0a5a14dc159050304d40b3812883bb08740ee809084ff02ec052427b824e04ac09a81670262105c0ac427980c2001c02d827904c109d6132829901a109360f281d504ed050e0a1812a82d305a406e82c08477115c09841b98372092211ac21f02ba08ec0cc8234847f092c11f424184960902102c24d0409000e14e800284df0a7414d4267853a09ea12cc2b70501095615b826e84a70b4415a4251857a09fa127c2bd04e9070615c81c08007099c001424984b2000a03ec2530875011603e8044841709541054239849e0922114c2530451044612882388073044401c429f81aa01ec053411d853e047214bc0d5015201ee03d829684e700cc1394459842e0722162c1e305890986130800288af0ffc14a4455833a056a229c183026511460ce815c84bb0974001444f844a0872226c09f0121112e10e82a5058f0af416342c5816a02b215dc2c50575112604982638006098c14444478172096a222c17f059f04cc150c00305420b3c12c41b9859e06e2221c23d03fd11062108092880b05ec099427380ee0104001840504e510fe0a881b1038d107e03c8090818b0314057440f841a072216ac1db08690b3610f829505870b3c16142c182b2103c06842af81220a1c145c40701a10a0e0bc812a84d709ac160426d82ba095e00182af057a0982086c0030052095c166826c80f30a2c20f813080e7043403c807284ef083c0e441b9854204c203ac28304ed00e603c81b9007201d2169c2d505a510f616782768877065c11442ad80da0ab413ec2c504f910e60f081f6886f07a40e4443583c2072220ac41504ed01ee15e829080c701ec031442d885a0a8a219c1d3039110c60f3842a885f0a14216c2c504e510ae0e881c88447090c0e8822284bf09cc12f8285011d100e0b88162851b100c1464429850e09e615e8278884f107409742a7856e0a9a212c035017602a2038c00b00e2000c202827c88470a4c132c00304c70994131426984d20a2a210c28b0266107e13482a884e30b3c138425b84b6024a20ec2a7056e0a2220dc1330833057420bc2a1082b0b3c155441381ce0352038c07100d50ac615b82b08823057406a840f85620adc14c440d8182024a141c2cf0529096e141825b052a0352205c3fb0529102606d80d2880f0af414b4405858a0972201c3fb011d100614980a887ff0b3c150428f858a0a3a1fec0bd07f2024c14683fb859e0a0a1fcc037017a02a21fbc1350251) (q (ReplayFast.packedGroup 6 0x10c23840ad86560c740a68116810b02640f68009010a080c04c8009060e07b400980ad06dd02160428013060d021609683cb037a0dbc060810f085a120a03fc09903da002403f808501d6077407c80b301ca07f4009820a83fb10ac1bd40eb839a0eea042c00901d6022404281fc81d70ef4182814d022e004c1b6407f80fe03ac101420b88560c4a101c42b079d0806215836481d702640f6800902fa0ed40758201060d048e09183cc837707341b0407f813207b40048307076a080c1e5814d037604cc03f82a3051e0292101c17f0403004c1b74081856609bc15583fb047e020422d41ed813207d4004801703af073418640cf839a0ca204cc09901e1023e04781f681330814067809902be066e10981f703a210d20afc03304e605c4249830d00260dd204cc22b02060264089c1cd07cd02660198249023a0b8c04c4103839a0f2204cc48705920a64144803302fa06140cd80988203073c1df40cf819e081206dc0e7091e104a067c0cf0226075c019826505320a4c14481030402040406d815f03da094a081c0bb05ce0f241fc840907c6040c1f241138066099414483d7013a0b9c08980b905ae0eda06dc3b50782036c1df40cf83e2080c067832503ae099414c8289065e0c8c06d81010659080e10182048413073c1a44205839a0d12101c1f103ea075c23482990512040410141d78426075c21a420388d20a240f081cf07ca0fc404e823e83c3073c1e6410183c2083c13b81010206075c07b82010796104c1f6420189260f2411683e683ef07341f141f5839a0f5a0f9c0f7041e0402078c1cd07b90266073822d047e104c22d821f013203c2027c0d9009d07c60198314838307341a041b7839a0cda0c3c035030d02b608d82810159055e0ab8394834f049417580070631055e0e5839880ab059c0ab8054833303642004189854e0ac40e08404811f0744047418582fa09b20b9c00d016212220b8c09b056a10520a3c17900f9046604d84948143030422140978232028404b41438332050a071c0e904e9023e1fd83ff04860794048808f01c602e41118147040505860b9821880a308540b88403031205840288185034d04ae0a280b5058a00f40db812a83db05140f080b503ee0b120e4c14504f5071e0bf80e50581070614084168377053406081c083670adc14081b8834f06cc0d3409f813e107a0d8c385039a0e020d7c34507c605341eb41ad81ce03941bd41a581b203ba0d0c03101620034211419f839a0e0a0c9c137084e12320c3c0bf04bd05b607e80d282cb039c14f415f87c6072c1f5414382de08440af406186f20c440308362824305b40a1405589020152075c0eb0241054e0d6819e829f05bc03e41418282103a09fc217038e06840c3816482770854161413982721102093c03704bd0496005800d000a0bca091c1cb0791048603b80bb0535046e15d80eb04ce112a08bc0c1092210bc0874113806a02ec0fa40ad80ee02b2087c03308c9042e004800d05d901d60ce83d080cb01d422e404f80ca013a02bc2bd049e044a01cc03900ad042604f846080a3014402a410383a60ae202dc05b0852024a080c1af00f903d60dd8116814b00d405240c3818610ca013c3ff02620fec21e805b004e0242070c13b024d037e132815a816f073c1f840b3806a0a5a03ec07d016607b409540b3846e02cc0cb8128816710341078237043201f408780f503c207c40598125048e10341078237043203d40f0823100fa043c0928101016d02ce03e80b30242083c11b8219044e07840f88141027e071c122810b0461033e0e6831680fb10e40f0823703e6054c107840d00fa048c084820b046208040e4407d881a083c11b821900fa03d4070407d881a037c21c81e1046e07cc0a9820f043203d4081844100fa0914118842b019d040e21c81e1046e07cc0a9820f0432046c0d881c7032605840d240cf8416048406781028237103406f81e1046e07cc107821901ea08bc119811b024a082411c82210391032e065814f04090146028816083fb02ec14681fc847f039c0484115842a1142078c24b022a09040784117822e08fa117c20f03c208ba038c02f00e111360b881288877085c16140ad830202b421d440582fa0562112c225030603a420241ab81ce06aa219c1e308d51086229845708b90ab6019807702fe0ab2031c0e7089901460318050819b114c0c182a5058e09fa022c0cd0089103e0b6812a8803039c13a42cd859a117201fc14d018200fa157c0d9055d0b960a2812a81bb0d6406e83a085bb0d8c06c83cc858705c40b1429d81ca0a6e049842900b908a60be829505320ffc158822884c708440b7816382c605820e0c421011d058e0e0816282e707040b941a1838206820e3c1c1038d04960e0812484bf0994200425383be10ca114c29b082d086e0eb840e80f301e404941f584c6023a0eec0bb0539070617282dc807f097c01f40ef81de034a05bc145016d06de0db8072833f0704129819e824f04fc09341bf82aa0a040ca41b5826a110203dc0f900f612120d7c23703c208cc11881bf035e06920adc0f905260a64242808701a5047616183fb07fe05f407381dd082d0196032815a820f0e041d2819d073503c608380f10239065e107821b0432065c07a822882270184003804c822307d40f88113036a044224fc21102de) (ReplayFast.packedGroup 6 0xfb2043c2930532034c04380a680ab00cc12e827d033a022402a826c811300cc0eb407b830209fa011c0230722008c0fa4005800a0c0202bc0d900ad01e600581d508b101d60e3835c801b003400482ee80e7051c091405b801e002417c404982fa08d2022c045072500f60e783f2804b00941cf402b80ea06141e7402781b205b2000c001072d00960fc80018002005c0154001871a00f402d802b0092002c039802500020e1c013803b063d01ce0f481db04ee050201ec38900e6002c0d880f9007901ce015804905aa0502024c08f0056005c1c6805b073601cc1d281b106720144024835880e706c4005838b007a008c0154049806603f40ce800304ca0984159829904a2012422a405b803a00aa01ec025071200f41c3404980d601240b6403d817a049a015c00b0721009e060802d089200841b4402587220d6400b80070601002e1cf8045004a009c015843b06b2002c01e831e80a300ec071403f81ea0bf201ec121028a02d41628073007900ae0138045004a00fc028813b06b2002c015831e80a30144180800706b100fe01f83a5071a0e8c076833900f203340d38386807f02241d24027808a024c012802703620e341ce803f0672121c0df8289026e0c04169807b024a0da201fc1b100360e1c01f802f063e006404c8368807f07a400d838701c204ca013c1b107460e3401380ed067200fc2438369051208b400f8386804f01141d1801906d203a40c1821700220c0400d8263070e0e84013829501a2016a049c045071a0e9404983390362121c0df8299026a05b40d1844d01b9024e012801906d206c41c681e300360e1c07280e1088e0282044c3a3071a00940f1801906d2024c0c180f704fe03141658089070d01161cf80450719027e0c482c880b303a422540458736027c0228059004a03b424182a904d2050c16981250671050e076810708350016002831e813f01141cd817f00220c041ce813700360e1c072809e808b04cc0a183688077051417080b505ae011401d41438026007c1c38301067206d41ce413380320da2033c20d044e058202cc025028601641cd83a302fe07a411580e902be052c0a480ed05be0b6c008801b06020e1c044802705520acc1658295032a04cc0aa815d043a11740c7829d00ce054a0afc41b08da108403381b081db053419c4059873604b402c818b02fe0e8c074815f01da041c0d482d882bf057c00d833882bf053406683a48287069c1cd8369074605f400c833903560e1a050c02f063d024e0c1815e80f308b414280a080e305341674025804a0e7a018c3a903960e9a012c38d071200c4012405b85860d62018c39d0362058c07c81cb074205bc0e382d102520d6409a8031028a0c7a018c00b00e2050c0dc402587360e240bd8387004a0da41fe81b0804b004c0bd8387060202f40c9836901ca05fc02d809300f207241448025063e00c41324193860202f40ee8193073907760a68019067105ee1c4839b002a05ea0d3c01f06d105ee180801f06d205fc0e4831f0062069c1ce414382f6050a0d3c005034d075e12b8454826705f40fd8132836705f40d941c784220b0a049c0bd012502860a680a081e705340794177829a05da0dfc14d0066117a0dac14d0182064a0d3c137037105ce0bc82e4819f033c0b9820483370f740e6839a83330f4c0e6838e831b0ecc0e6838680c70e8c1ce838d00c60c020b8c0e5015505ae19881cf0641058e01b81b082bf08f4166408f82be0e74131808e81b7003c06d415f84c601760e6805c82b307341f44141811e0e7209fc0d9006603f40774125871a0e1c248839e823703ac1c44117879207341c640018676000419c40f5800e0d4a06ac0d505ea00241ab40d5801e0352071c1a7024a002400782e8816f02dc1d781cb075903860c6846f0891036e06c80e28097012c20240d5800e0bfa047c1cb074101f600081cd00fa0f7406a808f08760d82047c08f01ca0272047c2af0136023a06ac07d039a0f4c0e7814f07a902ce1528083051502b615382b1037d0266072844680fb073404c80010206073c1f2807d02ce05e41b080d9038e027600c837481330734000801d07ad023e008830c811705fc0d94081801a003c18d4001800206c203fc26b01e901de114845a8003000403b81cd039e053c1a7407b842e03840a0816302d604fa03bc0010876000403d8077001e00240e7814f05f501de03b843b000101de03d803300ee040c124815f00fe075c04d808e80ef00cc081807f0856022c12483fb00ee0084040408b82e2124c186408984d209bc06d408582f6127a03dc1030002085c161807b001e004c131835506c6102c1b0407b806601ec0af819b00fd02061bb846307c501fe0e6836103320f9a03dc03304920fec009801706e2118c1eb407787b2124c1eb405d839e0f92021c089011601ea000c001040900fe03b846c80030004078402b816a0514170802b0075000604c81ed001201fc0428001007e082c004800d05de039c223403f813207b403f80850002003c01f8013040210ac1f3837b013a102c0bf80e5083e06d41f8403f813207b4042817d010205640b38013007e0fdc08d403f839a0dd2000c009001a00040218013061e0bbc01f830c80870034056804300ee05fc072829d00ba02e421e8497052a0352021c00106ee0dd401fc09d007e))) (q (q (ReplayFast.packedGroup 6 0x740cd801302fa005408e801700360aac0ae8069036100760e883a28037047414a82ab0492012c22d4017823a0a542094015801a00240dd83588027004c0e981f48027074c1c8400d83aa0632003c303000e0d6a004c0090876002403e8005003a0034004807d028e055a006c00d00e60022006c00900fa00340bc8441001608dc0f28479032d0036006800900fa002c00c842b003d0036004807d0009002604780270052005400d80f1088204d401080090026040c0fa81cd06ea03940bf81950166107a004c02108820a0c0a8813502f200ac004813d002e07bc0f58103039a05c41ba40098012003409882a9054e09a40f1802d035a122a016c36f060e04641e7402b804207dc2208135003207341eb830d035e0d1404d812f083a1182004c0a3093a0022010c1f7027200840e683e907920c341ba809b01ca0244143821b058e01ec1f34029802a03c400d8015004e073421883e907920f9c073802906ea06040194029879210c41f380e700420f5c0be8032804f017400a400986120f6c1e2809b0012039c11f8289050e0954203802908b6017c05580d70071006e01380eb0035009e00d802d004e040c0ac81cd07c6096c04e4027805a006c0ef802b004e11e40ac8103039a0ca41f380b102c9009e016802b003600f4091802701f60682015c1df05c20b940a2817302ea0444103802a805b006c0168173019d00b602e801a80570074008813c802b001400d8019004a078c00a804507260dac1d3838f01ca122c0e582a70752110423f813505760eaa00ac01b000a006401281e307220e3400a836880370e940118141004a0e240158045072611fc00d83aa8057110409a8107072210641b44025803a0012011c0190009005607280148037110409a836b071e03ec0154017838a019a000c00b0001000e00d8002800b0ce4047839b00060e1c0188391002e00940a0801702720e7c180839d02120a240b98004802f008c0f3814108f2005c0318289007600d2011c1d302820ae4016808f074a0e2405d81b1020e109407f812705260a4412c82b1080e01ac22a804702ce0d64011838c806b005c0024031811e0e6c0018387006205041c680350746039c107800b03ca0e7408e82950556104c07b809f009100d600581e508f100c61c6814100620e941d1817d01ce00ce20881b0806311fc005402d806a0e22002c31f000a11a200ac0ad0915000e001838d002a000c19c402b830608ec22e402381f201ac03780d2803f0e6c1d0839d07460da422782810449005600a801f006200ac0118003001606c408a8033071600b2019c1df03aa031c061843f015e041408f8096806300ac011800300f100ae001839b003e00ac019800300460e941b4838901f600c2019c0230006002c0f380c7015e03dc00f83a506d200c615681b08057008c001800b049a00c4011800300160934015842b028a11f405b402d87460da40328058805700ac00180048057000c01583a50736000c00f836900da06c2015c0230006002c1cd831f005a06cc21583a2800700540014027839a05aa006c17f02fa0dea001c00d000603540858173004d000e0d8800d0382009c011802b00060aa40d18135010a04c2015c023004e00cc0068037009e0c1c1e3802b0082076410684670795013e12683cb03e6061a020c037049209c400182a904ca0afc149814d017e06fc05480a502ee03cc0c881ff008201fc0654033801a067c006833f001a008c01383b504c600cc09683c7060e013c0de81e7049a11e4015404f806606441e4402783c200360d88027001a010c0048304804f009c0db8027001a0cf4026c03701bd009e00681b1009a013c013814f078604fc03a404f804600340d8804d004e06c42438299009e0ee41e180fd027e05b41ae80d700a9013e0198305049a0ef40a68191077501360d8800d090e040401980f9010d009e243815a801b00340d8804d004e013c0e38208809f01340138023003e0cd40e78349088204d41a18099054101360d88027009a071c02e404d8046121c14c8003055200cc0268027009e11040bc8135028e029c07e816d01ae020c029805500be0434185404f8066007c0e783df01160de2026c027004606c40df8135088211340f1803300e2053400f81cf01420f7a013c051009a013c0d880570666007c1a381e7018e02bc07b81cf004e0d2424c847b049a0cd41a5834d033a11da013c261080e03640e78349004e034c07b80af0386025413b8350809f013401181b1037604fc02781e903ce0fba027c01f039e013c23d813f01b2121c14c801f01a603dc05781c301720254049843706fd013e09f83f301b2121c14c80d305a603dc05781c30172024c1be404d809a06c4027805784c60822027c1e30132007c0e7834908f60bc41a18333066a09e41a5404d804606c405a804f04c600cc130824f037e04d400f81cf0252059c030836305ba0132027c03304c2093c0df8135090e0a6400182b3003e02f40f4812902ce015c044804f06cd02f6019814d037e04d4038801f039e0284094816700af0d7c02b837281430284222817d08f60dea05ac0b504c6073c18840b58066098412781bf026a121c14c8003056604a40b382f7009e0c2a006c03b0019029e1f783e103ce11e420b83f4814311141bc4099807607c2049c033049209c406d810f029a) (ReplayFast.packedGroup 3 0x3dc00d4017802e0e72009c025001f073408d80030012045c0d8800f005e04ac1944007811e066400180090052004c0478081000e00440024013811e00a40018009036202341cd801307c2007419380fd005e03ba014c11b000600240954019811e046c00180050012002c0f3801908f20e6c001838d06b20da423a83a0804f002401f400380060632003c05b000d008624d8116801b098c006401f8086013200ec3c701b20d7a007c1b1039a01f41b083e901fa003a00dc3a30452104a00ac3d7039a0e42009c3b100fa0e6a007c00f0349003615c81d1033600340098015022e006c08980d900ed006e1ce800d022e)) (q (ReplayFast.packedGroup 2 0x604780070006045c0128001002a06c408380f9000a11cc1cd40058006008c0028011004d00060018009000210ac005400d80420da2005c00b004a0052005c00b022e000c047800700120e6c1d1835902fa039c0b483a1001a0e9407d8016800f046c001800f000a001c08b80090026005400080190192) (ReplayFast.packedGroup 0 0x1c0008117003e06c2000c0070006008c000800d0361))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10485 : (runProg 5 (evenMask 217) (s10485,get4 s10485 0) p10485).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  intro h9 h37 h50 h66 h67 h77 h82 h89 h98 h101 h116 h118
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s10485 := ⟨⟨⟨⟨⟨(R u1 Z4 1),Z2818,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z897,Z3447,Z897,Z897⟩,⟨Z1507,(R (R (R Z6798 u37 37) u82 82) u101 101),Z1507,Z1507⟩,⟨Z2205,(R (R (R (R Z7403 u37 37) u77 77) u82 82) u101 101),Z2205,Z2205⟩⟩,⟨⟨(R u67 (R u65 Z129 65) 67),Z3030,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨(R (R Z1041 u82 82) u116 116),Z3644,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R u96 Z1645 96),(R (R Z6953 u82 82) u116 116),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2327,(R (R (R Z7543 u37 37) u82 82) u101 101),Z2327,Z2327⟩⟩,⟨⟨(R Z326 u3 3),Z3235,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1167,Z3829,Z1167,Z1167⟩,⟨(R u118 (R u98 Z1967 98) 118),(R (R Z7122 u89 89) u116 116),(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,⟨(R u48 Z2471 48),(R (R Z7665 u37 37) u101 101),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z567,Z3323,Z567,Z567⟩,⟨(R (R Z1354 u82 82) u89 89),(R (R (R Z6372 u37 37) u82 82) u101 101),(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R (R Z2133 u73 73) u97 97),(R (R (R Z7266 u37 37) u101 101) u116 116),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R u118 (R u113 Z2712 113) 118),(R (R Z7802 u37 37) u101 101),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u118 Z2870 118),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u50 Z902 50),Z3505,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R u96 Z1546 96),(R (R Z6848 u37 37) u101 101),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2231,(R (R (R Z7504 u37 37) u82 82) u101 101),Z2231,Z2231⟩⟩,⟨⟨(R Z165 u3 3),(R Z3103 u116 116),(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R (R Z1068 u17 17) u53 53),Z3651,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R (R Z7010 u37 37) u101 101) u116 116),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R (R Z2346 u77 77) u101 101),(R Z7549 u82 82),(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩⟩,⟨⟨Z478,Z3262,Z478,Z478⟩,⟨Z1190,Z3856,Z1190,Z1190⟩,⟨Z1983,(R (R Z7149 u37 37) u101 101),Z1983,Z1983⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R (R (R Z7706 u37 37) u89 89) u101 101) u116 116),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩⟩,⟨⟨Z638,Z3328,Z638,Z638⟩,⟨Z1376,Z6714,Z1376,Z1376⟩,⟨Z2146,(R (R (R Z7312 u37 37) u82 82) u101 101),Z2146,Z2146⟩,⟨(R u113 Z2725 113),(R (R (R Z7807 u37 37) u101 101) u116 116),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R u113 Z2927 113),(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z3522,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1559 96),(R (R Z6860 u37 37) u101 101),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2273 112),(R (R (R Z7531 u37 37) u82 82) u101 101),(R u112 Z2273 112),(R u112 Z2273 112)⟩⟩,⟨⟨(R u1 Z200 1),Z3153,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1101,Z3704,Z1101,Z1101⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z7024 u116 116),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2376 112),(R (R Z7605 u37 37) u101 101),(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),(R u112 (R u96 Z3306 96) 112),(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z3875,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2067 112),Z7169,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2612 113),(R (R (R Z7711 u37 37) u89 89) u101 101),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z676,Z3384,Z676,Z676⟩,⟨(R u32 Z1424 32),(R (R Z6740 u37 37) u101 101),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u98 Z2171 98),(R (R Z7362 u37 37) u101 101),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u118 (R Z2781 u114 114) 118),(R (R Z7815 u37 37) u101 101),(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R Z2993 u114 114),(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨Z990,Z3560,Z990,Z990⟩,⟨(R u96 Z1599 96),(R Z6903 u82 82),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2295,(R Z7536 u82 82),Z2295,Z2295⟩⟩,⟨⟨Z293,Z3207,Z293,Z293⟩,⟨Z1148,Z3759,Z1148,Z1148⟩,⟨(R u98 Z1848 98),(R (R (R Z7087 u37 37) u82 82) u101 101),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u112 Z2389 112),(R (R Z7660 u37 37) u101 101),(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨Z512,Z3319,Z512,Z512⟩,⟨Z1315,Z5693,Z1315,Z1315⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z7207 u37 37) u82 82) u101 101),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2616 113),(R (R Z7772 u37 37) u101 101),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z3427,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1483,Z6757,Z1483,Z1483⟩,⟨(R u98 Z2182 98),(R (R Z7374 u37 37) u101 101),(R u98 Z2182 98),(R u98 Z2182 98)⟩,Z2787⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),Z2839,(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33)⟩,⟨(R u50 Z898 50),Z3500,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R (R Z1513 u77 77) u89 89),(R Z6799 u82 82),(R (R Z1513 u77 77) u89 89),(R (R Z1513 u77 77) u89 89)⟩,⟨Z2209,(R (R (R Z7438 u77 77) u89 89) u116 116),Z2209,Z2209⟩⟩,⟨⟨(R u67 (R u65 Z130 65) 67),Z3051,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨Z1042,Z3645,Z1042,Z1042⟩,⟨(R u96 Z1649 96),(R (R (R Z6984 u37 37) u89 89) u101 101),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2333,(R (R (R Z7544 u37 37) u82 82) u101 101),Z2333,Z2333⟩⟩,⟨⟨Z353,Z3248,Z353,Z353⟩,⟨Z1175,Z3852,Z1175,Z1175⟩,⟨(R u98 Z1968 98),(R (R Z7145 u37 37) u101 101),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u112 Z2472 112),(R (R Z7666 u37 37) u101 101),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z616,Z3325,Z616,Z616⟩,⟨Z1360,(R (R (R Z6605 u37 37) u101 101) u116 116),Z1360,Z1360⟩,⟨(R (R Z2134 u73 73) u97 97),(R (R Z7269 u37 37) u101 101),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R u118 (R u113 Z2714 113) 118),(R (R (R Z7804 u37 37) u101 101) u116 116),(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z2891 u116 116),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u50 Z903 50),Z3506,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R u96 Z1547 96),(R (R Z6856 u37 37) u101 101),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2239,(R Z7511 u82 82),Z2239,Z2239⟩⟩,⟨⟨(R u67 Z174 67),Z3105,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨(R (R Z1091 u69 69) u81 81),Z3699,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R Z7012 u37 37) u101 101),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R (R Z2347 u77 77) u101 101),(R Z7550 u82 82),(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩⟩,⟨⟨Z479,(R u48 (R u32 Z3274 32) 48),Z479,Z479⟩,⟨(R u32 Z1216 32),Z3857,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1994,(R (R Z7150 u37 37) u101 101),Z1994,Z1994⟩,⟨(R u50 (R u49 Z2524 49) 50),(R (R (R Z7708 u37 37) u89 89) u101 101),(R u50 (R u49 Z2524 49) 50),(R u50 (R u49 Z2524 49) 50)⟩⟩,⟨⟨(R Z643 u9 9),Z3335,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨Z1380,(R Z6717 u82 82),Z1380,Z1380⟩,⟨(R u98 Z2164 98),(R Z7313 u82 82),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u118 Z2768 118),(R (R Z7812 u37 37) u101 101),(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R u113 Z2930 113),(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z3524,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1560 96),(R (R Z6861 u37 37) u101 101),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2274 112),(R Z7532 u82 82),(R u112 Z2274 112),(R u112 Z2274 112)⟩⟩,⟨⟨(R u1 Z205 1),Z3156,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u118 Z1125 118),Z3706,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z7045 u37 37) u101 101),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2378 112),(R (R (R Z7606 u37 37) u101 101) u116 116),(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u112 (R u96 Z3309 96) 112),(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z3880,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2070 112),(R Z7174 u82 82),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2613 113),(R (R Z7712 u89 89) u116 116),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z720 u77 77),Z3385,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R u96 Z1451 96),(R Z6750 u82 82),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u98 Z2176 98),(R (R Z7370 u37 37) u101 101),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R u118 (R Z2782 u114 114) 118),(R (R Z7816 u37 37) u101 101),(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R Z2997 u114 114),(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨Z992,Z3561,Z992,Z992⟩,⟨(R u96 Z1602 96),Z6910,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2308,(R (R (R Z7539 u37 37) u82 82) u101 101),Z2308,Z2308⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z3211,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1160,Z3821,Z1160,Z1160⟩,⟨(R u98 Z1857 98),(R (R Z7099 u37 37) u101 101),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u48 Z2411 48),(R (R (R Z7661 u37 37) u101 101) u116 116),(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3320,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1316,(R (R (R Z6369 u37 37) u82 82) u101 101),Z1316,Z1316⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7208 u82 82),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2617 113),(R (R Z7774 u37 37) u101 101),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z3430,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1484,Z6761,Z1484,Z1484⟩,⟨Z2189,(R (R Z7375 u37 37) u101 101),Z2189,Z2189⟩,Z2807⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z2866 u54 54),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u50 Z899 50),Z3501,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R (R Z1515 u77 77) u89 89),(R (R Z6821 u37 37) u101 101),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨Z2227,(R (R (R (R Z7462 u37 37) u77 77) u101 101) u116 116),Z2227,Z2227⟩⟩,⟨⟨Z156,Z3054,Z156,Z156⟩,⟨(R (R Z1065 u17 17) u53 53),Z3647,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R u96 Z1658 96),(R (R Z7001 u37 37) u101 101),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R Z2343 u77 77) u101 101),(R (R (R Z7545 u37 37) u82 82) u101 101),(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩⟩,⟨⟨Z404,Z3249,Z404,Z404⟩,⟨Z1186,Z3854,Z1186,Z1186⟩,⟨(R u118 (R u98 Z1969 98) 118),(R (R (R Z7146 u37 37) u101 101) u116 116),(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,⟨(R u112 Z2473 112),(R (R (R Z7697 u37 37) u89 89) u101 101),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z628,Z3326,Z628,Z628⟩,⟨Z1374,(R (R (R Z6606 u37 37) u101 101) u116 116),Z1374,Z1374⟩,⟨(R (R Z2135 u73 73) u97 97),(R (R Z7270 u37 37) u101 101),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R u113 Z2718 113),(R (R (R Z7805 u37 37) u101 101) u116 116),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u113 Z2921 113),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z936,Z3519,Z936,Z936⟩,⟨(R u96 Z1548 96),(R (R (R Z6857 u37 37) u101 101) u116 116),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2241,(R (R (R (R Z7514 u37 37) u82 82) u89 89) u101 101),Z2241,Z2241⟩⟩,⟨⟨(R u1 Z195 1),Z3138,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1093 u69 69) u81 81),Z3701,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1765,(R (R Z7013 u37 37) u101 101),Z1765,Z1765⟩,⟨(R u48 Z2349 48),(R (R Z7555 u82 82) u116 116),(R u48 Z2349 48),(R u48 Z2349 48)⟩⟩,⟨⟨(R Z483 u9 9),(R u48 (R u32 Z3284 32) 48),(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u96 Z1235 96),Z3866,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1996,(R (R Z7151 u37 37) u101 101),Z1996,Z1996⟩,⟨(R u50 (R u49 Z2526 49) 50),(R (R (R Z7709 u37 37) u89 89) u101 101),(R u50 (R u49 Z2526 49) 50),(R u50 (R u49 Z2526 49) 50)⟩⟩,⟨⟨(R Z644 u9 9),Z3351,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R Z1410 u89 89),(R Z6720 u89 89),(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u98 Z2167 98),(R (R Z7335 u37 37) u101 101),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R u118 Z2776 118),(R (R Z7813 u37 37) u101 101),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R u113 Z2933 113),(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨(R u67 Z981 67),Z3555,(R u67 Z981 67),(R u67 Z981 67)⟩,⟨(R u32 Z1576 32),(R (R Z6893 u37 37) u101 101),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2275 112),(R (R Z7533 u82 82) u116 116),(R u112 Z2275 112),(R u112 Z2275 112)⟩⟩,⟨⟨(R u1 Z206 1),Z3157,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u118 Z1131 118),Z3735,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1818,(R (R Z7060 u37 37) u101 101),Z1818,Z1818⟩,⟨(R u112 Z2386 112),(R (R (R Z7635 u37 37) u89 89) u101 101),(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u112 (R u96 Z3310 96) 112),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z3881,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2074 112),(R (R Z7180 u37 37) u101 101),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2614 113),(R (R Z7720 u89 89) u116 116),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z721 u77 77),Z3417,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1452 96),(R Z6753 u89 89),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u98 Z2177 98),(R (R (R Z7371 u37 37) u101 101) u116 116),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u118 (R Z2783 u114 114) 118),(R (R Z7817 u37 37) u101 101),(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R (R Z3023 u51 51) u57 57),(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨Z993,Z3613,Z993,Z993⟩,⟨(R u32 Z1642 32),(R (R Z6924 u37 37) u101 101),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2314,(R (R (R (R Z7540 u37 37) u82 82) u101 101) u116 116),Z2314,Z2314⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z3222,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1161,Z3823,Z1161,Z1161⟩,⟨(R Z1869 u116 116),(R (R Z7110 u37 37) u101 101),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u112 Z2428 112),(R (R Z7663 u37 37) u101 101),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3321,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1317,(R (R (R Z6370 u37 37) u82 82) u101 101),Z1317,Z1317⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7230 u37 37) u101 101),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2648,(R (R (R Z7797 u37 37) u101 101) u116 116),Z2648,Z2648⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z3445,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1485,(R Z6765 u82 82),Z1485,Z1485⟩,⟨Z2203,Z7392,Z2203,Z2203⟩,(R (R Z2810 u51 51) u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u118 Z2869 118),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u50 Z901 50),Z3503,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R u32 Z1520 32),(R (R (R Z6831 u37 37) u89 89) u101 101),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2228,(R (R (R Z7493 u37 37) u82 82) u101 101),Z2228,Z2228⟩⟩,⟨⟨Z161,Z3081,Z161,Z161⟩,⟨(R (R Z1067 u17 17) u53 53),Z3649,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R Z7009 u37 37) u101 101),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R (R Z2345 u77 77) u101 101),(R (R Z7546 u82 82) u116 116),(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩⟩,⟨⟨Z477,Z3250,Z477,Z477⟩,⟨Z1187,Z3855,Z1187,Z1187⟩,⟨Z1977,(R (R Z7148 u37 37) u101 101),Z1977,Z1977⟩,⟨(R u112 Z2487 112),(R (R (R Z7705 u37 37) u89 89) u101 101),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z634,Z3327,Z634,Z634⟩,⟨Z1375,(R (R (R Z6608 u37 37) u101 101) u116 116),Z1375,Z1375⟩,⟨Z2136,(R (R Z7271 u37 37) u101 101),Z2136,Z2136⟩,⟨(R u113 Z2720 113),(R (R (R Z7806 u37 37) u101 101) u116 116),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u113 Z2924 113),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z3521,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1556 96),(R (R Z6859 u37 37) u101 101),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2259 48),(R (R Z7515 u82 82) u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩⟩,⟨⟨(R u1 Z199 1),Z3152,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z1094 u69 69) u81 81),Z3703,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z7014 u37 37) u101 101),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2375 112),(R Z7564 u82 82),(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨(R Z484 u9 9),(R u112 (R u96 Z3300 96) 112),(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u96 Z1236 96),Z3868,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2047 48),(R Z7160 u116 116),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R (R (R Z7710 u37 37) u89 89) u101 101),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨Z671,Z3357,Z671,Z671⟩,⟨(R Z1412 u89 89),(R (R Z6723 u37 37) u101 101),(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u98 Z2170 98),(R (R (R Z7345 u37 37) u89 89) u101 101),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R u118 Z2780 118),(R (R Z7814 u37 37) u101 101),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R u113 Z2936 113),(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,⟨(R Z984 u81 81),Z3559,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u32 Z1582 32),(R Z6895 u116 116),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2285 112),(R Z7535 u82 82),(R u112 Z2285 112),(R u112 Z2285 112)⟩⟩,⟨⟨(R u1 Z211 1),(R u118 Z3189 118),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1142 u82 82),Z3756,(R Z1142 u82 82),(R Z1142 u82 82)⟩,⟨Z1828,(R (R Z7076 u77 77) u116 116),Z1828,Z1828⟩,⟨(R u112 Z2387 112),(R (R Z7652 u37 37) u101 101),(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨(R Z511 u66 66),Z3317,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1307,Z3884,Z1307,Z1307⟩,⟨Z2084,(R (R Z7204 u82 82) u89 89),Z2084,Z2084⟩,⟨(R u113 Z2615 113),(R (R (R Z7770 u37 37) u101 101) u116 116),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z735,Z3424,Z735,Z735⟩,⟨Z1466,(R (R Z6756 u37 37) u101 101),Z1466,Z1466⟩,⟨(R u98 Z2179 98),(R (R Z7373 u37 37) u101 101),(R u98 Z2179 98),(R u98 Z2179 98)⟩,(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R (R Z3025 u51 51) u57 57),(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨Z999,Z3614,Z999,Z999⟩,⟨(R u96 Z1644 96),(R (R (R Z6951 u37 37) u82 82) u101 101),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2319 u37 37),(R (R (R Z7542 u37 37) u82 82) u101 101),(R Z2319 u37 37),(R Z2319 u37 37)⟩⟩,⟨⟨(R Z323 u3 3),Z3234,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1164,Z3824,Z1164,Z1164⟩,⟨(R u118 (R u98 Z1962 98) 118),(R (R (R Z7120 u37 37) u89 89) u101 101),(R u118 (R u98 Z1962 98) 118),(R u118 (R u98 Z1962 98) 118)⟩,⟨(R u112 Z2430 112),(R (R Z7664 u37 37) u101 101),(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z565,Z3322,Z565,Z565⟩,⟨Z1352,(R (R (R Z6371 u37 37) u82 82) u101 101),Z1352,Z1352⟩,⟨(R Z2130 u97 97),(R (R Z7265 u37 37) u101 101),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u118 (R u113 Z2708 113) 118),(R (R Z7800 u37 37) u101 101),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z895,Z3446,Z895,Z895⟩,⟨Z1486,(R (R Z6795 u82 82) u89 89),Z1486,Z1486⟩,⟨Z2204,Z7394,Z2204,Z2204⟩,(R (R Z2813 u51 51) u53 53)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10485 ok10485)
