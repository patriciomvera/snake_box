import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s9908 : Store4 := (node (node (node (node (node (lf 1161938600137375748) (lf 958573) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 98967590600869) (lf 3195211) (lf 98967590600869) (lf 98967590600869)) (node (lf 8254873643) (lf 115458653700116) (lf 8254873643) (lf 8254873643)) (lf 14027448525)) (node (node (lf 900803498022609030) (lf 1080995317645164718) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 101716168319113) (lf 141298250874916) (lf 101716168319113) (lf 101716168319113)) (node (lf 1564857) (lf 11006738468) (lf 1564857) (lf 1564857)) (lf 16443482325)) (node (node (lf 112711552868493) (lf 1117028513516011702) (lf 112711552868493) (lf 112711552868493)) (node (lf 1433647) (lf 81373255860236) (lf 1433647) (lf 1433647)) (node (lf 118210990497927) (lf 14093713490) (lf 118210990497927) (lf 118210990497927)) (lf 8255135827)) (node (node (lf 1728659) (lf 3227907) (lf 1728659) (lf 1728659)) (node (lf 16443220149) (lf 666610817424326670) (lf 16443220149) (lf 16443220149)) (node (lf 1053955576194228362) (lf 909820590465564714) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 14967038111))) (node (node (node (lf 1409359877) (lf 16040911015) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 3227987) (lf 1368103) (lf 1368103)) (node (lf 138001528610987) (lf 9224263830953043476500) (lf 138001528610987) (lf 138001528610987)) (lf 14027432081)) (node (node (lf 2885804043) (lf 16443662547) (lf 2885804043) (lf 2885804043)) (node (lf 1342097980676988938) (lf 115457848393736) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 1548449) (lf 115460130095146) (lf 1548449) (lf 1548449)) (lf 65426781003847)) (node (node (lf 918828892453707914) (lf 1153058410180837560) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8781505959783715651750) (lf 115458116829196) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1646665) (lf 15972810856) (lf 1646665) (lf 1646665)) (lf 14832853205)) (node (node (lf 10404369013426366857226) (lf 3244301) (lf 10404369013426366857226) (lf 10404369013426366857226)) (node (lf 1499191) (lf 108861181181966) (lf 1499191) (lf 1499191)) (node (lf 14027432139) (lf 9002956957358282653738) (lf 14027432139) (lf 14027432139)) (lf 1827025))) (node (node (node (lf 2617368583) (lf 16846282987) (lf 2617368583) (lf 2617368583)) (node (lf 1324087980348203014) (lf 3285391) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 12684992669) (lf 9076707892761608142868) (lf 12684992669) (lf 12684992669)) (lf 1522263958689046546)) (node (node (lf 5033517067) (lf 16846315731) (lf 5033517067) (lf 5033517067)) (node (lf 1053944579064422538) (lf 7453376393276635529224) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 14295867593) (lf 111063962566726) (lf 14295867593) (lf 14295867593)) (lf 14564384969)) (node (node (lf 79724190736521) (lf 1130536563082215610) (lf 79724190736521) (lf 79724190736521)) (node (lf 16174686381) (lf 765688909446594572) (lf 16174686381) (lf 16174686381)) (node (lf 972891882211819656) (lf 891803992664358950) (lf 972891882211819656) (lf 972891882211819656)) (lf 16980353237)) (node (node (lf 990895282853224588) (lf 3227943) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 16577388711) (lf 909805197034340366) (lf 16577388711) (lf 16577388711)) (node (lf 43435743043599) (lf 1071972167417921618) (lf 43435743043599) (lf 43435743043599)) (lf 9445732885817342951584))) (node (node (node (lf 13355786375) (lf 15772246187) (lf 13355786375) (lf 13355786375)) (node (lf 1384489) (lf 1319016) (lf 1384489) (lf 1384489)) (node (lf 12819325087) (lf 81371109064724) (lf 12819325087) (lf 12819325087)) (lf 1089990970819895442)) (node (node (lf 13624500363) (lf 1135041812513849524) (lf 13624500363) (lf 13624500363)) (node (lf 103915460059301) (lf 8781559980984648679432) (lf 103915460059301) (lf 103915460059301)) (node (lf 1630279) (lf 115462277578826) (lf 1630279) (lf 1630279)) (lf 14564368537)) (node (node (lf 1204243) (lf 2105597) (lf 1204243) (lf 1204243)) (node (lf 133053390684306) (lf 76973062553612) (lf 133053390684306) (lf 133053390684306)) (node (lf 120410416455883) (lf 1098969576328986662) (lf 120410416455883) (lf 120410416455883)) (lf 14967070935)) (node (node (lf 1319069) (lf 3309867) (lf 1319069) (lf 1319069)) (node (lf 16711622837) (lf 1071934784022577166) (lf 16711622837) (lf 16711622837)) (node (lf 122609439694991) (lf 1099009158747635816) (lf 122609439694991) (lf 122609439694991)) (lf 16242262246)))) (node (node (node (node (lf 1204359) (lf 892965) (lf 1204359) (lf 1204359)) (node (lf 11544101029) (lf 3244363) (lf 11544101029) (lf 11544101029)) (node (lf 12685107371) (lf 137448886583316) (lf 12685107371) (lf 12685107371)) (lf 14027448521)) (node (node (lf 900812294115631238) (lf 140753663295664) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 828759099802173576) (lf 17247862888) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1564833) (lf 11140923430) (lf 1564833) (lf 1564833)) (lf 16443416725)) (node (node (lf 112711552966797) (lf 1117028512710705334) (lf 112711552966797) (lf 112711552966797)) (node (lf 25841409253391) (lf 9224038646573628030988) (lf 25841409253391) (lf 25841409253391)) (node (lf 1035941177416278150) (lf 14093746258) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 8255135819)) (node (node (lf 117108525670547) (lf 3260675) (lf 117108525670547) (lf 117108525670547)) (node (lf 16443154597) (lf 8781316789903305113614) (lf 16443154597) (lf 16443154597)) (node (lf 1053962173263995018) (lf 9002920928561263624234) (lf 1053962173263995018) (lf 1053962173263995018)) (lf 14966972575))) (node (node (node (lf 1409392645) (lf 16577781959) (lf 1409392645) (lf 1409392645)) (node (lf 1324087980348211239) (lf 3277139) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 16845856939) (lf 909808495569223700) (lf 16845856939) (lf 16845856939)) (lf 16174948553)) (node (node (lf 5033287691) (lf 2007283) (lf 5033287691) (lf 5033287691)) (node (lf 1342104577746755594) (lf 9127657480) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 1515681) (lf 11409358890) (lf 1515681) (lf 1515681)) (lf 135804653068487)) (node (node (lf 6420178585566483398790) (lf 1135045111048913082) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11879702697) (lf 137448349712396) (lf 11879702697) (lf 11879702697)) (node (lf 14027399367) (lf 16375513192) (lf 14027399367) (lf 14027399367)) (lf 14832853197)) (node (node (lf 10404369013426501074954) (lf 3244315) (lf 10404369013426501074954) (lf 10404369013426501074954)) (node (lf 16577405111) (lf 111060204470286) (lf 16577405111) (lf 16577405111)) (node (lf 13758980237) (lf 1098971775352242218) (lf 13758980237) (lf 13758980237)) (lf 1810649))) (node (node (node (lf 4764852231) (lf 16040943819) (lf 4764852231) (lf 4764852231)) (node (lf 819750800968704134) (lf 3252619) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 16980091053) (lf 945837292856688660) (lf 16980091053) (lf 16980091053)) (lf 1522266157712302098)) (node (node (lf 9597722763) (lf 2056435) (lf 9597722763) (lf 9597722763)) (node (lf 1417261) (lf 7748524298456525225992) (lf 1417261) (lf 1417261)) (node (lf 1671368) (lf 115462009143366) (lf 1671368) (lf 1671368)) (lf 16711885015)) (node (node (lf 114908697059469) (lf 139105067245757) (lf 114908697059469) (lf 114908697059469)) (node (lf 16174686377) (lf 9002776796880513089548) (lf 16174686377) (lf 16174686377)) (node (lf 1486230763086635018) (lf 945847188192903206) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 14832803997)) (node (node (lf 1302559) (lf 3309863) (lf 1302559) (lf 1302559)) (node (lf 1107989974287311014) (lf 909805197302775822) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 114912858267791) (lf 1098993765584797778) (lf 114912858267791) (lf 114912858267791)) (lf 1925351))) (node (node (node (lf 13355835527) (lf 7315497005) (lf 13355835527) (lf 13355835527)) (node (lf 97318121824421) (lf 2105448) (lf 97318121824421) (lf 97318121824421)) (node (lf 12819292335) (lf 1098959680724369428) (lf 12819292335) (lf 12819292335)) (lf 1744981)) (node (node (lf 42333143932933) (lf 2023543) (lf 42333143932933) (lf 42333143932933)) (node (lf 97318390243469) (lf 9076707886164538376200) (lf 97318390243469) (lf 97318390243469)) (node (lf 1468216364308684806) (lf 13556842570) (lf 1468216364308684806) (lf 1468216364308684806)) (lf 16711885001)) (node (node (lf 172051) (lf 2105593) (lf 172051) (lf 172051)) (node (lf 12416622757) (lf 1098955282677825548) (lf 12416622757) (lf 12416622757)) (node (lf 129207314784459) (lf 891806191687614506) (lf 129207314784459) (lf 129207314784459)) (lf 14967070927)) (node (node (lf 1319065) (lf 3211591) (lf 1319065) (lf 1319065)) (node (lf 12416524441) (lf 1071934784022609934) (lf 12416524441) (lf 12416524441)) (node (lf 122609439662223) (lf 1126034055449444456) (lf 122609439662223) (lf 122609439662223)) (lf 893033)))) (node (node (node (node (lf 1204363) (lf 16577847527) (lf 1204363) (lf 1204363)) (node (lf 12080971941) (lf 3293515) (lf 12080971941) (lf 12080971941)) (node (lf 12819325099) (lf 765693307761541140) (lf 12819325099) (lf 12819325099)) (lf 14027432137)) (node (node (lf 106507) (lf 16577896691) (lf 106507) (lf 106507)) (node (lf 1400875) (lf 141303619682408) (lf 1400875) (lf 1400875)) (node (lf 1548473) (lf 11140956198) (lf 1548473) (lf 1548473)) (lf 9003002018649834406036)) (node (node (lf 918820095555379338) (lf 1112522164304265398) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 61026049810471) (lf 93467883945996) (lf 61026049810471) (lf 61026049810471)) (node (lf 1035945575462789254) (lf 134154512400466) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 138003676356811)) (node (node (lf 954862087519273109) (lf 3293443) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 134702859460773) (lf 9076464695083194810382) (lf 134702859460773) (lf 134702859460773)) (node (lf 1679437) (lf 945849387216158762) (lf 1679437) (lf 1679437)) (lf 1827037))) (node (node (node (lf 1105927) (lf 16577781927) (lf 1105927) (lf 1105927)) (node (lf 1324083581899038726) (lf 3293523) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 1126004373065261226) (lf 909808495837659156) (lf 1126004373065261226) (lf 1126004373065261226)) (lf 1728595)) (node (node (lf 352267) (lf 16846348531) (lf 352267) (lf 352267)) (node (lf 837765199746654346) (lf 9127690248) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1450145) (lf 11409391658) (lf 1450145) (lf 1450145)) (lf 999917878962176198)) (node (node (lf 7600842263877932630150) (lf 1135045111048782010) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11879686313) (lf 747674510937079820) (lf 11879686313) (lf 11879686313)) (node (lf 14564270279) (lf 16375513196) (lf 14564270279) (lf 14564270279)) (lf 16980353243)) (node (node (lf 1946329101) (lf 3293467) (lf 1946329101) (lf 1946329101)) (node (lf 12819292327) (lf 115458251046926) (lf 12819292327) (lf 12819292327)) (node (lf 1695823) (lf 945864780378947654) (lf 1695823) (lf 1695823)) (lf 1810641))) (node (node (node (lf 4765048839) (lf 16846250187) (lf 4765048839) (lf 4765048839)) (node (lf 1035923583082487942) (lf 3309943) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12819325111) (lf 8781596016378737475604) (lf 12819325111) (lf 12819325111)) (lf 1522266157846519826)) (node (node (lf 13624254603) (lf 1135043461982863540) (lf 13624254603) (lf 13624254603)) (node (lf 59926403964941) (lf 891787500258377736) (lf 59926403964941) (lf 59926403964941)) (node (lf 1736904) (lf 13288407110) (lf 1736904) (lf 1736904)) (lf 14564368585)) (node (node (lf 7674638256168252850312) (lf 1153060609606779068) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 133053390700724) (lf 891789699013197836) (lf 133053390700724) (lf 133053390700724)) (node (lf 1486237360156401674) (lf 91266713714726) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 16980353229)) (node (node (lf 122058542678175) (lf 3195179) (lf 122058542678175) (lf 122058542678175)) (node (lf 12416639157) (lf 8781596013080202592270) (lf 12416639157) (lf 12416639157)) (node (lf 122609439695047) (lf 1126015363751706706) (lf 122609439695047) (lf 122609439695047)) (lf 1990887))) (node (node (node (lf 110512261177481) (lf 69826438094895) (lf 110512261177481) (lf 110512261177481)) (node (lf 101716168335525) (lf 1319020) (lf 101716168335525) (lf 101716168335525)) (node (lf 12819292319) (lf 9224443974938138624020) (lf 12819292319) (lf 12819292319)) (lf 16443416787)) (node (node (lf 81000834017453136196747268) (lf 1684415537855774774) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 103915460010125) (lf 8781596009781667708936) (lf 103915460010125) (lf 103915460010125)) (node (lf 1468220762355195910) (lf 130855440597066) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 67626072694859)) (node (node (lf 679955) (lf 2105585) (lf 679955) (lf 679955)) (node (lf 16443187381) (lf 1098955282677858316) (lf 16443187381) (lf 16443187381)) (node (lf 129207314800843) (lf 891806191956049962) (lf 129207314800843) (lf 129207314800843)) (lf 14967070879)) (node (node (lf 1319057) (lf 3260743) (lf 1319057) (lf 1319057)) (node (lf 16711622825) (lf 93468420816916) (lf 16711622825) (lf 16711622825)) (lf 8191291231262545068174) (lf 958569)))) (node (node (node (node (lf 9799024774) (lf 16040911047) (lf 9799024774) (lf 9799024774)) (node (lf 12081004709) (lf 3195219) (lf 12081004709) (lf 12081004709)) (node (lf 16845889723) (lf 9002776801278559600660) (lf 16845889723) (lf 16845889723)) (lf 16174948557)) (node (node (lf 2885787659) (lf 16846332147) (lf 2885787659) (lf 2885787659)) (node (lf 1342104577880981547) (lf 111059801817096) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1548465) (lf 111062083518506) (lf 1548465) (lf 1548465)) (lf 1761367)) (node (node (lf 918828891648401546) (lf 1153058410315055288) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 131404458745999) (lf 111060070252556) (lf 131404458745999) (lf 131404458745999)) (node (lf 1035945575865442438) (lf 884840) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 999920078253867210)) (node (node (lf 972878685320454292) (lf 3318163) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 134702322458773) (lf 93468018163726) (lf 134702322458773) (lf 134702322458773)) (node (lf 59928551710733) (lf 945849387484594218) (lf 59928551710733) (lf 59928551710733)) (lf 1827033))) (node (node (node (lf 2617319431) (lf 15503777959) (lf 2617319431) (lf 2617319431)) (node (lf 1324087979945549830) (lf 3318163) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 12685107373) (lf 8781559987581718446100) (lf 12685107373) (lf 12685107373)) (lf 12470404365078758055954)) (node (node (lf 614411) (lf 2023667) (lf 614411) (lf 614411)) (node (lf 1053944578930204810) (lf 130851011411976) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 9445588753034933305504) (lf 137450362978346) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 14564384981)) (node (node (lf 7600842271574514024582) (lf 1135045110511911098) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11879686289) (lf 7453250294686092181516) (lf 11879686289) (lf 11879686289)) (node (lf 13490512009) (lf 747687705076613156) (lf 13490512009) (lf 13490512009)) (lf 14832804045)) (node (node (lf 990895282853224596) (lf 3211559) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 16577454263) (lf 891790798524825614) (lf 16577454263) (lf 16577454263)) (node (lf 61028197556295) (lf 9224317901636362715206) (lf 61028197556295) (lf 61028197556295)) (lf 1777873))) (node (node (node (lf 9597689991) (lf 16846250155) (lf 9597689991) (lf 9597689991)) (node (lf 1035927981531652230) (lf 3219847) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12819325103) (lf 9224317874148572020756) (lf 12819325103) (lf 12819325103)) (lf 1089988771796639890)) (node (node (lf 13624270987) (lf 1117027414004367540) (lf 13624270987) (lf 13624270987)) (node (lf 97318390292645) (lf 9076689871766028861448) (lf 97318390292645) (lf 97318390292645)) (node (lf 1736908) (lf 137452242026566) (lf 1736908) (lf 1736908)) (lf 16711885013)) (node (node (lf 7674638256168252833928) (lf 1153060609204125884) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 133053122248850) (lf 9224317869750525509644) (lf 133053122248850) (lf 133053122248850)) (node (lf 1486237360290619402) (lf 1071947978162110502) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 14832738461)) (node (node (lf 1319071) (lf 3244331) (lf 1319071) (lf 1319071)) (node (lf 12416639145) (lf 9224317870850037137422) (lf 12416639145) (lf 12416639145)) (node (lf 113813078204559) (lf 9224444009022999085138) (lf 113813078204559) (lf 113813078204559)) (lf 1990891))) (node (node (node (lf 110512261243017) (lf 1080995317913600174) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318121808009) (lf 2105452) (lf 97318121808009) (lf 97318121808009)) (node (lf 1564861) (lf 11006705700) (lf 1564861) (lf 1564861)) (lf 16443449557)) (node (node (lf 95118293049483) (lf 1117028513516142774) (lf 95118293049483) (lf 95118293049483)) (node (lf 846773498580123788) (lf 8781289767206029213708) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 127007486189767) (lf 134153975529546) (lf 127007486189767) (lf 127007486189767)) (lf 6107586635)) (node (node (lf 1220755) (lf 3195139) (lf 1220755) (lf 1220755)) (node (lf 12685058213) (lf 7305577264003856629774) (lf 12685058213) (lf 12685058213)) (node (lf 981897982156300426) (lf 909820590197129258) (lf 981897982156300426) (lf 981897982156300426)) (lf 14967038159)) (node (node (lf 99517413531813) (lf 3293511) (lf 99517413531813) (lf 99517413531813)) (node (lf 1531963) (lf 111060607123476) (lf 1531963) (lf 1531963)) (lf 8781650092566125265038) (lf 860197)))))
set_option maxRecDepth 524288 in
private def p9908 : Prog := (q (q (ReplayFast.packedGroup 6 0x9c207ac0f701e9072e01881ca80ab084402a4219834604d206ec22b01b9057e01a815e841f08ac10741d584320a020c3c1d5030d075e11580e3041e03fc0eb406781f6019a140c03902c5074608981d104a909c60c1813284db08ac11b41f983e605a4099818302c1040e01a8162819f08140fc403782d605240b18037029a04ca057c10301b20014057402980520cd202bc0cf00ad09a60cf81a10275099601383848127053c049422d81c608ac11c415f82d6057a08ac115010e08b404240dd81d6037406a40f581ea02120e0c05d0381098e0b5813284bf06d40d78144817702ec05e812e806f00dc0bb816084bb073412a41bb837606dc09a40b18432046c08a80b084b707dc128822704ad096609b8163026606d40ed81c9030604ea0c2c1d90309055e0de8156847b028404241b1822604ba0c2c1b1030908b607b821d819a043c097420f81c603520f8c265011d011e0198051008e0114088806e830f044c12a40e18456038406a4055845a0e9a024c049008a033c02a415382a609b20c2c153030905360a9814c8277054c0f8412f82a604ba010c0510041022e09d82690115054e14f825c816300e40584149806a0a8a009c14902e2004c1408262814b05b410f409380320512045c03102a501fe01380a880f307ec100807906a20294049809901160d2c071809b013a08ec043807f017a03b404a408b83f608041a88233069600c407180870166022c07480d501fe034c055408b8646031404582a504e5024e0498186812b0a6c14c812e812700c404180b3054a09e414a80a901820254049820f01d20a24141821d0479061e0188083010a02cc12c80c5030d0966071835880ff089c03f80bf04a608e411a819f048d08c61d180aa80f701ec130421b81660b320ebc25b015501e60eb8078840f033405f41d783f6075c100834a83af0d44118823b033a04d40718085046e03f403b407983ae0d5c10381d700f20d44018821b013207ec1aa825906da0054046827104ee02a405980e3010d086e1a881d7010a038c1aa420783ae07ec1088355051e0d4a0ebc07903ae0d44018820103f60de407180870166061a0ebc0790526081c0eb81fb0512097a0ebc0310436061e05480d3854a09e2068c0d101a604cc0c381d6852f053c051428784ea09bc045427d840207ec16d420981c6021203cc34900f205560fd834080f308240aa80c3018207ec03c8289052e09f40a4813302ca097a13ec287069e09f214bc03104be0a0c0b2816702da04dc09982d5036a0e3414b805302a101e617781a900f10a1e0d4828686af07ec1b84355840207ec1b943498692081c149834983f60d220c5c0e301ad03460c580d301a2020a0abc1570756064a111c21104450a0e0df828286a3080c18f424f829e04d2126c14b028507de12781f704990c7e0fd831e812302440544287802a04f2136c135026606bc0e781f0832b05240cd813480f3005413681bf032a0e24143816504f601e21a7c39703290c1e1198306866b030c05442a5851a0a140df805d05490b3604c8082841307ec1a48209052708441ce428f8412088a144c1a906690a0e0ab826d8756065212fc1bf032a0eac1c4415582aa0c9212dc0b3010d09661088207044505560fd81548443043c05f415584b200c41a7835706aa08cc12d81bf04be0654144827705060554100816502ce086c1ac82cd015604dc042822101fe021c09981a101b2035406680bd00de001407b80a3003a011212dc0e304b509a60a481650265097e10881a906a2081c111825b84020d620cac1bf0329096610181ff06a908860b2822080fb0a3c136407b852609a2000c25f000101de12d83a880af01f402b405580fa015203ac07700e9019e03d806684af096412b424984b60922123c25b048d095612c825480870444021401b8036051a023c03300a2011a152c389032605941d041c18382064a130c26100010a8e0b58160854300bc1cf429f83f60a7a132c00104ca09ca12ec2a304020a94101825d05410e7e0e18156870b059c05a81cb870a02aa053c37f014d06160c281cb03e10e1e01a815e844b053c09941f9844a07e2148c10101550a2e03080068443068c09b421f844207cc10f42638056054a12ec22b070d090e000828b0522098a120c277051101e61cf813c80df01e40374223844e07e20acc1b5034905360c181db02fa05340f88159036a04da0c5c25d0315075e12e822282fb07240e58136829b060c0f8814d02f901c612081f50485010e03c81d7008601c21d4c1bb048d03b6083823301da03520c5c18b04450c1e10883a8860b0c14100830687570a0c14443a9840e07e21d3c20503f10e9610b810b01610e161c28388873300d40b5804487170e2c13a438f81ce021a13fc28f04fd09ae02d800b073200041c7826a8733016c1cc43a384f2099e000826584ce0992140c28102750e860cd8136873f0524099428385260a0a1cec23303f10e6e0b58136873301b4034428d851e0a321cbc29105150e5600a808e87270314054439182aa0004141838f852609821c6c03300990e2e137808c871300c40aa438784b609640718234870b09e4142c28f05090e0e0178156870301440a8428184f60a0214bc03300a2013213dc29704f509de1498276812302441bfc27504df0a5c137419580ba06521bec20d047d) (ReplayFast.packedGroup 6 0x25401d81e3004a025401d805904120264017802b058d00ee01280e3010e02cc017809500b20054021805b0532086c0de806901f600ec02e405b8086038c04380b30412026404a805900560b2c06982908087025405a82090132025402c81b900570054005800104ce09bc13c81d1072900960128181022a009400a801f02e60c140bb800b00cd009608a801f005e05e400a802b004a010c033800b02ce0622021c18d008500960808317016e0dd402d8024820304040e1818d03520c4a065c08702520212025c10d024a043406f804a816f0b5c0058316815b050c15c4083855607ec156405182820c3a015c27d0055012e093810f04b100ce05b8083019602b200bc205002e014405d8033009604740c1411383820cba07dc1010386072a02ec05d0315039e0978250801b003400782b1056a01e415940a9818a0a0a049c09305f1007e044801f0205022e00a8294806300c400a80a902de09fc142808a80570b740fe82d8803f05d400f802a815700b4055402b871e0a7c01580cd01f5010e0fd81128023021c04280b301320042015c0e70085004e0158171002504f609e8195032101fe0f9807e808f0d740fd835a804300840d0804682af0d9c0fd8364829f07041208290805f00bc0a7415582aa0d0a072c0e5047104d60ac81368027055c0cd801280ef04d403b819c83470d7c0fd8360831b070c080826483130b64005831880f70cac0fd832c804b01ec012418585e207ec179418186c607f41af4179867e07f419d4115822a05d20bbc2d103fa0b4a054c27304f202a2088c0850222021a0bac175040207f41a34175869a07ec1a54163865a07ec0b1416783fa0c6a0b1c20106d5044e100837a807b061c0894025804a00f2021c043071d007e00f829e82bb06340b14045807e0112010c0030041008e00a806680430084011414f805a0094167414b801e0a9a0a4c30b03f60c3202fc05f05c9051e02f82de828b017c171414380aa0aea0a0c055062104be12581cd04ad019e033819b026e05940d6410382060c7c190410383fe080c1a3409383f60bea03fc07f04c605ac0a4812f020501fe01a8263073605240fc807e80330064049413b818a029a00fc0e7071e086400f8042825b082c0a78019025904c61058003025b05140c081ab0275010e0d18043026d04560c281150515044e08980bf04ba075201bc1e503ce0692003c035006e001c0a08262825303341104119844e094c11a406d819a062201ec16700da002c01e4037800600140b5839b04c600dc1c382250252097c0a5817702ea01240964037800600dc0f9815d028d01fe0e781b502f204b2032c003000a014403f81190095010e02180648127024c0a781810262050a0c0c1810499054e01a815280d300b4034406381e2018a0d6c05d0485019e02e806682c701740b14183848a08fc124818303c206cc09640698522040403440c3864a07ec1914081825602ec04f808080ff005c0198051009900a600a807e8023030c014801107150366119810b074a001406c407f811a0dfc03f4115800a04520c1c1e903de06b20a9c2150292098c1cd818302a506a6012826a833b07d411b418f806a063a0c8c1a9032105ce1b3820106d1058e02d8300828f051c1268172829b045c0a6413183be04ea023c131008d054e10a8153026207140b1407f818a01fa0cbc34504020d0a07dc0fb014503e607b812a812b025407c418981fa04aa084c10f0256042405f40418312010204bc097029905ce1cd817302bd063e109816b027d02460188090830b06740c7406984f201f40344115845206740c28196802704dc09a81650025025604a8114833302540e44185812a061204dc0950135063e04a81ae82e702540cc4169812a0a4a0b0c09502e5054e04a8268806f025401b40bb812a02ea0a6c095043904fe04a8160827702540a9412f812a0532096c095027504ae04a812e80af052c0b481328083010402b4129827e04ca091c1bf031d02560958129025a048c04a81fb0539062e1d1829081af08bc06b4111819a028a07cc22b0315027604e80db0109026e0428087013606c203ac1bb048d01be071826c80c708bc1be8075036603e201fc1d3022200fc0378063000d0b260df81c306dd0b0601a8006854b02dc04f8082822b08ac07181148547074c0d24001804e002c000408d818a02320ecc22b01b101d611780f1041a0912026c04b00ea01320e4c0030456038c06b8115822a03620d7c229000606140cb4199839206bc0ec813a830b04d409b818503310a7e07380848537033408980be803705dc00d429980be0b0214ac01105d1029e0428087013202cc053808c819f084c0674291805a0a42149c0e30412021c05080bb020e0a3e077820e851306fc1c14281846a08f4140428381860bd2140c1b7048d09c602f82fc8093074c024421b80be0c0a0f1c05f05fd074607481d681530314054821b011905ee11b81d104690186030833882e705ec0b9813a816b01840f1403d816a00f20f1c05f060106e603082c880eb078c03a4021836a06e40104259814602020c9c26f072904f60d4813c80470144001802280cf06fc0178192804700840338022849307940f581ac81f303e41244097822e025a0e7c1c9039e058a121c1bf005e0e420c9c243032500de01a803682c309640b041818302)) (q (ReplayFast.packedGroup 6 0x13405f806f041e075c02080530342067c07f8279026601f40a88161009e01cc0df806a801f017c03c82e0801305d404a80e3010a021c006800b000208cc00f8089001e00240088013007601d400b806f00420612009c0e3010a02240a5811101ee083c07f80a7018a0cf2004c17501c602140688087000208cc08a8089060e088c108801902ea038c042802d0112052c08880f7041e03fc04a805901c6021c05981d7046209d413c800904f60a3415d813d0561003e0ba809501c6021404c80870166002c000802d0466007c0448011000e003c01d8075002e01bc05d8021020e083c0748093018a0a1c1c9400f81c6025402c80850132021c0598089022203dc10781d701fe09d41378013001e020a009c08d002a08c2003c17501c602140688087001a002c0008233022a022411182110032000418380e3010a034401681150112044400380f7041e075c07f8279014e0a14060821f02da0a22006c00b02ea02540068013016900360ba809501c6021c08a8011010a0004119801f0112003401d8075002e01bc01082ec801b025402c80e3010a026404380b3022a007c044811101ee0034107401382ea038c04280d1010e0454000823301120c1c11182110026006601d8075002e01dc08c80bb0342041c12d820f038e046c0ed821e8027025402c80e3010a021c0598001005a04540448111000e03dc10780ff04620024154400b803e00640ae800b000205d4071823b003e022400880130296044400d80dd00a203fc09d4013811200040ba80e3002601540438085019a032404a8005033204540b480cb053608b40d081f7038e07740ed804f0309006e0718087016608ec000802d0112052c08880dd01fe029c11880c5001202b2005c019000205d40718055002600b40cc81150112021c0428011012a033400280c90016006c0b4803b025a042414d822d034207dc0e381dd03b6013c0a28031028d006e071801a80170224000817501c6004c02a8087010a03340648095000a02640598011003e05740168199022a00740b4803b025a042414d820f045a03a40d081f7038e07740ed804f011607c4048800b018a0afa00ec0e3010a006e00f815d0112044407580fd03ae01bc13c819b051a01c40d38122803304540aa400d81fe011c0064017840e04a408f80f301a9001e0078006802b002415740138466041c07780d4801b00b4055827504ee09bc0468261057a002418a4007802a003415b4001800205d400380e304560a9401d8087017205ec095802b020a0a3c123400782ea038c1158089010e00bc0424001811200040038045000204540ab8015002e001c104809f0132038c04381990002004c00e80bf053604a4070822d01d2066c0478273051a044a00bc023000f058c000c0070456038c043817b041203f4066808901460004003801301c6021c10481990039001e0098001022a007c03f80170032001a00bc03502d6007c08a839b04c606d4151813f004a057c1cc815903da00dc0c7838102fd00060ba80e30036004c00f8089002e021c0428095016602640668059017e00f4065811f024a038411680e901e6066c0678001029e0b0c1848029063900060a78027011e09bc00082ca804f005419b402582b605f409a81328037004c0448025004e005c071822b010e05ec05e802b041203f40448111022a006c10480fd01c6021c05e806d03320b0412380cf01de083c07f8117014e0194054402b83d606dc12a822c803b0e6c131803f003a0e62013c0250112005c08a804305ae009c00f8317004a0dbc04a820900b202640154043804a010c0448016808f003c1544043804a038c08a8209010e0264059833301960a44107827501d2064a00dc0150665001e01a839b00ae001c03f816b04c6056400d80488077036c11e40138112004c01d8043008b011c00bc20901c6021c066822b002e0252021c1630077004c044804b02ea0254115820901c6021c066803b0662005e0218235030e089400b403b81c6021c11580230076082401180a101c6021c0598095000a066411581150592016c05e808102f601d4077820f01fe072c0b28133026e0074022405b866e038c04382090456033405980bf053603940cd814e802f038c00b81108097004c08a8089004a0254115820901c6021c066817b0666010e07e8297026201d201dc12d044a093c0c38280804708240718087019a02240518017824203d4025820e8027008c00b803b0086068c10480e30456021c0bd80fd0112044410480e30456021c0bd80fd017a01b404a805900ea03bc107811700ca0cbc00982e68087005c0b1403b802e04541944017804602240ba822b0412038c043801102f603f400b8111041203f40718087017a01b404a807501de083c08b806505d5005e0118175005a005c10480e30456021c0bd80fd017a01b403a80ef01a6075a017c17b01fa044200bc025012a0184012820901c608ac011808702f603f405e806d002204e408a8089006200bc1bb82f7018e005c088402f804a0824071822b0046021c0bd80fd005a0054044802f0221005e00b8074805f0824071822b010e05ec07e80bd00da025408a80d100ea03bc10781d701fe053413c80a700ca0a1405480a50541009608a8196804700bc1938025012a00bc1628023001609c2011c115005e008c194402f804a) (q (ReplayFast.packedGroup 3 0x30a001c007013a083411780f101ae021406a8003012e021a002c22b013a01d4002823501da026a003c0e300c500160bd80868003040c0008233000a0854003810b0072002401980e7041e082405880f8800f0004002817501c608541198153010e0214065829b049500160008233000e085c08580090016038c0ec820f01b2001408d803301f20822005c0010466001c10b80090216039a004c0df017202ba003c07b003e00240a4817501c6007c0048011012a0214043800d001600040168199046602240078007002600ec03a8017004201ba009c09500b200140718087010a03340cc81110242049407e80f70192) (ReplayFast.packedGroup 0 0x5d400081030006038c00240018002))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9908 : (runProg 5 (evenMask 217) (s9908,get4 s9908 0) p9908).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  intro h11 h13 h50 h66 h75 h77 h89 h98 h116 h118 h127
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u96 := Z1626
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s9908 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R u50 (R u49 Z2527 49) 50),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z931 u81 81) u114 114),Z3663,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u13 Z1486 13),(R (R Z7181 u11 11) u75 75),(R u13 Z1486 13),(R u13 Z1486 13)⟩,(R u112 Z2058 112)⟩,⟨⟨(R Z189 u66 66),(R Z2838 u127 127),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1029,(R Z6380 u116 116),Z1029,Z1029⟩,⟨(R u96 Z1644 96),(R (R (R Z7315 u11 11) u75 75) u118 118),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u98 Z2179 98)⟩,⟨⟨Z289,(R Z3048 u127 127),Z289,Z289⟩,⟨Z1148,(R (R Z6901 u11 11) u75 75),Z1148,Z1148⟩,⟨Z1800,(R (R (R Z7377 u11 11) u75 75) u116 116),Z1800,Z1800⟩,(R u13 Z2314 13)⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z3321,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u89 Z1340 89),(R Z7048 u118 118),(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R Z1920 u97 97),(R Z7662 u118 118),(R Z1920 u97 97),(R Z1920 u97 97)⟩,(R u112 Z2434 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u113 Z2614 113),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z936,Z3701,Z936,Z936⟩,⟨Z1507,Z7264,Z1507,Z1507⟩,(R u112 Z2071 112)⟩,⟨⟨(R u1 Z206 1),(R u113 Z2927 113),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1065 u17 17) u53 53),(R (R Z6772 u11 11) u75 75),(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R u96 Z1650 96),(R (R Z7336 u11 11) u75 75),(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2203⟩,⟨⟨(R Z298 u66 66),(R Z3104 u116 116),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1196,(R (R Z6925 u11 11) u75 75),Z1196,Z1196⟩,⟨Z1818,(R (R (R Z7384 u11 11) u75 75) u116 116),Z1818,Z1818⟩,(R u112 Z2375 112)⟩,⟨⟨(R u13 Z643 13),Z3375,(R u13 Z643 13),(R u13 Z643 13)⟩,⟨Z1360,(R (R Z7059 u11 11) u75 75),Z1360,Z1360⟩,⟨(R u98 Z1951 98),Z7670,(R u98 Z1951 98),(R u98 Z1951 98)⟩,(R u112 Z2474 112)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u113 Z2718 113),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z962 u17 17) u51 51),Z3823,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R u96 Z1559 96),Z7270,(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R (R Z2107 u33 33) u57 57)⟩,⟨⟨(R u1 Z213 1),(R u113 Z2936 113),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1094 u81 81),Z6848,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R u98 Z1749 98),(R (R Z7362 u11 11) u75 75),(R u98 Z1749 98),(R u98 Z1749 98)⟩,(R u112 Z2273 112)⟩,⟨⟨Z380,(R Z3157 u127 127),Z380,Z380⟩,⟨(R u96 Z1242 96),(R Z6976 u116 116),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z1869 u116 116),(R Z7599 u116 116),(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R u112 Z2386 112)⟩,⟨⟨(R Z721 u77 77),Z3501,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u89 Z1401 89),(R Z7146 u116 116),(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z1990,(R Z7819 u116 116),Z1990,Z1990⟩,(R u112 Z2487 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u113 Z2726 113),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z989,(R (R (R Z6270 u11 11) u75 75) u116 116),Z989,Z989⟩,⟨(R u96 Z1601 96),(R (R Z7278 u116 116) u118 118),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R Z2134 u97 97)⟩,⟨⟨(R u65 Z239 65),(R Z2997 u114 114),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1126,Z6859,Z1126,Z1126⟩,⟨Z1765,(R (R Z7370 u11 11) u75 75),Z1765,Z1765⟩,(R u112 Z2281 112)⟩,⟨⟨Z406,(R u112 (R u96 Z3306 96) 112),Z406,Z406⟩,⟨(R u89 (R Z1305 u81 81) 89),(R (R Z7022 u116 116) u118 118),(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨Z1899,(R Z7620 u116 116),Z1899,Z1899⟩,(R u112 Z2428 112)⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z3524,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1452 96),(R Z7159 u116 116),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2018,(R Z7837 u116 116),Z2018,Z2018⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u50 (R u49 Z2529 49) 50),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z3665,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u89 Z1497 89),(R (R Z7187 u11 11) u75 75),(R u89 Z1497 89),(R u89 Z1497 89)⟩,(R u112 Z2061 112)⟩,⟨⟨(R Z190 u66 66),(R (R Z2892 u116 116) u118 118),(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R Z1040 u116 116),(R (R Z6656 u116 116) u118 118),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u96 Z1646 96),(R (R (R Z7326 u11 11) u75 75) u116 116),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u98 Z2182 98)⟩,⟨⟨Z293,(R Z3050 u127 127),Z293,Z293⟩,⟨Z1160,Z6916,Z1160,Z1160⟩,⟨(R Z1814 u97 97),(R (R (R Z7378 u11 11) u75 75) u118 118),(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R u13 Z2315 13)⟩,⟨⟨Z492,Z3323,Z492,Z492⟩,⟨(R u89 Z1342 89),Z7049,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R Z1922 u97 97),Z7664,(R Z1922 u97 97),(R Z1922 u97 97)⟩,(R u112 Z2436 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u113 Z2615 113),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z958 u17 17) u51 51),Z3703,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u89 Z1510 89),(R Z7266 u116 116),(R u89 Z1510 89),(R u89 Z1510 89)⟩,(R u112 Z2073 112)⟩,⟨⟨(R u1 Z207 1),(R u113 (R u89 Z2928 89) 113),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R Z1067 u17 17) u53 53),(R (R (R Z6773 u11 11) u75 75) u116 116),(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨(R u96 Z1653 96),(R (R (R Z7337 u11 11) u75 75) u116 116),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2232⟩,⟨⟨Z347,(R Z3153 u127 127),Z347,Z347⟩,⟨(R u96 Z1232 96),(R (R Z6931 u11 11) u75 75),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u98 Z1845 98),(R (R (R Z7385 u11 11) u75 75) u116 116),(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R u112 Z2376 112)⟩,⟨⟨(R u13 Z644 13),Z3445,(R u13 Z644 13),(R u13 Z644 13)⟩,⟨(R u89 Z1390 89),(R (R Z7060 u11 11) u75 75),(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u98 Z1957 98),(R Z7675 u116 116),(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R u112 Z2477 112)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u113 Z2719 113),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z983 u81 81),Z3854,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u96 Z1560 96),(R Z7273 u118 118),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R (R Z2108 u33 33) u57 57)⟩,⟨⟨(R u65 Z221 65),(R u113 (R u89 Z2937 89) 113),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1095,Z6849,Z1095,Z1095⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R Z7363 u11 11) u75 75),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,(R u112 Z2274 112)⟩,⟨⟨Z383,Z3191,Z383,Z383⟩,⟨(R u96 Z1245 96),Z6979,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z7612 u116 116),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,(R u112 Z2387 112)⟩,⟨⟨Z724,Z3505,Z724,Z724⟩,⟨(R Z1411 u75 75),(R Z7147 u118 118),(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2010,(R Z7820 u116 116),Z2010,Z2010⟩,(R u113 Z2511 113)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u50 Z2753 50),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1016,(R (R (R Z6272 u11 11) u75 75) u116 116),Z1016,Z1016⟩,⟨(R u96 Z1603 96),(R Z7284 u118 118),(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2136⟩,⟨⟨Z265,Z2999,Z265,Z265⟩,⟨Z1133,Z6861,Z1133,Z1133⟩,⟨(R (R Z1788 u33 33) u51 51),(R (R (R Z7371 u11 11) u75 75) u116 116),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,(R u112 Z2285 112)⟩,⟨⟨(R u13 (R u1 Z411 1) 13),(R u112 (R u96 Z3309 96) 112),(R u13 (R u1 Z411 1) 13),(R u13 (R u1 Z411 1) 13)⟩,⟨(R u89 Z1335 89),(R Z7024 u116 116),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z1905,(R Z7654 u116 116),Z1905,Z1905⟩,(R u112 Z2429 112)⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z3644,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1456 96),(R Z7163 u118 118),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2021,(R Z7841 u116 116),Z2021,Z2021⟩,(R u50 (R u49 Z2523 49) 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u113 Z2612 113),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z3668,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u89 Z1503 89),(R Z7233 u118 118),(R u89 Z1503 89),(R u89 Z1503 89)⟩,(R u112 Z2067 112)⟩,⟨⟨(R u13 (R u1 Z199 1) 13),(R u113 Z2921 113),(R u13 (R u1 Z199 1) 13),(R u13 (R u1 Z199 1) 13)⟩,⟨Z1042,(R Z6664 u116 116),Z1042,Z1042⟩,⟨(R u96 Z1648 96),(R (R (R Z7327 u11 11) u75 75) u118 118),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2185⟩,⟨⟨(R Z295 u66 66),(R Z3051 u127 127),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1161,(R (R Z6920 u11 11) u75 75),Z1161,Z1161⟩,⟨(R Z1815 u97 97),(R (R Z7380 u11 11) u75 75),(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2335⟩,⟨⟨(R Z511 u66 66),Z3325,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1351,Z7051,Z1351,Z1351⟩,⟨Z1924,(R Z7667 u116 116),Z1924,Z1924⟩,(R u112 Z2472 112)⟩⟩,⟨⟨⟨Z88,(R u113 Z2616 113),Z88,Z88⟩,⟨(R (R Z959 u17 17) u51 51),Z3704,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R Z1516 u77 77),(R Z7267 u118 118),(R Z1516 u77 77),(R Z1516 u77 77)⟩,Z2083⟩,⟨⟨(R u13 (R u1 Z211 1) 13),(R u113 Z2930 113),(R u13 (R u1 Z211 1) 13),(R u13 (R u1 Z211 1) 13)⟩,⟨(R Z1089 u81 81),(R (R (R Z6774 u11 11) u75 75) u118 118),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R u96 Z1655 96),(R (R (R Z7338 u11 11) u75 75) u118 118),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R Z2237 u75 75)⟩,⟨⟨Z349,(R Z3154 u127 127),Z349,Z349⟩,⟨(R u96 Z1238 96),(R Z6965 u116 116),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u98 Z1846 98),(R (R (R Z7389 u11 11) u75 75) u118 118),(R u98 Z1846 98),(R u98 Z1846 98)⟩,(R u112 Z2377 112)⟩,⟨⟨(R u13 Z676 13),Z3447,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨(R u89 Z1397 89),(R (R Z7061 u11 11) u75 75),(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z1977,(R Z7776 u116 116),Z1977,Z1977⟩,(R u112 Z2478 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u113 Z2724 113),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z985 u81 81),Z3856,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u96 Z1599 96),Z7274,(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R (R Z2109 u33 33) u57 57)⟩,⟨⟨(R u65 Z227 65),(R Z2994 u114 114),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1105,(R Z6851 u118 118),Z1105,Z1105⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R (R Z7364 u11 11) u75 75) u116 116),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,(R u112 Z2279 112)⟩,⟨⟨Z404,(R Z3208 u118 118),Z404,Z404⟩,⟨(R u89 (R Z1302 u81 81) 89),(R Z7003 u116 116),(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R (R Z1896 u33 33) u53 53),(R (R Z7618 u116 116) u118 118),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,(R u112 Z2388 112)⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z3519,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨(R u96 Z1440 96),Z7154,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2014,(R Z7826 u118 118),Z2014,Z2014⟩,(R u113 Z2512 113)⟩⟩,⟨⟨⟨Z186,Z2807,Z186,Z186⟩,⟨Z1017,(R (R (R Z6274 u11 11) u75 75) u118 118),Z1017,Z1017⟩,⟨(R u96 Z1604 96),Z7289,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u98 Z2170 98)⟩,⟨⟨Z272,(R (R Z3025 u51 51) u57 57),Z272,Z272⟩,⟨Z1138,Z6865,Z1138,Z1138⟩,⟨(R (R Z1789 u33 33) u51 51),(R (R Z7373 u11 11) u75 75),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,Z2312⟩,⟨⟨(R u13 (R u1 Z424 1) 13),(R u112 (R u96 Z3310 96) 112),(R u13 (R u1 Z424 1) 13),(R u13 (R u1 Z424 1) 13)⟩,⟨(R u89 Z1337 89),(R Z7028 u118 118),(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z1911,(R Z7655 u118 118),Z1911,Z1911⟩,(R u112 Z2431 112)⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z3647,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1457 96),(R (R Z7176 u11 11) u75 75),(R u96 Z1457 96),(R u96 Z1457 96)⟩,Z2025,(R u50 (R u49 Z2524 49) 50)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u113 Z2613 113),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z3699,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u89 Z1505 89),Z7235,(R u89 Z1505 89),(R u89 Z1505 89)⟩,(R u112 Z2070 112)⟩,⟨⟨(R u1 Z200 1),(R u113 Z2924 113),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1064 u17 17) u53 53),(R (R Z6771 u11 11) u75 75),(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R u96 Z1649 96),(R (R Z7335 u11 11) u75 75),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2189⟩,⟨⟨(R Z296 u66 66),(R Z3103 u116 116),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1194,(R (R Z6924 u11 11) u75 75),Z1194,Z1194⟩,⟨(R Z1817 u97 97),(R (R (R (R Z7383 u11 11) u75 75) u116 116) u118 118),(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R Z2343 u77 77)⟩,⟨⟨(R Z614 u75 75),Z3326,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨Z1353,(R (R Z7056 u11 11) u75 75),Z1353,Z1353⟩,⟨Z1934,(R Z7668 u118 118),Z1934,Z1934⟩,(R u112 Z2473 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u113 Z2617 113),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z960 u17 17) u51 51),Z3756,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R u96 Z1547 96),Z7268,(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R Z2105 u33 33)⟩,⟨⟨(R u13 (R u1 Z212 1) 13),(R u113 (R u89 Z2934 89) 113),(R u13 (R u1 Z212 1) 13),(R u13 (R u1 Z212 1) 13)⟩,⟨(R Z1093 u81 81),(R (R Z6775 u11 11) u75 75),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R u96 Z1658 96),(R (R Z7342 u11 11) u75 75),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u112 Z2269 112)⟩,⟨⟨Z352,(R Z3155 u127 127),Z352,Z352⟩,⟨(R u96 Z1241 96),Z6974,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u98 Z1848 98),(R Z7495 u116 116),(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R u112 Z2385 112)⟩,⟨⟨(R Z720 u77 77),Z3500,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R u89 Z1399 89),(R Z7139 u116 116),(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z1989,Z7781,Z1989,Z1989⟩,(R u112 Z2481 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u113 Z2725 113),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z988 u81 81),Z3868,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u96 Z1600 96),Z7277,(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R Z2133 u97 97)⟩,⟨⟨(R u65 Z233 65),(R Z2996 u114 114),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1122,Z6854,Z1122,Z1122⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R Z7369 u11 11) u75 75),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,(R u112 Z2280 112)⟩,⟨⟨Z405,(R Z3210 u118 118),Z405,Z405⟩,⟨(R u89 (R Z1304 u81 81) 89),Z7021,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z7619 u116 116),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,(R u112 Z2389 112)⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z3521,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1444 96),Z7157,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2016,Z7829,Z2016,Z2016⟩,(R u113 Z2515 113)⟩⟩,⟨⟨⟨Z187,(R Z2837 u127 127),Z187,Z187⟩,⟨Z1027,(R (R (R Z6276 u11 11) u75 75) u118 118),Z1027,Z1027⟩,⟨(R u96 Z1643 96),(R (R (R Z7314 u11 11) u75 75) u116 116),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u98 Z2176 98)⟩,⟨⟨Z281,(R Z3047 u127 127),Z281,Z281⟩,⟨(R Z1145 u118 118),Z6897,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z1797,(R (R Z7374 u11 11) u75 75),Z1797,Z1797⟩,(R u13 Z2313 13)⟩,⟨⟨(R u89 (R u65 Z440 65) 89),Z3319,(R u89 (R u65 Z440 65) 89),(R u89 (R u65 Z440 65) 89)⟩,⟨(R u89 Z1338 89),Z7044,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R Z1919 u97 97),(R Z7661 u116 116),(R Z1919 u97 97),(R Z1919 u97 97)⟩,(R u112 Z2432 112)⟩,⟨⟨Z920,Z3649,Z920,Z920⟩,⟨Z1466,(R (R Z7180 u11 11) u75 75),Z1466,Z1466⟩,Z2028,(R u50 (R u49 Z2526 49) 50)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9908 ok9908)
