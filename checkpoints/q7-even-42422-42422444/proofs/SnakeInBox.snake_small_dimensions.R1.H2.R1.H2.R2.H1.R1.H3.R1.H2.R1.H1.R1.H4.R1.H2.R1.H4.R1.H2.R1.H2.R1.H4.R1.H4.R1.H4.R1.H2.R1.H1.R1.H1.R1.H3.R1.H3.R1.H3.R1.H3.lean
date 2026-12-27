import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s30485 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 9298140883638609985564) (lf 1098993765987549266) (lf 1138821)) (node (lf 1044931881915957412) (lf 1157515273583230988) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 14832738445) (lf 1098986069003108360) (lf 14832738445) (lf 14832738445)) (node (lf 138555110105268) (lf 738675008666370074) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 113810124955787) (lf 9298239969427482083368) (lf 113810124955787) (lf 113810124955787)) (node (lf 33538661834789) (lf 141297579835418) (lf 33538661834789) (lf 33538661834789)) (node (lf 121510330785989) (lf 76973196263436) (lf 121510330785989) (lf 121510330785989)) (node (lf 1056895) (lf 747687701452734500) (lf 1056895) (lf 1056895))) (node (node (lf 14429905055) (lf 9371864823832450269238) (lf 14429905055) (lf 14429905055)) (node (lf 104466222637210) (lf 1157552660737228868) (lf 104466222637210) (lf 104466222637210)) (node (lf 67626341195803) (lf 7748380186566983991310) (lf 67626341195803) (lf 67626341195803)) (node (lf 3375457) (lf 7748524314949199642662) (lf 3375457) (lf 3375457))) (node (node (lf 10551960982613844549658) (lf 9372026966613175435342) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1613893) (lf 891794094777597960) (lf 1613893) (lf 1613893)) (node (lf 1810641) (lf 747678904822841364) (lf 1810641) (lf 1810641)) (node (lf 6862891440528599253016) (lf 1044942872669356082) (lf 6862891440528599253016) (lf 6862891440528599253016)))) (node (node (node (lf 581671) (lf 7527109338470707314718) (lf 581671) (lf 581671)) (node (lf 11068316686594672459788) (lf 1157506477624295438) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 999913480378695822) (lf 1108013059601661960) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 139654621749462) (lf 882790193923702810) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 82209907429036952849055752) (lf 9372080991117006307372) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1098981675520925860) (lf 90170759004196) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 9003002017000365523092) (lf 7748524300655548481548) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3440913) (lf 90168141103140) (lf 3440913) (lf 3440913))) (node (node (lf 50029859676187) (lf 8043708259921224646714) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685058205) (lf 141303753916490) (lf 12685058205) (lf 12685058205)) (node (lf 8389369941) (lf 945833992576712718) (lf 8389369941) (lf 8389369941)) (node (lf 3424633) (lf 1044926380397887526) (lf 3424633) (lf 3424633))) (node (node (lf 270353) (lf 9298276037806919712880) (lf 270353) (lf 270353)) (node (lf 5302198343) (lf 84669777526792) (lf 5302198343) (lf 5302198343)) (node (lf 61579698176040) (lf 1044916484390076436) (lf 61579698176040) (lf 61579698176040)) (node (lf 6420178592157042720796) (lf 8187887666) (lf 6420178592157042720796) (lf 6420178592157042720796)))) (node (node (node (lf 42333143965709) (lf 8855419026968287068190) (lf 42333143965709) (lf 42333143965709)) (node (lf 855780697969049742) (lf 141296774627342) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027432081) (lf 7305577262904345001996) (lf 14027432081) (lf 14027432081)) (node (lf 9445854497302812360920) (lf 1107970178647736346) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 46181367611413) (lf 8043708253324154880046) (lf 46181367611413) (lf 46181367611413)) (node (lf 3825655861) (lf 141298385240102) (lf 3825655861) (lf 3825655861)) (node (lf 16577650899) (lf 76974002126860) (lf 16577650899) (lf 16577650899)) (node (lf 3408159) (lf 9002902910864219226148) (lf 3408159) (lf 3408159))) (node (node (lf 6862900449933387776138) (lf 9371864833728054919240) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819292335) (lf 666609712007053320) (lf 12819292335) (lf 12819292335)) (node (lf 6376087631) (lf 945833992576909326) (lf 6376087631) (lf 6376087631)) (node (lf 6862873421732043227152) (lf 891820483057057834) (lf 6862873421732043227152) (lf 6862873421732043227152))) (node (node (lf 94569275629700) (lf 88520081375240) (lf 94569275629700) (lf 94569275629700)) (node (lf 99135754527527676485861384) (lf 882796790993436680) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16980517069) (lf 7748515297854340235284) (lf 16980517069) (lf 16980517069)) (node (lf 9371702679952213475356) (lf 1098986069003157572) (lf 9371702679952213475356) (lf 9371702679952213475356)))) (node (node (node (lf 112711552966797) (lf 7600896320263237877800) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702701) (lf 747682209196195866) (lf 11879702701) (lf 11879702701)) (node (lf 119861130453138) (lf 7305649320498383061004) (lf 119861130453138) (lf 119861130453138)) (node (lf 14020102025499227619388) (lf 891797396802551834) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 117110136283269) (lf 9150422829054728552500) (lf 117110136283269) (lf 117110136283269)) (node (lf 12416524441) (lf 134148203560993) (lf 12416524441) (lf 12416524441)) (node (lf 16711885015) (lf 9002704740385986658318) (lf 16711885015) (lf 16711885015)) (node (lf 3440961) (lf 91266847424550) (lf 3440961) (lf 3440961))) (node (node (lf 86322065875085) (lf 9372062992111659581512) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564861) (lf 78068681129992) (lf 1564861) (lf 1564861)) (node (lf 17114587343) (lf 693635709831168020) (lf 17114587343) (lf 17114587343)) (node (lf 7527109330774125920272) (lf 127550328750122) (lf 7527109330774125920272) (lf 7527109330774125920272))) (node (node (lf 57727112241189) (lf 108862456250376) (lf 57727112241189) (lf 57727112241189)) (node (lf 5235114059) (lf 135247849406472) (lf 5235114059) (lf 5235114059)) (node (lf 16175145169) (lf 9076743921558627172372) (lf 16175145169) (lf 16175145169)) (node (lf 7822257242551085383708) (lf 108859839332422) (lf 7822257242551085383708) (lf 7822257242551085383708))))) (node (node (node (node (lf 10000375941) (lf 9372080982320913285148) (lf 10000375941) (lf 10000375941)) (node (lf 32438747504683) (lf 76968632786956) (lf 32438747504683) (lf 32438747504683)) (node (lf 52232104534087) (lf 945864778902454280) (lf 52232104534087) (lf 52232104534087)) (node (lf 2023543) (lf 747682203357724698) (lf 2023543) (lf 2023543))) (node (node (lf 927828394321764490) (lf 7600842279266732589100) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 64324987412501) (lf 1157560354500165658) (lf 64324987412501) (lf 64324987412501)) (node (lf 117112149942421) (lf 76970780409868) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105599) (lf 7748380198661611896868) (lf 2105599) (lf 2105599))) (node (node (lf 117659959279768) (lf 9298140897932261146678) (lf 117659959279768) (lf 117659959279768)) (node (lf 4094124061) (lf 141300532330566) (lf 4094124061) (lf 4094124061)) (node (lf 67626072629275) (lf 747675611656667150) (lf 67626072629275) (lf 67626072629275)) (node (lf 3490145) (lf 9076689888258703278118) (lf 3490145) (lf 3490145))) (node (node (lf 12819095707) (lf 9371927890719907987540) (lf 12819095707) (lf 12819095707)) (node (lf 5100863557) (lf 1098959680723648520) (lf 5100863557) (lf 5100863557)) (node (lf 2105561) (lf 747678906970325012) (lf 2105561) (lf 2105561)) (node (lf 8043492068447412797464) (lf 108856617779250) (lf 8043492068447412797464) (lf 8043492068447412797464)))) (node (node (node (lf 4899282953) (lf 8855274911780210950174) (lf 4899282953) (lf 4899282953)) (node (lf 12684992677) (lf 1157516373229092878) (lf 12684992677) (lf 12684992677)) (node (lf 7583965263) (lf 135248118464520) (lf 7583965263) (lf 7583965263)) (node (lf 139654554370230) (lf 1044919782924959770) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 936845490254913676) (lf 9150404811357684154414) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 9002857885867424645268) (lf 141298384584742) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65427317907539) (lf 945832893065281548) (lf 65427317907539) (lf 65427317907539)) (node (lf 3408153) (lf 945846087204618276) (lf 3408153) (lf 3408153))) (node (node (lf 49480036745243) (lf 9371873833230728282170) (lf 49480036745243) (lf 49480036745243)) (node (lf 4228341815) (lf 141301338030162) (lf 4228341815) (lf 4228341815)) (node (lf 8389369885) (lf 78073513263118) (lf 8389369885) (lf 8389369885)) (node (lf 3375485) (lf 1098969576329035814) (lf 3375485) (lf 3375485))) (node (node (lf 1319057) (lf 10805583880) (lf 1319057) (lf 1319057)) (node (lf 118211393167559) (lf 747687700647411720) (lf 118211393167559) (lf 118211393167559)) (node (lf 132506789159081) (lf 81372048080916) (lf 132506789159081) (lf 132506789159081)) (node (lf 7526983236581629083676) (lf 1108000964973576242) (lf 7526983236581629083676) (lf 7526983236581629083676)))) (node (node (node (lf 41783321034765) (lf 9372026940224896368670) (lf 41783321034765) (lf 41783321034765)) (node (lf 855780697969049742) (lf 141297176690708) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1728595) (lf 9002677717688710758412) (lf 1728595) (lf 1728595)) (node (lf 69827377979483) (lf 7748515301152875118618) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 99516071190675) (lf 9371873826633658515502) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825639449) (lf 107756703268897) (lf 3825639449) (lf 3825639449)) (node (lf 9076798002144061571270) (lf 666610812995141646) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3457321) (lf 90167336058916) (lf 3457321) (lf 3457321))) (node (node (lf 8043618171440365453450) (lf 9371873840927309676616) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 17114325167) (lf 76969169485832) (lf 17114325167) (lf 17114325167)) (node (lf 8523604055) (lf 78073513459726) (lf 8523604055) (lf 8523604055)) (node (lf 7822122127965194256400) (lf 107759522054186) (lf 7822122127965194256400) (lf 7822122127965194256400))) (node (node (lf 30239724216359) (lf 81366075211784) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107132035271) (lf 1044926379994693640) (lf 128107132035271) (lf 128107132035271)) (node (lf 138554572898476) (lf 891794097462362132) (lf 138554572898476) (lf 138554572898476)) (node (lf 9371720694350722990108) (lf 945863682075279428) (lf 9371720694350722990108) (lf 9371720694350722990108)))) (node (node (node (lf 7527046286980775231620) (lf 9297996775047603634216) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879686313) (lf 88521021210650) (lf 11879686313) (lf 11879686313)) (node (lf 51132995625029) (lf 7305658327697637818380) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980549853) (lf 9002956948562189631514) (lf 16980549853) (lf 16980549853))) (node (node (lf 7822230218758660702340) (lf 9371900851529957670964) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 33539064487979) (lf 17247977514) (lf 33539064487979) (lf 33539064487979)) (node (lf 14564368537) (lf 738668407033200654) (lf 14564368537) (lf 14564368537)) (node (lf 3547567) (lf 891803990382493734) (lf 3547567) (lf 3547567))) (node (node (lf 121506572181645) (lf 9371927886321861476428) (lf 121506572181645) (lf 121506572181645)) (node (lf 2105535) (lf 945833992576417800) (lf 2105535) (lf 2105535)) (node (lf 778329) (lf 7748326146669990330388) (lf 778329) (lf 778329)) (node (lf 9297996761853464100880) (lf 8187887658) (lf 9297996761853464100880) (lf 9297996761853464100880))) (node (node (lf 57728185999369) (lf 10805428232) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535388921925) (lf 4966465544) (lf 44535388921925) (lf 44535388921925)) (node (lf 68727597867061) (lf 1098959680724385812) (lf 68727597867061) (lf 68727597867061)) (node (lf 9297996768450533867548) (lf 115456103563338) (lf 9297996768450533867548) (lf 9297996768450533867548))))) (node (node (node (node (lf 13221666949) (lf 8043555122140730982430) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 141296640016396) (lf 1417261) (lf 1417261)) (node (lf 52232104534031) (lf 127550328750088) (lf 52232104534031) (lf 52232104534031)) (node (lf 69826975031351) (lf 747682205505208346) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1187857) (lf 8043618180232095678508) (lf 1187857) (lf 1187857)) (node (lf 93091568025198314593222676) (lf 141298250367012) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704738771093) (lf 1098955282677383180) (lf 134704738771093) (lf 134704738771093)) (node (lf 3416479) (lf 90163309264932) (lf 3416479) (lf 3416479))) (node (node (lf 10330573028833030774804) (lf 9372080996614564446262) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 8389107765) (lf 1157559257941311558) (lf 8389107765) (lf 8389107765)) (node (lf 999920078253867162) (lf 945833992576647182) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3408241) (lf 91266847686694) (lf 3408241) (lf 3408241))) (node (node (lf 12819095695) (lf 9372026971011221946454) (lf 12819095695) (lf 12819095695)) (node (lf 112713432342661) (lf 747682203089190920) (lf 112713432342661) (lf 112713432342661)) (node (lf 9445732885817342951584) (lf 9002758786880050085908) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 9371864807339775852568) (lf 1098987168514752562) (lf 9371864807339775852568) (lf 9371864807339775852568)))) (node (node (node (lf 40134926082057) (lf 8043681222930297585694) (lf 40134926082057) (lf 40134926082057)) (node (lf 61026184060971) (lf 891801246435426318) (lf 61026184060971) (lf 61026184060971)) (node (lf 7583965257) (lf 7305550241306580729868) (lf 7583965257) (lf 7583965257)) (node (lf 66528440393785) (lf 84670582964250) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1269907) (lf 8855274920576303972398) (lf 1269907) (lf 1269907)) (node (lf 65424633258023) (lf 1157533967026012198) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564384979) (lf 1107962482066538508) (lf 14564384979) (lf 14564384979)) (node (lf 3522841) (lf 7305793448880598712356) (lf 3522841) (lf 3522841))) (node (node (lf 102815008792731) (lf 9298140900131284402234) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228309023) (lf 141302814425192) (lf 4228309023) (lf 4228309023)) (node (lf 14832853149) (lf 882783599672721422) (lf 14832853149) (lf 14832853149)) (node (lf 3473789) (lf 107756703334442) (lf 3473789) (lf 3473789))) (node (node (lf 2953117733) (lf 141300532297761) (lf 2953117733) (lf 2953117733)) (node (lf 14362984647) (lf 891802890870751240) (lf 14362984647) (lf 14362984647)) (node (lf 131957033337000) (lf 945837291111596052) (lf 131957033337000) (lf 131957033337000)) (node (lf 8043492070646436053020) (lf 134148606820402) (lf 8043492070646436053020) (lf 8043492070646436053020)))) (node (node (node (lf 112709673787531) (lf 7379481348182792060968) (lf 112709673787531) (lf 112709673787531)) (node (lf 3288719377) (lf 141297176887316) (lf 3288719377) (lf 3288719377)) (node (lf 6040502355) (lf 693631311247785996) (lf 6040502355) (lf 6040502355)) (node (lf 69277555056730) (lf 9076680874462378754074) (lf 69277555056730) (lf 69277555056730))) (node (node (lf 86321931657349) (lf 9371927869829187059758) (lf 86321931657349) (lf 86321931657349)) (node (lf 8120639513) (lf 141300532297770) (lf 8120639513) (lf 8120639513)) (node (lf 5973385289) (lf 9076464695083194810382) (lf 5973385289) (lf 5973385289)) (node (lf 3457325) (lf 945846089889234980) (lf 3457325) (lf 3457325))) (node (node (lf 33537051025429) (lf 9298122893429356281928) (lf 33537051025429) (lf 33537051025429)) (node (lf 516153) (lf 1098955282677071880) (lf 516153) (lf 516153)) (node (lf 8523603999) (lf 945833995261329422) (lf 8523603999) (lf 8523603999)) (node (lf 8043492064049366286352) (lf 108856617779242) (lf 8043492064049366286352) (lf 8043492064049366286352))) (node (node (lf 29689901285415) (lf 91262015512584) (lf 29689901285415) (lf 29689901285415)) (node (lf 8560262142083443769540) (lf 91267652698120) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 69826438094895) (lf 945837291111792660) (lf 69826438094895) (lf 69826438094895)) (node (lf 8043591149838238384156) (lf 108859033731142) (lf 8043591149838238384156) (lf 8043591149838238384156)))) (node (node (node (lf 25840603766799) (lf 9371864816135868874792) (lf 25840603766799) (lf 25840603766799)) (node (lf 16174686353) (lf 88521021407258) (lf 16174686353) (lf 16174686353)) (node (lf 46734814781461) (lf 747674511339733004) (lf 46734814781461) (lf 46734814781461)) (node (lf 69827243728991) (lf 9076843004048964386842) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 12282175635) (lf 9372062981116543303732) (lf 12282175635) (lf 12282175635)) (node (lf 67624193450027) (lf 141302814277682) (lf 67624193450027) (lf 67624193450027)) (node (lf 1794139) (lf 738668409180684302) (lf 1794139) (lf 1794139)) (node (lf 3391821) (lf 7305793449980110340134) (lf 3391821) (lf 3391821))) (node (node (lf 8117414157133615939732) (lf 8043744299713359953998) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 2105533) (lf 1107963581577674760) (lf 2105533) (lf 2105533)) (node (lf 729169) (lf 693635714663006228) (lf 729169) (lf 729169)) (node (lf 9371846788543219826704) (lf 1108000964973576234) (lf 9371846788543219826704) (lf 9371846788543219826704))) (node (node (lf 97318121824421) (lf 135250735710216) (lf 97318121824421) (lf 97318121824421)) (node (lf 12249052440094493458444) (lf 134148203626504) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 68177774944308) (lf 6125057707475405668378) (lf 68177774944308) (lf 68177774944308)) (node (lf 8043699236229295472668) (lf 1108013059601662026) (lf 8043699236229295472668) (lf 8043699236229295472668))))) (node (node (node (node (lf 319497) (lf 8043591150937750011934) (lf 319497) (lf 319497)) (node (lf 33538124898317) (lf 1157559254048997388) (lf 33538124898317) (lf 33538124898317)) (node (lf 100949364644900102929465358) (lf 1044950569250865160) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69277219209270) (lf 9002758790178584969242) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 26939175854089) (lf 9371873825534146887724) (lf 26939175854089) (lf 26939175854089)) (node (lf 103915996881045) (lf 1157552658589745188) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002018649834406084) (lf 882782497745174540) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3547567) (lf 945846087204552740) (lf 3547567) (lf 3547567))) (node (node (lf 14563877013) (lf 9298059835337991585850) (lf 14563877013) (lf 14563877013)) (node (lf 12685107381) (lf 141301337702474) (lf 12685107381) (lf 12685107381)) (node (lf 6241869909) (lf 78073513197582) (lf 6241869909) (lf 6241869909)) (node (lf 3506545) (lf 945847188595556390) (lf 3506545) (lf 3506545))) (node (node (lf 1318945) (lf 9372026973210245202010) (lf 1318945) (lf 1318945)) (node (lf 112163609419908) (lf 891797393312530440) (lf 112163609419908) (lf 112163609419908)) (node (lf 62129453998121) (lf 882786895388819476) (lf 62129453998121) (lf 62129453998121)) (node (lf 9372062965723380514840) (lf 127550328750130) (lf 9372062965723380514840) (lf 9372062965723380514840)))) (node (node (node (lf 10403045515) (lf 9371873817837565493278) (lf 10403045515) (lf 10403045515)) (node (lf 61026049810447) (lf 1157552657113350158) (lf 61026049810447) (lf 61026049810447)) (node (lf 14027448521) (lf 639588121087950860) (lf 14027448521) (lf 14027448521)) (node (lf 113643749955258445950812216) (lf 945840589646479386) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 29139004497941) (lf 8855337970971087274030) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819292327) (lf 1157552658723962918) (lf 12819292327) (lf 12819292327)) (node (lf 122609976631495) (lf 9002956940865608237068) (lf 122609976631495) (lf 122609976631495)) (node (lf 3473693) (lf 882795695105933348) (lf 3473693) (lf 3473693))) (node (node (lf 120407060603019) (lf 9372026955618059157562) (lf 120407060603019) (lf 120407060603019)) (node (lf 8523341855) (lf 141303619731572) (lf 8523341855) (lf 8523341855)) (node (lf 16980353229) (lf 7748524301755060109326) (lf 16980353229) (lf 16980353229)) (node (lf 3383707) (lf 7382384682) (lf 3383707) (lf 3383707))) (node (node (lf 95119098552453) (lf 141303619682337) (lf 95119098552453) (lf 95119098552453)) (node (lf 48933166964745) (lf 1107975676205760520) (lf 48933166964745) (lf 48933166964745)) (node (lf 1974445) (lf 1107966880112853012) (lf 1974445) (lf 1974445)) (node (lf 9371657643955939688476) (lf 9076689904751377694788) (lf 9371657643955939688476) (lf 9371657643955939688476)))) (node (node (node (lf 86321394720901) (lf 9150368779262130241576) (lf 86321394720901) (lf 86321394720901)) (node (lf 7583703085) (lf 1157560354097512468) (lf 7583703085) (lf 7583703085)) (node (lf 119861130461395) (lf 9002704739286475030540) (lf 119861130461395) (lf 119861130461395)) (node (lf 2072701) (lf 8560181047596826542106) (lf 2072701) (lf 2072701))) (node (node (lf 117108257235077) (lf 9372062977818008420398) (lf 117108257235077) (lf 117108257235077)) (node (lf 16711622839) (lf 141301337702442) (lf 16711622839) (lf 16711622839)) (node (lf 5973286937) (lf 693632410759413774) (lf 5973286937) (lf 5973286937)) (node (lf 3359031) (lf 891803990382428198) (lf 3359031) (lf 3359031))) (node (node (lf 85837127537679366701088780) (lf 9371927884122838220872) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 466993) (lf 693632409685573640) (lf 466993) (lf 466993)) (node (lf 14967070879) (lf 1107963581846962190) (lf 14967070879) (lf 14967070879)) (node (lf 9371729694952907980816) (lf 1098987168514752554) (lf 9371729694952907980816) (lf 9371729694952907980816))) (node (node (lf 12215189671) (lf 17247322120) (lf 12215189671) (lf 12215189671)) (node (lf 1044953874766045382) (lf 115454224187400) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 62129856913457) (lf 1107966880113049620) (lf 62129856913457) (lf 62129856913457)) (node (lf 9371765730346996776988) (lf 9002956972751445442630) (lf 9371765730346996776988) (lf 9371765730346996776988)))) (node (node (node (lf 43433863667727) (lf 9371873823335123632168) (lf 43433863667727) (lf 43433863667727)) (node (lf 3892740147) (lf 945840592800858138) (lf 3892740147) (lf 3892740147)) (node (lf 102762974726248130400632852) (lf 76969169731596) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140754603131102) (lf 9076897047244492931098) (lf 140754603131102) (lf 140754603131102))) (node (node (lf 14429905049) (lf 9150422830154240180278) (lf 14429905049) (lf 14429905049)) (node (lf 67623924883483) (lf 17247977522) (lf 67623924883483) (lf 67623924883483)) (node (lf 67626341195859) (lf 747675606824828942) (lf 67626341195859) (lf 67626341195859)) (node (lf 3391829) (lf 882796793812254758) (lf 3391829) (lf 3391829))) (node (node (lf 34636696870927) (lf 9298140911126400680014) (lf 34636696870927) (lf 34636696870927)) (node (lf 1450145) (lf 747678904554258440) (lf 1450145) (lf 1450145)) (node (lf 1827025) (lf 7305649324896429572116) (lf 1827025) (lf 1827025)) (node (lf 9372026932528314974224) (lf 134148606820394) (lf 9372026932528314974224) (lf 9372026932528314974224))) (node (node (lf 128105521160359) (lf 1157506477490077708) (lf 128105521160359) (lf 128105521160359)) (node (lf 14027432077) (lf 107757106135048) (lf 14027432077) (lf 14027432077)) (node (lf 139104933028021) (lf 7305649328194964455450) (lf 139104933028021) (lf 139104933028021)) (node (lf 9371900838335818137628) (lf 9003056058540317540434) (lf 9371900838335818137628) (lf 9371900838335818137628)))))) (node (node (node (node (node (lf 1204357) (lf 9371927859933582409756) (lf 1204357) (lf 1204357)) (node (lf 1044936279962468516) (lf 747674506507853836) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 990906280989720716) (lf 1107993268392067080) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 136355885252788) (lf 9002749782979330211866) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 113811198697611) (lf 9372026945722454507560) (lf 113811198697611) (lf 113811198697611)) (node (lf 64325524299827) (lf 1098966830100152346) (lf 64325524299827) (lf 64325524299827)) (node (lf 134705007206611) (lf 1107962482066276364) (lf 134705007206611) (lf 134705007206611)) (node (lf 1056893) (lf 7231871364596804927524) (lf 1056893) (lf 1056893))) (node (node (lf 100066162573458) (lf 7896134305132256542774) (lf 100066162573458) (lf 100066162573458)) (node (lf 12617998490) (lf 141300398407748) (lf 12617998490) (lf 12617998490)) (node (lf 67626072694859) (lf 8560036925811680657422) (lf 67626072694859) (lf 67626072694859)) (node (lf 3408225) (lf 8560181054193896308774) (lf 3408225) (lf 3408225))) (node (node (lf 86441664369572614550798350) (lf 9372062995410194464846) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 46734412161093) (lf 81368826675208) (lf 46734412161093) (lf 46734412161093)) (node (lf 2105565) (lf 747678905359712276) (lf 2105565) (lf 2105565)) (node (lf 8043483061248158040088) (lf 107759522054194) (lf 8043483061248158040088) (lf 8043483061248158040088)))) (node (node (node (lf 1677860873) (lf 7600896314765679738910) (lf 1677860873) (lf 1677860873)) (node (lf 97318390243469) (lf 725164211931660302) (lf 97318390243469) (lf 97318390243469)) (node (lf 122059751022734) (lf 127551536955400) (lf 122059751022734) (lf 122059751022734)) (node (lf 139654621749430) (lf 891797393312661530) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 936836693155233932) (lf 7822230230848925761582) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1098981675520925844) (lf 141298251022372) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 9003002018649834291348) (lf 8560181039900245147660) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3457297) (lf 882795691481907236) (lf 3457297) (lf 3457297))) (node (node (lf 50031738724379) (lf 8855364999165921312826) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091061) (lf 17247977546) (lf 16980091061) (lf 16980091061)) (node (lf 6241820701) (lf 1044913185855258638) (lf 6241820701) (lf 6241820701)) (node (lf 3449251) (lf 9003056034351061729318) (lf 3449251) (lf 3449251))) (node (node (lf 1319071) (lf 9372063014101892137072) (lf 1319071) (lf 1319071)) (node (lf 5839069255) (lf 1098962979258581000) (lf 5839069255) (lf 5839069255)) (node (lf 65977744687144) (lf 81371242774548) (lf 65977744687144) (lf 65977744687144)) (node (lf 6641539521041959993372) (lf 1044950569250865202) (lf 6641539521041959993372) (lf 6641539521041959993372)))) (node (node (node (lf 42334217707533) (lf 9150566932148176764958) (lf 42334217707533) (lf 42334217707533)) (node (lf 104465417232550) (lf 725164212334313492) (lf 104465417232550) (lf 104465417232550)) (node (lf 16174948553) (lf 666609715630997516) (lf 16174948553) (lf 16174948553)) (node (lf 9445854497302812229816) (lf 84670583029786) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 46182978224149) (lf 8855364992568851546158) (lf 46182978224149) (lf 46182978224149)) (node (lf 3825655849) (lf 3355787297) (lf 3825655849) (lf 3825655849)) (node (lf 135804653068487) (lf 1098955283080577036) (lf 135804653068487) (lf 135804653068487)) (node (lf 3490079) (lf 9076689887159191650340) (lf 3490079) (lf 3490079))) (node (node (lf 8043492070650799079562) (lf 8855365006862502707272) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819292319) (lf 693631310173929480) (lf 12819292319) (lf 12819292319)) (node (lf 8523604059) (lf 1044913185855455246) (lf 8523604059) (lf 8523604059)) (node (lf 9371630615761105649680) (lf 107757106135082) (lf 9371630615761105649680) (lf 9371630615761105649680))) (node (node (lf 98967322140804) (lf 141296639508488) (lf 98967322140804) (lf 98967322140804)) (node (lf 114912455614661) (lf 891803990382395400) (lf 114912455614661) (lf 114912455614661)) (node (lf 16980517037) (lf 882786899012911124) (lf 16980517037) (lf 16980517037)) (node (lf 6862963500321660567580) (lf 1107993268392116292) (lf 6862963500321660567580) (lf 6862963500321660567580)))) (node (node (node (lf 6346382602072256233604) (lf 8043618178033072422952) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702697) (lf 84665214181402) (lf 11879702697) (lf 11879702697)) (node (lf 1744981) (lf 747674506776330252) (lf 1744981) (lf 1744981)) (node (lf 114852675792889672658288700) (lf 84670583226394) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6641530511650192507012) (lf 9371846808334429126708) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16711622825) (lf 141303619682346) (lf 16711622825) (lf 16711622825)) (node (lf 14564384921) (lf 9076491716680959082510) (lf 14564384921) (lf 14564384921)) (node (lf 3473729) (lf 1098969576328478758) (lf 3473729) (lf 3473729))) (node (node (lf 121506572230805) (lf 9372081006510169096264) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564857) (lf 882783596853706760) (lf 1564857) (lf 1564857)) (node (lf 14966972575) (lf 7231817312605183361044) (lf 14966972575) (lf 14966972575)) (node (lf 7822257235954015617040) (lf 7382581290) (lf 7822257235954015617040) (lf 7822257235954015617040))) (node (node (lf 57727112241161) (lf 141300532297736) (lf 57727112241161) (lf 57727112241161)) (node (lf 6040420427) (lf 8187625480) (lf 6040420427) (lf 6040420427)) (node (lf 1153054011328954544) (lf 945837293796212756) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 8043618171436002656284) (lf 1098987168917782598) (lf 8043618171436002656284) (lf 8043618171436002656284))))) (node (node (node (node (lf 11074117765) (lf 6862945487022662680606) (lf 11074117765) (lf 11074117765)) (node (lf 3087368235) (lf 141296639754252) (lf 3087368235) (lf 3087368235)) (node (lf 61028197556295) (lf 1098987168514752520) (lf 61028197556295) (lf 61028197556295)) (node (lf 69827109511255) (lf 747682203894595610) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 927837190414786698) (lf 8855220876281263800364) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 33538661720085) (lf 88521021800474) (lf 33538661720085) (lf 33538661720085)) (node (lf 134704470319253) (lf 945832893065084940) (lf 134704470319253) (lf 134704470319253)) (node (lf 2105597) (lf 747687705479266340) (lf 2105597) (lf 2105597))) (node (node (lf 117659959279762) (lf 9371927874227233570870) (lf 117659959279762) (lf 117659959279762)) (node (lf 8389107771) (lf 1157540566243360838) (lf 8389107771) (lf 8389107771)) (node (lf 121510733439131) (lf 882783596853936142) (lf 121510733439131) (lf 121510733439131)) (node (lf 3514795) (lf 891803993872318502) (lf 3514795) (lf 3514795))) (node (node (lf 14966579355) (lf 9372026969911710318676) (lf 14966579355) (lf 14966579355)) (node (lf 5637734469) (lf 1107966880112607240) (lf 5637734469) (lf 5637734469)) (node (lf 1777825) (lf 7748380189865518874644) (lf 1777825) (lf 1777825)) (node (lf 9371765728147973521432) (lf 945864778902454322) (lf 9371765728147973521432) (lf 9371765728147973521432)))) (node (node (node (lf 22541666230281) (lf 9150422816960100646942) (lf 22541666230281) (lf 22541666230281)) (node (lf 11611185293) (lf 78068144414734) (lf 11611185293) (lf 11611185293)) (node (lf 5436465169) (lf 6124958620587021942796) (lf 5436465169) (lf 5436465169)) (node (lf 2039929) (lf 84669777657882) (lf 2039929) (lf 2039929))) (node (node (lf 1220755) (lf 9371765740242601426990) (lf 1220755) (lf 1220755)) (node (lf 1499191) (lf 1157532867514368038) (lf 1499191) (lf 1499191)) (node (lf 65426781003847) (lf 1044912086343827468) (lf 65426781003847) (lf 65426781003847)) (node (lf 3424537) (lf 90167335862308) (lf 3424537) (lf 3424537))) (node (node (lf 49481915793435) (lf 8043735281518988918842) (lf 49481915793435) (lf 49481915793435)) (node (lf 4228341791) (lf 141302814326888) (lf 4228341791) (lf 4228341791)) (node (lf 14832853205) (lf 7305793436785970806798) (lf 14832853205) (lf 14832853205)) (node (lf 3391869) (lf 9076897053841562697766) (lf 3391869) (lf 3391869))) (node (node (lf 1351717) (lf 88520082333708) (lf 1351717) (lf 1351717)) (node (lf 117661570236615) (lf 90162772344840) (lf 117661570236615) (lf 117661570236615)) (node (lf 136904835670185) (lf 882786895388885012) (lf 136904835670185) (lf 136904835670185)) (node (lf 7600770212876601507868) (lf 115456908869682) (lf 7600770212876601507868) (lf 7600770212876601507868)))) (node (node (node (lf 41784394776589) (lf 9372062969021915398174) (lf 41784394776589) (lf 41784394776589)) (node (lf 104465350049934) (lf 891794094777704468) (lf 104465350049934) (lf 104465350049934)) (node (lf 50033618231379) (lf 666609718852222988) (lf 50033618231379) (lf 50033618231379)) (node (lf 69827377979451) (lf 8560172040397571784730) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 117108257235091) (lf 9150539919346505515054) (lf 117108257235091) (lf 117108257235091)) (node (lf 8120639541) (lf 141300398063658) (lf 8120639541) (lf 8120639541)) (node (lf 5973401685) (lf 7305577264003856629774) (lf 5973401685) (lf 5973401685)) (node (lf 3506473) (lf 1107975676206071844) (lf 3506473) (lf 3506473))) (node (node (lf 8043618172539877081226) (lf 9150539933640156676168) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 17114325151) (lf 882782497342062600) (lf 17114325151) (lf 17114325151)) (node (lf 6376054815) (lf 8560235084195285319694) (lf 6376054815) (lf 6376054815)) (node (lf 8043483056850111528976) (lf 1098986069003108394) (lf 8043483056850111528976) (lf 8043483056850111528976))) (node (node (lf 3154452519) (lf 81372517662728) (lf 3154452519) (lf 3154452519)) (node (lf 128107668906183) (lf 91266847391752) (lf 128107668906183) (lf 128107668906183)) (node (lf 69826572574799) (lf 9002902902068126203924) (lf 69826572574799) (lf 69826572574799)) (node (lf 8043564128240474112028) (lf 107760327704644) (lf 8043564128240474112028) (lf 8043564128240474112028)))) (node (node (node (lf 7527046286980976582788) (lf 9371783751342576058408) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11879686289) (lf 141297579343898) (lf 11879686289) (lf 11879686289)) (node (lf 64327672045651) (lf 747674508923813900) (lf 64327672045651) (lf 64327672045651)) (node (lf 16980549821) (lf 9076743924857162055706) (lf 16980549821) (lf 16980549821))) (node (node (lf 7822230220957683957892) (lf 9371909858729212428340) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 67624059232307) (lf 108862456250418) (lf 67624059232307) (lf 67624059232307)) (node (lf 16711885001) (lf 738668407570071566) (lf 16711885001) (lf 16711885001)) (node (lf 3424585) (lf 91264431570982) (lf 3424585) (lf 3424585))) (node (node (lf 121508719730837) (lf 9372026965513663807564) (lf 121508719730837) (lf 121508719730837)) (node (lf 1548473) (lf 1044913185854963720) (lf 1548473) (lf 1548473)) (node (lf 778321) (lf 8559982885914686996500) (lf 778321) (lf 778321)) (node (lf 9371783738148436525072) (lf 1044950569250865194) (lf 9371783738148436525072) (lf 9371783738148436525072))) (node (node (lf 89462576903014139050622984) (lf 17247879176) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 42336231399437) (lf 115454224252936) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528305913909) (lf 81372048637972) (lf 66528305913909) (lf 66528305913909)) (node (lf 9371783744745506291740) (lf 1098993765584617546) (lf 9371783744745506291740) (lf 9371783744745506291740))))) (node (node (node (node (lf 13221798021) (lf 9371720695450234617886) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131685) (lf 1157540562351046668) (lf 26941055131685) (lf 26941055131685)) (node (lf 61028197556239) (lf 134148203823112) (lf 61028197556239) (lf 61028197556239)) (node (lf 69277286588502) (lf 7748380193164053757978) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 9346855575561) (lf 9371783753541599313964) (lf 9346855575561) (lf 9346855575561)) (node (lf 101716973625493) (lf 1157533966891794468) (lf 101716973625493) (lf 101716973625493)) (node (lf 134705007206597) (lf 1107962482066341900) (lf 134705007206597) (lf 134705007206597)) (node (lf 3449251) (lf 882795691481841700) (lf 3449251) (lf 3449251))) (node (node (lf 10330573028833030774792) (lf 8043681238323460374586) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4094009373) (lf 1157560357452955718) (lf 4094009373) (lf 4094009373)) (node (lf 122060556427418) (lf 1044913185855193102) (lf 122060556427418) (lf 122060556427418)) (node (lf 3441009) (lf 1098969576328740902) (lf 3441009) (lf 3441009))) (node (node (lf 14966579343) (lf 9372062999808240975958) (lf 14966579343) (lf 14966579343)) (node (lf 117111478853765) (lf 84665214124040) (lf 117111478853765) (lf 117111478853765)) (node (lf 1908841) (lf 9076545763175022510100) (lf 1908841) (lf 1908841)) (node (lf 9371873814539030609944) (lf 1107994367903711282) (lf 9371873814539030609944) (lf 9371873814539030609944)))) (node (node (node (lf 324281165013975049) (lf 8043699237328807100446) (lf 324281165013975049) (lf 324281165013975049)) (node (lf 25841409253391) (lf 1157533965415399438) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436416017) (lf 639588117866725388) (lf 5436416017) (lf 5436416017)) (node (lf 66528306077785) (lf 882790193923768346) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1728659) (lf 9297996778346138517550) (lf 1728659) (lf 1728659)) (node (lf 11437512784544570728486) (lf 91264431472673) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 135804250415303) (lf 76974001831948) (lf 135804250415303) (lf 135804250415303)) (node (lf 3375389) (lf 882795691884707876) (lf 3375389) (lf 3375389))) (node (node (lf 102814874558611) (lf 9371927876426256826426) (lf 102814874558611) (lf 102814874558611)) (node (lf 8523341879) (lf 141303619682414) (lf 8523341879) (lf 8523341879)) (node (lf 14832804045) (lf 9002893891570336563214) (lf 14832804045) (lf 14832804045)) (node (lf 3506557) (lf 108856349179946) (lf 3506557) (lf 3506557))) (node (node (lf 3489988645) (lf 17247584289) (lf 3489988645) (lf 3489988645)) (node (lf 1646665) (lf 90164919828488) (lf 1646665) (lf 1646665)) (node (lf 136355079848104) (lf 1044916484390141972) (lf 136355079848104) (lf 136355079848104)) (node (lf 8855148809891132719132) (lf 891820483325509700) (lf 8855148809891132719132) (lf 8855148809891132719132)))) (node (node (node (lf 95118293049483) (lf 7600842277067709333544) (lf 95118293049483) (lf 95118293049483)) (node (lf 7583703087) (lf 1157552657516003348) (lf 7583703087) (lf 7583703087)) (node (lf 120410953392339) (lf 693631311784656908) (lf 120410953392339) (lf 120410953392339)) (node (lf 69277555056698) (lf 882790197547794458) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 99516339658901) (lf 9150666020136072118318) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416639157) (lf 4966400033) (lf 12416639157) (lf 12416639157)) (node (lf 8120901717) (lf 666610818363850766) (lf 8120901717) (lf 8120901717)) (node (lf 3506477) (lf 90168141660196) (lf 3506477) (lf 3506477))) (node (node (lf 51129237069845) (lf 9371909869724328706120) (lf 51129237069845) (lf 51129237069845)) (node (lf 516145) (lf 1107962482066030600) (lf 516145) (lf 516145)) (node (lf 14967070935) (lf 1044913186258354190) (lf 14967070935) (lf 14967070935)) (node (lf 9371702673355143708688) (lf 945864778902454314) (lf 9371702673355143708688) (lf 9371702673355143708688))) (node (node (lf 100617059377319) (lf 91268122460168) (lf 100617059377319) (lf 100617059377319)) (node (lf 972891882211819716) (lf 107756703268872) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 69276749652014) (lf 1044916484390338580) (lf 69276749652014) (lf 69276749652014)) (node (lf 9371756723147742019612) (lf 108859839037510) (lf 9371756723147742019612) (lf 9371756723147742019612)))) (node (node (node (lf 43432789811215) (lf 8855364989270316662824) (lf 43432789811215) (lf 43432789811215)) (node (lf 32439284441139) (lf 141297579540506) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135158293) (lf 9002758782482003574796) (lf 64327135158293) (lf 64327135158293)) (node (lf 69826975227999) (lf 1044919784133427226) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 14429659283) (lf 9372080995515052818484) (lf 14429659283) (lf 14429659283)) (node (lf 32439015923739) (lf 17247879218) (lf 32439015923739) (lf 32439015923739)) (node (lf 51133398278219) (lf 9076536752677232869390) (lf 51133398278219) (lf 51133398278219)) (node (lf 3457357) (lf 882796791396335654) (lf 3457357) (lf 3457357))) (node (node (lf 8117414157133615939724) (lf 9150548944137946316878) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1515697) (lf 78073512968200) (lf 1515697) (lf 1515697)) (node (lf 106390194915959185433296928) (lf 6125057704176870785044) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 9371864802941729341456) (lf 115456908869674) (lf 9371864802941729341456) (lf 9371864802941729341456))) (node (node (lf 101716168335525) (lf 141303753916424) (lf 101716168335525) (lf 101716168335525)) (node (lf 12249052440094493409292) (lf 135247849472008) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 65978550091828) (lf 738675004102967322) (lf 65978550091828) (lf 65978550091828)) (node (lf 9371864809538799108124) (lf 127551536955466) (lf 9371864809538799108124) (lf 9371864809538799108124))))) (node (node (node (node (lf 581641) (lf 6863008537417445982238) (lf 581641) (lf 581641)) (node (lf 90671650296583557193433100) (lf 1157560353560641548) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912858267791) (lf 115456103563272) (lf 114912858267791) (lf 114912858267791)) (node (lf 140204444672215) (lf 9076545766473557393434) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 44531361898505) (lf 9371927868729675431980) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702859460773) (lf 141298250924068) (lf 134702859460773) (lf 134702859460773)) (node (lf 8117540287063797563540) (lf 7748515293456293724172) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3383707) (lf 1044925280483098660) (lf 3383707) (lf 3383707))) (node (node (lf 972878685320454292) (lf 9371846811632964010042) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 12685107373) (lf 141302814277706) (lf 12685107373) (lf 12685107373)) (node (lf 6241869901) (lf 882783596854001678) (lf 6241869901) (lf 6241869901)) (node (lf 3539313) (lf 9002956955159259398182) (lf 3539313) (lf 3539313))) (node (node (lf 270367) (lf 9298276025712291807322) (lf 270367) (lf 270367)) (node (lf 116561655931012) (lf 84667361607688) (lf 116561655931012) (lf 116561655931012)) (node (lf 66527500509225) (lf 891794094777778196) (lf 66527500509225) (lf 66527500509225)) (node (lf 9372080980121890029592) (lf 7382581298) (lf 9372080980121890029592) (lf 9372080980121890029592)))) (node (node (node (lf 84671925944459) (lf 8043735266125826129950) (lf 84671925944459) (lf 84671925944459)) (node (lf 61026049777679) (lf 141296774529038) (lf 61026049777679) (lf 61026049777679)) (node (lf 16174948559) (lf 5682263784414951669772) (lf 16174948559) (lf 16174948559)) (node (lf 113643749955258445145505848) (lf 1044919782925025306) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 46731190542357) (lf 9150485876150976970798) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802505322663) (lf 141298385141798) (lf 135802505322663) (lf 135802505322663)) (node (lf 14967038163) (lf 945832895749701644) (lf 14967038163) (lf 14967038163)) (node (lf 3490077) (lf 891802891139465252) (lf 3490077) (lf 3490077))) (node (node (lf 102815008776331) (lf 9298276008120105762874) (lf 102815008776331) (lf 102815008776331)) (node (lf 12819325111) (lf 135250735743094) (lf 12819325111) (lf 12819325111)) (node (lf 14832738461) (lf 8560181040999756775438) (lf 14832738461) (lf 14832738461)) (node (lf 3539327) (lf 134148203626538) (lf 3539327) (lf 3539327))) (node (node (lf 99517145063557) (lf 134151224172660) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729259986953) (lf 90168141053960) (lf 57729259986953) (lf 57729259986953)) (node (lf 2072781) (lf 81372048146452) (lf 2072781) (lf 2072781)) (node (lf 6862945485923151052828) (lf 891820486546735172) (lf 6862945485923151052828) (lf 6862945485923151052828)))) (node (node (node (lf 95118293082253) (lf 9371729708147047514152) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288670225) (lf 88520619147284) (lf 3288670225) (lf 3288670225)) (node (lf 981902380739747986) (lf 9076491715581447454732) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 68727732084829) (lf 891797395997245466) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 117110136316053) (lf 9372080992216517935150) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416622761) (lf 127550328487969) (lf 12416622761) (lf 12416622761)) (node (lf 8120901657) (lf 693632411296284686) (lf 8120901657) (lf 8120901657)) (node (lf 3424567) (lf 91264431505446) (lf 3424567) (lf 3424567))) (node (node (lf 85837127663781805736280084) (lf 9298239987019668127816) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1056825) (lf 738668406630367240) (lf 1056825) (lf 1056825)) (node (lf 14967038159) (lf 6051225691885624573972) (lf 14967038159) (lf 14967038159)) (node (lf 6862999522521609830416) (lf 1107994367903711274) (lf 6862999522521609830416) (lf 6862999522521609830416))) (node (node (lf 12215238823) (lf 3355713544) (lf 12215238823) (lf 12215238823)) (node (lf 1044953874766045380) (lf 127550328487944) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 13577380161132323012656) (lf 81372048343060) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 7379535384781250838556) (lf 945864781586907206) (lf 7379535384781250838556) (lf 7379535384781250838556)))) (node (node (node (lf 113809185431691) (lf 9298140890235679752232) (lf 113809185431691) (lf 113809185431691)) (node (lf 3892756531) (lf 1157540563290570778) (lf 3892756531) (lf 3892756531)) (node (lf 102762974726248130400518164) (lf 891789696731267084) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1153061708849987774) (lf 1098962979661971482) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 12282224787) (lf 9297996782744185028662) (lf 12282224787) (lf 12282224787)) (node (lf 104466222637210) (lf 891820487016497220) (lf 104466222637210) (lf 104466222637210)) (node (lf 52232909905947) (lf 7231871352502177021966) (lf 52232909905947) (lf 52232909905947)) (node (lf 3424597) (lf 9002893904764476096550) (lf 3424597) (lf 3424597))) (node (node (lf 52228882915343) (lf 9371927887421373104206) (lf 52228882915343) (lf 52228882915343)) (node (lf 2105521) (lf 81366679191560) (lf 2105521) (lf 2105521)) (node (lf 2105567) (lf 738671707715567636) (lf 2105567) (lf 2105567)) (node (lf 9372062961325334003728) (lf 891820483057057842) (lf 9372062961325334003728) (lf 9372062961325334003728))) (node (node (lf 128105521160357) (lf 725164211797442572) (lf 128105521160357) (lf 128105521160357)) (node (lf 14832738501) (lf 945863679390810120) (lf 14832738501) (lf 14832738501)) (node (lf 136905641074869) (lf 738675006250450970) (lf 136905641074869) (lf 136905641074869)) (node (lf 9371909845535072895004) (lf 1044950570459005010) (lf 9371909845535072895004) (lf 9371909845535072895004)))))) (node (node (node (node (node (lf 1204363) (lf 9372026939125384740892) (lf 1204363) (lf 1204363)) (node (lf 1044936280432255142) (lf 747674512614801420) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1695823) (lf 107760327360520) (lf 1695823) (lf 1695823)) (node (lf 138554908508340) (lf 9076536759274302636058) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 113811198828687) (lf 9372062974519473537064) (lf 113811198828687) (lf 113811198828687)) (node (lf 29140480991253) (lf 1157559254988521498) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510330785941) (lf 76974001569804) (lf 121510330785941) (lf 121510330785941)) (node (lf 1056889) (lf 7305658340891777351716) (lf 1056889) (lf 1056889))) (node (node (lf 117658348617874) (lf 9150512902146787754038) (lf 117658348617874) (lf 117658348617874)) (node (lf 12752216218) (lf 1157559257807093828) (lf 12752216218) (lf 12752216218)) (node (lf 50033349713947) (lf 9002758783581515202574) (lf 50033349713947) (lf 50033349713947)) (node (lf 3440993) (lf 891803993067012134) (lf 3440993) (lf 3440993))) (node (node (lf 10551960982613844549646) (lf 9372081009808703979598) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 46184589230149) (lf 945837291111350280) (lf 46184589230149) (lf 46184589230149)) (node (lf 1810593) (lf 7231871355800711905300) (lf 1810593) (lf 1810593)) (node (lf 6641539518842936737816) (lf 1107993268392067122) (lf 6641539518842936737816) (lf 6641539518842936737816)))) (node (node (node (lf 2751602697) (lf 7822257243650597011486) (lf 2751602697) (lf 2751602697)) (node (lf 11879686309) (lf 747675606019481614) (lf 11879686309) (lf 11879686309)) (node (lf 999913480378695822) (lf 8188182536) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 136356019486902) (lf 84667361738778) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 7674638256168252850316) (lf 9150395804158429397038) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1098979476296204436) (lf 91262283989025) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1761367) (lf 9076689873965052117004) (lf 1761367) (lf 1761367)) (node (lf 3490065) (lf 891802890870865956) (lf 3490065) (lf 3490065))) (node (node (lf 50031738740763) (lf 9150512904345811009594) (lf 50031738740763) (lf 50031738740763)) (node (lf 12684992669) (lf 1157552661676752978) (lf 12684992669) (lf 12684992669)) (node (lf 8389369933) (lf 78072707956750) (lf 8389369933) (lf 8389369933)) (node (lf 3506553) (lf 9076843010646034153510) (lf 3506553) (lf 3506553))) (node (node (lf 1319069) (lf 9372081028500401651824) (lf 1319069) (lf 1319069)) (node (lf 5839118407) (lf 1107970178647539720) (lf 5839118407) (lf 5839118407)) (node (lf 136905372803273) (lf 1098959680723828756) (lf 136905372803273) (lf 136905372803273)) (node (lf 6862900449926877265948) (lf 115456103563314) (lf 6862900449926877265948) (lf 6862900449926877265948)))) (node (node (node (lf 42334217805837) (lf 9298140884738121613342) (lf 42334217805837) (lf 42334217805837)) (node (lf 96768768655502) (lf 747678904554364948) (lf 96768768655502) (lf 96768768655502)) (node (lf 14027399313) (lf 7748299120674179547148) (lf 14027399313) (lf 14027399313)) (node (lf 9445854497302006923448) (lf 7305793443383040573466) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 46182978256917) (lf 9150512897748741242926) (lf 46182978256917) (lf 46182978256917)) (node (lf 3825655833) (lf 10804936746) (lf 3825655833) (lf 3825655833)) (node (lf 14967038151) (lf 6051198666989325418510) (lf 14967038151) (lf 14967038151)) (node (lf 3522847) (lf 891802894360690724) (lf 3522847) (lf 3522847))) (node (node (lf 8043618172539944263826) (lf 9150512912042392404040) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 17114325175) (lf 747674506507681800) (lf 17114325175) (lf 17114325175)) (node (lf 6376087583) (lf 78072708153358) (lf 6376087583) (lf 6376087583)) (node (lf 5829873768000938803216) (lf 945863679390810154) (lf 5829873768000938803216) (lf 5829873768000938803216))) (node (node (lf 98967590576260) (lf 88520215609352) (lf 98967590576260) (lf 98967590576260)) (node (lf 119310502125765) (lf 91264431472648) (lf 119310502125765) (lf 119310502125765)) (node (lf 16174915757) (lf 891794095046443028) (lf 16174915757) (lf 16174915757)) (node (lf 8043555121041219354652) (lf 107760327409732) (lf 8043555121041219354652) (lf 8043555121041219354652)))) (node (node (node (lf 7526974222789667537028) (lf 8855274917277769089064) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702673) (lf 88521021145114) (lf 11879702673) (lf 11879702673)) (node (lf 48933972369477) (lf 747674507313201164) (lf 48933972369477) (lf 48933972369477)) (node (lf 14020102025499227422780) (lf 8560235090792355086362) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 7822122132367603810436) (lf 9371864822732938641460) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16711622809) (lf 135248588226602) (lf 16711622809) (lf 16711622809)) (node (lf 14564368585) (lf 693632416128122894) (lf 14564368585) (lf 14564368585)) (node (lf 3506497) (lf 91267652730918) (lf 3506497) (lf 3506497))) (node (node (lf 103914386186381) (lf 9371873843126332932172) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564849) (lf 891790796242665480) (lf 1564849) (lf 1564849)) (node (lf 17114587295) (lf 7305604288900155785236) (lf 17114587295) (lf 17114587295)) (node (lf 8043618164838932889616) (lf 134148203823146) (lf 8043618164838932889616) (lf 8043618164838932889616))) (node (node (lf 57727112224777) (lf 17247584264) (lf 57727112224777) (lf 57727112224777)) (node (lf 6040436811) (lf 107756703334408) (lf 6040436811) (lf 6040436811)) (node (lf 2007157) (lf 9003056024455457079316) (lf 2007157) (lf 2007157)) (node (lf 8855274910680699322396) (lf 1107994368172539974) (lf 8855274910680699322396) (lf 8855274910680699322396))))) (node (node (node (node (lf 13221601413) (lf 8043537107742221467678) (lf 13221601413) (lf 13221601413)) (node (lf 3892674603) (lf 141296639819788) (lf 3892674603) (lf 3892674603)) (node (lf 43435743043599) (lf 108859839004680) (lf 43435743043599) (lf 43435743043599)) (node (lf 69827109511223) (lf 7231871359099246788634) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 927837191354318991) (lf 9371729710346070769708) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 64324987297813) (lf 141297579933722) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704738771141) (lf 1044912086343630860) (lf 134704738771141) (lf 134704738771141)) (node (lf 2105593) (lf 9002758795676143108132) (lf 2105593) (lf 2105593))) (node (node (lf 1253401) (lf 9372026953419035902006) (lf 1253401) (lf 1253401)) (node (lf 4094074925) (lf 1157552660871446598) (lf 4094074925) (lf 4094074925)) (node (lf 122060556427474) (lf 891790796242894862) (lf 122060556427474) (lf 122060556427474)) (node (lf 3539297) (lf 945847186716442662) (lf 3539297) (lf 3539297))) (node (node (lf 105014032031887) (lf 9372062998708729348180) (lf 105014032031887) (lf 105014032031887)) (node (lf 5637767237) (lf 81372047900680) (lf 5637767237) (lf 5637767237)) (node (lf 2105553) (lf 8560036929110215540756) (lf 2105553) (lf 2105553)) (node (lf 8043618169236979400728) (lf 1044943972181000242) (lf 8043618169236979400728) (lf 8043618169236979400728)))) (node (node (node (lf 40133852274697) (lf 9297996769550045495326) (lf 40133852274697) (lf 40133852274697)) (node (lf 846773498580074636) (lf 88520215904270) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7583965261) (lf 639588115719241740) (lf 7583965261) (lf 7583965261)) (node (lf 66528440393833) (lf 1098962979258712090) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10403094675) (lf 7600896323561772761134) (lf 10403094675) (lf 10403094675)) (node (lf 65424767508531) (lf 891803990382395425) (lf 65424767508531) (lf 65424767508531)) (node (lf 12618104422856315822150) (lf 76973196525580) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 3473689) (lf 1107975676205875236) (lf 3473689) (lf 3473689))) (node (node (lf 49481915809819) (lf 8855419042361449857082) (lf 49481915809819) (lf 49481915809819)) (node (lf 8523341883) (lf 1157559260223012968) (lf 8523341883) (lf 8523341883)) (node (lf 14832853197) (lf 882783597256802318) (lf 14832853197) (lf 14832853197)) (node (lf 3416479) (lf 1098969576731738150) (lf 3416479) (lf 3416479))) (node (node (lf 29140078370853) (lf 141296773898254) (lf 29140078370853) (lf 29140078370853)) (node (lf 13826064583) (lf 90163309215752) (lf 13826064583) (lf 13826064583)) (node (lf 136355549880520) (lf 891794094777843732) (lf 136355549880520) (lf 136355549880520)) (node (lf 7822131141761518780444) (lf 1099005860212703282) (lf 7822131141761518780444) (lf 7822131141761518780444)))) (node (node (node (lf 41784394874893) (lf 9372080983420424912926) (lf 41784394874893) (lf 41784394874893)) (node (lf 1450033) (lf 891794098737430548) (lf 1450033) (lf 1450033)) (node (lf 5772050515) (lf 6051225687487578062860) (lf 5772050515) (lf 5772050515)) (node (lf 68727731871803) (lf 882790196742488090) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 117108525670547) (lf 8855401021365870575662) (lf 117108525670547) (lf 117108525670547)) (node (lf 3825541145) (lf 108856349114401) (lf 3825541145) (lf 3825541145)) (node (lf 8120901719) (lf 8559955861018387841038) (lf 8120901719) (lf 8120901719)) (node (lf 3522857) (lf 90168141365284) (lf 3522857) (lf 3522857))) (node (node (lf 1286173) (lf 9371900862525073948744) (lf 1286173) (lf 1286173)) (node (lf 9371806279240076607646) (lf 891789696731021320) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8523604047) (lf 945833994456023054) (lf 8523604047) (lf 8523604047)) (node (lf 9371648630159615164432) (lf 1107993268392067114) (lf 9371648630159615164432) (lf 9371648630159615164432))) (node (node (lf 3691323431) (lf 141297176444936) (lf 3691323431) (lf 3691323431)) (node (lf 128107132035269) (lf 1098969576328445960) (lf 128107132035269) (lf 128107132035269)) (node (lf 69826572574767) (lf 9076689878363098628116) (lf 69826572574767) (lf 69826572574767)) (node (lf 9371729701549977747484) (lf 945864778902487110) (lf 9371729701549977747484) (lf 9371729701549977747484)))) (node (node (node (lf 1171471) (lf 7600959370658021179432) (lf 1171471) (lf 1171471)) (node (lf 11879653521) (lf 891801247240732698) (lf 11879653521) (lf 11879653521)) (node (lf 51132995624981) (lf 7748380185467472363532) (lf 51132995624981) (lf 51132995624981)) (node (lf 1153060609204125884) (lf 945840592331096090) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 7822230220957885309060) (lf 9371927873127721943092) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 67624059232283) (lf 17247584306) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564270233) (lf 7231862345302922264590) (lf 14564270233) (lf 14564270233)) (node (lf 3490121) (lf 945847186716246054) (lf 3490121) (lf 3490121))) (node (node (lf 6936696433977169445004) (lf 9372062994310682837068) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1548465) (lf 78072707661832) (lf 1548465) (lf 1548465)) (node (lf 761945) (lf 9002704743684521541652) (lf 761945) (lf 761945)) (node (lf 7600959357463881646096) (lf 115456103563306) (lf 7600959357463881646096) (lf 7600959357463881646096))) (node (node (lf 89464347826477860678582280) (lf 134151224066056) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 12249052440094493458500) (lf 127550328553480) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 68727329169461) (lf 1098959681127088148) (lf 68727329169461) (lf 68727329169461)) (node (lf 8043681221830785957916) (lf 1108000964973576266) (lf 8043681221830785957916) (lf 8043681221830785957916))))) (node (node (node (node (lf 882795696851353733) (lf 6862972508620426952734) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 33538124898341) (lf 1157552656979132428) (lf 33538124898341) (lf 33538124898341)) (node (lf 61028197523471) (lf 135247849668616) (lf 61028197523471) (lf 61028197523471)) (node (lf 69277286588470) (lf 8560036932408750424090) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 26939175854093) (lf 9371846803936382615596) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702591025317) (lf 141298250629156) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510330671253) (lf 76974001635340) (lf 121510330671253) (lf 121510330671253)) (node (lf 3482023) (lf 891802890870800420) (lf 3482023) (lf 3482023))) (node (node (lf 84628054252200188107194376) (lf 8855337977568157040698) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8389107757) (lf 108860309192774) (lf 8389107757) (lf 8389107757)) (node (lf 120960977617050) (lf 78072707891214) (lf 120960977617050) (lf 120960977617050)) (node (lf 3457393) (lf 91267652993062) (lf 3457393) (lf 3457393))) (node (node (lf 14966841503) (lf 9372081014206750490710) (lf 14966841503) (lf 14966841503)) (node (lf 117111747289221) (lf 84665750994952) (lf 117111747289221) (lf 117111747289221)) (node (lf 66528037642313) (lf 747678910191550484) (lf 66528037642313) (lf 66528037642313)) (node (lf 9371900836136794882072) (lf 108859839004722) (lf 9371900836136794882072) (lf 9371900836136794882072)))) (node (node (node (lf 9597722763) (lf 8043708244528061857822) (lf 9597722763) (lf 9597722763)) (node (lf 61026049810471) (lf 141296774234126) (lf 61026049810471) (lf 61026049810471)) (node (lf 7583965201) (lf 8559928838321111941132) (lf 7583965201) (lf 7583965201)) (node (lf 66528306077753) (lf 891797393312727066) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161240211) (lf 9371783754641110941742) (lf 14161240211) (lf 14161240211)) (node (lf 12416639143) (lf 91268122755110) (lf 12416639143) (lf 12416639143)) (node (lf 14564384967) (lf 8560235083095773691916) (lf 14564384967) (lf 14564384967)) (node (lf 3391773) (lf 7748515306650433257508) (lf 3391773) (lf 3391773))) (node (node (lf 120407060603027) (lf 9150666026733141884986) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228243487) (lf 141303753916526) (lf 4228243487) (lf 4228243487)) (node (lf 16980353237) (lf 882783600478027790) (lf 16980353237) (lf 16980353237)) (node (lf 3539325) (lf 4966465578) (lf 3539325) (lf 3539325))) (node (node (lf 3490021413) (lf 141302814277665) (lf 3490021413) (lf 3490021413)) (node (lf 57729259987013) (lf 945846087204503560) (lf 57729259987013) (lf 57729259987013)) (node (lf 1117024664621220008) (lf 81371242840084) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 9150296715071022415900) (lf 7748524331441874059332) (lf 9150296715071022415900) (lf 9150296715071022415900)))) (node (node (node (lf 112710479093899) (lf 7895990182247599030312) (lf 112710479093899) (lf 112710479093899)) (node (lf 3288703017) (lf 141297177182228) (lf 3288703017) (lf 3288703017)) (node (lf 118211795902611) (lf 7305604284502109274124) (lf 118211795902611) (lf 118211795902611)) (node (lf 68177976049722) (lf 891797393581326362) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 117108525703317) (lf 9298239972726016966702) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416639145) (lf 17247584298) (lf 12416639145) (lf 12416639145)) (node (lf 5973385241) (lf 6051225688587089690638) (lf 5973385241) (lf 5973385241)) (node (lf 3391797) (lf 91262820892710) (lf 3391797) (lf 3391797))) (node (node (lf 33537051025421) (lf 9150566955237920948296) (lf 33537051025421) (lf 33537051025421)) (node (lf 499769) (lf 76974001324040) (lf 499769) (lf 499769)) (node (lf 14967070927) (lf 1044913187063660558) (lf 14967070927) (lf 14967070927)) (node (lf 6862963493724590800912) (lf 1044943972181000234) (lf 6862963493724590800912) (lf 6862963493724590800912))) (node (node (lf 100067236446375) (lf 141298384551944) (lf 100067236446375) (lf 100067236446375)) (node (lf 1044949476249747652) (lf 108856349114376) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 69276682272814) (lf 81371243036692) (lf 69276682272814) (lf 69276682272814)) (node (lf 6863008536317934354460) (lf 8560235114981610897478) (lf 6863008536317934354460) (lf 6863008536317934354460)))) (node (node (node (lf 43433863553039) (lf 9150512894450206359592) (lf 43433863553039) (lf 43433863553039)) (node (lf 31889461510195) (lf 945840589646340122) (lf 31889461510195) (lf 31889461510195)) (node (lf 64327135043605) (lf 9076545758776975998988) (lf 64327135043605) (lf 64327135043605)) (node (lf 115457138711704186634616894) (lf 1098962979259269146) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 12282224793) (lf 7379535399074901999670) (lf 12282224793) (lf 12282224793)) (node (lf 67623924949035) (lf 141303619682354) (lf 67623924949035) (lf 67623924949035)) (node (lf 67626206978123) (lf 738668412401909774) (lf 67626206978123) (lf 67626206978123)) (node (lf 3490125) (lf 7748515307749944885286) (lf 3490125) (lf 3490125))) (node (node (lf 8117414157133615890572) (lf 9298122896727891165262) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1515681) (lf 693635708220506120) (lf 1515681) (lf 1515681)) (node (lf 1827037) (lf 738671705568083988) (lf 1827037) (lf 1827037)) (node (lf 9371873810140984098832) (lf 134148204118058) (lf 9371873810140984098832) (lf 9371873810140984098832))) (node (node (lf 128104447402149) (lf 10805526536) (lf 128104447402149) (lf 128104447402149)) (node (lf 14027432133) (lf 8187691016) (lf 14027432133) (lf 14027432133)) (node (lf 68177573347380) (lf 738675004639838234) (lf 68177573347380) (lf 68177573347380)) (node (lf 9371873816738053865500) (lf 8188182602) (lf 9371873816738053865500) (lf 9371873816738053865500))))) (node (node (node (node (lf 319503) (lf 8043600158137004769310) (lf 319503) (lf 319503)) (node (lf 11068316686594672508964) (lf 88520082276364) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 122609439662223) (lf 1098993765584617480) (lf 122609439662223) (lf 122609439662223)) (node (lf 140204444672183) (lf 747682208726433818) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 82209907429036952849072140) (lf 9372026947921477763116) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 134702322458773) (lf 1157559255659610148) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406036) (lf 882782500966400012) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3375377) (lf 90167335796772) (lf 3375377) (lf 3375377))) (node (node (lf 1269787) (lf 8043699252721969889338) (lf 1269787) (lf 1269787)) (node (lf 12685107357) (lf 17247879242) (lf 12685107357) (lf 12685107357)) (node (lf 8389369947) (lf 891790796242960398) (lf 8389369947) (lf 8389369947)) (node (lf 3375481) (lf 9076743931454231822374) (lf 3375481) (lf 3375481))) (node (node (lf 270365) (lf 9372063002007264231514) (lf 270365) (lf 270365)) (node (lf 116561924366468) (lf 945840589646282760) (lf 116561924366468) (lf 116561924366468)) (node (lf 65978214719560) (lf 81368826855444) (lf 65978214719560) (lf 65978214719560)) (node (lf 6198817663272125448220) (lf 134148203823154) (lf 6198817663272125448220) (lf 6198817663272125448220)))) (node (node (node (lf 1155085) (lf 9371900839435329765406) (lf 1155085) (lf 1155085)) (node (lf 97318524477583) (lf 1157559254183215118) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027448465) (lf 6124985642184786214924) (lf 14027448465) (lf 14027448465)) (node (lf 113643749955257345633878072) (lf 84669777723418) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 46732801155093) (lf 9371846805035894243374) (lf 46732801155093) (lf 46732801155093)) (node (lf 16577388711) (lf 1157559255793827878) (lf 16577388711) (lf 16577388711)) (node (lf 135804116164807) (lf 9003056020057410568204) (lf 135804116164807) (lf 135804116164807)) (node (lf 3522845) (lf 7748524313849688014884) (lf 3522845) (lf 3522845))) (node (node (lf 120407194820747) (lf 9372062984415078187066) (lf 120407194820747) (lf 120407194820747)) (node (lf 12819325103) (lf 141303753949302) (lf 12819325103) (lf 12819325103)) (node (lf 1826911) (lf 9002902898769591320590) (lf 1826911) (lf 1826911)) (node (lf 5756068777307456864272) (lf 135247849472042) (lf 5756068777307456864272) (lf 5756068777307456864272))) (node (node (lf 99517413499013) (lf 141303753916449) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259970569) (lf 91262283989000) (lf 57729259970569) (lf 57729259970569)) (node (lf 2072749) (lf 7305793440084505690132) (lf 2072749) (lf 2072749)) (node (lf 7822176177757792567324) (lf 945863679390859332) (lf 7822176177757792567324) (lf 7822176177757792567324)))) (node (node (node (lf 95118293049477) (lf 9371765736944066543656) (lf 95118293049477) (lf 95118293049477)) (node (lf 7583703081) (lf 738678859909857306) (lf 7583703081) (lf 7583703081)) (node (lf 117661972979858) (lf 693631316616495116) (lf 117661972979858) (lf 117661972979858)) (node (lf 68727732084797) (lf 9002902905366661087258) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 117108525670533) (lf 9371765743541136310324) (lf 117108525670533) (lf 117108525670533)) (node (lf 12416622745) (lf 141302814277674) (lf 12416622745) (lf 12416622745)) (node (lf 14564384981) (lf 7231817309306648477710) (lf 14564384981) (lf 14564384981)) (node (lf 3375425) (lf 945847186716180518) (lf 3375425) (lf 3375425))) (node (node (lf 85837127663781805736280076) (lf 9372026963314640552008) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 401441) (lf 747675606019325960) (lf 401441) (lf 401441)) (node (lf 17114587351) (lf 6125012668180596998164) (lf 17114587351) (lf 17114587351)) (node (lf 9371756716550672252944) (lf 108859839004714) (lf 9371756716550672252944) (lf 9371756716550672252944))) (node (node (lf 1384489) (lf 8657453064) (lf 1384489) (lf 1384489)) (node (lf 50033081294923) (lf 7382319112) (lf 50033081294923) (lf 50033081294923)) (node (lf 111225898279995991730552880) (lf 8560235087493820203028) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 7527109337371195686940) (lf 9003056051943247773766) (lf 7527109337371195686940) (lf 7527109337371195686940)))) (node (node (node (lf 113811198713999) (lf 9371927866530652176424) (lf 113811198713999) (lf 113811198713999)) (node (lf 1482805) (lf 1157552657918656538) (lf 1482805) (lf 1482805)) (node (lf 119311307530437) (lf 945832893065019404) (lf 119311307530437) (lf 119311307530437)) (node (lf 140754602934462) (lf 1107970178916728858) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 14429708435) (lf 9371783759039157452854) (lf 14429708435) (lf 14429708435)) (node (lf 12752224443) (lf 1157533969039278148) (lf 12752224443) (lf 12752224443)) (node (lf 67626341195851) (lf 7305658328797149446158) (lf 67626341195851) (lf 67626341195851)) (node (lf 3539285) (lf 882796794617561126) (lf 3539285) (lf 3539285))) (node (node (lf 52231030431771) (lf 9150666037728258162766) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105505) (lf 81367216062472) (lf 2105505) (lf 2105505)) (node (lf 1826977) (lf 8560027921910960783380) (lf 1826977) (lf 1826977)) (node (lf 9372080975723843518480) (lf 107757106135090) (lf 9372080975723843518480) (lf 9372080975723843518480))) (node (node (lf 828759099802173604) (lf 1157509776025010188) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 121509793800333) (lf 1044942872669356040) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104664330421) (lf 7748371185964799000602) (lf 139104664330421) (lf 139104664330421)) (node (lf 8855419025868775440412) (lf 115456909099090) (lf 8855419025868775440412) (lf 8855419025868775440412)))))) (node (node (node (node (node (lf 9799024772) (lf 9372062967922403770396) (lf 9799024772) (lf 9799024772)) (node (lf 1044936280432255140) (lf 1157516373094875148) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 61028331806795) (lf 108856617779208) (lf 61028331806795) (lf 61028331806795)) (node (lf 1135043461982617780) (lf 738675009471676442) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 783713206245908618) (lf 9372080988917983051816) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 64324987412517) (lf 1107974029354909722) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704470319301) (lf 891789696731332620) (lf 134704470319301) (lf 134704470319301)) (node (lf 1056881) (lf 747687703063347236) (lf 1056881) (lf 1056881))) (node (node (lf 117659959230610) (lf 9371900852629469298742) (lf 117659959230610) (lf 117659959230610)) (node (lf 4094124077) (lf 141300398506052) (lf 4094124077) (lf 4094124077)) (node (lf 67626072694811) (lf 9076545759876487626766) (lf 67626072694811) (lf 67626072694811)) (node (lf 3473761) (lf 9002902911963730853926) (lf 3473761) (lf 3473761))) (node (node (lf 10671579279) (lf 9371909876321398472788) (lf 10671579279) (lf 10671579279)) (node (lf 46184589230149) (lf 1044916484389896200) (lf 46184589230149) (lf 46184589230149)) (node (lf 1777873) (lf 7305658332095684329492) (lf 1777873) (lf 1777873)) (node (lf 6862900447727854010392) (lf 107760327360562) (lf 6862900447727854010392) (lf 6862900447727854010392)))) (node (node (node (lf 4899151881) (lf 8043618172535514284062) (lf 4899151881) (lf 4899151881)) (node (lf 103915460010125) (lf 747675612126429198) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465229) (lf 134148606820360) (lf 5436465229) (lf 5436465229)) (node (lf 1144050661371592886) (lf 945840589646413850) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 936845490254913678) (lf 8855256906177794457646) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 1098981675319459988) (lf 91270269976614) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 65426915254355) (lf 891789700221157388) (lf 65426915254355) (lf 65426915254355)) (node (lf 3522833) (lf 90164919943204) (lf 3522833) (lf 3522833))) (node (node (lf 31887850700827) (lf 9298086856935755857978) (lf 31887850700827) (lf 31887850700827)) (node (lf 16980091053) (lf 141301337931858) (lf 16980091053) (lf 16980091053)) (node (lf 6241755165) (lf 1107963581577969678) (lf 6241755165) (lf 6241755165)) (node (lf 3539321) (lf 1044926381203193894) (lf 3539321) (lf 3539321))) (node (node (lf 1319065) (lf 9372081032898448162936) (lf 1319065) (lf 1319065)) (node (lf 47284235075655) (lf 84670582833160) (lf 47284235075655) (lf 47284235075655)) (node (lf 136905372803241) (lf 1107966880112787476) (lf 136905372803241) (lf 136905372803241)) (node (lf 7379409283991684235292) (lf 1098993765584617522) (lf 7379409283991684235292) (lf 7379409283991684235292)))) (node (node (node (lf 24191134990349) (lf 9371927861033094037534) (lf 24191134990349) (lf 24191134990349)) (node (lf 104465417232526) (lf 81366679298068) (lf 104465417232526) (lf 104465417232526)) (node (lf 16174948497) (lf 8559955859918876213260) (lf 16174948497) (lf 16174948497)) (node (lf 9445854496202495295672) (lf 882790194326568986) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 86321931657363) (lf 9298086850338686091310) (lf 86321931657363) (lf 86321931657363)) (node (lf 8120639543) (lf 17247387690) (lf 8120639543) (lf 8120639543)) (node (lf 16577650887) (lf 6124985643284297842702) (lf 16577650887) (lf 16577650887)) (node (lf 3424553) (lf 945846087204814884) (lf 3424553) (lf 3424553))) (node (node (lf 8043618172539944263818) (lf 9298086864632337252424) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819226783) (lf 76968632614920) (lf 12819226783) (lf 12819226783)) (node (lf 6376054863) (lf 1098956382189207566) (lf 6376054863) (lf 6376054863)) (node (lf 6862891436130552741904) (lf 1044942872669356074) (lf 6862891436130552741904) (lf 6862891436130552741904))) (node (node (lf 1368103) (lf 141296773742600) (lf 1368103) (lf 1368103)) (node (lf 128106595147973) (lf 945847186716147720) (lf 128106595147973) (lf 128106595147973)) (node (lf 16980222125) (lf 7748524305053594992660) (lf 16980222125) (lf 16980222125)) (node (lf 9297933718055750565916) (lf 8560235113882099269700) (lf 9297933718055750565916) (lf 9297933718055750565916)))) (node (node (node (lf 7527046286980976582794) (lf 9150422822457658785832) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16174686383) (lf 141297579278362) (lf 16174686383) (lf 16174686383)) (node (lf 64327403610195) (lf 7231871351402665394188) (lf 64327403610195) (lf 64327403610195)) (node (lf 14020102025498824769596) (lf 945840591525789722) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 7822230220957885309074) (lf 9371873829932193398836) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1531963) (lf 141303753916458) (lf 1531963) (lf 1531963)) (node (lf 16711885013) (lf 6125057700878335901710) (lf 16711885013) (lf 16711885013)) (node (lf 3522881) (lf 882796790993535014) (lf 3522881) (lf 3522881))) (node (node (lf 103914386137229) (lf 9371900864724097204300) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564833) (lf 78070291742728) (lf 1564833) (lf 1564833)) (node (lf 778333) (lf 693635711441780756) (lf 778333) (lf 778333)) (node (lf 8855274904083629555728) (lf 135247849668650) (lf 8855274904083629555728) (lf 8855274904083629555728))) (node (node (lf 57727649128457) (lf 141302814277640) (lf 57727649128457) (lf 57727649128457)) (node (lf 1679437) (lf 108856349179912) (lf 1679437) (lf 1679437)) (node (lf 68727597867093) (lf 1044916485598543892) (lf 68727597867093) (lf 68727597867093)) (node (lf 9150422815860589019164) (lf 1044950569250865226) (lf 9150422815860589019164) (lf 9150422815860589019164))))) (node (node (node (node (lf 11074183301) (lf 6862963501421172195358) (lf 11074183301) (lf 11074183301)) (node (lf 3892690987) (lf 1157533965281181708) (lf 3892690987) (lf 3892690987)) (node (lf 61029271330891) (lf 115454224449544) (lf 61029271330891) (lf 61029271330891)) (node (lf 66528440148023) (lf 7305658335394219212826) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 927837191354310794) (lf 9371765739143089799212) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 93091568025198314593337364) (lf 90162772344865) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311307415701) (lf 76973196328972) (lf 119311307415701) (lf 119311307415701)) (node (lf 2105585) (lf 747687706284572708) (lf 2105585) (lf 2105585))) (node (node (lf 10330428900450345582600) (lf 9372062982216054931510) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 4094074909) (lf 141300532625478) (lf 4094074909) (lf 4094074909)) (node (lf 999920078253867162) (lf 78070291972110) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3375473) (lf 1044926379994988582) (lf 3375473) (lf 3375473))) (node (node (lf 122606218076303) (lf 9372081013107238862932) (lf 122606218076303) (lf 122606218076303)) (node (lf 117111747322053) (lf 738675003700232200) (lf 117111747322053) (lf 117111747322053)) (node (lf 1712289) (lf 747678909386244116) (lf 1712289) (lf 1712289)) (node (lf 9371846792941266337816) (lf 108859033698354) (lf 9371846792941266337816) (lf 9371846792941266337816)))) (node (node (node (lf 40134926016521) (lf 9371783745845017919518) (lf 40134926016521) (lf 40134926016521)) (node (lf 1433647) (lf 1157532865903755278) (lf 1433647) (lf 1433647)) (node (lf 5436448785) (lf 639588116256112652) (lf 5436448785) (lf 5436448785)) (node (lf 66528440393817) (lf 1107970178647670810) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 14161191059) (lf 8043618181331607306286) (lf 14161191059) (lf 14161191059)) (node (lf 65425170161715) (lf 891803994342080550) (lf 65425170161715) (lf 65425170161715)) (node (lf 119311441748167) (lf 1098955282677579788) (lf 119311441748167) (lf 119311441748167)) (node (lf 3490073) (lf 90168141168676) (lf 3490073) (lf 3490073))) (node (node (lf 87421711769739) (lf 9150566947541339553850) (lf 87421711769739) (lf 87421711769739)) (node (lf 4228309039) (lf 1157560359734657128) (lf 4228309039) (lf 4228309039)) (node (lf 16980353243) (lf 7748515294555805351950) (lf 16980353243) (lf 16980353243)) (node (lf 3441021) (lf 1107976775986495526) (lf 3441021) (lf 3441021))) (node (node (lf 28590255439909) (lf 88521021857818) (lf 28590255439909) (lf 28590255439909)) (node (lf 14362935495) (lf 882795691481792520) (lf 14362935495) (lf 14362935495)) (node (lf 136355549880488) (lf 81368826920980) (lf 136355549880488) (lf 136355549880488)) (node (lf 7895918118056491204636) (lf 8188182578) (lf 7895918118056491204636) (lf 7895918118056491204636)))) (node (node (node (lf 95117487743115) (lf 8043555127638289121320) (lf 95117487743115) (lf 95117487743115)) (node (lf 3288719405) (lf 88520618754068) (lf 3288719405) (lf 3288719405)) (node (lf 6040485971) (lf 6125012663782550487052) (lf 6040485971) (lf 6040485971)) (node (lf 69827243499579) (lf 9002893898167406329882) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 117110136283283) (lf 9150548926545760272430) (lf 117110136283283) (lf 117110136283283)) (node (lf 8120639529) (lf 108862456250410) (lf 8120639529) (lf 8120639529)) (node (lf 5973401625) (lf 666610817558544398) (lf 5973401625) (lf 5973401625)) (node (lf 3391789) (lf 945846089083928612) (lf 3391789) (lf 3391789))) (node (node (lf 15944730714125) (lf 8043744296414825070664) (lf 15944730714125) (lf 15944730714125)) (node (lf 516157) (lf 945832893064773640) (lf 516157) (lf 516157)) (node (lf 6375989279) (lf 9002956941965119864846) (lf 6375989279) (lf 6375989279)) (node (lf 6862900443329807499280) (lf 107760327360554) (lf 6862900443329807499280) (lf 6862900443329807499280))) (node (node (lf 3691372583) (lf 141298250317832) (lf 3691372583) (lf 3691372583)) (node (lf 128107668906181) (lf 1107976775717404680) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129856700463) (lf 891794098267668500) (lf 62129856700463) (lf 62129856700463)) (node (lf 6862999529118679597084) (lf 1044943972181033030) (lf 6862999529118679597084) (lf 6862999529118679597084)))) (node (node (node (lf 2080514063) (lf 9371846801737359360040) (lf 2080514063) (lf 2080514063)) (node (lf 16174686377) (lf 1157533966220705818) (lf 16174686377) (lf 16174686377)) (node (lf 64327135158341) (lf 8560036924712169029644) (lf 64327135158341) (lf 64327135158341)) (node (lf 69827243729007) (lf 9003056027753991962650) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 10671562899) (lf 9372026952319524274228) (lf 10671562899) (lf 10671562899)) (node (lf 34638576115755) (lf 141301337702450) (lf 34638576115755) (lf 34638576115755)) (node (lf 16711884953) (lf 7305649321597894688782) (lf 16711884953) (lf 16711884953)) (node (lf 3539273) (lf 91267652796454) (lf 3539273) (lf 3539273))) (node (node (lf 8117288054694580748428) (lf 9372081008709192351820) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1548449) (lf 1098956382188716040) (lf 1548449) (lf 1548449)) (node (lf 761937) (lf 9076491719979493965844) (lf 761937) (lf 761937)) (node (lf 8043681215233716191248) (lf 1098993765584617514) (lf 8043681215233716191248) (lf 8043681215233716191248))) (node (node (lf 89464347826477860678565896) (lf 141303619682312) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 100344237589254090412032012) (lf 7382384648) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68177774944340) (lf 1107966880381845524) (lf 68177774944340) (lf 68177774944340)) (node (lf 9371846795140289593372) (lf 115456908869706) (lf 9371846795140289593372) (lf 9371846795140289593372))))) (node (node (node (node (lf 122889) (lf 7600842271570151194654) (lf 122889) (lf 122889)) (node (lf 24741897609229) (lf 141296640311308) (lf 24741897609229) (lf 24741897609229)) (node (lf 61029271330831) (lf 8187887624) (lf 61029271330831) (lf 61029271330831)) (node (lf 65978684325942) (lf 747682207921127450) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 44531361898509) (lf 8855364991469339918380) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702591025301) (lf 1157540563961659428) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470204565) (lf 7305793435686459179020) (lf 134704470204565) (lf 134704470204565)) (node (lf 3514795) (lf 90164919877668) (lf 3514795) (lf 3514795))) (node (node (lf 12416393365) (lf 9150485882748046737466) (lf 12416393365) (lf 12416393365)) (node (lf 8389107741) (lf 141300532723782) (lf 8389107741) (lf 8389107741)) (node (lf 122060489244826) (lf 1107963581577904142) (lf 122060489244826) (lf 122060489244826)) (node (lf 3482023) (lf 8560235097389424853030) (lf 3482023) (lf 3482023))) (node (node (lf 8191210140627843104910) (lf 9298239996915272777818) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 116561924391109) (lf 882790193923571720) (lf 116561924391109) (lf 116561924391109)) (node (lf 66528037642281) (lf 81367216242708) (lf 66528037642281) (lf 66528037642281)) (node (lf 9372026936926361485336) (lf 115454224449586) (lf 9372026936926361485336) (lf 9372026936926361485336)))) (node (node (node (lf 10403029131) (lf 8855364983772758523934) (lf 10403029131) (lf 10403029131)) (node (lf 61027123585067) (lf 1157540562485264398) (lf 61027123585067) (lf 61027123585067)) (node (lf 14027448525) (lf 9002650696090946486284) (lf 14027448525) (lf 14027448525)) (node (lf 66528305946681) (lf 84667361804314) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1220629) (lf 7600959373956556062766) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 141298384846886) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577667287) (lf 945832894944395276) (lf 16577667287) (lf 16577667287)) (node (lf 3440925) (lf 8560172045895129923620) (lf 3440925) (lf 3440925))) (node (node (lf 102814874558603) (lf 9298239979323086733370) (lf 102814874558603) (lf 102814874558603)) (node (lf 8523341871) (lf 17247977582) (lf 8523341871) (lf 8523341871)) (node (lf 14832803997) (lf 891790796511559694) (lf 14832803997) (lf 14832803997)) (node (lf 3359103) (lf 115454224252970) (lf 3359103) (lf 3359103))) (node (node (lf 99517413531813) (lf 17247879201) (lf 99517413531813) (lf 99517413531813)) (node (lf 40136939708425) (lf 90167335747592) (lf 40136939708425) (lf 40136939708425)) (node (lf 1974477) (lf 1098959680723894292) (lf 1974477) (lf 1974477)) (node (lf 9297870667660967264284) (lf 9002902928456405270596) (lf 9297870667660967264284) (lf 9297870667660967264284)))) (node (node (node (lf 112711552835723) (lf 8855220874082240544808) (lf 112711552835723) (lf 112711552835723)) (node (lf 3288702993) (lf 1157559254585868308) (lf 3288702993) (lf 3288702993)) (node (lf 120410819158163) (lf 8559982881516640485388) (lf 120410819158163) (lf 120410819158163)) (node (lf 69277487677498) (lf 7748524308352129875994) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 99516071190661) (lf 9372026949020989390894) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416639129) (lf 115454224187425) (lf 12416639129) (lf 12416639129)) (node (lf 8120901705) (lf 6125012664882062114830) (lf 8120901705) (lf 8120901705)) (node (lf 3424565) (lf 882796790993469478) (lf 3424565) (lf 3424565))) (node (node (lf 51129237069837) (lf 9298140907827865796680) (lf 51129237069837) (lf 51129237069837)) (node (lf 499761) (lf 666610811518697480) (lf 499761) (lf 499761)) (node (lf 17114587355) (lf 1098956382592204814) (lf 17114587355) (lf 17114587355)) (node (lf 9371720687753653223440) (lf 108859033698346) (lf 9371720687753653223440) (lf 9371720687753653223440))) (node (node (lf 11678318759) (lf 2818842632) (lf 11678318759) (lf 11678318759)) (node (lf 1044953874296258756) (lf 4966400008) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 62129856913489) (lf 1098959680724090900) (lf 62129856913489) (lf 62129856913489)) (node (lf 8043600157037493141532) (lf 945864780781600838) (lf 8043600157037493141532) (lf 8043600157037493141532)))) (node (node (node (lf 5301854223) (lf 9298086847040151207976) (lf 5301854223) (lf 5301854223)) (node (lf 3624304691) (lf 945844442769276954) (lf 3624304691) (lf 3624304691)) (node (lf 102762089264516544363790356) (lf 747674512145039372) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 115457138711704186097745982) (lf 84670583521306) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 14429708441) (lf 8043618185729653817398) (lf 14429708441) (lf 14429708441)) (node (lf 67623924949019) (lf 141303753916466) (lf 67623924949019) (lf 67623924949019)) (node (lf 52232909905995) (lf 747675606287958030) (lf 52232909905995) (lf 52232909905995)) (node (lf 3457359) (lf 8560172046994641551398) (lf 3457359) (lf 3457359))) (node (node (lf 1302559) (lf 9371909873022863589454) (lf 1302559) (lf 1302559)) (node (lf 2105529) (lf 738671705165299720) (lf 2105529) (lf 2105529)) (node (lf 1827033) (lf 738671706104954900) (lf 1827033) (lf 1827033)) (node (lf 9371900831738748370960) (lf 8188182570) (lf 9371900831738748370960) (lf 9371900831738748370960))) (node (node (lf 128104984289447) (lf 17247977480) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912724033677) (lf 891820483057057800) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104933028053) (lf 7231862351899992031258) (lf 139104933028053) (lf 139104933028053)) (node (lf 8043735265026314502172) (lf 134148606820426) (lf 8043735265026314502172) (lf 8043735265026314502172))))) (node (node (node (node (lf 581647) (lf 7379535385880762466334) (lf 581647) (lf 581647)) (node (lf 11068316686594672508940) (lf 141296640409612) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 122059751022790) (lf 115456908869640) (lf 122059751022790) (lf 122059751022790)) (node (lf 136905775308983) (lf 84665751126042) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 82209907429036952849072136) (lf 9372062976718496792620) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 846777897163456660) (lf 1157560355171254308) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 9002984002601856041108) (lf 891789696999931916) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3408145) (lf 1107975676205809700) (lf 3408145) (lf 3408145))) (node (node (lf 32437673631771) (lf 9371864826031473524794) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685058221) (lf 141303619682378) (lf 12685058221) (lf 12685058221)) (node (lf 6241869853) (lf 78070292037646) (lf 6241869853) (lf 6241869853)) (node (lf 3408249) (lf 945847189400862758) (lf 3408249) (lf 3408249))) (node (node (lf 270361) (lf 9372081016405773746266) (lf 270361) (lf 270361)) (node (lf 1630279) (lf 1044919782924828680) (lf 1630279) (lf 1630279)) (node (lf 65978214719528) (lf 945837291111530516) (lf 65978214719528) (lf 65978214719528)) (node (lf 6346391615862070296604) (lf 135247849668658) (lf 6346391615862070296604) (lf 6346391615862070296604)))) (node (node (node (lf 24740957921293) (lf 8043744273325080887326) (lf 24740957921293) (lf 24740957921293)) (node (lf 105015105872015) (lf 1157560353694859278) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027432137) (lf 666609713483513868) (lf 14027432137) (lf 14027432137)) (node (lf 136905775554793) (lf 1098962979258777626) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 28589181566997) (lf 9371864819434403758126) (lf 28589181566997) (lf 28589181566997)) (node (lf 1107989974287311014) (lf 1157560355305472038) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14430134471) (lf 1044912087552032780) (lf 14430134471) (lf 14430134471)) (node (lf 3359007) (lf 891802893555384356) (lf 3359007) (lf 3359007))) (node (node (lf 120409073868939) (lf 9372080998813587701818) (lf 120409073868939) (lf 120409073868939)) (node (lf 12819325087) (lf 639588113840177160) (lf 12819325087) (lf 12819325087)) (node (lf 6376087639) (lf 891790799732785166) (lf 6376087639) (lf 6376087639)) (node (lf 5829855753602429288464) (lf 8187691050) (lf 5829855753602429288464) (lf 5829855753602429288464))) (node (node (lf 98967590600869) (lf 10805583994) (lf 98967590600869) (lf 98967590600869)) (node (lf 99135754527527676485877768) (lf 91262820859912) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1679533) (lf 882786895791685652) (lf 1679533) (lf 1679533)) (node (lf 8043537106642709839900) (lf 1044942872669405252) (lf 8043537106642709839900) (lf 8043537106642709839900)))) (node (node (node (lf 112710479093893) (lf 7379535391378320605224) (lf 112710479093893) (lf 112710479093893)) (node (lf 7583703057) (lf 747686059164614682) (lf 7583703057) (lf 7583703057)) (node (lf 119860996235410) (lf 6125057699778824273932) (lf 119860996235410) (lf 119860996235410)) (node (lf 14020102025499227619420) (lf 9076689881661633511450) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 117110136348821) (lf 8043618184630142189620) (lf 117110136348821) (lf 117110136348821)) (node (lf 16711622837) (lf 17247879210) (lf 16711622837) (lf 16711622837)) (node (lf 14564384969) (lf 7305604285601620901902) (lf 14564384969) (lf 14564384969)) (node (lf 3408193) (lf 1044926379994726438) (lf 3408193) (lf 3408193))) (node (node (lf 85837127663781805736230924) (lf 9298276015816687157320) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 96718788214909369626001440) (lf 78068144259080) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967038111) (lf 693635709294297108) (lf 14967038111) (lf 14967038111)) (node (lf 9371765723749927010320) (lf 115454224449578) (lf 9371765723749927010320) (lf 9371765723749927010320))) (node (node (lf 22542605918217) (lf 141300398063624) (lf 22542605918217) (lf 22542605918217)) (node (lf 49483258363979) (lf 134148203560968) (lf 49483258363979) (lf 49483258363979)) (node (lf 13577380161131920359472) (lf 945837292990906388) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 7600896313666168111132) (lf 1044943973389238342) (lf 7600896313666168111132) (lf 7600896313666168111132)))) (node (node (node (lf 96217938911371) (lf 9150666016837537234984) (lf 96217938911371) (lf 96217938911371)) (node (lf 31339638579237) (lf 88521021702170) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311307530389) (lf 1044912086343565324) (lf 119311307530389) (lf 119311307530389)) (node (lf 2105473) (lf 747687700915863588) (lf 2105473) (lf 2105473))) (node (node (lf 14429905043) (lf 9371846809433940754486) (lf 14429905043) (lf 14429905043)) (node (lf 104466222637210) (lf 141300398112836) (lf 104466222637210) (lf 104466222637210)) (node (lf 52232909840411) (lf 747675608435441678) (lf 52232909840411) (lf 52232909840411)) (node (lf 3359063) (lf 891803990651093030) (lf 3359063) (lf 3359063))) (node (node (lf 10551960966121102983182) (lf 9298239990318203011150) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 9445588753034933305504) (lf 882786895388639240) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1810649) (lf 738671710936793108) (lf 1810649) (lf 1810649)) (node (lf 5829873772398985314328) (lf 945863679390810162) (lf 5829873772398985314328) (lf 5829873772398985314328))) (node (node (lf 8560118009301034123428) (lf 738678858970333196) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13758931085) (lf 107759522054152) (lf 13758931085) (lf 13758931085)) (node (lf 138555110105300) (lf 8560027925209495666714) (lf 138555110105300) (lf 138555110105300)) (node (lf 9150566931048665137180) (lf 9076897078030818508882) (lf 9150566931048665137180) (lf 9150566931048665137180)))))))
set_option maxRecDepth 524288 in
private def p30485 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16342c9885d8b120f6a3afc3710ebe0ddc47e868d0d16429414f86008f172cc458d850316491d7e47e837706e21d7c3c585e505451f6652c862d14a51e2e3c581ab0d121a3c486868b122219fc2c68589007a08ac44785c911fe096418a822107fe1b3c36886910d2a1c4439886670ade177c2c983da8f171d7c47e86890d1a243c347890d0d16244433f858d0b060df41b881750fb214a418b86670e561a44388878b0bfe23fc83d85c9120206dc216885d04ba165c2ef478b86e20ddc151475f91fa1a24346890f0d1624442c1837d06e2237430085e90f16295c50c81750ebe1f64058814f150923f6344868d121e1a2c488867f016e242c0d5800f11fa23740e285e906220b2c2df829112021b5c29286930e5e199a47ec90b20461e2c344868d121e1a3c486868b122216341b8836905fa23f485685e7120e23fc83d85c9036e21742d78597214123fe344836906e20bf447e868d121e1a3c48688ff0b5a1654850caf115ba0bd459850238d1a1a2c14e8600921702dc344868d121e1a2c488867f06e20da4850890b11ba18042f4831105962ce457190230b7e240429286670e5e1a4c36b828f05ea0bf447e50238d121a34487868b1222428448588dd0bd21804347890d0b92408c1f383ff165a165485550a18d1e1a34345858d0b060dec1b8822d0b92100c85090a7892e17fa850d0a72141242e346868b06ee0dc448585ff0541242e004868b0d1224442c1857b06e20da406780df0fb241e4180851311fa242c857c1232153193454650a78d121a34487868b12220ddc1b890a68f1742a400480b7007a1a24346890f0d1e2434345891106e20da40d5822b111e071412c831504421b4417e869511fa1ae485685e7120e036c06f878b0fb2067c294815ea15b2ce457182f515e942a601e86890d1a243c347890d0d16244433f85890b0642940d5822b111e172412c831504420ffc36884a30d2a241c39885e70a42199a852c6890d1a243c345891106ee0dc415488dd0bd22a7654e90a514ad408e811803d0b2602dc344868d121e1a2c488868f0cfe223c2e4831507ce0ffc2d683b3215242ac2ff860101b6037c3c587d9033e0b4426d85290c7a057c821871ea1570e2458250a98d121a34487868b12220ddc1b885e5214f17a415088dca0471a24346890f0d162444347858d0b060dec1b8822d0b9216b4201838f0bfe241c2f390a08ebf1a241b8858306fa05d43ec8a1914ae053c3af8a849157160c1be837102ea02b40b9475f8d12160c1be837706e222ac52b81750fb21d7c0039023153a0aa446e90a5850a2bd2811c6890b120df41bb9023120e046c05d878aa1432b8c50c868906f60dc48508a9c8ebf286401c875e91570474344868b122226e433f80b711561f64294831702b6428e35d86970e66199a455c16121460dec1b48007115600e412381daa1472864344837b06e2003c54e8ae3214308b410b888e91572af4344837b06d200e45718a3d048208cc455475f947a1a242c6837d06f627bc05380930ebd427e1b8836905fd427658b840b166d426e01c814aa1330bf40a55097830e050a84ac3eb07c5424e2c68589001a0f6a848c4bf0761423e05a908d8072001a845c28d036942262d38646a10f0cbc160835ea10b147c29f90688f8f421418583070f8d42163e183150fd1420e34284cd0a7e15ca31dc35f0c7641ac370507d887e41f2834d06902bd04de1b4857b032d04ce09b8133000d42060d2831d06760dfa83fc45d0a1d41f61c783d2a0f300dc003414789ca12720a2c147000a0512838c55520f241c283dc38f0a66100a83cc52b0a5a0e7283bc6df06bd41c621c90710b2141d60ed81fca0c341841af5073836e081a838c3c5084141be01b8062a0db1a64386506b8d261c82834c5730d6a1cb438150658a324192833c72d0d9d419629f906480c3069429d806102e54196265844b0ae611dc381872d0df11c2634b87090ae5418e18a86f58a4a08841f986d30e161bd2830c6dd0e6f1ce439b505f9da2141476646d58e5a1b5282ec29106be1b5439686dea0b713ac322505985ee3cc282bc4970541411e2d586469403411c36849ff84d20c7c0db8a0113fe0dfa82ac269063e06dc1164aa195422a8c1bf50538b5617fa828c15f05221adc39186d6a09f06dc18f82a0a09b0e3c1ed4ac5958e2b141bf4aa7954e2aa41bf504b852641260f981c2a08b0c5c82250478e2e1ae2822c6830a520d7c0af86df20871cb435a50418d0e177481fc35f0e2a1c5c37146ff8e721bfa433c29d03892196347868b0d1226142e6897e90bf1a3c346886710be1654432503d8466083a4a5c68d0b12160c2f284a308ea252a81dc40507c940e60bb812ca06f003c003503588de113a819c011000d40c60a7812aa05f1294228502d8156001a815cb3508162c4a814c00d000d409e05e8a56a04b003c07550238b12160c0078013094503160a780c4a0430ac413d501f8d1a1a2c1bb83710c02406c14f501d850e09e280dc68d0d16122c2ff5019851209e280bc3e707c540563078982a027102c1f25011801a402a43fc68f0d1a1a24442887f0b9a2162807c68d0d1212f4310500d8b1a16242bd837d06ee02cc25f845d0762041c08584230102001c06c811aa01700d4003500980422c42803cb11163e102c5995005897e1182801c235041d) (ReplayFast.packedGroup 6 0x16241be837b01f203dc05483d90ebe212c3bd8593066215aa37cc6890df61a3409884cb132613543cc85710ad20044231839b15fa0ffc2c1857b06fa0dc40b988070a261a34344899d0d121a3434789a30cfe16342c4837d06f603e407b80a907b21d7c425877b0b260cc4090856b84be177c0c0870f08f71ce435f41318d1a1a2437d868f13462bf400883810a4219fc2c6857b113e04c42b5847b0ae515ae57e838100221bec1ff858306fa0dc42b5906502e61be2832c68d0d1216342bd80ad20ca2674872884b0a9e260c8468420a1cb02b485dc13d000d419634686890b1a15ec2a085451306212c2108081000d1be634686890b0615ec37c851313391be623180b70d1a1a2433f90650a8a264c42580f709f302ac072447b885211de20f89828263148405b868d0d1219fc2c1857b0e021c0c382869b0d221a4c35f86b50df21cac355847b08ee19942f6844911e214344ce864d0a0e140c27c893d02b629cc403813101a6212c3cc818106a2044244fc68d0d120dc418b830b062a201c49e889f0266018237dc01108c60e6c1c08521016e19fc2c685890bce134c23d86f90df61a44349871f0e5e199c1aa863d0b260f6257ec46321c642ea4efcafd16020eec4ef50bb819e016c34686890b1a15ec20f90e50bce260c85e90bb15fa2c0c2058afea1cb16342bd841f0d1216245888b0516662c7c1c1840b07a62522871c011073942ee34686890b1a16241c0838307a22582067d0bb019d438608a879102bd43761be81db020601fc86e50df86fa0ec4082808121bb04bc09b50db8d1a1a2431090d1894a11323c5c68d0d121e2a867c037026d406e346868906ee0da415f878b898e18821d1c3a30715033e347868d0d1216342c485830af60dec1bb80cf07a642f486790c112ba25843f9829d040e406c437850d0b2e1e2c4ac50c1a16e0ef486050cf819e42f42c4858d07a61a3c346868906f60ddc4ef8afd16020eec4ae89610b2e21bc54bd0cf0fe5033e347868d21a2033c2d741af801240b2067c37b03ba1a3c346868b0b1a15ec1b885c90fe6084413e829d045a406c2ff8009019e001c01a8423076212940d78aa3152a2a5c86cc50308a1435e2838450a1ab02a43bc50d18b1a16241ed90d0a1a7166c44150d18d1e1a34345858d0af60dec1b885c90fe60a7411683ad0bfe002421180cf2015433e14e8206a19b165c43750c38d1a1a2c06a80d30c0d1e3e2c6858907b61a3c34686890f2e1e64861878ea19700bc4f350c98d161a2434689a70d1e26942c6858907b6258c2ca802d13cd431e346868b0d12269c3078994a18b08b42e450c38b2a42dc58090c1876e2c3285fc2d1120d16d6347868d0b6a1a244d18797110625742cd803113cd42f6347868d0b1a16241e985aca177125c85250278bd2409a850c2bd0c4d415e1bb837120ae0a7a83cc6990d4d414601589e6957b0dec1bb820692db16341be837b00d601a401a80a692d70674828496982e2250601b9008923f1634472c37d06f602a245fc68f0d1a07d42d74871857e0ac43af405b8d1a1a244b6868f12d61a2c1b883690b92016c45f90550b5e21c417e85972142247a45fc05b217a1a2c34786890d1a25b44b7896b0b1a16242c1837d06f623943f985e9143225940e18b39217e22fc0fa80a913de2cb43b985950126250451e83db00720e7400380ad016a127245fcb3315c61a241bd836904862af411a88be92cb1a2c34790bb0b911fce346868b0c011e4635a872d0d51016e346868912da1a2c4b7805b0bd241e4472405b8d161a3c2e4822b0d1a1a244b6896b06f60ddc02d820710e2165c596860116621e4401b90be80b71a2c34785c9007a1a244b5867f0b1a15ec1bd83690b2625a43f9805b0ee6068412f84350bbe1c6434b86a5013a01b41238423117e01d44b249698d121a2c4b7867f0b0615ec1b88369033a14a418b86670e661a5c35d815d023a0c04289891f024625a23c8c68b0d1e1724346868912da25bc4b5867f059e09742cb879100b61fcc2948317120e199c2b887310bbe259e34a87148f231a34344896d0d1e25ac2cb825d059e42f433f858906fa0ddc3b98065086a177c38986930e4218f426984db12ce1e4406f811aa0f31a24345896f0d1a25b42f3896706ee1a3c2e4822b06e2179415480df0fe60c5c294867f033a02dc01e815f0d761a5c3998665019e42f483c90bf8d121a2c4b785830af60dc41b483010a26247c3268968a17b1a2c34785c90d1a1a244b6896f0cfe16241be837706e242f402e80090fe6430408d90bf0f22239426d82d1120e179400582a8a1831a34344896d0d1e25ac2c985952126250285fc68d0d1225b4165868b12de17a433f858906fa0ddc85e805d00121fcc08d890709b61e4285ec68d0d1225b4345896f0d1e25ac33f85890b060df41bb8371217606f40dc800f11ca21c408d81750bd20b2c2cb87910fe6136c48350bb86f60dc411650b98d1a1a2431150b793c6277c1da89e68fa702f405d87d2a16b002c00350b3870242c605b84a28d9b1a6436650ab8d1e1a342d650a58d1a1a2c1bb83710c0e0e740088013053d40260588006950b097c2ef490f8a122c62486c25f086a177a485c3110ccd241e18b85290c7a199c480c71f11ff1cb439548fd8d1a1a3c2d748dda0122af2358c6990d6121762c6885c911f)) (q (ReplayFast.packedGroup 6 0x1ddc544447788ee00f4347868906fa0dc41b48007006a00dc0298137100a21243c7875f01f226442a587750f291e6611c8aba8f2b1a2c344868f134a0c5c294819d06e20da40ae86b30d361afc0c0832b0e711e3e34586890d1e269418b8529033a160c2bd83310f1e0574359869b0d7e06042a2851313311e3e344868f0eef0dc41b48775823e1ce617d89388c6f1ce436c44778b120df41bb80090235031e2c1837d06e2031c058817080a71a2c347805500a61722204c58d0773160c20142538cfe1cac33341318e4a038638586ae81ab094c2ef40cb95622b4411a8b0e81931a3c346858d0b12032c1e985ad0191034e5658b03046a2aaa064c5890b1a032c1e9813101921a3c34686890b060df41bd870f12ba25844a68499015e035459685e911c6036c070878f01a621bc06b87710152402c05340d381961c3c1bd837701a5035606585890d1216341e9870f0d1a25841bd83770df2034e1038689019216242c680cb07a625343468961026215ec20f894901a6238c2f4900681a706ac344868f12ba02dc345858d0b06037c0db87ef0b9222540ce8529062e100c12c803d0442280442540cb8d1a1a242c6858906fa0dec00880d307b20e641cd83ff091202a420489610ef6035406589e313d61a34344858d0af61dd423b40cb8d1a1a242c1857b077600b45078b0b16121e6404980cb1466001c01c850f14de14144ce40d586f61a34344868f134616342c483d912c20df4054877b04be068421880b70cfe160c2bd8b0d13ce2c9450a85df0772024c01687110e2a28e43cc86910d2a032c06d80d50d6a1c1c00388f1100e00e4188852902b6143c2b984fb1339151e2cc90ca881316342bd841f0262034c2c6858907b200441cd837b06fa0e641ff80a90c6e1a3c346868906ee151c102875d0eee25743b881a104be10242e788bd03a61e542058b110c5a188c58947958d1a1a2458f862d0c462c82204c6890d1e2574214867f16662c3c58e85db0bd218cc204871511c61a5406f87070fde14a42b947778d1e1a242ca87790eee0eec3ba89ea8eef1a3c3448b1113c617a401688ef01b61e5a3bac3bb081627923aecb0d1636102c59546378d1e1a244a489810eea16544f38b2d005a17a43c980db11cd151e2c6858907b21a2437c8b0d13ce2c6c595840b129221e4017877481a71a3c34685ad0022032434686890b1a16242c1857b01a6263483e848900b6107c2868983133a0f745848b2316322c74283841514e628d41aec0ad2119034e2c980c90d1e1a2433f858d0b120df41bd854706ba016c1ff907d0152262c4c38777034210d412f85df0e221c4c38a86910d261a5439586ab0e421b8c1f688e90eba18dc06982d1058e1e5407c875e81a702dc344867f0222034a31bc6890cfe136c31b80d38f2a034c07b80f90ff220f43af83170ff70cc41af475d8d1219fc1f688e90ff6199c1aa83170c7a1fe426d875c8ff71a2433f856d0a5218f43fc82d10ebb034c3ca43ed8bd20b2c44f856d0c790d762c9838102621a3c346868b0b1a160c2bd837d06f60dc41f385c921c6122420f85af0a1a264c1f686910e220d743fd80a9045a415445f875d0bd223723aec68f0d1219fc3ae8a8511dd1fee345868f07ce172429280b70d1a1a2433f85890af60dec1bb803d04560fcc0fe86f30d2a1ae4398889f10961fec26482bd0c451fee47580df0ff5212e18b815e86bb16342bd841f0d1e1a2433f835d136226cc4db85df081626022a3c0c90b2600441c0868f0d1a1a2c2c685890b0615ec1be837b131241f4244805b0b92149420f85af0a1a264c1f686910e061c442a380a9009e40b22a3c4cd0d1e1a2433f884b0a8e15cc0d0835d0bbe1de2425c97b0eea068442543ed93261494344867f0de21cac44f88ed07e60fb401e83dd20aa239a4c9c68f0d1210b4213898091db1a3c344899911da10b482a803d07e52626252868f0d1219fc2c685830af60df41bd898b21c60ffc0548777034210d412f85df0e2a1a54383884b13121434485c0af08b9227e2f4890a9097147484141318d1a1a2c853868d0d1216342c483d3217a1c3c09889608e1f43044ef4131a17a03241bd8377152e16242c683d3217a033c1f386f9070e2c02064c68d0d16118c09880c90bce17fc2c4858d07a627bc5828b11076e1a241b8836905fa42b448d46fb8d1a1a2c2ff46f98d1e1a2437c859521a51be63478689219a257234bc37b06ee41ca06bc59720a1032609880c901ad15c623d87008ad715cc210c6ab0e461c1206bc6890d1a1e642c6858906fa0dec1e9896101ae02a43bd802d217a42da06bcafd0012035c02a902c81af118c27c40c98ad61a34344813115fa148405b858d0b060df42b88807062e1a5c2f688f10192035c00384211096100c02b805120de00d409b46a38d2a1a8a210c6890d1a1a3c4d1867f0b1a16242c1857b07a625842688431080600f401a90690842153c4c146978d1a1a2457e81310ae2201c18b856b0a4202dc33f858d0b06199c39986970d76057c01e84028ae316342c180c701a2001c02a84028ad71a34344819d033e201c3cc90c301a626e42f688f082632bf434686890b1a0df41bd83ff0df604c40d080a90ef504c634686890df60044231839b15fa0ffc09885690ae2132c26a89930f321be408e86890d1a1a3c4d1867f0b1a) (ReplayFast.packedGroup 6 0x1a242c4837d06ee0d6412d82571106227408d86890d1a1a3c4d1867f01de031c31e42918d121a3c04a88ef0e3e1b7c34589a5062e0674029868d134619fc2c6837d06f603dc07c88490ebe0b1c198835f013203bc06d80a913161de4269825b04ae18f4441889d018f164c34b40998b120df41bb811a812b1b7c36086a90d161a2434789a5062e0674029868d134619fc2c6837d06f60b2c02e8797018e15a4266899101ee03e4424875f06620d7c0c2806d014a1de404a809883d7125c20440958d1e1a241a98095030a03dc42440998d121a3c34689a3018e13344c885690d5201743cb82cb0dbe1b0434589a5062e0674029867f01ee03e4424875f06620d7c0c280991385031e344868f0d1a268c354805d0f2e16241be8377018e02dc08d41338e061b0434586890d1e2694294819d00a61a344d1867f0b1a0df41bd860f0ebe03d4424854b0ae605fc0368097014a1de2063c6890d1a1a3c4d182cb0d1626942f4867f0e3e18f4354805d0f2e1c0c2c4837d06ee046c06385930d121a3434789a305961a2c4d285e904fa0c5c294819d029a014c33f858d0b0615ec1be837b06ee02ac05487790082016c099895d0df210cc10385730356409414884090dae122434986b70e5e056c331811d0a021442099c58d0b120f6c008838f01d5031e2c986890d1a1a3c4d182cb0d1626942f483170a52014c1bd837712d606ac4e1820703ca220a02ec2cb033a136c05c811080a71a2c344868f134a1a344d1803d018e1e5c0cf84db05a207ac477871d0eee1a24347805d1092031c3cb819f0b060df41b8805302e2047401b81330d56001c49c8729026a0cac34d89990d7e15140c040538eee014c81646ab8d161a2434789a50d1a268c0f588ef0bd20c443bb867f006e04cc0038939026a266428e864d0cc5094e0cf85290172212a120c1212151086e3ec8a5683d71a3c346821b0b5e0904347868904361634355858907b2075c0ec883d1106094c0d58241038e1a24346868f1346031c3cb82d109b6067c3e987790056096c08981eb0d5a1c5c36447d38b1a0df41bd80a70fa6404407f83b084a71a24347821b11060ddc1b88253053d20f610d885d0d551e3e0cf90e08d57031c2da4253816e1ddc344868f00ba212434689a3018e1e5c16884db033e1a2c4d2867f06e20da40558111000e1aac01b869305f61b8449c830b06560d7c12d82550ef2013c44e421b8d121a3c02e884904821a344d180c70f2e0b4426d819f0d16269433f8377043602dc129904f113a0c54055811102061aac0e9869311ae1b8419a824f06bd094e10d80cf0bca02dc3bb86890d1a1a3c4d180c70f2e0b4426d819f0d1626940558111000e1aa402a8691100a14a418b825284371a24347805d1092031c01e858306fa0ddc1b8829f035606dc44e821b0ebe040c05881710f1e2012367c68d0d16121c2ff421b8d161a2434789a5062a1ddc02e884904821a344d180c70f2e0b440cf803d0cfe0dc41b481d311ae0cd4127835f0dbe1a44367821b041224e44a082fa8ff70d7c08986e10fdf1c8c35547d38b1a0df41bd807d014d1dde344868f018e1e5c1bb83710016002400687770f2b0a7c3f947778d161a2434789a50d1a268c2c4858306ee0dc43ca405d8e721a3c344868b134a1a344d1837706e2017407d80070016002414f88ef0bd21fcc54e46d9801202b4003405d8d121a34311875f0e721a24346868f1346031c3cb82d109b6067c01e868b134a160c1be837706e21b64003800b00120a7c477805d02e21c7640285290172212c3c8811080bb1a2c344868f134a0dc439c86d9000e00241bb800b053e23bc188871d0d1a268c063879705a2136c0cf867f0b1a0df41bd8187014e1de402e8111149228844e686ab055e0264349805f8dc20d7a02ec68f0d121ce436c800706e200241bb800b053e23bc06387970d1602e4402805d00be172236cc6890d1a1a3c4d186d90c1e03f44c8473986fa00d486746d981621b6238ecaf70d1e1a241bb83710016002414f8a9f14b20a1447746d98482071c344868d0d1e268c063879705a2136c33f837106d21f4c2f286390e3a1a6c36c82b306521ce2120c68f0d121a344d187ef0482001c0588777109203ec07e875f1322189c3078a8915ee427c59e82f712711dde34586890d1e26941b887ef0482001c058858306fa02ac0b88805062e031c3cb87d30bca1a344d182d109b6067c33f837b06ee0da43bb86910d521b7c38f81130c7a18e42c98609040a0afc441875f03ce1fea3bbc68b0d121a3c4d283710fde090400380b10b060df40558171100a0c5c29480c70f2e02cc0cf803d0af61ad40ae81210a2314444cc42418d1e1a2c344837d06f60da401a80370eee090409b88d7109201c43bc8051009e17223e9c68b0d121a3c4d2868d134616242c1837d06ee0dc405580b301620a8c24e817111de262c3e985e914ad1fe61bb837105411fbe34780c70d1a0dec1bb800b03fa16d42d790928f2b128c154898b204e23ba3bbc68b0d121a3c4d285830af60dc41b48035006e0c042898a41127219344cc4775833e045405084778d561c8c35040f39316037c47740f18a122662063c0c708ed03be34586890d1e269434689a30bce17a44c580db11dd031e34786890d1a268c07780c701e603c40588849100a26443af86270c1e))) (q (q (ReplayFast.packedGroup 6 0x1fca063c37106d20bfc063413391fe1b7a079c0f310061fac09287b881e7072441781211265031e2c1857b0a261a2403d8933018e2a345398503014a29ea063c689126602940638b290a0a2c8a063c5090a0e2c62052c0b3200901ee120807b05ee0be4563407b95d20bcc57c405b8bca1a242c1837d06e20da402d817301e6026c03d82fb06a6060c0bf80c7014a01fc09988030fd61ee4092824082670dc41b482fb06a61a241638933105e087409086cf14fa04cc0f540c786e20da417d858306fa05cc0298689018e140449485cf142e135c54045018b060dc41be817306d20bec063868900a60904091897b0b9e285c26bc14f14a9031e34480530d1620243fa88030fd6173c063418386e20da417d835300da1a2c3448081010602940c188090f72200c3f5864d09a7049454643538b0615ec289418386e20da417d82c7033a1a2c344867f127e24cc4178529062e199c2a2833502421cd40c186990d890b1e34481c90483299c54682f514d508763448933105e04845398a7b0a062a3203dc0f30136160c1b8837d00b605cc2f2868f0d1a1a2c344858d0af60da42ff85c9080641ec28983010d9e0eb403d80810106029410e8241058e284450589fd142608242828932858f014c346868b0d1219fc2c4837d06ee046c01f877b0efa1dc43a1859509ae42fa120c68b0d122284409889b0482224a10ec6890f92087410487ea843b014c346868b0d1219fc1bd8377100e1d343e487eb0f721f1c0d0843504be0cac16387c1059e1cac39886910d2a1c4436885df043a164c0d58206859f1a2c34488090cfe160c2bd86670a3a144c40142c78b2e0b3c148d03f0bbd07ae029868d0d1224f42cb886a8393048c08f884682ff1a3c34685af075a0f1c099c58d0b06100c4b281b70fe503ce02d803a814b1a2405287cc81e30be410640c78c9a2cda052c68b0d12236c46890af1169016e029868f0d1a1a2c344858d0b0615ec1be837b06e20da401c80a5013605d4063805b085a1fcc2e490550846091c17e85af03ae406c3af862301e2068412f80f30082281c50682b1143503ce029868d0d161a2440388090fd61f043fa87cd058e0c2c19485970b9e4102078c0530d1a1a243bd87530eb2165c0e48ab881df03bc3a680450ead03be02080430f91031e2c680390df641ec2c6857b08460eb204dc58d0b06033c2018095892e1bea029c0c700a602540778a18812b026c02986890d1e025440283710b060df40ba868b0d1a03c40f5860681e31a243478095100a0dc4029858306fa05d406f86fa81df026c344868f0b1a0dec1be805301521de4063858306e20254402817513de024c51e80ef0022100a077c6890d1e0df4029858306e202544028173007222ac003409b8d121a3c2c6837b06fa014c0548779018e160c1b88095100a05cc4558175019e27bc50c8093147a026c01c888300561e5c0688006818f0dc4029858306fa1a243478095100a05d434589a50d1a268c2f385e901e5026e344868f0b1a0dec1be805301521de404b83710b0602544028175019e05cc455868b134a1a344d1905511de17a44f78a19012628f401c8007001e08b204bc68f0d16172204ac68b0d121a3c4d28529012a1a4404b867f0d1a268c395889f11de0c5c33385e50ff1026601c9008812f025434886b50d161a2434789a50a520674029868d134616341be837b01521de404d898b01de17942f488ef0132212c01f889d036e025c4ae85b501b6031a04bc0530d121a3c2c6837b06fa02a43bc868b134a14a40ce80950d221ad407785e50132212c020805b0136262c2c480972099026634786890136262c2c6837b06fa014c05487790de21ad434589a50a5216242c180b70132128c1c0838f00b6010421783f281df1a3c34480950d221cac34589a5062e14a433f866681331a24347837d06ee162405b811b0f2e02e4477858d06f6014c054877912ba16d404c81b7007e2272063c6890d1e16341bd837d00a602a43bc858906ee046c4e6802d0f2d026e344868f0e561a2c4d283170a521a344d1867f0bce199a04cc6890d1e16341bd837d00a602a43bc868b134a0c5c294819d0b120ddc0af89c3016e00b408d8796812f1a24347858d06f60df402980a90ef2025434886f10d6a1a2c4d283170a5206742c1857b012e0e041c7805b008210bc0ae83ef023a287c28980f0812f22fc344868f0b1a0dec1be805301521de404a86910e561ad434589a5062e14a434689a30cfe16241e985af012e00fc44e81b7113e23ba04bc19d0b12160c1be837702be02dc08d849b016612fc80d8106812b1a2c344868f134a0c5c0ce80530d1a268c33f858d0b12160c1be837b0d521c7c04a88ef012e1e5c26d82d10226044405b80bb0152262c3bc802b005a220c4ae809b035606dc44e803f018e0f6c04c84a2818f095c1c0838f00b610bc37a409b8cfe0dec1bb83710552081c04cc5e50b2618f204bc0530d121a3c2c6837d06f64354344868d0d1e268c1488991099a1c0c360868b134a14a40ce80530cfe02641a882c70ebe03d4424854b0ae6061404d80971385026638f86890d1e0254477868d13460a444c884cd018e1c0c36f86c10d16269418b8529033a014c33f837106d20d7c04c80ef0c72183c3af80f51092152c195857312720bec08e813302fe026c4e140c78d1e) (ReplayFast.packedGroup 6 0x1a241bb837109fd00be345868912c6015c346868f06fa16341bd8377014e1df401788870b5a081a02bc68b0d121a344d3805306fa16342c1857b06f6026c00780a70efa1a4402b89632156165451c8093142a0fbc4a084fb1649015e3488057012e00645144097802e1a4202bc0970d161a2404d800f0156001c34880530b1a0dec1be80a70efa10d40d080b70d26013c34689a70cfe16242bd8369117e0f6c34c83a9132a133402b8197025e04ec07a813d101224fc313899f06120724049908480af22fc04b868b0d12026c00780ab000e1a442c6837b06fa029c3be804f0d1a269c029884d02160af40e4809300e2236c0e98887038607042cb80db142a015c1ce4699917e1a4c04b86890d1616341bd837d014e1df4027868d134e26141d880f7098e213403981c9947a28e43168a3e812f1a2c344809b001e02ac00386910b1a0dec1be80a70efa1a4c3cd802d0056258c443869903ea432434d83a90392074c86e80968d3702ac86f809781ca038c1c78697012d1a66344868b0b1a0dec1be80a70efa068404d80b70d1a269c26d82d102221abc38587190d2200ac4438053086a097c33f8377040a164c2ef46918d26271c34888bf003a275234ac49908de263a348c04f13de1a2c344868d134e014c1bd837713ce165c316888713e6081426390a087df1a4c1d784bf0d25026e345868906fa16341bd809b043b029c3be409b8d26013c34586890d1a269c2c4858306ee0dc410e803d00160fbc4b1809b14ae086c1e384a30c73263c2dac5eb054623ca10dc04f14ae1a2c344868d134e16242c1837706e2086c15188f30bd6263c807849c81371a2c344803d07de258c1be83770b12046c3cd80910d26013c34689a700a6160c30788090176263c25183c70b6a026a1f7c6890d160df41bb858902361e6c027868d134e014c016863913de0fbc4e6421d8d121a2c1be83770b12046c3cd81ab009e014c2c1837102ea1a4440480bb0172263c47984a30d2a00fc02088a112de06dc1c7888711fa087234ac3810d161a2434689a700a60ddc1b489c30c7200ac4b18887071e27fc04b469386f60da4344868b0b1a0df4053877d0af6109412381c88d2327e44e68093144118e626d843504be06842ca802d01420f0435386e90ddd183e027868b0d120df42c4858306ee0dc405b811b02e21e6c01b8007016a051c151898f017a23ca2dac0b7009e1a2c344837706e2202405d80b9131e23cc1c782a9036e01aa2a3c809017223ca288c0bb0a461e3a27fca5305520a3447943ef809e1a2c34485890b060e0423a83ee89ef013c34586890d1a269c2c4858306ee0dc415484a309af23cc2f5898e87df128c4c741c98d161a244c2805311b6173c3458689130a236c03a8a3a81af1c6404ac70b0d49017612f84350139013e0278593012a179434586890d1a269c33f837d0b1a16241bb837102361e6c06b813100ba1fcc1e9805b0392002c14f41c98d121a2c3cd837d0b12160c1b8894102e2202405d898f093602cc25f80070e72041202ec68b0d121a344d3837d06ee02542c4811b0f36136c16885e5009e164c33f863d0e4a1c2c357819f0226035c39087230e0a1c7c39686f10b1a160c1bd837107021b3c0dd81c9071e25bc1f78175015220243be805d005623cc4439055012d0fbe029842d0d161a2433f837d0b0615ec1b8803d128205c440485270ae60fbc287899f09ee13fc53d41c98d161a2406b81bb0cfe1794027859306fa0ddc04a858902361e6c34689a70262160c1b8898f073a02ec404817102ea015405881c883770e441c990a481af1a34027868f0b59013e04a868b0d121a344d3805306fa16242c1837706e2013c0b88175006e046c3cd80d712c616544f3802d0efa016480440d786fa02541b88583009e05d40b880372126402204dc0d7110d013e344868b09ae23cc04a868d134e014c1be858d0b120dec1bb804f02360f6c3cd896321921654387877d0136279c02d80a7006200d44438207016606ec003409b8d161a242c485830936026c4c7404f8d121a2c04a86cf009e258c029868b0d121a344d38595164a0df42c685890b0615ec1bd83770236279c3cd802d0efa02a40539011016213ee58d850f14fa14144cf404f8d9e1a2434584d711e620240ce80950bca1a344d380530cfe0df42c685890b0615ec1bb811b07b21e6c02d82d109b60034280896f12da10b42938697110e165c06b8b250c7a1df4390804f0e46001c38280b10ae629f427d850f133d1406346868b071e17fa26bc27d0fe5026e5298b0108e22c9204ac09b00a21a2c344858d0b1202541ec89630e1e096624b80110735025604d8051012a42f204dc09b019e015c0d7421d8a8e258a028c0cf00b600f4063821d00aa014412c868b0d120dc41b4840985f601ec49f42cf8b2e081c44342598bca014c34686890cfe0dec1bb8409100e1f243a68259062a0b3c39587310d221a5438886d1121a08842c985970356081c3e04409816e179433f82c7833a0c5c0bf421d835e016a0bfc5292146212a063c0370db1016e346868b00b6033c853840880b705fc063805b0162087404b4241897e041210ec40903931a34345837706e2001c1ca8013053e181a0bfc0c700b60dec1b8817f045906f605690368263067c16884db022204c431e41838e161aea0bfd009037a)) (q (ReplayFast.packedGroup 6 0x243c53d46f98a0e140c53946f58d1a1a24029899d0b2e21f236cc5830af6144c05a850c8a6b14d429086d88ddf0bdc36fc66f0a0e24ca36cc68b0ebe14d432589088daf1a3c3458053132e192c49646c990ee16644a344098d1e1a2420446c58d161a244ba89770c9225c2360c68b0d12254c4a7864912a11afe33786568d7714241f246a78d1e1a3435346b78b2e245a35ac21704191abe481860d12e51ab6117820e8a8f1774347868d0a8e192c42f89350b3624522a3c68f0d1a1a2c2a345dd8d1a1a2402986f90bba16644b0469b8d1e1a3434d46ab8b2e166445d46a791a6215c2cd88b88d4b02c40c3810a8d37233c42a859711991a66155827a8d2b2b9c1bd836906ee0dc4553887115891a4e34586891192231c348c64907c918e60108aba8c1f21cc43a859510d9177634686890df222122e9c66f0ba91746347868d118a230c2ca88b68b6b061c04745718c22195a2a3c9a11102166c4ad45358d161d7c47b864911f51486327864d005d135e269897b0c9625e2269c68b0d1224844948649124d0df6344802f11a2193445a41379116172c444407986f601b41b482470b0615ec1b883010a26134c03c88ad124208e427d40798b0615ec289837d00da04dc20984fb104e01e445744d38b0615ec289837d00da04dc345868909ee08e420984d71192231c460864b09a513fe2e885cf00a513ee5408509166d13de54082f9166d135e3478689107220dc2e68816884314241f14409916e25242e6894287df067405d82cd02290f5e2e985970c290f561ea858707ad0ee621f852d0b210e4e34385dc862317f429a866c859f1a2c16f85f90c8505d60d2817481db0c5c33240e781da000c073421d89be156c21c85908437066c2138079026715cc2b8818481a70c44341824f210e04cc06941c98b8e438a09dc00f0385035e0d080410a4e057a069c6830a4217b43334097850e0a346d64057815e122c22f404f85a2136c2b98421022100be04b804f01a600bc01a902c809f013c1bb83710d121a2c2c480570b06128c4c7868d134e16d4344868b06fa0ddc2c4811b0f36013c02b85830946263c069837114ae02ec4b4880881a7015c005800907dd026e59582351571025e02b868b0d121a344d380530b1a162404b896f01360f6c4b1859516362c041f58a148137164c344868b012e25bc2c6837b06fa02a43be81a100ae00bc03680530d1e19fc1b883690b9224341168719117e1c2c12186a511b6017406983eb15aa2adc11a8b1c812f16341dc8057805e01b4345868900a619fc1be858d0b12160c1bd837706e2015c2c9813101ae026c01a803902e620240ce80a90efa097c21a890d0e321c2c352809f00ba01044b780970276046c3cd802d0176258c83e898e812f1a243458583005e035c04d803906e20df401a8173101216341bd868d0d1e015c054877d00a60674036867f0b26243438c870b0d4a017401f88a1008225bc00281310b12025c2d7907d20aa03aa09dc02f01ae026c01a89f9009e295c34586890b0600e41b8837d02e6202402b81310d1a269c2c6858906f60ddc054811b139a1df43cd802b005a010401f888712c625bc450907d20aa135a06bc04f0d161a2434689a706fa16342c4858306f60ddc1b8800d002600440ba80a90552046c404877d11e61e6c05c8a57139a17ac016898f0726258a04dc0070156035c027868b0d121a344d3837706e2295c04d863881af1a2c344837d0b12160c1bb8371016e025c08d879b0136263c05d88090c1e05d204dc04f0b12160c059849c812f42ac02bc09b00ae035c09d80970026001a09dc05701ae026c81940d781ae02ac52940d7809e2cb4345868906ee0dc405b80d680af015c34586890d1a269c029858d0b1204ea04dc0570d161a2434689a700a616342c4809b027716541ec896280af00bc345868906e20da402b80130276001c01c8408827702c4055804f0d161a241be85890b060ddc1b8811b043605c415185470f35026e578802f0d161a241b883690072026a06bc2a315e20a24479409b85f629f456e82f3127d015e34586890d1a269c029837b06ee081c4438597013500be34586890d1a269c029837b06ee1a4c02b802f01ae04c41678a3882631a3c34683c70b59035e0178693009e1a2c344868d134e0df42c6837b0276403c0e4821d005e26b4029867f0b2604c401e805d01ae243209dc02f145e013c51e868b0d1216242c18695146d04c602b80f58d1e1a2c2c6858306f60dc411684030b9100be02b86930d161a24346837d0b1a15ec1bd8369005e04ec1e380a70efa0fbc09884f7032e03dc07a89110c4e431c4f98093018e286a27bc05702760ddc1bd84f703fa23f227bc68b0d12213401786930b1a0dec1be813b014e1df403989850752015c1e383ef0156042c03888db03a623f2098c05706ee1a4c017813b078e13dc02783710b06162424c82a1026113de349858d0af6108c84841318d121a2c479879b00ae1a4c017813b078e0fbc05b85930d1a269c33f898f0bd604c21f7c04f0d161a241be85890b060ddc1b882a9023613dc25188f30f36295c05e898e82771a2c344868d134e014c09d8597110e015c55e413b80ae026e0278b2d15321a2c344837706e20a84578828711e500be344868b00a61a344d389630b2a00bc85589e6812f013c5968a990d16) (ReplayFast.packedGroup 6 0xf9c1f585c90456285a44bcb03161e0ed40d580f5112e2ccc44688b98d1a1a2c0d9827d0c01225e2c1857b0716118c23a846f14aa2c9c057845f018e144a446c1e103ba075c55d4137912e04dc446489789fe1a3c34488970b9a2262204c68f0d12102427f88b90b9622f24eac20b15961d0c1c449cd842e06c24e3c2f504f526e6586801b13cd26de1da838893670b6432249b182de05cc19080e8935b14ac28949a7810a268a4d2c01307310916122824704c607624d1c347032d2686170811a933f3c1c4cec01b1799265e04789958112099613280a8932700645fd499180322fda4c7ce0d00322e5a435c22f10d5263600d8b96931725340e0498987660eba4c3c23512b5138e271811a930b383c00d8b9093033ba44bfc01b177d25f663680351a0125ee010894692f3313c01a8cd692ef23fc83b4975855607624b9c1f503b125c600d8bee92df00847bd4261863e09841bf496d988a11d465c496b94f629dc1bf49698c5a168a4b2c01917cd258e158827692bb18b42f8495b856207424aac46f1b21254e13e827692a3006c5e0494f80322faa4a6c2110419252e00c8c0892930edc5cf494780322e624a2c43b0759250e0fa81d6927f418433b493985b60812433c50510cd24d600b8bc29253002c8054927889a24961d984a5075d248e34c81da92232284742490fa0ea0752035c01f16b5019e035800100cd243616c864281f7404401a81db01f6023a484c01b1769241e00d8bea920b0aac30a490380423af247dc4f108be118c1c648f3897e0eba478c019176d23be1e3839890df0ecc43748ed9e0223ae00d8bc691bb237422f48e9801a0e62471c48708ba2376001839c83f307e446bc2b503b1231606380b1118a0ad408d8105030e062c21148cf88160f82466c3c7113e0eb420283e1094a0f9c44e839691933afc463c01b176d07de0fb81d6918b076408381f90235230e1e183ac91830f1c1d648bb8472082a45bc437073122b600d8b449157102c1d346c38d860d7a450c01917611bde37b8702913f0f1c1d7489d88c6113244dc28704ed22561d984630735224e009888b8a0a22261f1844f110f0f9c231839c910b0aac0ee81d891070ef45cc48818c5a17ca43ec187010d21e614a904890ef0a2413b48758882029a439c299038921c60f881d687fb0ff41ce404b8126012a437c805075921b60f281b090d70aac0ed48678fb221961f284a510112186282903b0759217e01c81870b6a022411e80a890bb07740eb4859850a09da42ac1db10a708bc105485185562136107822f03b5212e1d98405075921260d8820b03ba08bc0eb483d806e40a241cc2f3106f09e4106827d0422071219ac62d0c2d086e19a821a902f0ecc1d6481380260e72404c4050761201e31684730be5201620283e09007004c0e24149806e02b40b081488ff3002c4a047f58a0a0f923ecc50508a11f4e13280a68f9b125c871472b81561caa396c19d20d1013e0cf804e82ff06740bf47238d06241a38bc0b71295144626a851087db1a141f6470d833a41121f7c4d507dd03b634180ec8e171a1444f40d58d0e0352064c0c9005d1c1e34690888dd31a34823463d8d0a18f20aec19d02b9056e0ce815a82b306740ac415f833a057a33ac6810ce919de34086768cc31a0c33040a18342028204ec1a10139177e34385de822b067c08a4111833e0442087c19f021d044e0cf81128cc71a0c33146678d06199a32fc6830cbd199634186648bb71a1c2ed46bd8dd21af2376c70b0dd91b0e38586c28def1c5c37b46f38e2e1bca368c7170da11bae39186ea8db71c8c36d46f18e5a1bc22b9c70d0ae51c0e38385728e031c0c2b946e58e0215ca1afc6e506bd1b8e371835e8303066c0c0409f8342027a0c2c19b03090c4634583108f931a3482d47c180260e6a3dcc00f10cd01760d0805c8f371a1c4864799801e412a370c4ff10c902a60d480a8814706a405140a78352029a0b8c1a502e105be0d2816e82db06940b64173834a05ca2f1c68f0bc5046e0d3811a8c8f1a3432346458d1a1912321c68d0c8519063468640832f068c0cb467d8d1219f233dc6890cf519e634486788cdb1a2c3364061864a0182363c1ed06be1b8439186c68dcf0d7c2b9906d0dcd1b7636e835e8f2f0d7c37486e68ef700645da4779830e02223a6c0b10e991dde10581cb036115c613d857108a116d601c85b48497140c1f24245848a0d9412542ff8b0615ec1b883690a260bfc2694715886a15cc38387170e2a24323b8cb2109562c623afc01b13a91ce627883e48d5f1ce434686890d5d1d66346868900a6260c2ca894889af172c49944d389a6148426b475780a61a3c345875689af1a2c34484d68eaf248c325897e8ea72bcc1588b348e9b061c84d474395a22b741da8aca8e731a343448739202a1d7a39cc60b0c222412307c68d0d16257c32489548b331a3c30785990b36165c4a145998d1e1a344be859912891cae00380d902091b26347868d10a623142cb88c28bbb151c2ee85cb0d911abe35789768d4f1a34353460f8d1e1a34307471d8e422b9a35bc68d0d6e217a364c5470d1a1a2c364864b10c2165c49246ab8e3e1c7458746a78d4e1aac42c859510a11c96392823304762b7a392c79915511c8656c84ab15a11c7e209841516111c762068b1c8e0b0a140da46f98df2)))) (q (q (q (ReplayFast.packedGroup 6 0x3d415082f1201a00ba178c58d0b12160c2bd837706d20afc0179091016612fc1d784610a2623141ed402f805e0dc41b482fd0d1a1a242c685890b0615ec24c850d0d2213fc26984230e9a0bc2067c66f0c12014c049837706d2033c15f80ff917e0dc41b482fd0d1216342c485830af60f6c1d683af0846040407f84bf0a1a426c178c07b0df224ca067c09306e20da417e866f0b0615ec0ed900d0a1a0bc41be40518d1a1a2c2ff809300b60d4c27b80cf0b7e01421a9c5890b061fe48118353014a126a27dc66f06e20da417e8689163e42b42eb405386ee0da433f860909f61b8415582bf03ae176433780530e222b8c4e38af48e23024c347868d0d1617fc300805b20ae06dc1ff85c88bb30da433f84fb0bb2024c1b882fd0d1a1a2c34485830af62c7456f8af305ea1c4449e893b0c9224bc2869091080a1d4a388c2f5163a1a242c1857b0c5a2ccc367850d164e140c228860b12651b8627d867f0bb2024c1b8836905fa1a342c1857b03b61b8456f80cd15e614d417a850d11f21b3c3168b328dc319fc27d85d90c12024c33786950e220bc627f823505e113ee33f86090bb21a3c3468b3715f22ba427d81db0dc22b0411a88a9114e165c4c344fb8cfe024c57c8b370c120ddc1b482ab057e075c27d805316721b3c3ab827a80a719fc30480528eaf01ec591837106d20bf42c685830af61434594874d08460ec4252875689f72c8c1b8836905fa160c2bd840509fe104c84884fb148214343a6807a8cff024c33f878b16791d5e098837b06ee0f84226820707ce118c409467f86e20da417e867f166a2bdc5908ae705ea1d5c15581db157e08d43acc4fb0ea51d5e33f8ae7138e2bda33fc0930d1a1a248078621094a196c56a90d915b1196e85c82ab0c62271c5764631812642e4344868d0c421294155900f21b2271c57745d981260dc41b482fd02621a343448b1b15ba2cc42ec8b2f201e1884592862f894a43622ecc09302622bc459882f516362cac344866f0baf22d4207c4ff0ea50bc61bd837706e20da45608ab70ea62a9a029c093026218bc0298b210c622c8a029c68f0d160dec1bb837106d2014c5748b3d0c5a225c1f0861507ce172410889f7041621b42e68aa10b3a0ecc4d240538d1e1a2c31889bd15ce1d4c27f8897081e083c31a863305e2014c32585cb11a9014e33f8053005e17642eb865b0cba1b9a3a9c68f0d160f841f283e70a4225342e446318c5a19bc30a462f8cfe26d458d8add165e2cc43378053005e196c32e86150c3218c431784a510120f841f285d3085a13f411b82310dcd1c7e14382748e27032c1d846918e261a4446547138bce17b4452471182621a3434488d900a60dec1bb8597040a216a387cac1003227da370cac1167a0ac457c46ab898e0ec227dc68f0d1213ec45a4697917e0f6a349c4c7075d1a462f488a28c732ba43378ae689f7172c45844f786ee0dc43ca440987b60eb2180c2f5204103ee47e8b2a819b2aec155868d0d121d4c263862681970404046409381962c3c31c80cb163a2b7c049858d0af6107c2c1837b06e20da445f8a9b019a1aac51d80fb142e247c1168217011600e427d84f70a260c0444840fb819603343558a3b012642f42c6857b083e03ea066c0cb012622fc85e8b1d0b1a15ec20f837b06e205c411683ff001a0e7407d80a7019905c6347868b0b9204de1f383e08197024c2c6857b083e0dec1b88171019622fc116813708122b445498217141d1026204801b1386085c4e7440980362762065c0cb00421d7a065c4090d2216342bd841f01951a462058ab10032278a065c0cb0d262c5a0b8c68d0d1e024c2d785ad02e21a3c345858d0b120dec1bb83d303fa0ffc11585c882e31024049858d0af6107c1bd90bd07fe00341ce80fb014e05c45688a33162e1c7c11c869282e316342bd841f081603360b8800d019a20f20b8c57b06e20da44d6830109a62ba403c8a40819b160c1b8800500ca0334058817088132c2400d89e4826f1a3c344813681ab084410540938b1a15ec20f809301aa2c7218ac235041503565848b1b0b1a16244f283d90776102204dc58d0b120f62049c09b0e1e16342bd841f01aa000418a8a3b0d56024a2e8c21710910c5618a80d487db0f9c2e44315813600e4000870f0b1a16241ec839907ce13ec1f1409394762cac587858d0b120dec1ec89eb014e0e641dd83ff0eda024c50b40d581362cac387858d0af6107c2c4837b06ee035451d86ab062a001c00983d9040e166218ac6ab0b1a15ec20f837106d22cdc36c82fd09a50356387858d0b12035400683ff07b20e6206ac58d0af6107c472808a813716342bd841f0b12026c1ec8408813716342bd841f0766234c205809b0ba21a4c598409b91a6102c2c6857b083e1a4456e809b03ae1d5c56e8231046e26d4370868d0d1219fc2c483770862173406a89830e361c4438988ff20d60fb447380c90d2e046c44c8793062a0b443cb475796620dc41b487568d2316342bd841f0dc2234c20583b307761d6434889f691a70ecc2c6857b083e2c3446985d10eb217341b88369162e1d5e17e875691a72b44347868b09fe225c2ca805311aa2c5c325820e912f13fc347868d0d12234c2e588d88e1f225c2c4858d07a215ec20f870f0811225e5818b1d161e2cac1da889715360e2445ec68f0d16) (ReplayFast.packedGroup 6 0x2c8c58f8a95163a19bc0648a51051a06ca066c07b00b604c406680ff01f62b442058ade81ff1a34344868f00f6016c2d7802f06f604c41b4824303a6188c066858d0af6107c12380ff0d5e01e457340ff8d1a1a24311858d0b1215ec26480b32022217c17f40cd80f6016c0988ae9213a01e204dc07b00b61a3c34685ad0b5e07fc0dd87f3036e41541ff90570739016e066805b1636026c017837b06d2091c01c808314fa0ec425287d921222c92066c05b1371026e02d8b1b01361d7407a409b819a101402d809a81fb085c84540cd805e016c56e807b0d1e1a2c1bd837106d20ec41d68247019a004c84983912189033603d858d06f6001c06683ff015203f2066c02f045e1a3c345809381aa172203dc58d0b1201ec04980cd080a102207ec0fd011103d603c8adc819b016c03d809b95ba01e458d409380b626e403dc09307ce0e2457f807b1595024e346868f0b5e04fc45f81dd0d161724108809303622a42049c853005d01ee07d8b0680b7016c0498593005e1a34344858d0b0615ec1bd837106d2188c12182ab03a60bf4066807b0a1a403c20f809b0bba2bcc2ee854715be0bd435b40cd805e08bc1bd837706e20da45748af91672082c13b821104fa0a1c0df8aa08127164c017868d0d161a242c685890af60dec1b88369217218842ff84630486074c17e809300f62c8c86d8b29201e1b3c1e8841f213a1662049c5830af6114c2864079805e08bc347868b01fe0f8202dc09300b6160c224857b0a1a01e4017822f06f60da459b8ae9048e0334107850505ce1d34546409380b61a343458b2901262ce43678b0700a217fa049c05b167a01e4017822f0d1e1a2c3168ae90416168c2ce821103ba17241f383e1166e024c2e5890480f32c8c02dc07900b603d40b882e70d5a00ba0b8c2bf01f62c84316817103d50afe017822f01f62c7c06a81ff8d1e1a2c28085c883d71a34344893d05ea03ec57640f5911e01e203dc07b01e904fe017837b06d2090a07ac1eb0a421bd203dc68f0d1a1a2c03d85210c9224dc49d859710d101ee34586d700f6165c43d864b10c501ee346868b1336192c497405b80f2164c017822f06f60da456a8ae701ea2b8c1238adf0c7204fc02d9093006a001c36c807b076210142e9407b83fe1a34345807b08aa17fa03dc68915b20264281807b126507fe1b8836905f904fe2c685890b0615ec1e88ad1083e1b3c205850d09921c8436240f581ea19bc56f40f58c5a0dec1bb837106d218542d182ab03ba07640e68aa681270dec1b481d9048501e63468689012601e407d8adf15ce18e4316896080f301e4049868d0d161a242c1857b15fe2c84316895f12c21c5c325860f14a2245c289813f018e06f407a4079812601e41d783ad080a07fc34686890ea60afa150c68f0d160dec1b885c9134a0e64006822c83ff1a3434586890b0615ec56a8ae70c5a257c4b0860f0c920f7c286845307ce0e5a049c093163e03ec571409386e20da4049807905420ebc346868b0bfe114c367868912b207fc31c8ade8543160c2bd837106d2143417882fd05410bc61b8836901270bf4290868b0d12024a150c68b0d12244c4ac864b12ad024e48d8649123101e603c802f0d1a1a2c344837106d2024c1788ad115ce18b44af89610c960bf415042f180f2024c346868901f60afe590862d12c205c63378b1c812716242c1857b012603ec58f86cf0a1a132436087711611024e2c485830af62b8c367850d09921c7436040798b2600bc117837106d201e404981ff15aa2b2c5718ad105fa0a8403d817104220afc1158a0b07d6275215fc37106d20bf42c1857b01ea407c27b850d02910a86347868d0d120dec1bb837106d2245c48d89150c1a1adc01088f503a62a9a0ffc02f045e03ec57f8b1f01aa05c6347868b0b921bec1f38463070903ee017822f054101e603c809396422b9c815875280f31a34345868906e20da4316895f12c2192c17e891680a718b4309402f80a603ec03c802f06f60ddc5838b2315d22a8c04988fd02e207f2049c0fb005e2a8c574807901261a3c346868906f60ddc59882bf158207fc11a81e10d4e215c43f885b0b961b241d486210d36182c59e42bf80a603ec0178b0715462c8c574807902e3075c0ee868f0d16212410881b31172172459c83e707c20e342f5889681f700bc029868f0d162c1c59180fb166227dc1de838907ce0fac2e4822b143d03ee45f870e819b1a3c34583e507c613fc07f4079966e00be0178b1d00f210140668a9b01f606c4108817081f7077444680fa819b01e4202802f163a014c58188bd07c1032e1f583e080f3014c049858d0b1203341d680790d2e03d203cc02f15be2c740658a3b00f2024c06683b10b0615ec15f90910a190afe01b81db06e20da408080b12131032e04980cd0762076c065891f006a040404740cd805e0bc43928a3b0b0615ec06685b50a2503360178b1d15be024c1bb837106d20bf40668631057e14d2178c02f15be2c74150c2a10d1e1a2c1f180ff81fe082a150c521041d03fe10883ec819f23fc380405188c60e2a017c05301260ddc1b8802f019e18e434a805103b62b8c07f80f505420bc2067c02f15aa024c3468689201e18843178ad8805f0dc41b482fd005e196c57b8b2105ea103c3ac402f86e2014c04983770c1219bc02884fb019e)) (q (ReplayFast.packedGroup 6 0x2a2c17a804506ea0dbc1bc83670422095c0c089fb14e213d4281896b00ae290c116831302ba1ae4368847b044108b60d181a5028a290c545837506de1fac32487e90efa297414f82850f9d06060d181a5028a056401f87eb0c9216ec3f44159842206a40d2806713f6010c01f87dc808b068c0d2814515161dcc0228a690352068c0d281a705ea1d3c3a087470ed61d6c2a2851f067202e41878180808b0dbc2c281a3034a051454581a90ee61da43368045135e06641bc81a7062229a417a874f0eaa1d043a387630a8a171c2e1851f09aa02ec3b08767148610b414e8701045a410c01e81588ee7068c0d28145151606a43b280ef85ea29a2022c1a3034a0514545837503520dbc2c2837906ce1da4336804514ba29c4281896b00ae290c534829f05ea0a143ad4045834606940a28a8b03521da4108877d13f6211c3b0804501de193c3a347618ec2193c3b94847835216ec3b4477d86de068c0d2814515160dd40d4837906ce1c94005831100c629c4002850308be25aa3b4c7690c9a19243b547698ed2193c3be45ad8c7e16b2408c50307c518ee16884db0c7503d607a864d0c96211a07ac0f5104d01d611781a90346101404680751445054e358907910a50446408843504be1b9c1af815301c20442408c25f1021013e12f84db05a20c5c027881182fa05ec1af809501c22042027c3170a5210d412f84db05a21b9c2b9817920f201740a7804e90af068c41381a506720cc4079861d11ed2126070809509b2215a3acc58b03460b34164880d103217ec27d46738b160dd40d1873b0e6a19d430486430bca17dc42d461b8afa0d9c30d867a8cc718740794393859a096c015835f0eb2025442442cf8346069408f861d01e606a43a884350612162c1ba8199059e19144868789108a164c2f28b3b0cc61cc439989670e1219cc1c9461d8afa0d9c30e867a90bf15f41b3867c90b7198c4224857805a10cc429c1151093053c05047598056096c3ac811490870ea41ec482f8bf61fda416c1a903461d3c12f8828902f068c0d2882b02421f9a1c2c1a3034a0e123c0c1a3034a069c3c081210f0d204602e814f02211ffe3ff811f10851e2608f852910891b0e0d181a5034e1e2408f8782830b1b0c0c2480f83460694327864b037520260d181a50c920e161c2882c900343441d840cd8f2603323f9c2dd01b61e7e274811a8f2b0b7c2fd8646891b1234249837e8f270ebc21c83b08f230c7c14f478b8912438a3bcc46301d51dc60018001212d15962b2867a8d1b14b43e0843f0d190ff600683fc8edb17fc16f86048ebf0f141cd475d88e2113a23fc47f0962116a359c1f50b6111ee14282788483068c0d380b3048106060ad818108f61aca3acc7ef00bd0d3e1a78351081f103c0af4757805627023a9c2db05a60762061c4750e85009e061802707151d0e1de838a8e4b002c11581c48e4300e40c3874d01621c760a087178a6205d2388c2d303850e4e12f8435072511de16884db022611dc04f470f85aa098c0e982048df7007449a46f98a0e113a37ac4e509ba0eba374c5150a26155425c83b08dc318a431184b30c8d1b662ba858108451b5e114822506091b3e111822706091b261e283ae8d8b0c8c188421d875208744d285330f811b0630b89450bc51ade1d683b109be0f6a357c2670876185c1d641c98392181a353c2b903b51a6e0ec834105a600ba34bc43d01511a5616b81d88d2307d416c81d88d1f13ac27387c08d1b154c1bf84df09ba1f0210ec21d0ab61f0426e837e8b23154c2c8468b87d60e22344c55f134519fe281844e8cb714ec0ba4639838a0b6c0e04631877a0e2230bc4430bc5183e7c683b71f011836299837e8bbb070418f81c28bb3131c08345d7886e108a2ccc5610cf9165e1708102864f0c9c182459189be0ee22c6c41307c90c6e134831b0609162628486568b0711d41c5457b83ea16ca2a3c4990f72126a29ac2fd0281148600d8021178910ee21d82670bc51406270864489ff02cc260845c89f70b8c374421f8a5223fc82190670cca057417c821e89ef13bc172811a84e309c405444d389be13b408344558012038a207c791022109ae277864684c30ffc47440a78a5a14cc22f406580d2019413580a6805f00bc13043b9805e0ee210ec02f04391026017907087db00bc840437f805e1642182c02f06fd0c0e17a82f91ac10a9e181836106090a96153836b05490f7e25583a6837706ec422438582421fa21bec8b3116a1924457437b85ea09e21bbc473089d0dc63f88833023e24721b4c79f1022048c4074353845e248a17fc1dd0b450bc62d188850c2d0afe00981c085430f94202902f076107fe18586e683d700e43bc41bb9262047c40041718a0a113a09fc46f071504c601b816100d103fe0048161015a03aa07dc239041d03d6324882e819b0f6c1d740c98956113204dc6090ce901ee008839880b719bc309402f80b62c8c02d8ad5005e08bc576807985ea083a02dc07900b60ecc15083e701362014064407981360324202807b01ea026c02d80c9080a01e456583bd13b1032640b805a8137026c58b809b01f62b4204dc07b00b6026c3ae840b077627aa04dc07900f6016c1d98743026e0a8203dc05b076642aa02dc09b00b601ec347868d0b5e0774098802f0d120dec1b48243117e074c31180cd1642) (ReplayFast.packedGroup 6 0x149c2918371107617041c7831107b6164c14840b9808a013c08f81a3101a20c42c783790172176c18880bb8b52178a05cc06d03460114027811f0afa163c20b8423106902760cc804f061241dc02e87970e6a1b8c35181a90346011408f87510afa06941b38155013a159c01f804106d20dc42e381bb0cca19f407a405d8352068c022804f023e1d4418481a5085e10d41b883110b8217140dd8369007e087a027c0450352068c0cc81a50b1e0de40d388270f1a1d940a8805d009e02e4128868509b6217c0798339022202ec49641558dc61b9c35181570139035e33e80f2817702ec2c985e281771a14391863d12621c9c2e1879704ae224205cc04f00ba05440d48765034e1e34022858b06ea066442b80b91376191c2c98291125a1c1c431802b13d902e60228857009e01740a881a90eca069c3c681a3104e06640d2885f01e61a0405c892d04be04443cb856d09aa1cd449586670bee24c205cc1a3034a011442f85cd01e5013e02e815103521d940d3878d0346209c0228199034a0d6c16282d10592057412888df0c3a03cc2a8804f0bf217ec0dd892b0a52135405d866702fe1ccc01f80410e1222441b884350b8a24b2027c1a70f1a0b4412882cd10c60d642c5837506de1614383892d0cda013c0dd405d86de16142f2805d0cda24c202ec1a90eca0174448803f04ae069c3c6852901ae094426d82d1017202dc1a7870c8173035c12885e7125617a446f81a70f1a0b4405c81a90eca0174448803f04ae17940a880450b160dd41b785850552128c0d5838f0442244c42486d281af17940d4876500ba224412b804f125a1a0c0a881a70f1a01142c583750332191c42b87070b4a218c48982cd10920d7a05cc5e503521d9402e889104ae013c496803f034e1e342c58375034a247403380b904a21c1c3ab8862817306a43b2842f00ba224401f82570bca05440d3878d0346209c022858b06ea0dbc2c285e90bce136c16888df125602e405b82a9094606ac1c09062817314a4341870d02fa1cb202ec5e502a206a43b281a70f1a162c1ba836f00ba06ec29480b906b2096c12f8863125a1c1c2e28251123a17a426d804111be06dc15480b7081d02e602e81bb03521d940d188270afa163c027892d0b8a2474217804101721a8c04e806d00e6055205cc1a90eca01740dd804f125a171448e804102a2069c3c6837506de1ae406b8253016e0a8c46f404f8a521a0c0a881a90eca069c3c681a3104e01142c5837503320694027843504a2191c42b85930f361c6438d8967012a1e5c30c82c510c6057427d861d122603cc26c85510e0501760a881a90eca069c3c685c30b8e24b448e80410a4e017435c815f016e0c3c05c88de861f0dd41b782a280bb06a43b2843504be15f42c786a30de6259c02e83f10bb601b42098155884624820a8c04506aa0d5c1898155061e054418b889111be24c42e1892d0e0206a43b28435034e1e342c580a10eea025426a84db0e3224ac12885df0b261e52380c1a90eca069c011878c8de3199c21780ce8523097c21a82908dab06940d4874b0fc6011412b825f0f8a170c18846d18b82202232ec42f00821c0437883f086fb068c0d280450c7602f40908781034e17dc2fc80e7104a02ec32e40bd808a18ec3c085e5034606940d3885f01e60df42fb85f901ce1f843e780bd0cbb296c2848a4e86fb068c0d287a5067215140d487470f02162c1ba83851012147432f87290e621cdc4b386750c1219142c9879b0fca169c1be87ba8c771794022858b06ea06a40d181a5034e048c09287450efe217c079864f0a860cb431d87b70616198439487310e6e259c33a86090c8a164c3cd87b30b4e0df43ce463b8346069c0d2877f0bee17e407387ad0f4602f452d428f83460694022885f01e61ec419586c30bca0664176880f05ee17dc2fc87f70fa20b2405e90770daa0a3a188c1a3034a1ff408f88408063068c0d280450afa0d9c33d80f30b160dd432286c30352169c2d2863b062200ac018876e8c77068c0d287bf023e20322e6c2f10b99186601582cd014205543cb45cd8b160dd432281a90eca069c3c685a710c60df6015831193ea27c433789e885e3163c1bc863f0bc509460228251125d06ee02281a3034a06ea128c1a3034a1ffa0aec0450346069447b881b02421f52077c62d05e1023610b81b4808b068c0d28145008a299203ac4c108c101160ae81a3034a0514545857d06de16141b3867d008a03bc336807504a202341be864f0621023653f857d06ea06a40d1836f0b1e0de41b3823914460234538841f010e140c002896b097a1182128c1a3034a051453f8a870cde0944188c37d0c9a236a128c1a3034a051453f857d06ea06a41b7858f06f20d9c11c8a23011a29c420f8503048225aa03ac1a3034a051453f8251150e19bc468807507ca29c2128c1a3034a05145418a7f135e162c1ba81990b1e0de40d3860914d20bd41be878d126224cc19b82510b9a08d432e892d14be178c2c981d70c761c1c497415d834606940a28a8b034606940a28a6902b30bd435640ef82ba01140d181a5028a03bc18885b70b72056444840ef834606940a280ef15150c460d181a5028a24cc4968a7114fe172c1f2415d834606940a2815d14d108b6337861882bb068c0d28145151605740c0c2f5041905760d181a5028a))) (q (q (ReplayFast.packedGroup 6 0xc40d181a50f4a147c0d4874f009e01143c082d109b61a140cc885f01e6150c05d881f013a02f4038842f086a10ac4108829104617142e0843b06d20e1440a83130cca0cdc4bb4071808a00c40d181a501e602f42a187a50a3e013c3c084db0d0a06641b785850e121ccc03840bd86de16143368808813b068c0d4874f0332164c2d4809c817700b421980b982a615ca04ec715105101ce2c783790bc501c6076866d0709013e01880450b160dd40d481a3033206940d3804f0242147c091874f0f0e20ac039809d09f6191c383881f0b2601c4414882d09b21a1c3cd871910921c2416285430cc6057204ec0730062011402781210346048c415858f06f2027441685a70bc502762f2804f008a00c40918121034620ac1be8385062e147c333873112ce1ca439b81a510be03cc404854300e606a43a7858b06ea02741a886750c1219142c985a700e2177c414409d8bca013c0228031024604840d1882b06fa0e1418b851f0cce1cd40d2885f01e61a0403981990f2e0274199815c813b1a040d1819906f20d9c3cb8337102a074c12140738062011402781210346048c41581a70f0e06a43a781a5101600ac039885f06fa03cc40489f480e70114018804f0246069c0d181210f0e06a43a7802b04b620ac2c58375034a191c0388073014200fc02083690b7e2082039c1a303521d3c1ba858b0c8e01c42c981a70f0e00ac12d82cd0b0a1a8404a87ef0dd61c641f785df104a20a42d2881f09b20f04859811480e310d421988290b4a207a027c031008a162c1ba81a9034a027405e80710c8e013c05c87810e8e01cc05d843508661f942d287da817706a40d287470f7600ac12d80bb013d01ce0d481a50e8e1eec015825b059a068c3d283750b16191c2c9819906de01b403981790fbe04443f286870f360a4438c871b01c21b3408781ef016e06ac14582a90f9d04462be858f0b4a1a4c21240bb835206943a387bb0056096c16681a30f4a15141ba858b0c8e164c0cc85850d42025483c87ef0dd61c642ef87e50b4a1f6c4d484d9078215cc08a83810a3202dc25187e081730dd42c58031017a191c2c980450352068c0d2836f034e04943a2877f0f3a0b3412d802b01721ecc2d287a713d227b426c843301761b2c0f781ed0356044404f86a10fde045405b828d05521e8a088c1c7034606941bc836700da08ec12487a0817706940d481a30e8a10cc0d3877f09b215f42c780950dda027c1df806d073e105421287aa8173068c0d381a5008a00c4092877f03521d14015825b059a10d43cd87190e360254366809f003a07b2027c045006202741ba858b017a191c2c9804f09f602e40d481a3034a1e043a387a50fca1f6c12f84350f3600b438c809500de027a05cc3750b1600c405e86470b2601140d481a3034a069c09287450efe1ecc3d3825f086a1e6c26c802d0e320254376809f003e0efa04ec1a3034a205c09287b480e300c42c58375017a190a027c0310b160dd40d2804f0fce02f4383404f806201142c583750346069409287b50c761c1a018c0450b160dd40d481a500621f8c3a5804f04b6097c3df831100e2094438385a705e21912038c031009e01140d287e303521d2c12f831100e20d640d3878309b6044c018804f0daa06ec0d281a90e96095c3e280450fc6097c18885c50fe214941ab86a911fe02e4332409b82f615ac0894071834a06a43a5825b0f7e069c3c1858f06f200b405d87ec80bb136c16887fa809f06940d480310e96068c3d8806f00ba069401887e3008a068c3d8832b034e1e0c0cc836f0b0a013c176866d10be03cc3408551051e0442027c1a50062069c3c181a90e96008c0d281a900621d2c027809f012a069c3c1807108ee0942038c05d034a00c43f181a30f620cac0cc8071137e0d7c18385bd0f8901c60d381a500621e0c164809d0fa1017602781a500621f8c02281a30f620cac0d4874b00ba159c05c885f01e601c40a8809f0d3a047c39b809a82a3069c0d287830352008c3a5411f8172069401887e303760c2c34181a30f620cac0d387830b160dd40cc869f012a23fc1af866105a21794321825080e3068c0d280310f6206a43a5837906ce01b403882470f95044612882d1030901760dd805d017315f41b381a3034a01140dd80310fc6192c06b405d834a00c43f1830b0d06013c0d187b10656069c3c180450b160dd40cc86650e521ccc39a87370f2e0b1416882c90fae09443e8861d01e6154433a87090c1213544178642809f069401887e3034606a43a58045085e10d41b885b7062100c6022804f00ba02e401881a3034a0cb407ac85f01e502e60d481a3008a013c08f8751034a1a1c3418311108a17042e1883300ce01044d5405d8352068c022804f023e1d440d2825704be0da42dc83108063068c022804f023e0c243618199034a0dbc2c280310ad215b426784d509b6136441f883b04a220c430d875901e61e5c339880f0bee19b2018c1a3008a013c08f86c3034a017416282d10592207412888190c3a03cc04e81bb0f12203c07687330e521cdc05c8549107e187c01882cf062102e60d481a3008a013c08f875103321c2421a867506221824018409d86de16142fc866c80bb06a40d18045009e047c3a883090d86162c0cc81a50b1e1b8c83b835f12ce2124418805d0726027405c86e70f12) (ReplayFast.packedGroup 6 0x2cc75a4477816237ea223c01b17f10e4e1c98276862f02cc18b443b816602ac6e04435816602ac6c5434b81560d2a1a8c0ab06a110ce0558d98885f02c4727442b81663dba212c0b31c91105e0558da4881f02ac6df4401880a023a1f9c47107150fc605980b11cc902fe0ce819f017d0e861d08388870b02ac1c243ef874a1f621e0c0ab07810f460598378879702ac6ce43c18162359a0b8c46f02e10efe0558d7a87272214187438f81663b1a1c2c0b31ba10dc6059837082af11d40ab437d8162384a1bcc0b11cd10dd60588e3886e302ac0588d6886d336c40568e3886b707844e643598a7605ba199c47106650d5e238846f1bc90d56238846f18910d460588d5c869f0a1c1428da4869702c46af43398162358a199c46f1b490cae1448154862f02ac6cf431380362ef2188c47517090c3e14281b28613008447542f180323002176c62b0b450b4600d8bd2859f3d3c72982f31f0d0b360588d6085930bcc10642c5816237d2154c1d703b60ad4103429188e22dda147c2bd03b10a2e1db858284e315d42c0841e84d707840f28bc684bf10041bf425b8aaa26b212bc86f071101a608f8ce680c7018c43a806884a70b7c3234251829a04aa124c5050fb20e941f2424383ba06ca110c3b70715087e00d8b6884070d24311420186760c120bec33b02f907be117885d036507b62c086d90d6d06ee0ed8263040d0666179818590a209ea0bfc2b50b2e07620bec33d03b505ee31688e082d302bc004848502d203aa0bcc3490cf9057e143815082bb0edc1da8b6a82af06cc1c5859b0be50556179827882a714141f14151836607744ba827682630ca4363410f8042043a092c2f92005048e25783ae824343441d7411f80322d6a08ac3cb096a0eba089c62b0be504461438962821f00645b240f580362d72076d0d101d903ce682801916dd03b64c4838a81c312842bf849e81b7118c27f40d7855609d205ec3b5071502ee17b8278817308440344045886e0112050c2d50e21027e10183730401027600f86fa813702ac23f4095801204c2039c34b0ac901c627584fa80df0b941354067888e09c202ec4ed1341013e14d81be808b10e41cc4043890e1174001839a8083145c2ba8514807f0af40ed403185ba036c151402d801608ac0e0402b8aae19f2011c1a3034a011407a804f008a00c401581230346069c0d281250efe0b4426d81a90e8a1a140cc864f0a860cb401187b70a3a0c2c33287330e6a1c243cb842f086a095c3d487b30b8a0da2011c02b065a00c42a1864f009e011409181a3034e0694092877f05a206a43a286850b1606642c780230a3614643d487ad0b82171c3d9836904be0c1c14887970b26165439d87a70cee19d41c785cb0c160f443d583a90f5d008e02280310056048c092802d0a86013c0d181a7034a1dfc16884db0d0a06642b986b10346069c0d2877f03521d140118112805b06940d481a30e8a10bc21a87a90b821eca015c03103460694022802b005a048442f80f30a8606a43a7851f0bca013c3c084db0d0a066401f83e7085e010432e87090a121ccc50e865f00ce16f41c2403f8062011401681210346069442f80f30a86147c027878105a2136c3428821007e16dc0d181a90e9e0664414882d086a02e201fc1a30352008c3a7402d808a00c43c081a9034a1d1c01181a3034a0114015885f01e600c43d2854503521d1c2f2804f0f020b4426d8685033200b401f87e500860d5c12b87c30b8a170c3ee86f10709010e0d281990f0206a43a381a30f4a151401f87e50672027421780710da21f7201fc25f086a0272016c1a3034a1e94022802b10be03cc19c803103521d1c3c0804f0d0a066428e851b0a3202f41c287dd0fc21f942e385fd04be1f0c3e7830d00b900ae0188045007e04843c08073008a00c4016803f0242069428d87dd0a321f840d4874700561f94027878100de010a039c1a50352008c3a34043835206943a3843504be0b4426d858b0b0a027c35080950fde1c6408a879b016e1654251838f0fb500b60d481a50062011401f81210e8e00ac3f2843504be1514027878105a2136c34281990ae641e4011809b013d00ae0d28031008a00fc0908545009e1e0426d86850afa068c0cc8367017a00ac3dd80730ae61c0c38490790d621bcc399802d0f86010c3ee85c10176035c1c2402d817a06a40d287470f020b4426d837506de0de42e183850e161f3c0db82a9016e045401682070b521f6a021c1a9034a1d1c2c5858f04ae010c05083f3005a0e043ed85a907b502ee05e81a50b8a17043e38665070901ce0188045007e04840d2802b0f7606a43a384330fb616a4039402b808a00c409080bd035206943a38545009e1e0416884db0d0a15f40d1819906ce02ec21787dd0b820e1401580d78c92035a015c121034a06a43a381990f02151405e80bb085e1f742e083850b8a1f1c01586650e5e1fbc08940bd834a147428d83850b821f7205dc02b04b6027604d857320f2027a038c1a9034a1d1c0cc856f085e1f742e285c10f8e0e143cb87350cc900fe027804500621e0416884db0b1606a40d181a50b0a1d3c3d2851f013a202c015885f01e601c405e842f086a208441485c506d20c4c01f8a1d0a221e3c1ff90b1104902760d181a90e9e01140d2809d105a095c1b485c5104210bc42f8070813b)) (q (ReplayFast.packedGroup 6 0x381c6fe85031bf51dbe82f85090a0e3b1a3b5c01303851b2e3658f1f1c26142478646cb8d96141c2818e108d971b2c70e47698a5a144a3b3c57f0a191d96702866f1c011d8e3b18ef51df611cc6c247638ec625546c5476388ea11c478d476185ba040a3adc34104ce0c12320c4eb0c8112d625a811b02051d66243845c89bb14ac26e855306fd1b1e16186c68eaf1d5c1cd46518a06194219fc2fd067e050a07bc0f701c91d5e1ce859108bd18361cd839909ba18323aac3131db108ce11982391e31159e23785668e1b0a740e1406382c2018a10dc54f04351a36005870c884b02c421246838d1a204a163c683058d1d460b081408e9f006460344438886137c1e9474b85e609ea3a3c01d1a911d06747801d19e91cee205844d11560e0c1f04737850a258a399c01717311cc668e872f802e2f9a396c01b17b51ca600b8bd48cb302ac6bc441792a61812166c4170cb20b34391801b01622e9a393c0b11c391c8e0588e608e37067439146598e361c0432c4723833e030238dc659082e0b3437180b11ca91c660588e228e2b02c472d471189ba1892386c1c3038a07cc367469b857608fc0ed466383b6188c312855d02f1196632c84170036198a32cc2cd082e02c40558d648947006c5dd44178d36105c25186590e0311c41d1469d80363092251c69d0332128a34ec69b082e09240108f148d37105c16684a31f2a02ac6e78379090a3b12251c4170946006c5f144a3882e0b347ae44178d36105c283875d0492128a20bc69d03321c343808507206a105a34ec69d0e1b0bdc283870c8d3b1a6c28390350a0e00843ae869c8e0702ac6cd469b859a1a6c38087028e1b1c1c227469b859a1a6c38080ab1b3637243398dcd0b16361c356803e8e1318fc2ff470788c6173613c85cd0ca91c0e0558dac8e03141c3ae469f8b02178a34dc2f705f23cca1d1c3a30899186e28385051fa5182e20587f48bcf141c7e942cd88920b322efc5f90b91176e33585c8878308ac3dc43718aba19e2166c0c3059a0dc21bec01916c10dc628b84a2859b145c1664351888a0f6a166c0c310ce0b32061c0c306a20f041b88f7106fa179a2dbc01d1a210df681082f71ee50dc606183c106a20dc42c585b686e30ac44e3858b0c35030e1e085db1dba0dc4061828502aa0df22edc3710726030a2b9c0171a210de6142815481870f0406183791d120f0476e8485800620e21bcc0c307820de40cc8e9886f30de4061443583323daa1bcc00307820d4441c8f710ae63dcc2e2843481870f04001837d0bce121430583c10006177c1b883f1077a176c0ee87430186168c23183790c56180c13e827905ea186a21ac00310723d7a1b8c3c106a21a841b8831705e640841e08371033210d21e5c01d19d10f0628b83c10d360ac434f87010b160f2a380c2b110ce1a7e1a589c70d3d1a6e1e083510d36162c33a46ff8156331a37eccf5002e2eea1e0c517078115b6674801717550f061e086fd10ce15b237ec19910ce0f2a1e0c3c1071e1a7a37dc0171a2d1bce23787428de3005c5de46ed816238422b8c2f50a0615c2375c851138d1b8e281875c8db3140c81d880085db09f417686028d9b11bc076459b83ba00b21c2c4751fd50d462cd86ab080a15ac36683510db20bdc23d83848db33c7c2c58f728b3715ac05886cd0b360df2256c6ff09591b56142830f039a09da369c28501750e3e281886521b10e1635d838486a30d4405886ab080a1b342cd86d3071e1aec7af438f80061aec41c838e8da7000c76888391ee5166e7368e270b361b4617a90028d9b0d443558405016202ac28b86cd0b1636a435d83ca8d9b35c42b78d5e8d87140c81a456f85ea15ba35cc01717a115ae05580b10ad50d461a886b901561aac349840507661b0a365c5051e291b0e3618f1f0d763c32361c3f31b2a362428383e48d730d4408e86b886a302c435c837d0a2e0d4235ec2f503091ae6055856a8d63005c5f546a98a0e1a8e17c86be8d4302cc0558de08d3f02c40558d708d3b02ac6c8469b8156369a288c5110c411a160558dd48cef02ac6ec4675816202ac6b746738a0e170a331c0b101562dd2330c0b11c49197e0588e068cbb02c47214659815636ea324c63f0c0518ee73180ad1bb5187e31f86208c3b00746a0461b816239b230cc01917b1182e0588a771c2617f64a181f503861a6c0e045f7887e1ada2f9c753005d13ee312862109f60ec22f3c0b11c4d177e0588b9c8b6f02c473542df8c0a17fc16f85008ad715ac01f85b70d56158c4d145db8386147c0ec45cd8cb209f430245c58a12170e17b86be82db0c940b645c1816202cc72b45bf85123b022dec01d1a6d16e600b8b7c8b6f1aac2b58085007d169e1a485988b3702c40598e668b2f10143fa459581663b722c5c2f30add15ce0598f6c8adf09ec0e7820e8ad70af4263856b0d2515b60558d888ad7076402e81088ad30c6415143f987d6095a12fc3f904bd159e23a8d9e8acb079418745518d7a1bf22a4c41d08360dfa2a2c4c30a8710741d84393850a0e4a294cd9b015a388a28fc2ab12a5145e238892707e5145617b8f5c8a23189427dc3450b31136e25983ae89b302cc7bf42cd81560b3226ac0b31f4d133e00d8be8894702ac6d742d985b2191a250c0b11c650dd60598374893f02d40578d60890b02cc0588dfc88ff) (ReplayFast.packedGroup 6 0x2b2413b827d01f203dc52340f98022125407440f784ee09f403e8ac910ee1c6c1428ae108c62a3c193860681470f0c1d7407b810a01f456480f905ae298c0518011098a067c0ce81a1000e03dc097848f00f61cf2051c011033e06840cd873f12820d74051807b8786110403d40f9894a03e43c18a47094a021403e8ac9033e06740cd877f02061b2407c843d145602640098a8f15860a1414f878481f303e453146c9833e066c16982d50f0a2b0c3b58285151d0b5e25280f98fb22b4a042c08514c606740cd8ad30a0a04a2042c07d1592021400889d701321d12042c07d15921e0c16b80f913ae12d417081d901090b5e08582d70d92046a3c1c187145610f600b89d680fb01f44108a46810b0064552407d93ae067c0d0843d0f062a944118acd075e0ec41d9813f15c200cc4eb81dd03b2075c38682b5057201f454781e515b604540428745802e28aa042c19d0342066c042823d0a921d140b583048f0700644eb443d894a06740d08ad30fb2298c0638783141101f621e807c9047006c4eb482188e21c6a3eec1d903861f740eb481f8d361e8418246a7847e1a9a40bc799102d20762a9851290370cec1a1814090331f841a38140902f17f414c8304896f040c25b811a8ab315644d1481582ee1294085480f800612f4406c46108ba0ec43c985550a561bd41bf480b89da13a42c3857f0736100a100c3190401190e2aa843706fd13ae27586429013156c306431b867607140e182d506351c4627387109003011446147d3913e23041e3867b8ab619ea32dc14b02860c7432d407d80fa1f4a3ffc21704151c36007870c81ef04bc07b47fd85c2081233dc01107320e6c21b848e8ce30eb41d7843704390f6e1d7810502320f6a29ec2bd007e268c08544fd8a7a19ec27e867112651fee04387db011d1fde35382b9068e040a3f8c7f1076a25223f8c8831cb11fbe25280ee80df131c15e810700de18923f6c3b5077a3022072c9b101c91e5626f87948fd30d841b682468fcf0a141448e028fcb0064606477189be0dfa30bc48b121516a613785a90c2d192e2d287c88a873eec17a8f4087a7150c1e941978ab2065a2e5c7710131153621f837e85cb13bc1728642865b1a1c19685cb0c96153449f40718c0a01c2119cd0104663b723f0c319067a0c122f6c279089e17b432a47df8026075c0ec876b0fbb07042f9c3410be51f6e21e879a8faf130c1d847d5977e2f341438ba888a7114c30247d19ae6078c6be47cf97ca0ed45f347cb83c22de2385c2f705e62f8a307c60f07770eec1de8f7a8c7b0ffc1ce45678ace3d142398d988bd30ccc7a544199f82141472743dd87ba0a141468fac87bb37941438db285970b2c38585e90c790d7e21383dd0831060e1af818302b51f1e0c381408f8b0db41b982a28f8702bc008848900451eee15e84c109fe041c085846101b242ea3d9c55507611ec61d887930aaa0dfa204c5550a5611f42a4837f081222da1b7c105021613a41b747a7830e04123d2c143063a0bf212dd091014a12fc08a855504b61e4c285837e8f470af426383b1075e076c0ec87a3019a16ac2d3c5a70c4d1e8e2bb84eb02f2189a3afc437079a0e6212dc45d04b611823adc4870045038e1b582db01c51d5e73682f51c71008e011845c81170014045402380461d5a2f9c0230be51836011860c891f008c247432780460c9a36bc0230eb50ff601183fc89bb008c26e420180460802367c0230f491a3601187a28d07008c3d345fd80461a3212fc02304bd164601185fc8a93008c2a4448d804612322c7c0230d9d161601186d68afb008c2c8453580461a0a10ec02304390c6e011831a805f008c01743b980460ee2204c02308110dfe011837e860b008c182418f8072063c4cb4457830e1a941cac10506df0b5c08d436788161aea17dc003072909060018457073906a610b82c8834f0b9c35f41a588e21132011c0230b1e1ec40d28a2d004609043af41a3842e03c2011c0230f62090405981a3034e040c15581a9002e27820d4ca31159e06943a58a6c834b00e429a40238f62090401180010351008e01187b1016615f40d181a506de16141b381a7020a114c07280070f1a0bf43d9857d06de16143dd402386de008c1b382fb03461ec405981a5028600e43d947bb8e42144a1cac39508bd06a60d487b2844311bc11047b7855609da3dac4130472174a3d9c01f003627123d8c57d06de16141b382fd0a1a008a29ac1a3034a0dbc1b380b50a69163e2be85850a26163a3afc01f15d5163e011836f06ce0bf20d4c57d0352068c2c7841f0111124608c849101c90ff624783fd0ebe0dfa247c48f092a0dfa3d7c2690409094e3478071078e094c3b547ad8a6612723d5c1f303b10c9e009876b038a07c419347a98d1e19123d1c00f0f451e9e3d081db068e0c123d1c7a302751e96009876b0f470c6c0e247a183b2098c0ed479d83ea04ea3cdc26d01511e5621c88428f1f0be417a8df48f1b00dc2894789864619b22f3c7891caa179c7e6478982723f6c2848e56827314142818e60826b04e409a80068f0f02cc22d463d920218f214fc321053d1e0e1f580488f030c840ba44838906117a100c2d304011df611e887081c7038c074853702e51dd600c8c168ee71dcc3ba85050a0e3f123bacfc90a123ef23b9ce531c92140c723476f8ede))))) (q (q (q (q (ReplayFast.packedGroup 6 0xec2257c4bd097212bc24384290b5a0dfa448c8911c212036059880c912f004c03d489180322e6a447c1ef0ba5223673189c71c4922162978512866b12ac19a417380362e3a02ac53b00aa05ca3c3c4bf0f0d033e6378c6b019e31d243fcbc310f7007c5ae44e18aa613823b8c5530ee1032e20580ca8f4b1e940a5486f86320bf2436c2f5207917c62b086788bdf156c1bf45cd9cbe006c5d245ab8042388a2cfc0211c69065e00c8bf4827b0d0c09e81968ad32304202824a8a730dec7be42d98c420b643144515898e042a272c4f10b990dbe4d288130c8a13941ec423b86de08ec11c8eda86df33fc11a8d0e832702cc25d819306dd130e2ba857709390e561ca810a89670ffc64f445b88b61224057852d0aaa41fa254c0b306dd119e2338f330a2a388a233c4a708ce0be47ca44a79c6a0bd4730445b891202bc22d4459890e1162235c8030c7215a2233c2f705e63d72218d05305bd10a616f85390a5e1e0a1fbc3f71349104626184b284a3094407543ab878e04ba141c1e1061d097617a80fa83ff00e44ca85b481130f0c1e2837f0a9213140c980890209033e437886d18da3194639862d140616ac0ff844d110217bc06484a5094e12a413e828318d21dac0ee89690b3e0ecc21883ab019e20120ffc86f10da31b46328c73002618b45028a0308c6119c23588130f820f9c1d9815312d2167462781dd04ba02640e18c2b04fa0f8413b85f104f210a420882ad055e07fa2d5cc7310de21b46368c65002619fc2d5846303ba1f0443ac3b312d121be4378c6490e30f9c408486f98e6317c3008b4490db31cc632801318ee16ac0ee896907661f04231848911020a2461e45ab838208440c08c6283c72d1c00b8c2c83bf16ac0f181df03ca3bda167c2cf10d321a417c82f51c6521a682c8e2090cb005c5cb48638c323b72135c26b0365077e0ef81e290bf006477a485d802e2ea22a6c3ad076213142a6485b9a16215e00b8bd290a7006460f485183e207cc18245fd83e207cc2fe829b060921264b489250669044e089862084bf161c2bc825e908f343c3d6c01717ad1cfe5fc80170e7d0e6e1cd87ad0731211600c8be48f6713143d9484380322d32420c405045e16d241fc4a50d4920ee23783a2906b08bc3ff40638012018a0b7c16f0a62120a16dc2db0fc120ce01c808e9063005c604482f9812005c69c4751806e1d42416c979007200dc615482b8c5a185233dc3ad0cf60eba340c01b0d0120a600b8cea82470f14091482780322eaa412ce8f104700645dd482180322fc226dc3c509b51a561708694903314142838fa085531fa4154480f81623942404c01717ed1fbe00b8bfa8c4b006460143458a0a163212fc25f0b91039e5d7801719d9018607480e7015a0182015c63f0c3e18941a2802a8fa30ec41d987ee8c030a1c3e244e78c02181427389b2896b12d408547cf857a042a3e5c01109120e6a3e2c1e503650f4e1b28818865b15e41e9430b86160cb22a0c5e50a810eee1dd87ce88af02c422b418f8af2063a1fec00907f9199633288028f7702b43dd4491815612423d3c33d0b091de616d877885f702b417d45998ad616623c2c73d0c85189e00486268f07121c46e46f781621e9a362c5550ed1190e29686428abb18942ae86228d5f0ffc11586650e491a1e35781d68ccb0afc009839d134a1b142d485c884cb000c03d40898006001404780890cca1e0c13244e189c20dfa332c00501f2265a2dfc0031de63acc2c88fbe862b085c18a444589be11141bf44b389660dfa2a0c6c908e611d47bf452588e2032228dc02117cd0d7e2a0835e812f16fc7c880971d490d7e1af851b0ded033e2928687019e19923c1c44107311dfe71184ab1c4d16fe2df8285050e372a2dfc5bf1af11b961b7845c895b12b4372402f867a00ba3bcc26920e51cfe69682cd1a810cde19b873f0fa1100e2bf8587080516ae0f18bfd03c22f022ccc693098e0af401f828f021616ac1a385988ebf0aec15b830487430fac1d083e08c9f0a74812462782c241ba2ccc6ab098e1664313407b878e01ea2eac64f0ba91d4e00280010eb51d16026838d029a1de239fc1df03ca363239ec5770ecd1a060108ba883c72ebc75b81e31d050cde5c387cb16ed017e340833700bd1c6e0ef81e117b51bd67468bcd03ca3c8a2f4c1c1037e003c3e245678ace17a47b746c99b6236dc2378daa8c8b004c2c845ad878613de1fa839688ab0ed42c14409803a2d7a06cc003057a189408380d909ed07f631f85ad0b6609bc0fe425b8cd617fa052c6ab098e203c27f80a50812096a21ec0b308c110e6243845e853f0c640be87a1053d0bee0b0845485af007c5af429f8ea60c120cfc02117a9008e059802281f310e4222808880f70ebc1d6875f101100ce07c807b15ae02cc22e819f076600cc0288ac884b71bd406681a18166096a0cfc823159a03e41d7403390462b344eb80f900660eba097c487072e0bec1cd40f990462b3403d84bf15ad03de2e5874d01470c740ba408583ba1daa03dc07b10462b3203ec10709ee189203dc9d700fa2b24019807b0162298c16b83ae8067067c0d083b3078e00cc56d81dd03c6079407c8aa480f701f4564808500f6227c083810505560d0c4eb80a3075e0f1400c8aa507620ad415e85631586191407b837e81f31f7c54740f780fa) (ReplayFast.packedGroup 6 0x4e631480db02720ee41f44139814a036c12186290f46398409c909518aa396c166867f0b1a11c466f855d1ac9116605287a30487036c121862908b239f431484f58a060f941d290d888b3223411b41f7847a07da1dcc40b0e760e8c22583e48487036c31483b90486398409c8e5f08ce1afc72d424381b618a4121838f1ca50f3e23887428487036c16680a50c520f3c7178e411cfa090c2819095050a316c6b780092016338c00b8ba4879f18a406d80a508b218a41e78e3d1c561af473b43cf879e12f428186bd0b1a336225ecce5002e2e9a1e7c3cf1c3d1166166825707d603b4238838f082331742ae8d708773036c6fb82cd089218a43b790950eba31346ad800920160f9466a84131c010b7e6fa86291be6112402082a71c0e1dbc17a8e070eca0f94499840506e20ec206dc0db01de029211cc41109f5036e06d80a502d3130422c40db814a036c077ce6d1c721af471340db81b602940778e051ca239c40b48e2f0c52397c73e89b707d6007c62d8ce3006a390403c822f0166075c00381dd00120c3c6b74169814a38147208151050e0a1473c8d6f0916015c30b83b905bd03ee11c80fb0b1a104c2ea40ef81b6029427a80ef1ca6109471988691c42083c11781d703ba0c3c0d98d63050e393c24584bc81df029406d84f5101a02cc05284b90c5205a428884fd08c6117c22e84f1094a03bc72e90131ce9144625e8463091602f46b2846708f512f622e84bb097905a671d8e731c520bd403c820d045e085c0eb8c5703ba0c3c0d98d6b04fa0a1c00481691cde001c02b861709761e3227ec38b017a220a27ace071be637d43c786ea899b007c66d42cb9cba06c600d8ba281df1fc407741a18816223a06dc1a101b602942e6862904fe22640d882cb0556271c71e42cb84fe22640d881db045e01e471e41b18b2619bc27e822f03b6075c15581dd045a18540d981b1099a082435f865309ea0b2a27ec0790ba6102c71a43e980362e8213fce61046f006c5d341a181b6029431481a11c9201047358e6d1c4e38e43ab884d0556090c13f8281054e29e453a82b909fa399c337822d0d7e083c12b84f5046208dc1f48615099a1b9a121c2f501ae090c0ec43cf9c861ed466d43b98a5e1ba2089ce570223006c5ce40db9bfa068409740a58c5205cc70e80a5071e167c70740a5814a05cc6f881111c26036c2ab81110e6e029206dc3b90f8638641e78d5c814b18a40b98e1d0222044c0528e0d059a140c70b858d10220fac3ae8c4f105a35740048006814b384c70680a51c1e036c05e411382e618a408881131c1a14447078e1d0b3f207470b45119c3a385428886c31c31044e0b98e13022205cc70a8df10b3e386470582870225167e2cf811090e30ffc871455789fe1304059848108fa11842ab85128e6f121c27f45578aae0b62344d01118b116ee0559032879f0a34089c4ff098202cc08943b9890e010c38483cf079a16ec1dc88dd0a5e1dc2288c63f0d56131c288459f898202cc01584608227118c089846082e700644538ba6825f05cc6fc41118c5204440978e131c3a1b2c70d82a10d1104be088812f1be2167c4c284af1c322e4470a86011c1504be0888b910222386c2cf8629025e384c70e85690d132234707412f822204bc2cf83c711e504be00d8e0e822322cc2cf8885025e1a2400c8ba302222e52344c6290d121cda362c4970d891cde3148019173e2e9c5ca81e10a06113c187846316ea1b1643890e28d13228c1e3825900322e5439b8b74894f2044443867e825f22142cf8689025e129c457845b8f1612fc22d90908d131a242cf86c50ed302cc3af46c58d8a25ea097ce69022238e2021c487025e010c1cb85530ed11b1636287d3115f00645ca8ba316ea0ac443b46c58d120eae1e38487075623043628396903b102c125475f890e1d6421c8429103912e671a801b172912be25784b88b3f263c314859f115e39f42818e1b059a1d7484a8d6f18b60024805875e916700645d248af8b3e18a44578e1d111a0e3c70748b188c619fa451c8a3111a251a457c59f0c5216ac28190950eba0b3400c88ae8c5f18bc1d748af96ea2d0c004900b003a2d62453cb9317421b445ca488d895643622cfc59f1c3639ac453888c9153102c11ac235041e17541f248a7914e18a238fc3eb071916ae00c8ba68b3f18a42cf8e13114e26122cfc6890b56229c2cf82b1138e228a2d5ce27101a16aa253c5ab115200842538e5d0e3e38d2454c2b10b3d229e84884bf080a0ebc1f283b309e20e2c2318786914b00645c948a38042398244cce2300362e4a448c3eb11f60f8a446c0211cbd221600c8b8e901b12fc40641d1841207423afc01d19c51a2600c8b9c8cfb00645ca453d82061a24083408383b615ac35584c70a2a001c04185630a7919c633889a48c5338dc31482ab111918a671b889103b608bc73180791c49072614e87b9092e0722311c953037d03ae05580ea84071d7c182820303b516ce1da82ed8716118c17681b28abb002480543d783ba075c0ec822f05560f5a16ac63f03fa16cc1b182d50aba19f4311461f878e1a4a2d6c49721c616ec38440618026125c030881288b302cc27f82bd08c211643144113822611662ab89ac8773116402188e30c3e155c1dc444383ea16bc221857a897b0b7c442845e8973116447181230c86)) (q (ReplayFast.packedGroup 6 0xbcc4068bc72006306a2e2c5c5114f066405245c5814a20342e280e51ee117164068f6d0b8a3dca451c80d183d227e0c387fa913322644068edd17b2227c1fc8c7c913f203474c80171a2215741c98d9e913320347a2488f900a1aaa426c473109915c663a857118ed2236631888791063b92442c21711751e363c68883072630fa441c503212921ae281858c90d312940cd486182c60512426c2891101212e22785070e8d210e40683f918d901de1f2807702591d463a88cea902b0d3c0a8480785ee3d8c35f8f668fe3006460247e781761f467478f270f8a2f423d7c14f0a1204aa2d2c5a50b911e4e7f8835b19611e4628482f92061100610783e5045e1002374c0af20651b9e37382850dd117c61b885f10761162633785888f1b3da41fc8c848cc708bc20286628f0f0fac210477f9d2636641c98f3084773c5411d8eea8ed3005c60b4765802e2f123abce0918c6031c6c04751803a3a02275c4eb0b5d1d3e10b88550e770aac4e3471d85ee408211dcf111db608ec03c47179d923a9c6788e9704ba3b32375cd1f1a921af468743f787860fda374c2891d191b9e6b982871b2118860e187af038915862148620810b09f4042413b852604ea11ac41304690aa61b682a88a3307941de82ec8853158421143d78c5a19bc02d83d7094a26244b443db890e008a1afc42706bd066e3c9819a87a70e0428c428d890e10a20abc28d02ad018e01b8062865b0d8c1e9406f8b3201ba16dc5770659038e17080e280c301843dc4263815a1d420cec26305b5060e0ce8182833702ac1ed4133833604ca364cd13002e2f6a362c01718091a8e28486a28d7315dc06646898d723422241c0b50a16120a20dc41b1185082600c8bb283c3078481087770412256a07bc0211f99037606e80f68cf70d6c7d146759baa15746564663a072023a320c4cb095918f60a980a48c2b00645a445d58396210a2e6c01917b5167e43380a48afb371c0618dc08aaf3d4c0618f448aa302cc7c5453781620292299c02112951466364854108e23e9a28ac1410e2e426a06ec09901ba172a288c0210e9d13f680880f78b9614dc07b41ff830e07fa27dc4c70d49126e299849a835f00d40d744d180322f7a266c019182512fe006807a897b12ac3ec44b980422642257c01917f112462ae8b5288f300645c1445b8042259222cc01917d110c600c8bd6882f13c48094281801a25020e6c7d31ba1056e0ad82768397085c4e681cb0415056e0e681b2809b085c1f59095036a01341c683890a320a1c140815b09a2154423c44118e3a052a204c41307c10f762388dd287570aac40a437d80322f4a1bac3c710c10b8e00e801916cd0b7e238846f1bad0b2e01088a0854b00847a9427f8b7603da13ac019168d094600e837c840f118c225825083df0064204417b80322f520b3c01d1a7104e6238871e825f02cc8084123801a18f2089c66305c6081a077c01b16b1036e31f8662814b036c0528629007e05a411780e501de044c091812f00362e9c125840b174104be03c8e6082471d5c107411381ca38e47218e35103a38f2077c0a501b605a43148e271c62092c0728e230c52102c71540e5807e0af42b586ab0a2a158c4d340db81de173407780a50c52039406d855709f611246fa8e071c061e3c3b785ec81b7039407780a501b6044c0978139025e12e43e1812282730b2c16f816706ea04e20b3c28705ea01e443582748273358471a80fd18a6404426641239cd21d5c14381ef041d044e6f98e271c3e0e4c3e18d5e81cb03bc052862901b6048c09c811280ab004412c8497015640cc1ce843f07b215fc08c849101ca059c02a4139827212e41c98d65111a35c209cc7cd07ce204413f4113824603bc06d80a5027205ec08987691c721d5c23d8d68822702ac3af811282f7048c05280db01de05ec1528e39072635a2152c0db01de05ec05281f901b602cc3ac84870086117c1e687710afa14bc2ff86050b4a090e3c885c882f702ac8198753022504e67138e1f01661d6424380430ebe10e41e687710a5e105c2188974824704bc077c0a501b603bc7178e411cfa0bd47028ba5002e1164671820d050a085c27e40ef814a18a406d80ef024612bc288813905be15a41ee4139816e1f4c055817b0496212c121412381de029431480db024604e4152838f05bf35c41c98e42854b02dc3e984970156438c1f3881102f72e9c73981e5139a104425e41399c62387c36283931abd048e16f80ef81b60294077817b0272048c3ab8e39203a39a2091c629097e02cc22d909102461e4c1ca84050ac60dfc24087390f0d04e671384bf113e04e20bdc0a501b603bc1538dfd1be637d47038e03097e23cc22d878f113e19041528d5b1bfe1f9c0bd40ef875603ba2abc4490efe436471845119c6238b45c985030a2238a40f2837712d2357c1d9867a8a2338b43e983771abd12be22480a50c52036c703876f1c0612bc6ff83770496356c20287d10cf512be3e983771ab50eae1d584ae89fb316c33a901089f712e40af82ca88b3054470243dd88b20f7427d828d100d13ee6b0860116e90f7671d83dd02a1116671f8ba31cde15946b6424388b2057c1214459974639bc00b81e519c227343444243972a38ec31681e50b4504e670f8e2d1726180471440db8272036c22c8e531c8a18a4125840b1c99) (ReplayFast.packedGroup 6 0xcee2a9850d0afe1322035c06b118d0c76278840081b305a406c809881a3404c028c4f100a101ae068806a8507105c1a540d18506128c0688367014903462348680802b02640c3874d0b96016418e82fd002a0cec068810288d3102c39c83ab8e9a172c18e82fd06c60d9415c833d121d0d2e3a685cb068b0c7419bc17d05f90146028845e81bb037422f430f898200fc03a85590f9d01660c380350e9a172c18e805905fa0cf404340d98982036427f4307875604b203ec2bd098201f2089cce710d63a3a06dc0db007e0af4147823d02250a0e00d8bb284af026402a40db857a036a12ac2f5203101ae00d806a822b00f408a81bb8ad60af42ec41158d2a0af40dd828e807b155c01e88cd022a034c2ab8019071e30a208ac0d30032155c01e80d3003a045415882550e3a029401c877b138e2f6c1418b7a84ab308c0f08be2822b0e3c5b940d3817e0454069803d0aae2304202824b1e5d034e06980bf022a3c940f2803d0aae18041878f2b002e364c24b8d070022438c1f3835d0c7904561c980bf01a6005c01e855710ce029408a80390ef637bc35e8da6822b0e3c6ac40d3817e2f3c2ab8867072602945c580c716a617445f040bf807a034c4608405017e155c08a824b0aae1f4c460840500f600344318265078e0dd400b83e5014a3424278818709fa196c1cb40d3822a02fc2ab80d3002e0a143f3830f04ee02940f282ab0fa2340c41f90d881a7045401e80d30aae0e3c6848d9500220d742cf41158726034c01e855710ce029408a86bd0ba209546698c4b0162404212ac011018e0d7461c411590ce029408a8da906963324125883d083611a208ac01106ba0e3c68c40d3802e02fe2ab80d3050a0c3c05f827704f206d40ee82ab055a0abc12a830703b2274c5e890770a0619fc86c88ff06ee11b430886670ca1034e2ab811501a6066e1c78bd081a7155c2e8886701a6029208ac38f17c5034e06986bd022901de07f8b3e807b009c2ab803d00ee006440680c31852140c36a8b8b003a42542488b7080ef0064158855710b200741c7880d01862e345b9855d00ed04565aa80c71719034e5a38b7b018e2e4a03bcb5503962f8a01ec0270c4a009c00c82b1180a271c5e9402988de1c7a013c029004e155c43380a501da11c403b8017007a095c1f58c63185631dc416818705ea140c200403d807a031c3ab8a451b2a0bd428189c700f2083413c80d30ca901de5bc83f9018e2d12014c0271dae2f0477e82f5002e33ec01481af0d6a319a014c47b1b09009e01380770336155c28b880d0186219c0528017022a155c00b8867014a2034061825707d60cdc0c286bd05ce00a43a6803906890cde6168337190911a620281fe822b00dc063880d022a061435e82e719a60e0e3a68345830e1ecc42141159b52332486c8115094a115a0cdc5570a2e219c05288b7018e22ca03bc0770336009a116c2f503bd086e08a81f90162061c1ca84b5094a0aac116419b8aae005c43380a50726086c063819b1a163d3c19bc24b0c5e10141e481fe843722f46cc40778aae2f4c43380770149077e28186be80ef22f42e880c7169500a612b83eb1871009e2ab8899004e01dc0ef888d043600a4637421b83ca27342b841df9dae077c4e68c6680ef155c03b80271132086c1fc815f0d7a054413e80ed04ae118c1c18cbf07f207942d1862b0c06330a10dc55700ee009c44c878d0aae219c052801704ae0fac6168c85030e21a486c4077804e01dc0cdc5d10d7a327203bc8990efe155c4338017014a342c0c3819b094a43647a740279132205445a8557068a01dc10d828508e2009a10dcd8d066e0ef430082ed1b2101de40680c30aae157406380a505e6141403b844f07ca0f8c1078a2708d2119410d812c868b3b7c1e78d81101a030c01e80b70aba1d5c67b83451dc122d60ef830f1b0a005c0d78cfa902b155c45a8899102a219c05280c702be145c35e815101da095c13e83831bce118c0f285a30c56180c6f64815916a22642ab851710ce03b412b80a50706031c40a8da103ca0bb245ac8b50aae22e443380a5018e22f635e83931b8522e668581af0efd22d600b8899913222d45e083f9168922d645a88b784ae0fac5a386bd16a922d65e985d1169522662ab8867014a031c44c8bc10a2e2de244cc8990a2e22ce5bd88af8d7a2e3244cc39316fd218e000807a9087143429881408ef702b481947058ff6075a2abc80d0aae2ed438280191d111c1640685571d321af4768455790861dec2ab85c510c61c1400c88ae8e0b20346368217178e005c6808039016240cc38248438ef6155c2e2884310c600644068ef518da00a64e680290d15218e2e285570ef6210c00c88628e0b1c146c54863901a031c6c5828504f20bd478f46db8db60aca421c80d178e072c5a780c70daa2e123bdc80d0aae3b7440686188aaf155c2e2877b101a174435e8cba8ef7031c40683930d7a378a2abc1c70aae20345ec85c5101a0e4c00b8d9f1a2200441ae4557901a0e7c2ab88988b8b20342e288431d1220343bd4843901a02942e28863108622bc2c5880d11660f1c13081a918d922ce4068f1703ca273400b897d0aca16ec6c548af901a2f1c42fc56f183d210e05285c5101a218c2c5880d014a171443182f3115e217c06180171a02210c2ae847b1b15217e406885e915f))) (q (q (ReplayFast.packedGroup 6 0x435c17c8507025a12940bb873b0215133e0088888892309742488f5d0e8238c2248c25d014a229c7ca8fa10c163eba23bc01b18090c0e12e8303079701043b782a708ee3a4475083cb1d3911de05282a90f1e039420bc2a90be224cc4338ecb0cde3b22181c01504ba0c0c0358df91d62004475d867f08c60ea61ce83e708410c0e0358ec484bb0c0c00a80390ef609742ae835107523e5c7bf83f919150ea62ab8f5f1fde0e0e3a78ca886a3124475443458ada3d4a19dc5591fb50cde64a83f91f410c0e00a80390ef609742ae80b70f46061c1a2870509e21ecc11783830a1a0b9c2c081ff080a0c0c19b83e51f36174c7cf433787ca3e82181c1c70606009c18e83370d7e19d43a78f62866f32c43a78f66863b3da42e88cb286070c0c1258ec90ba63b2a181c3e51d990b167c3881d1ef9097600a80c7068a063c12e850d0b0207fa138c18705890976138825c831f15540c742c5807220cc04387db03ad077e03584ea817f133c7c440a38a120be433786bb041e10142e7822f075a26642d481d6802b028c05f8015045a077c79b85c51ebd08b67d285c51fd1077e00a80a301ca039c00a80a3017e029419d85571f561a8c7d44015814602fc00a81139e6e155c7af40158226028c01c82c5030e0e0c00a82e70639044e05f8fe9017e0cec07340bf814602fc07280bf054e010405180a5045a17c4089821b1b2e36d46dc8daf1b760c0c0ef421b807a36746ec8dd51bb60bcc36f4113854e0294089821b05b7219c79a421b903217c443381a59f363e7c7d0866f05f224ca089c5f1054e029428b803d02263d8c7b386ef1ed1044e16482170da63f148088cb2817f044c11680a3038e069410d8da71b3a02fc6cb421b834a028c01c821b1b6a36e46d78dbb0a06069c1c1421b81460694116803d1bb237546ed82f508ee1afc2788014834b028c19b82c5082e0ecc26e81a505b600543b38456834b12941d484df034a07ac7c28f8304360d4226ec3f31f0d105e1d783ad094a101420b824b034a3df220bc1a51f0d0b16051901108360b1405183ad075e106c8088039030e1a9c20b817f06da12d40a5878509ba0e5a19bc39304590b161e281ff0752115a116c0e71da63a7435e8eaa81471c74116871d09d6028c7ae8d9b1e660b143a840a38e3a028c2758609058a02942f384670eae0cdc6e78a4d14961f64095812d0d76108433f85270a9e109c32043378eba068c3698c8720220cda3aec3791f291d5e7e98dc50da63e2219bc6e31ef5028e38e80a3045b3af47ed8f531b8e0cdc7c540a38e3a08b47ae8d9b1d2a3ccc05187518da60292116c71d0ea21d5c6e48dcd1b5a08b46e247578ea21c7427580a3014a179c0d1844f08e21b4c7bd9011190d1d4638e84eb1b9e0e4c7ca471d8e3a0b1405289090ea21d5c6e883671bbd1d5e36989068ea3378c1c98faa8e3b0b14052871d00d618f63a0863d07df0fbc35d474184923da238ec2c500d6029434a82490e3a1af46d7471d8da6133a34ac2491f420e4c6ed468786f23eaa32dc01b17b9194600d8bd68c7b36741c98f34868b061c01c83450e990cee7f78dd11f2e0cde142837a858b044c051c18700720b1419d874d0146050c0b283368c5f006c60b4625872606646b446119f5e0e4c6f546039b520e4c79f45b18036306a2b6c01b17b1156600d8c1e8a2b006c5bd44eb81ce3afa264c4eb0b6112de00d8bf4894716042c3849c80b712ac02d43ed853618121a2c3450285052e0a583ed0285105e17e8514869b0ae411f834c86770cec286857708ad028e0c380390e9a028c0a142c58aea15fc2648394852313b408d4075816601d203ec0b300f909be343826f0d81044e0c382bd0f9e05fc25b40e780d6039c4068bb1022601ac073880d09463b12073c29101ce0b1420b8ea9175a3a9c748878f00323a040ef80e51d59105e14884170923155c763441781ce0a9c162829100821dbc1e5838f082d0f2e05282f701ca17c4499866f10ce3b2a162ced101ce381c14882a990ce3b32148c06b1d7a039c6fc8ec51af2141c148875d1d610a460358ea51af23b1475e80e71bf23aec33f84630522048c630429180d63b1475e850705ee40c212ec5550a19047e0358eba8227006474240e784ba0f2c07382910bb2155c41285030b1a047c089429181ce0f2c12e82a909fa155c412867f058a00641488bae858b35cc2388e828553039c1e5825d09fa2094317855681cf0f2c12e82c50bb2155c15486fd0a06039c33f858d0c050aa62b685570dfa08b428185690b1a0aa4679856b057a131c24842c584ba0b142ac8ea91aee3abc3718ea28ab30b141e5825d0aae15646ba8ea10dc63a4a162c3cb04ba047420d86111d523abc28182c50c4918be281841b01621896808903b03fd18461e58477883600e40589011030e07fc0bf841d096a0aac13d82e710861d321e5c25d00d63a9474a806b1d8a0bd475e85030b1a33bc1f28841041d097623b85cb0ea209741e58e7e84bb1d0417a825d2006339a2acc6bd0ab1180e2388cc48b971bf42e585d990522eb22e5c6bd0ad915c66778017176115667688eb90a2e35fa27ecbad00323a0223bc417023a01ac75d8e971d4e3b3423b82f5030e05fc34c84b489473a9435e8e9481a30ed406844918f9e041c34a868288db15dc2ad85630729105e5d980191d0d) (ReplayFast.packedGroup 6 0x203402680591eba0e4c6cd855d18f6010c7a083eb212a1084278834b0149010e00a880d1eba010c3748f5900720a1c05d80a480b3013400a81590d7a20342e88393194e15746e7404d817e056400a804d0726035c052805903420bdc28483670842195480e812b1e920fac16340598702010c11682f706ce407402c40d78726035c0d081df1e92368c2ae8c8117ba0edc34541df8a2a1574138822f0436320c0658f4c834336a42ae81de81af00e402186e9034101667ba80431e910136453825d017e056400a82a9058a013417a80590aba1ab4138405985ea0e4c03c8de9045e0a1c06b81da809b423c08e844900b23f2c05b855d009a3302162c469017d0aa601c80bf02b2005480886e904e208bc23480790c2109764538015017e010c0ac86bd211e016402b84f120261a7202cc6110816404c1c983e109e2370c1f58059189508b60af8f788437102c2e941df9eee32140658f4e83430e4c301834f1b4606846d34159802a02cc05f8015101a01ac4648ec31d8a3a540ef81590149077e17a858882b30054073855d101a3b140ac8270817f00540598015017e0054406811f02be005440681df002a203408f821b0aba203411682f508f62e0c00d8dc4845b2034154421b802a203408f825d04363fdc2488cae84370054406811f043608b405282f3059209e435a81ad193232ac2d98c9e845b20341a584f1045a0aa63178fd2845b0bd4248822c84bb0054406811f04ba0e4c2e88dd70aba32ba12ec1f703f21a9c182866b04ba229c00a855d006a061c1d581650f8e1b9418c845284bb0054406811f04ba13c41a588a684bb0c742e882f5045b32b435f8cb084370054406811f045a0a1c12e8f69017618a401c86e90435097614390110726066431481b50072085c3748c42845b00540218ff7202232bc00a880d023e12447b2404388721d642a984870ea612c4021875f051a061c1bf80f909ed010e24387530eb607dc0fc86a7060a19ac30285ff063e0c6419087c700860e442d24027804e3d6205fc80d017d077e3288f50834b3fb47f588491fcd04ce1ac839c81b7222c05240a3a03a1ad4657405580362f92013c01b17bd005606d80270226005405580db004e005419d835101620294020822d0ad617c431280a31f2d009e00a80db03be029401381331f5601547c54133815604ca0d1c3ff0f9904ce0998d9f0da63dca099c00505e604cc0d18fcd0bce1aec33180788347068c1b385b08347006c60741338d0e378a06dc01501b604cc058859e8267068c099801501b615ac0d2421b872636720d2c5f10162010405282a70a0e069410d8f6306f21a1210dc50705ee24cc10d80b70cde19da0d2c1a51e69086e369821a8347005406d856b0266005406d81a30a0602c402080a5054e105c7488e9f0b863a720d1cec901ce02dc1df4133802a036c2b58133034600f4433865c83470aa432f41339ed23e847668199072618ea06dc015059a01b406d802703463eec7a08afb1ef6150c7d98503016202943a586f9025a04ac1f183e50fb2152c1988523084e04ca0d1c015059a068c79880b1059e11ec21941a3802a068c166825d058a3e0a12ec2cd04923f14369840e8347005416684a1002a0b340d182f5066e11ec19c41a3859a02c472940db804e0054001825d01b6068c7a88f3306060bdc13c8285050e366c7ac849707510c0e79983930a51068e06d825d004e005418180030df2118c1ce83e70842068c25940db804e005406d8383015618f21c1c0db04ba00543308003094d036e12e801506061af405583ef05f2141c6d7852706ee036c7ce4337815a0292181c5370029097600a806d04ba3f847ca8f5d162a3f4c391861b05e61d2c096812b0fea1144227854b0662148c2038133899604ca12ec027002a14dc0558694804f009c00a41df81620052013c1df00d602dc32c4015802a097401383030aba0cdc0528041022603942f8833b0706155c7d280a381463ea21c1c3831f2d0cee7f785571f550cde013835106070c0c12e8027014a00542ae833b068a0cdc7c581a919410cde0d18ca906ce32da02acfa506ce3e5a013c0550796097426e8041002a157405282a7004e039428385f1066e00f44418c8f1926028c63c4337866e201c79a43378be21af40d24027838e0e0419b80e5004e0c721e5c25d0796137220bc0a50f1e105a26ec25d00aa005418184dd0bce02942a7855d0aaa16a67a8878718f515562aa8199190d15563a790951f11153e7e99095035e329a26ec30304ba005426e80a50a9e15541f78f628aab2074328454f8aba153c0d182491959153e40e86bd0ba2322226ec05504ba02943a084dd077206647d044dd84923fd2181c25d0605124617a86b4860701ac7528df903323a5202ac25d002a0c0c02a8491014a157426e82db05f2219c2a744dd814a141c17b84dd0aaa3d0c072803c8aab1f4c08a8bd71ec2180422787071ec9124612e8055002a0c0c052849110ce3e82248c1991e9e3da43e9811480ab005412e83030aba12442aa80a500aa3ce4799881d1e69015617b85a900aa0fbc7a09033007e01fc3e784a521ad01567a1901d1eca16b402a45a985ee141c2d483ef1eae1afc7ad45a99ec619cc7b34555814a0be426e85550b521ad464345a983460d9c647455585f2153e35a8c888a4f3e7c35f8f9a89bb)) (q (ReplayFast.packedGroup 6 0x6461342cb831e098416582da861f0d7473642db8ade214a165c46f059600a433f801916a90b2e171800f054b20e41ae862884c3134430c846f086200a433f8c84846b15bc661418f84ba028c17882050146264c04782f506b2028c257408f81461fc2017c163030e00e411a802f05fa023c04383650d2d058e3a680390752058c0c7850c815f02bc245864e84bb028c422420581460df20cec58f0381038e0718204805f04ec007833d0726067401781c084af026471142538d261aac26382530786158211ac36105320e4a051c7c301450736406825d0f95059e406810e822f0e444a74113822e03a2051c0a305b6059a051c0a3039a100408941cd839a028c1658011046a1c6c2e684170366095c14384a71ec9095e1878f34846b028c089c113054907360518021086503de01087e481470b2c05180f7039a06bc11a856f0cf6322a11acffb06b632ea0e6c42706763f6c00f8d5081ef028c165801101ee01ec0d781cd04c21b442488cb6839b3e947cb8fab11523e2a07bc0a3059602dc12b8235039a03da11ac261046a0e4417a802120063f5a11acfa5046a3482130cffd062a32ea12bc0a30042098206dc0390f49028e165849501b606bc19b8453094211a405182f5092e11ac12b4453861e114a24bd0210f25028e25080a308d332cc1ad8ff288a70044444850503960d7462e40db892a0b2c06d87cd07ce068c00e845281b7125416580db08d21d1c25080a385ea028a234c30f003a127c23440db802221c4063846301b6125a250cf9906b6322224fc35b1871125e4258628892b004403d85110042004403d84a70fc911ae2a284db08360dfa234c01d1aa60c5461a445388a60d6c61988111871114e6a188111aa910ce008807b02f5098613083c71295105e79f8f790c022f8a207c02102f510063e683e70796204421843cb80322f8a0e4c55f0761059e008816700423d747a984a71ea1059e010801102ce02642f381c911123e2c12cc8391cad07262078f8882cf059c2de801d094e34fa038c4970f72096438687cd053a07242e38070821f007408742db802201ec0558401082e02640e386af079609f416d861906f63e940928e3885b7071c1e5827d08660b6c05d88a485b70b6c70f443386f619f444981251f35105e20b85b7084f094417a886d2006353220bc1ef0022094400e82f5094e400c6a2440180220fbc04c84011ee6105c7d543cb80220f2a1f7c01d07dd0b2e2138011059601a404c80a508663b3c0928e98886710cc1c78e9688670be41c790031d91109e7688ecd00d20044444835d0edd0f2e1e5876a882f20e4736440f907218a2203c4a71a3d100620085ab1072219c7b444019f42224c72143ef80322dca12bc01104ad0f9604c80a48797038c31040618f721c3403082690ff90efe34786468677203419d4113901a044a06ec0b101b90eae009846a869b06441a643a981621f1a1a8c80d06a1020e15e808280df15ac037439382761a3201ec1ab00790e460d5855680c30a740304369893e0da21c1c0151d1107ee02680088087010c004413b83f604ea061c80d01850de60d58008802b0054004434b8a5a143213fc03904fd073640681cc80d30d2c004806886b3140c2f6434b803a002442e43398aa6143219bc3fb092a438a187c503099d0a0e40687c309d509b61988d0c82bf135c4964151877a25a2069c81d16cd01de059830e8013172c069833906b20a0c19b80d302be01dc198801b16c62dcc17a80b511222cfc23d894100122d5a03bc33100362da45b1870116ae05441d1827d08c6174403b415f8506057c19b80d306f202d40ef826d00360d2a1bcc3590506034c00d8b6916e620745b6435985060c74069426d8662034a031c06304da189a1a7c7bb00f9057e069828302be0c7a1a5cb7309222cfa19cc28300362d8219bc0d3050603bc14180d300362d9c5b68367060d0cc600d8b5e863f006c5b7431d80362d9a183c01f0607006c5b94283803e034e069857101a6176414180d30e2e0e3c2ab42838dfa034e069873101a60a0c162cd0d0d7a34fa141c28301a6005c35e8bd4855315f41668dbc822b1af408a428381a6045212ec4ed07b1045600b8c0c81a7034c08a8d291a3e20341c78d20822b034c40686b101a6045400b821b871e2fa208ac0d3002e2fd2069c0d30d7a086c0e382a9022a352210dc0d30d7a005c12e81150ed1034e0e3821b0506034c68742a981a63522141c1151a1d09c617b850721ae0c1c13d421b8436005c0e380d317ad09760e380d3182d08b600b8c24840f1be410390d6843704543d641df801a1d6a069c59901a5069e0ee887483432fac1668be482cb005c68e4159802e2e4a06bcc07017f005c69b4097901a1ca202cc4f1202d013600a80d9008700540598043002a203402680591e663e345f38015101a3a940f287c5139a321c2ae9011012e14647bd4059817e010c02c80a502b212da02cc0bf00860a0c4b8404d817e010c00a880d009a3a944068f8f101a3e4c7998f950d4638d401c81f700b207e4353834b060a13c406b405984e220d4643404d817e010c0268059014a0566284901312e1035e0b281a70f8d01661a584f103ee07e43538305030e00e40358043017e0f9480984051e7216d4200822f05ce1ffc3e38165191d013625b8043802a02cc05f8159002a) (ReplayFast.packedGroup 6 0xf143ef81f30786004c16d833703120ae41bf84c502150c7e406831f1a7903ce0798369069e30da1b4c31f1a7a20346a780091a660b3419f8d4710ce33821a7c31f1a7a34cc1fc8d4680ef0d3c03b435f876a1c1c1c5435b901a03d21aacd2b1862224469b40d196d62d8c5b380d116d90d2e5b28d2b0e8634ea0b4c34f02d10cfe01b90b4867b070c0e2822910a10cee2388384862f005c6964315901a19c400a42dd803208d20cec1030216138c16e819c861f1c3c3fd42e3856a0b8a05fc01b017d0b8616e82e103850b4e169876085ff16d434b887c846b006c11a4163801621e42fe816285f707cc46b42f181ce3a2a0c8c1910ff50b8e15c858485b721442c2887285970a246c342a580161642149c01310f2161415f880305362142145c0151cfd09d6180811884d302645c8426385fe1daa130c3b50956113400f846508a20e9c1af838884bb15bc08c4257910222544b44251901a155c78642438a423bfa11ac93519f9089e00d887a8447005c5e640f581ea33f210dc9511de1081e785801b17a1046622d81190032086c5fa41198232116a0f7c0e7003a23c20cbc0a301cd06361aa896c81d3192c12140af89fe130403a81930952061c4d640299c720b34719401d81d21c9413e86af001600a40cb80af031a07bc005818d003a20e42b7894119c902be00c80ae832f03a4357800b0052046442282cd2016094208cc80d129d02be60287f901762e5a014c511021e03dc074845b004204640cb80290ade02bc7a04119804203a40cb806d00160064299889302310816059845e833f004c1ed419d85c206fa0cbc0b312510636061900a83170bd441b4181a11e38d20a1c1431831058e005819c825b141409641439ff2050c6ee4045808a107a08dc7f30236202c1ce41618732051c1ce414988ea0e2c3f68c1902873f541458fc68277004c253413387ea16143324125859a1702074c01901d204945f48bf5101a0e3c5f54125803203a428d4119973202645b240e980320494074880d033d03a600c80e902320494014801303de2f645a38b7b17c602645c982a700821c2c37c8507029e118c09987e2824b03a400c8119024a004c014813b16822d5417a80b30eb640645a8413b901a04ec0108c0c82772034009802905ea00840878b81211e2e643d78c06824b006407481190ade00740098c1f182e2dcc04c8893174d04665e98c0505ea400c5ff411387f6124c1ce40ff84ae3432078c0130eb503a600c802101d22fd45a48be7101a2fac4418be881d3006401080e9101a03c45ec8b4717c6220c5eb40f18042006407480f10ade2d52078c80d0052217c2b78b8d0272305a074cc0d0ade2f52071c403093502be7a98d9b1eba1b8c7a8405983fe11040f5402d876a00b2014c0af00522034051896f00b2003c01481af013202bc40680211f2a321c7c487871c6902be014880d081e0064010856f181902561798ba680cb2d8400d8d1c80c7018c02b8617015e154c298851280c7003c02b8135015d01660b38028805f003c1498112805b0edc5ed402980521ee4115802f005a003c0518059003a018c6458f7f1a420fac210835d1c71018e01487b90422018c0c0805880c700bc01680290f72084414e800f014602dc63e8f4507d60c5c3a24059805e00b401487b904220a7400780a31f9232ec1f580ab0e8900be0168059005e00a43dc8211038e018c2818065059a0604386829d001e188417080e908c64254047cc8d0e862d22032c063005201643dc821103020972031c00f0052023c166870d0f7200740178269053a071c31080e306c60dac17e801902c62dca017c02d00b200a43dc8211005e060403188830c29018e01480a30f72084402c802f03022112017c19700b2007400788390b5600640178b7280b300b41e58205110609d2016c0290f720844218802d1f2e06047f7402d886200a414e80a3095e1dd422c82cd001e0b8c1ae82f5001e081c3144029812a00b407f806500c600a405680b7045603c41b480591c7103c60928fa4812b00b403182f5001e20da02cc0f100b2025207fc065005a3e5c00782a50c390196032802d00c603fc361856f104103fe032802d00c600a4392827d001e0dec166801d2016347a031c02d00c63eac0078839003a0c3c6a84063805a01940148063001e03fc7d88839128239ea07fc2cd001e11bc00e817101fe402c69440ff8e4a09f42278279003213c41738149174d018e7fb8fa1059a003c00e8839206a18a46a484f102c200dc84b402d80520f2c0168f370e4a09f405d87f91c4d00b61e58065005203fc281802d206a3cea016c72504fa00b41158503206a09dc15590d90176129471686a500c503fe03283cb00523d9479a846f0e4a09f405d8629005208ac04a83e7071a0192078c161006e0cfc0a440ad801e0a6411381c480cb028c4c9808f015a0194051850305e2063c4224065815a028c7a28f4f0a063d2c01480650bda3cc2032c2e70146003c1678161006e098c0a4818b069614341d4858100c902b601480a31e86028c7e2800f038e007469682350386071410880f10c520bec05682230ff902b607f82fb02c202b401a813b0b1e063408c84990a56050a11ac27d0a71063e17a85ec805308d44108235031e253c22c80290c2908d60c78261059608d42b79000846b133411a83eb1022)))) (q (q (q (ReplayFast.packedGroup 6 0x3a1c166846308e23624007835e814314840508efe81fb157411d40c18a2e3622050cf0f178a0ef40f280ed08de0bb4789407380e604747794073814201cc78940b5917603d2050c0770d9a090a039c0731e1a3b6c2908eff1e2a02846c487b9019a2532050c1a30141018600980731e1a05d400280fd18d601846c4823b1db63bac376814f05e6262c05a8127089a03040bb84a5021a0c3c08441a3832a0474743419581fa31ac76d82170ffe083411782e7032a18a4376876501ea061c01c877b08220db417f4195842e08341798eea82eb11245e280fd18d6004c7758edb00ca04740308d89000e00e431482f30d9640c208ec01302390036006811d80f6090a07ec0fd1dd6068c6c486af1d0e2f1412182650aca3c3a07ecbc5001a402c03240f18162203478680f11b1211cc07e883d01da3bca07ec0f11b1231ac07e8eda81e32f14032880d1e1a00e42dd86cd1de503be0d48eda81a30a1c0da40cd85ea3baa05ac11d08c6112478a86cb024631ac81882f71dd5028628b8ef280ef3c34039c80d0485019600b80f480c702cc0ef405b80b63bfc2098f0480b710542068f1080a314043e483ae801301dc00480730589002602d80f3001201442c880ee80a3016c079800900a202d407880770016018c0fa80d100360d52031c1d70012016c079806300a2120c05a80010016033406981bf009e05d40788077065a091c17e826702820194080845d08c617ec2d780d100360d2a032c00900b603cc02880b5014208bc078807712e60344032801b00f234fa069c2290b0a05d440d81d5068e1e9c20840cd80120d8c1b981f3052a091c0df82e303a902861368077901a01dc6888d19071e343a03bc80d00ee06546a8407780b603cc4068077027a002411280a106c2058a050c80d00ee016c079800904420b34050826f027a1f740f88879044a0334392822b07820cfc12f80d3043e17e4101422180b603cc4068077027a34bc406807700b603cc09e82211a6903360f686b7084615dc2f780cc827b00243ee867100e20a4c0898801078a017409e837e844b089461c8d3507f23522112c2250d7a30ba112c2250d7a0fe468f4225832a08861c78d2c843f065435e8d2519b61aa469341958d7a05464068d20827b065426282b902110286004859100ef01dc6888d510d7a348203bc009002601dc00780a101a7334c28b8d34814301dc1c786ea80ef0024007801300e634e46958ccb1a3a34fc238834b001225cc39d8d0c80e7006c1838b6d01a62da202dc05b0bca087c1128b6b16e62db40a8839f00ee02cc5b8866f0c5a20ac30982ab094a042c08380a100e60b941ea8b6302ba2582050c0090d5e004c05980070076088405082e305720714129811b020a04f423042218026042c083818905c2094c08d833c843f016c2f2800903ea01dc15b405b82a2002402d8013063a087c253830280b70544110805b044a2d8a15bc1d703f225cc3f486d70991089600d815080b7054410f8009027e0ecc0ae83b70af607d45b9862b051e016c5b842219a9a2db41108d3082a3179416d82c5044a09bc00482b7034e07b416c87dd03ba0aec0e283230692349c5b08d2302a2346a191c2e30011089600481f504490b66004800f056e0b6c162880d16c2348c68d85410e850ade00482b7001e0b6c16285e5044a07c40fa81b90d82069c0f685c90cda1fa40ed82ab0f4621dc6678cd3199a0f5c66842b785b60b1400485e50b2209bc15b81a703da089415d81c5067a084415c81db045e082c6898d151a2e0f5c68c42bb8f121de42e44225844a07620d3c1a70bae156c35c42b7801216441378349056e0aec11288510b0a0cf419185c9034e10dc2eb84290ab615dc16c4349801207640f987a103b6091c1a486e085b70b1416d831f800a00243ef81f30ce20f0c1e2831f00ba1fdc2c2866507f61534236837e863f0024357834f00750c2e34184b485b70024322880d05b635546a5813b1a850b6e00480130fbe077433883b3101a25a416d8d29080e348216dc0090026001c2b58d590316345a112c00903ae0d0412382250bd10b161628d1c84a7003c3cc858505b607020d3c5f7075904de33881a70fbd03d6684835b1a0233e407a8cfb19fe140c09b831f19ee0bd438386d8826f33f41ad8d0109ea33fa07acd0919fe0d6c68080f5001a0ffc458839c81eb342461580f500d233e42488cf681eb0d6c6808d09027633fa029c23519f203d4355840519fe014c07981370f9903d667c87d301ea03cc0308069007a33fa07ac0f519fe33e4029c5e5063e33ec029861f007a225c03440538bca0c7c67d8d0306d2014c2f28b5d0c02094c034405386b634042398cc70022118c6818b5d144a341c01e862d00d21bfc40987c1005e0f9c1d9862107c60f844b4859d04fa112c0f481e712ba09e4185805286d30d6c680867f1a110d7e017829d0c410c7e079835b0d9a3402077c051016a03c440680d1003634fc68e818b1a19034640680d116c90146059805100cb20340324051901a01440778cde80a303c400e835b101a01442c8897300160aac18f830705ee09ea18fcd2b1a7e30c43c38d3680a303c440680511a7e0bdc1a5846309ca117a028c01b16e603c417b8b6316d60574028835e81e70c7c5b780f3002a006468240f381e60c7c6a78d470276355a1a7c0ab062a) (ReplayFast.packedGroup 6 0x543ef81f301560c5402e83c510020ae40868109094a13141bf83fb113a0e72028c113000602cc00a859100a210d47d1405180a2044c00180b1010602cc0a88f711ffe3ea419586a082a302cc0288015022600a43ef81dd062a0ecc4b484d5090a10aa028c0b3002a000c2c880b1010600a43ef81f300a202ac18a805d027a1f7c0f981510629044e059801500521f7c0ee80ab062a01741d980030162020c2c883f11cd625a41e886af0226022409e41518d4e21440b1829b01120c9c0a841a1817200a405980150e2a224c7e84191982a219c5d24125824a2e7a0a9c23f032105462498606829b02ac0598003073605342c0843f02c1053605580b300060f641cd412590ce3042088c01b184502e605981110172049431785590c163dda092c12502221942092c111029a2074092414d8cb60446058814d046e02c4059814d0c5200a400a813b022105360a680b3120e053401480b3002a006c4498be8829b02cc00a80030052062c059855901660054449862e817302cc0588111016218a401480b3002a02c409d82368053053405880b3017200a40a88f7f1ef6219c7be4151829a02c405980b9002a000c2c880ab059a3e8c7c5808303421f743a181f308c60f4c028801704b605443538850829b02cc05c801b03410496059856c817302e4061814d0172030c16680b3016208ac0888124829b0b340598344817302cc0a680b903323d1205cc14d016608d405c815310ce1cfa0a9c235017208e400180b3002a1a9c3be887902a505360598015046a02e405580030162020c2c88e491ac6392c407884d085e21e40a68cdd0efa1a9c0a9c30505360cf20a6c0b110c902e605580b10166000c0028e4505523ed47d98f410a0a0bcc818812b02a6325c0a683e701720b2211cc0030162020c0598015035616440e380ab047236fc2df8fc3109a3f0211cc0ab01620a8443384191ac6392c426880e846b0b4411580b1131908ae0598485002907262b181c8844b0a1c0ad422384222152110c0031115087e2b3838a8407223c01e41fd901a155c776412f803e2022091c01701e501ce7078ed91dd2003c41c404b80b63bc4774804b1d0a01cc006404b8e4a3b6413e804a80e73ba476c8f05059a048c0398d868247031c70785050b1a157467e405b8246118c785805b1e0219fc006405b9e163c140068ed9025e33f402d87b50d763c2470784ff0f8611f42608bc308ae08d20f5c383101a3a120efcc870d9a324207cc5e101f21aca05ec463017906a677682cd1dcd068e00f8008833f3e346438f7b1f120eec34541958d4e094a069c78101a606fa0bac08d1dad059e406801504520b8c0ec81f30615049e171897282431d0c5a6411d89460dba087c01f01320022086c36106861a0a074c0b1211a02fa053c03907510276238838c80c71a442d74059901a2602021c19f00c6010c074810d101a02cc25d84b10872029c321851300b2043c04e4043890e010a074c487102603a4021c4ff008503a60868487072e1e0c40987c30e6e04741e687710a5e1db42ff80e90c09047608687830aa6121c1cb873704820a343ca875f088a07ac0b384870f06090439b875f021a0e5c3ca8553101a0a3422281eb013b02741ad410d81661d62078c80d040d03be6c382851dd1033600e880d1141030608c8ee8816b20343aa40a1816a00340508d81018204e476b40c188920a2c1e380c1005e0b5401e8ed481830f1c2398120816b02d444b8ed6816b221c00640a1901a3b7400680a11cfe003c5de87d31dae0fac00b80f506ba054c70440a181421f4c76b40a1835600344068edd1daa00f438f846308de00bc31f87090c920a5c33481fd079208e203bc46f071901ce142804b84f20bd4785402f9e5200344ce8f0700e600bc78d8505009601dc639909506ea3bea03bc99d1e0e012c5e6802f1e36005c07a84bf1df60b342ae87630db23cb2025c073179a00bc78d801701ea14140258c73089e118c09181af0ec5012e02586f51dc6273474640739c32012c7468ee300e6267478380a118e6085c03b80b48143203478d8efb018e1d8c0764077807201dc117887d01223b8c0258e8d042e08341738047029a0ea203bcee300961ffc746407380e603d4058804b1d1a3b8c41e888518e501ce79680b100963a34771901118e62674783880d1e3600342b486f51399018681986e704f1012e025802f1e35012e11180f51e5a00340258efb059a220c4948c728097003409d8f2c805f20344cf400d80ee0284779802f00960034635404b805e01cc7438eeb009603bc314404b80963c4c01780731d0e03c4121404b805e01cc74380a1032a3bca017c0a11de600bc7898061032a3a1a017cf0f1dd600bc7438601178900be77580a11de60334231881307ce004c01782bf0422012c31488391db5012e5e2809901ea012c3fc8c6a805f02847798f0f0182362406684631dd603f413b80ab005e043413c83290f820ecc0098ab51566077412b85a30c6a0acc31b8939049a1b741758f14821b004c31040fd88c61f041d9827d0bd6098a066c44f0182362422486cb01423bcc009835d04750306775828906ee11cc2fa82790c9a3c52050c2430182028407e80cd1e2903f616680fc819b3b6c06680731d0e1ad463540a1821a11bc0508f12821b3c3c3a18bc481433c3c5e287430142)) (q (ReplayFast.packedGroup 6 0x8402380b5011b0bd41bd820d04fa0844401816e80c300d40358107004200341d088ac806b06ac0fd8021006a00bc00d804700c20bd423d8b7900af122c2728056806b03440d581fb004200d4006801b050e023405781af12a22f240ab8b78815f00840d581fb115902360d581fb074205d201ac1ab03f600840688035008601ec01780cf050e02341894061835607ec0108312806b008406c803500ea13c4809800c806b036426084ff004200d400080611c2e061c39580ae80c3008406c803500023b8417980bd1df2010c0098060817b13fc01080d101b202f4790403581b201d42788007013200d40068e1718e204c484a8ef882633b8417987c32062363a068c021019706dc18980d100d606dc00f80f5020e006c0e6800d1796032c5a240d1803607340db82270b2603444e889d302620a145bc81af00ae2d142789095001904c60da81b304ee09e410a8213058604c2068c9d113a606ac01787d501a2407444d81b3042a084c17786c6839b06dc0e6806b03d60084189801b1782010c03d87d5011a2d120f5c021036e089a0f2c021044d078600e8226839b07340db801d044e06dc00e804700260264006801b17220d9c5e541cd803a25440dbc1fb12e60aac0fa82e30c4503e64b982b90b22003c000864503f2061c094850b01f21bdc08b829109de15ea07cc80d088603e427041a98316329a0d2c23d047e0c1208fc14b023d068639d8972833b42542488fd2826b203422481eb01463ac204dc80d0f1612243e0843f07b2073404d813509f106460cc862882ff03bc1bd417982323b9a0b7c01d12a105b640680c082cf080418d4005800a181a0b0c2b505720c120afc01b170d01460288b4482ab004c00340d38036041c5a240038006034a0a9c00302cd0186001806082a3000c169414d800606720a5c00311210506001841081b7000c06d413d800609c209cc003029504a600187a4824b000c29e411780060e52089c00302dd043600184b48217000c81b410980061fda083c00312510416001900a8207000c0bf40f18006134a06bc003020d030e00181408173000c08240b38006040a058c003021502ae001902480c707cc031409f80362e22028c0c716f1011e0788041801a3c7c0208e8f017202aa020c207008e3c7c5e8801701ea010477240479dfa3c7c00680471d1e01443444047813e011c1d0800c813f31dc0598206808f3c2c777800d07d6080a020c0c300f631dc10b8011008231dc10b820d0ffe0b9c117872106da02c2020cbd10022365403d8c77035611240068e1d0d960104023814f1e4e027c0f287bf02da213a061c00d0132219c70e40b980a23bf4009809911163872028c003125231dc0288e1d0132003c09c8d9480a3014400640b3901a3c7c0768003101a3c7c2388d950aba02aa058c03905fd02ae1f786888123078408c408b86c60432044c01d0019021e40681a48107162c08c407b80064042023c505029e3b9410b804702521ffc00d809102ee08bc7858863010d001e001800680a3219c1248f0a808b005c0044029802a3a12002c1b703b217cc0eb4003816600a40018005003a014426c8045084901460028003005202ac05980511b6200842be4051800a007401480b300a23aa4061890280a301440598029129e0012028c28502b60012022c43b08fe0a1405d8fc8800b00140598029000606a477a80c311d900f617987af1e3d000e0018029000a02cc4768003005202cc29940038052000c03d80b3007a00740228fa30aae3f9a022c029007a00741a88029000a02ac059826b022e3e5c1428dd0807b00140068003016600a400280b11c2607f477688390b2900a600280b10006011404180291c16222c0064029810600140228051005200f4006813b0e4d014602280050106014201ec083000a02ac17840298356020c0148005001a14dc01e85970d55020e00e80290162167c22c801d015602240418208811302c40b988670051020e36a8478808b00a402280b1059a02cc3b982cd054212ba022c005059a3b5c00282cd008a3a0c05981a9016212147064045800a02cc0d482cd015636140588e0d050a055476b4029859a0014014821b00520014006822100890146110800c8053008401440458052008400280b1130900a61668029097200a402282210a2100a6014800501820b3402282f301563bfc7788d87112609e41428e84805300a438c4045816200140b98e0e80530b3400280ab016600a47bd82a91de200747dd86d31d6100a6055802904421d5c75d4029800a007476c40058172014400280b3001220c40028009016600a400a80b101720144399889301ad001601480b3002a1abc059802900a202e400a80030b22001414781c104220b8c0ea822f047e0a4c022820b1e661c0c7aa8f5b109a3d62022c051017202cc2e0855105923d4a002c0b30052014405c80150006164405580b1000a054c149814d0afe161c0b0879b07ce01147e685e707c5011605880b3002a000c2c8802900a20a4c0a6857f0aee143c2c380ab03e616141d581f10172178c0d080450116119c0bc85e702be2482028c0290166005405583150fbe01740f9805101061a9c357858501120fec33240838166005400185910fbe07c40ee80b1010604f40048109048e076c1558017024a06444248ba31126304a084c0030166) (ReplayFast.packedGroup 6 0x222c71a40cb802602640b240bb802602d405d80cb019a03a431440cd802620e403940bb8006004c0398259002602ea065c0b50276004c4498e610177026402240b58006301c60480b517ee04ec60640b5980e000c1f58c091022303203ac003003a01d478040b3800602ec059807b105d02ce00180bb105e000c05d8fb5016a02cc3be86a7102e058c6e381491fb102ee05d800b00e6032c6d6818b1b9d032e06580cd0d5e031c059800b00e60f0441c8e451cb21bcc72e40cd816a02cc1e086af04a6036434d8730817702ec065cbe700e61c9413e837b181902ee05980bb0d5e3dec30783f2817701cc05a80b30d5e061435e8543079e3f7a05ac003003a012a059c003003a0a94025c04b1e0101ce0018f511ea602cc7a08013111601ca059c0031ea23d4c05a8f5908de02ca05ac0031ea23d4c05a84711b363d741e08503212a31ea05ac0031ea63d44059c67f1eb902be3be804312e5026e09780088053000c01440979f12220c7ca40918006146c04d8be717d2024404b8bf313b6277425e8b95007205545f283b904c1025e001851b012e026a056c88b04d1025e28d8bbf01222f9c5f98bed0c8a16445f2800f012d026e00a8bbe812f14945be409180062faa046c693051e01740dd407d803a3b4a03ac13b008d0186281818e80bf000c00a81f5051d016e3928c4e80af015c18a83c308461aaa02bc01106ba039202acbc91c2a013604c8064806b0f94034402b815a1f7c1fb885107fa022c26282b90161008e15588768007203401a800302da008c00e8f0b1db200ac00e8f0905ea2abc5568f0506f6271c03c820d0cde1afc13e82ad055e08c4108830d0ca61e5c0e2851d0e6a003c1658666805700d44068003004600740b6807509e2182476c8f0b155a0bd41bd89c700f2083432b82c1049e0cbc18686db00bd008e01a8003101a008c76c880d02f5008e01a8003004620340158fbb04ba3bc2015c02b006a000c0b6880d009a016c02a8f0b05ea0dec80e80ef00ae00ba02ac25d1fca02447ef404d805600d400184ff08c620340268f03101a1d0c5e1404d901a00d427f846304ba3f7c3a18c0c805700d4001816d101a0134015805500ea13c4030819d18d209746534061901a047c6304055806a2034026800302da015402dce851d8a0c047614055901a00d4001816d00aa01660308f0a80ab00d4001816d101a072c6538301194900ae01a8003004620347dd8eb11de209d47dc8003006a008c406816d0a8601d4260802b203a3eda026c035101a000c4888035000620340268bc304ba3032026c16d101a006416e8047035e05fa001c1fb006a008c406804d1eba3d0479980031c4602ec13e87250b51000e01a880d009a0154001804517a90156011880d006a01343fc8c7b1e8216447a88f5507d618c45ea404d80aa1fe44068023006a01347bd8f890296321a02ac80d009a00d402a8c87020e1cbc0044055901a013401a8f891c6a3e5401187871ef5013601a8023101a0134233805500161af46068fd31f76329c1f586311fbe1a644b94055806a20340268467106d013602680990012203401a80cc809b00d4406804d0007003c00087f9030e03e4029805505c60ad415c81bf01b621bc2858003014d01560c3800f000207540a6823f04520bf40a04053801e00040dc830f0299013608a8008806b008c026803503f6014c02a801f0012065423b80590036300412a8b7e80b305a4083844700362ffc20580b280ab008c1688053806a013402981b7005a0e2c2318205003613c45ee901317ad014e026803503f61af40298107060d014e0e38053076a006c5aa868b182d014e0658110806b013401a80230d020074044804703c2023400e83a101a50136406845b00b225c400d8bf5009a07ec5f4840b119e1aec1f58b950ff22d22026c02300a9010e171804f02c100d601081ab03f600d402c804700360dec00f8285092203d40688b44806b06ac0fd831280470134011880d00fa00d402180471db2016c03040438086014a01ac035009a079203ec035009a05b408c8226806b013403e8035023225fa01ac07d006a008a03ec04d004605b403d880d0086014c0238ed900c312446344053901a00645e182251815013601181ab009a0de2011c05300461f0c03e402380a607ec01180130b2205543578253013600c6353803a8047014c0fd801302aa1abc01182a7007600c40f980af0169008e029802303f6004c08740238506014c030880d002605a40118009012e033600b818b181901ce5ea801701fd0186029880d1d4a004c7c481691f263e3c021880d1f223e5479980fb0d46060416d4053819a028c02c80530146007c03080f480a7028c0088381101a04d45e180730132005c02940cd901a0374066800d1d0a011c76c8d8700b62f0c0098c690f220b748478e0e81bb008402c8681008e004c0c5831281b33e4c7c68f91033e0eec2cd896881a306bc5bc408d811a3b5a05ecb9f08aa2dd2059c0b301ba1ce45fc40b397a62d2c5bf8b9702260bcc0a780b309e204aa059cc0317fe10f41538371180a19bc3f54031838217740e182e303aa069403f81508047010c0098155017a0afc3b585dd00460b8c01881d500fe02ca05ec013013207cc15380b5091202ba05ac013004502be240847d032619e41bf834d02650186030803500d6))) (q (q (ReplayFast.packedGroup 6 0x13f200cc019004e000c00a83831be204f474740278006005400c800d0006006400a8e8f070620440018019002a3a0c1f58c5f018e0bc200cc0210232006417a88228033008400c808302e500660358029023201a413d801905560ac427d8bb88043013c0148043003a0c4c0278029003600b40218021004e013c014803900660e2c1f9846316f61c3414e87b901d60c9442886a705ad00b60218021009e00a401985910059009e021801d009e00a401080390066009c09f802d076e16445de4027804e013e02c804f0066211c1fc81e280b3010c3fc804f0072211c43381590149013e0278059008602240ca8d9c80b300e428b8032809f00e401081050132013c4338c50809f0fe40194043800601dc0374021807200cc03b8097008635d423880b300060084021c0430016007402c806c808701b4057897303ea025c01c8033008611c45bd8017009e3322021c0af00da25cc4a18341016a0f9c02181f500c616bc2c285df037d010e0fa8042816b01b40578973128607d401980b50087099c02140b58d660ecc1c340b381da00a2057c033012e00e419980ed074600a202cc59300722ef4631805900a1025e0018077012d01b6001807700da025e007806e80db00e4019807700da007474d8d75011b11c41f980ed076a00a2036c003007200cc03b828b001601b46d08c7f08e200cc1c683eb1ec101b600180770516002c019803900da0fcc0168517005101b60198b7b187e0ef43458d9c8073000c019838100ee3a6400e8edd1e6e00e47b78bd900da003c6cf856700461d0c7b54023804625ca036c00300ee3a6400e8edd00da000c0198bd900720e041de821f00062f6403b8e99003a3b7400b81951a2100e60018bd90ae6000c03b8e99003a3b7401c8f6b03ea02ba027c2b903f2250c0d28585009d00e60018bd900660ef47af80390d1631f201cc00317b201dc74c801d1dba058c35385728067000c01980771d32007476e8f45002600e4036c5911ed500e6001803300723dc4046806d00510236001803300ee3a6400e8edd01763d1201cc0030b2600cc03b8e99003a3b747a280391ede01b4002802880db000c019856c8073000c0198bd900ee3a6400e8edd1e8a04dc0284033807200a401982d0807300cc7a1803300ee3a4c00e8ed700da342c3be88671c420a8401c84f1037a061c0818139021901b642b8033812e01b40198029003e0cc2036c097006600a4328806d11260232036c08d002601b40198029003602d2046c003006600a4010c07700420a2a019c00300ee00cc037c827051500ce0198013003a01bc05980f480df026400688671c1100ce0378593006600163ef831500e201740f983c3011a04243d488510536200c1938005091a072426280b880670554009803317be3d94060888b1c59030601c8122806702ec06083b1080a1f7c0ee831507660e7c01989690b422b942d18633019603342278f670a7e0f84279842d09590336009844b11123d9a065c405089a118c40983e707c23d9a060c4a50196030422681db01fa1eda065cbdf00263d9400b886701e6026471640c1894a1f7c0f981dd062a0f0c1e283b3002625a42268be108c611cc26288131b4e0dfc29d80eb0df60a640d240bb8176055205fc315078608742d381da81770c541e182bd01ca1aac26380b10072158c211406f8fbe077418a83b301763cec4b4806f1e7902ee3ef831500e201740848292816b2d7c04c8b92814b041c3fc8cd8813b1f7c0f981f1002605f40b3829f0d9d025e04b809d1e8d028600f8028813b1b2403b8e9b002602647148f610e5a027204bc0770142025c76b801d1d25025e05080a5012e1d52052c077016a00740528e9c816b000c03b8897051502ce00e86f0814b000c03b8197051502860508f31000600540fa81f903ae216c0d28229000600540fa89730556188a050c0030c8a005204ec867005101de04e80030356005402583cb000606ac00a804b003201dc5eb409d80062f6400181ab002a00640254097804200a2025c04b008e003403bc24b21b20e941c780288097000c0d58edd1dda0944025407582560b1c32a4073800601ec0ff85810af2143413f405981423b7a028c01b0051012e00680290096000c184404b835600a4025801b049202945a2828100a21c045e0404b805225fc24880468053000c03980150182000c039801500ea3b64014804b00b101d603988a1081e1754025c0750096097407b4075881e012e0018073002a012a039c0b300ea01dc620800f190e06a40394077800602cc03a8ca1190e00746348c9f00e6329c09d81a1192e328c238812080eb01d4060809700eb02d403a807701763eca03bc09d016a01dc03ac01d001a01d477840b58006007405a8041003a02d40068883013902d604e8073016a068403b8fd2816b027405a80771f9e0ef41f980bf032a371204ec0031f9a000c00e8f01013a02ec7da409d80060fac04e8fd50c62302204ec003003a3c0403981a11fb501de04b80bb016a01cc04e80cb07d618c403b8fdd03423f8a065c5431f760d647db409d813a02ec1f58fbb012e01cc03c80bb07d6025c2a18352813b02ec04e88111f75027604b80b500e618c406580cd034202746e740cd91063f7a065c29d0f3a20447ef4097800602ec7c580971ef502ee00180b5002602ec7c58f890196) (ReplayFast.packedGroup 6 0x3c001801502aa001401d8629119e102c1f389a5076622ac2528b9d07be02c45d2807f007d003e1ae8008800f001c0018005002a01ec00787f903b2076c092801980ba1e7c3e0400f8006005400281f303aa000c00a801300a618e2003c003002a004c2c88005000e054c00783f507f600643e080f107b100660018005002a004c2618147093a183427480d6801f000c00a811d1025001e0018015002618e4002814d1006046c06b855f0cca0fec1fa837f09be1832002c2bd00060054003864500320014014805900060054009800701320aac011800f04f5008e0018019002a19140028050801f003c0104019803200a40018315002a001c32287df03a61df4083841b01521c4c3ca815501020f142a4841d02c2045c14c816b091e02aa00cc007073e0164155827b0006008400a8013000e026432282ab05e6006c0018ba3173a2e9419a8b9e801f0bd404a4007800600540218013063e001a005cbed17e225a45f940018032009c0058001004600a4007801f005200cc00d8003005a2da2019c00302ba0edc02f8b6916ae14945b840238032009c0058001004600cc022802100060aac45189c717d500ce0048517001e16e40108017115d008e00080190046009a016c3f316ad008e3d58009001e02840ed824501160432000c0270032002c01182fb0002076c0d281d903ba003c0168033077a013c03080ed07f2118c16f80370b450186027802d00660ef4083800f07e6310c1c78c4a809f000c019802d05f600040ed81a5047e25cc1378107001e013c3a186310b0a06341f385da809f076c0d281d903ba000c1de874307f2118c6e885a3067600de315825a8067000c0838033169e0fe46074033820e003c076847117060fe45a0402d800600044b9802d1832003c28b8b86805b00044b98107001e00b401b800112e600b400783f907ba00ca01bc517188d00b6001800112e6041c65a83f91fcd008e00c800b020e008c014801b000600a45a783a1181d008e0058019004e003c083800112e6008c01b85e50052013c1da83f3003602444e58b41139200b45c6404f80520184238815e806f00a401b804f06ae01861c580c9076e3082027c3b507e604fc04f4037800600a40a183b50716006c1888c1c8047000417d881f0efa00a44b98107001e008c001800112e6006c01b838b07460ed460c40378042000c007800112e6076c117820b04220f4c0cc814d030e02f401b8e688047000c114866b07da038c38885c90d3e151a000c00100460a6c3be81608047000c011800104fa0aac08382fb001e0a8c18c832100c2018c1e9804f00060f4c05387431b66031471d40638a3e0002030c003031a09dc04740238006000417d8943034a0a6c007810704fa07dc3f0832101c201840fa82ab057a029c26480670046018c13b800307a600cc71c40638006018c1e9806b006636c2035c14f0f7a00943a440238006008c0318c8b0036077a031c74b0041008e62c8c53004630ea030c27d055609dc00183d3009f2fc40278bea800300040fa8127037d014e117805280031df40b082bd000219ac273400180da077403582bd05c60aac083800f00020404030806f0042000c0318b9d03322faa031c021011a2e7c0cc8bec80c3000c010806100660f4c238846f033235b2030c003003600a41d78063076601842c18c4480670e2c076803280df00845be819916e901b617181be80d70b8c0838187000306fc0e281d300021fea031c3f9010e0b7c0764061800606345a887431979016600d809080a708441058020801f008400787b90422094c15c8854801f094c007859105720d941b081950012028401081db0d82069c0f6822f0cda024a021c1a3005100de41d81b080630664010400b804e0064021800b0052006c0218bf880172fe40108f7d006200dc003800b00b23f140d080170012054c353818700c6014c43781be80b300840c88f7c806f00847be81910002026418b40319efa003c129810b006e00c41ae8316806f008408580370321010e013801900c2008400180431c923dfc02c883880c30064013806100860e3c4338e5280c3010c030405b876200a202cc043001e002c02c82cf00b60e3c030c029003609245cb405b800639246e087af193501660018fc91ca630144338050808701640be804300b21fe4437806105f90166021800f00021fe402d80590012018e0c3806280c308a40df806100b20022031c0030252030c39e85310672045a030c1f5030e014a02dc3610312050202cc059025d010e04c8009008601663628003071e1fba021c0990135009e00c8027008600740bc802105ea3bf2021c021003a010c41b8ee6808705e4010820d04f6000c00e8211001e2f040068ef5055605340bb801701ea061c0968e0c804f00640138042809f20ec0594043800600740204039861200a2013c019004e0222019c3b7005100b601082f506f6271c03c820d0582093c197821920b9009e010801d004e00b444186e3187a002c0c58d82805b0084001801d1dda01e417a820d045e0dec108827d031606fc000800b178e31b400b878701ea227c7094027804e0084001801d001e062c7764027804202dc00e881107d6009c016805b053a00bc0308e0a805b008428182f902e201d2013c81107d6140c007801d018e026407a858d18e1006600c8003002a)) (q (ReplayFast.packedGroup 5 0x14010815b039e09cc1074007800600043bb8020800b0464001c00300960002001c1fb03560006001800900020014044801d0016066c0048001000a007400b80f5000e002c000846b0012136c0aa86ab098e020419b81168017002400080050052007402882270006002400080050112004c00e80ac8007000c00080050072000c0008009003a001c0028bc70d56131c0aa84db0016045c0408064801700840018009003a000400280071dda011c19b846b046601e2004c0010012028c0f74009800200141788003000200140068011070601a400480990b3d00260018001000a003400883830052092401a40078042000400380090146039c12e807c800f000c0048001000a3a3c003802900d20e0c006824b080a01cc2cf40098002001404480090006002c002801d02760102005c0210006001400e807100262f1c7768d8b002e055407a897d013200f470940098002001404480070052004c00e802f0012269440988ef0766118c007800b11260152005c01d000a00bc00988ef134a0ecc4098463001e002c00e8005179e02240098893009a386a007c003003a001478e8f17001722040428968801300040aa83e70002001404488050002001c014800b07ce004c00483b3098a0fd4306400980060084431801d000a00bc009800901ea026408280cf001e3bb441c8e12801f008400e800501120f8c431801310ce13cc70d8a611c2a382c5c8884d12d220dc0f3802503d20bbc17481830091002600180050112007400480408017001c02d400980060f8440884131e31001e00080050d02000c00080050612004c00e8005000e006c13488930019001e1cf8005003621fa002c003002a001415f800710060a6c4288009002621e400c8108800b008400282228013000c00380710029001e0018021001200540038799000a076c11781a50532035440140098086000c0048015000e1e6432283bf000a076418a801f03ba0ecc022800a8013000c010801502aa001c3cc8005001e00a40ed802b045e082c10888030532069401d8021000600540038799000a003c01481db045e082c108880305321a0c0d2831507860f1404e80090846123c1bf83b10a6a2182004c021000600540038799001e00a400281db045e082c1088803053206943418079062a0f1404e857500460ec43d88405028a037c40983e707c21da400440238042000c00a80070f3200140ed822f041608444018299034a1a0c03c809d0aa6051406f881307ce002411684090ed1007e0018015000a02fc3eb8056801f000c00a86af0006001c00a80310026007c011800f07d1008e001801f000e005401880130036) (ReplayFast.packedGroup 0 0x200140018021000e056c00481ad03a209ea004c0010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30485 : (runProg 6 (evenMask 217) (s30485,get4 s30485 0) p30485).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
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
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [15] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6487 := (m.poolC false [20, 58] [63] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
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
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h57 h68 h75 h89 h115 h117 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u117 (R u113 Z2507 113) 117)
  have u121 := (R u117 (R u113 Z2515 113) 117)
  have u97 := (R u117 (R u113 Z2516 113) 117)
  have u81 := (R u117 (R u113 Z2517 113) 117)
  have u53 := (R u117 Z2681 117)
  have u119 := (R u118 (R u117 (R u113 Z2708 113) 117) 118)
  have u125 := (R u118 (R u117 (R u113 Z2712 113) 117) 118)
  have u101 := (R u118 (R u117 (R u113 Z2713 113) 117) 118)
  have u85 := (R u118 (R u117 (R u113 Z2714 113) 117) 118)
  have u54 := (R u118 Z2734 118)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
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
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s30485 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z5185,(R Z7831 u125 125),(R u65 Z20 65)⟩,⟨(R Z1038 u68 68),Z6048,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u118 Z1970 118),(R Z6845 u68 68),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R (R Z2994 u114 114) u121 121),(R Z7407 u119 119),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z341,Z5413,Z341,Z341⟩,⟨Z1312,(R Z6336 u119 119),Z1312,Z1312⟩,⟨Z2167,(R (R Z6978 u85 85) u119 119),Z2167,Z2167⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7490 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u75 Z557 75),Z5679,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R (R Z1516 u85 85) u125 125),Z6548,(R (R Z1516 u85 85) u125 125),(R (R Z1516 u85 85) u125 125)⟩,⟨Z2311,Z7100,Z2311,Z2311⟩,⟨Z3758,Z7598,Z3758,Z3758⟩⟩,⟨⟨(R Z747 u11 11),Z5834,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1712,(R Z6755 u68 68),Z1712,Z1712⟩,⟨(R u112 Z2478 112),(R Z7215 u85 85),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z4910,(R Z7691 u89 89),Z4910,Z4910⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z5259,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R Z1121 u54 54),Z6104,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R Z2025 u101 101),(R Z6872 u68 68),(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨(R (R Z3046 u115 115) u121 121),(R Z7424 u85 85),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨Z379,Z5508,Z379,Z379⟩,⟨(R Z1355 u89 89),(R Z6398 u125 125),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2187,Z7002,Z2187,Z2187⟩,⟨Z3394,(R (R Z7511 u85 85) u125 125),Z3394,Z3394⟩⟩,⟨⟨Z622,Z5727,Z622,Z622⟩,⟨(R u96 Z1557 96),(R Z6624 u101 101),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2360 48),(R Z7121 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3860,(R Z7619 u119 119),Z3860,Z3860⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5869,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u3 Z1772 3),(R (R Z6789 u68 68) u119 119),(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R Z7232 u85 85),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,⟨Z5059,(R (R (R Z7711 u89 89) u101 101) u125 125),Z5059,Z5059⟩⟩⟩,⟨⟨⟨Z262,Z5303,Z262,Z262⟩,⟨(R Z1195 u85 85),(R Z6168 u125 125),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 Z2071 112),Z6908,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3099,(R Z7442 u89 89),Z3099,Z3099⟩⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z5561,(R (R (R Z481 u2 2) u9 9) u138 138),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1414 32),(R Z6448 u125 125),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u75 Z2231 75),(R (R Z7033 u119 119) u125 125),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3462,Z7536,Z3462,Z3462⟩⟩,⟨⟨Z665,Z5760,Z665,Z665⟩,⟨(R u96 Z1603 96),(R Z6714 u68 68),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2403 48),(R Z7145 u101 101),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z4740,(R Z7643 u85 85),Z4740,Z4740⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),(R Z5954 u68 68),(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1844,(R Z6808 u68 68),Z1844,Z1844⟩,⟨(R u118 Z2774 118),Z7250,(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z5087,(R Z7745 u101 101),Z5087,Z5087⟩⟩⟩,⟨⟨⟨Z293,Z5365,Z293,Z293⟩,⟨(R u96 Z1229 96),Z6299,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2135 u97 97) u121 121),Z6950,(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨(R Z3180 u54 54),(R Z7460 u125 125),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z505,Z5605,Z505,Z505⟩,⟨(R u96 Z1456 96),(R Z6481 u85 85),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2274 112),Z7079,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3616,(R (R Z7574 u85 85) u119 119),Z3616,Z3616⟩⟩,⟨⟨Z702,Z5787,Z702,Z702⟩,⟨(R u96 Z1643 96),(R (R Z6737 u68 68) u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2435 112),(R Z7191 u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z4850,(R (R Z7661 u85 85) u101 101),Z4850,Z4850⟩⟩,⟨⟨Z993,(R Z5994 u68 68),Z993,Z993⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R Z6827 u68 68) u85 85),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u118 Z2878 118),Z7276,(R u118 Z2878 118),(R u118 Z2878 118)⟩,⟨Z5141,(R (R Z7793 u119 119) u125 125),Z5141,Z5141⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z5192,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1044,(R Z6053 u85 85),Z1044,Z1044⟩,⟨Z1988,(R Z6849 u68 68),Z1988,Z1988⟩,⟨Z2999,(R Z7411 u85 85),Z2999,Z2999⟩⟩,⟨⟨(R Z348 u67 67),Z5423,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1317,Z6344,Z1317,Z1317⟩,⟨Z2171,(R (R Z6984 u89 89) u101 101),Z2171,Z2171⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7494,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z5700,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u32 Z1522 32),(R Z6572 u101 101),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2315,(R Z7106 u125 125),Z2315,Z2315⟩,⟨Z3762,Z7603,Z3762,Z3762⟩⟩,⟨⟨(R u75 Z762 75),Z5846,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R Z6761 u68 68),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2482 112),(R Z7219 u101 101),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z4932,(R (R Z7697 u89 89) u101 101),Z4932,Z4932⟩⟩⟩,⟨⟨⟨(R u3 Z151 3),Z5264,(R u3 Z151 3),(R u3 Z151 3)⟩,⟨(R u118 Z1139 118),Z6120,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u48 Z2038 48),(R (R Z6883 u68 68) u125 125),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z3051 u115 115) u121 121),(R Z7428 u85 85),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨(R Z405 u68 68),Z5529,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨Z1359,(R Z6404 u85 85),Z1359,Z1359⟩,⟨Z2201,(R Z7009 u101 101),Z2201,Z2201⟩,⟨Z3433,(R Z7515 u89 89),Z3433,Z3433⟩⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z5731,(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1573 32),(R Z6652 u125 125),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2364 48),(R (R Z7127 u89 89) u125 125),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3873,(R Z7627 u119 119),Z3873,Z3873⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z5875 u68 68),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1796,(R Z6793 u68 68),Z1796,Z1796⟩,⟨Z2673,(R (R Z7237 u85 85) u125 125),Z2673,Z2673⟩,⟨Z5064,(R Z7716 u89 89),Z5064,Z5064⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z5309,(R (R (R Z269 u2 2) u5 5) u134 134),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨(R Z1199 u119 119),(R Z6192 u89 89),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2083,Z6914,Z2083,Z2083⟩,⟨Z3108,Z7446,Z3108,Z3108⟩⟩,⟨⟨Z488,Z5565,Z488,Z488⟩,⟨(R u32 Z1425 32),(R Z6453 u85 85),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2236,(R Z7041 u85 85),Z2236,Z2236⟩,⟨Z3512,(R (R Z7542 u101 101) u119 119),Z3512,Z3512⟩⟩,⟨⟨Z669,Z5767,Z669,Z669⟩,⟨(R u96 Z1607 96),(R (R Z6720 u68 68) u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2407 48),(R (R Z7151 u101 101) u125 125),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z4761,(R (R Z7648 u85 85) u119 119),Z4761,Z4761⟩⟩,⟨⟨Z941,(R Z5961 u68 68),Z941,Z941⟩,⟨Z1850,(R Z6812 u68 68),Z1850,Z1850⟩,⟨(R u118 (R Z2786 u114 114) 118),(R Z7261 u119 119),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩,⟨Z5101,(R Z7753 u125 125),Z5101,Z5101⟩⟩⟩,⟨⟨⟨Z298,Z5371,Z298,Z298⟩,⟨(R u96 Z1238 96),(R Z6306 u89 89),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2141,Z6962,Z2141,Z2141⟩,⟨(R u118 Z3201 118),Z7471,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z509,Z5637,Z509,Z509⟩,⟨Z1471,(R (R Z6492 u85 85) u125 125),Z1471,Z1471⟩,⟨(R u112 Z2281 112),(R Z7083 u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3620,(R Z7579 u89 89),Z3620,Z3620⟩⟩,⟨⟨Z715,Z5810,Z715,Z715⟩,⟨(R u96 Z1647 96),(R Z6741 u68 68),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2457 48),Z7195,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z4857,(R (R (R Z7666 u85 85) u101 101) u125 125),Z4857,Z4857⟩⟩,⟨⟨Z1009,(R (R Z6014 u68 68) u119 119),Z1009,Z1009⟩,⟨Z1925,(R (R (R Z6831 u68 68) u89 89) u101 101),Z1925,Z1925⟩,⟨Z2959,(R Z7287 u119 119),Z2959,Z2959⟩,⟨Z5146,(R (R Z7799 u101 101) u119 119),Z5146,Z5146⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z5217,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1095,(R Z6072 u101 101),Z1095,Z1095⟩,⟨Z1992,(R (R Z6857 u68 68) u101 101),Z1992,Z1992⟩,⟨Z3018,(R Z7415 u101 101),Z3018,Z3018⟩⟩,⟨⟨Z353,Z5459,Z353,Z353⟩,⟨Z1333,(R Z6356 u85 85),Z1333,Z1333⟩,⟨Z2178,(R Z6989 u89 89),Z2178,Z2178⟩,⟨Z3331,(R (R Z7501 u85 85) u89 89),Z3331,Z3331⟩⟩,⟨⟨(R Z588 u11 11),Z5707,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1532 32),Z6592,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R Z2344 u125 125),(R Z7111 u85 85),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3827,(R (R Z7608 u101 101) u119 119),Z3827,Z3827⟩⟩,⟨⟨(R u75 Z767 75),Z5859,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z1751,(R Z6780 u68 68),Z1751,Z1751⟩,⟨(R u112 Z2487 112),Z7224,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z5028,(R Z7702 u89 89),Z5028,Z5028⟩⟩⟩,⟨⟨⟨Z161,Z5272,Z161,Z161⟩,⟨Z1152,Z6134,Z1152,Z1152⟩,⟨(R u48 Z2047 48),Z6892,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3056,(R (R Z7433 u85 85) u125 125),Z3056,Z3056⟩⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z5538,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,⟨Z1375,Z6416,Z1375,Z1375⟩,⟨(R u75 Z2219 75),(R Z7014 u101 101),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3439,Z7522,Z3439,Z3439⟩⟩,⟨⟨Z647,Z5745,Z647,Z647⟩,⟨(R u32 Z1578 32),(R Z6672 u125 125),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2378 112),(R Z7133 u119 119),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3877,(R (R Z7633 u85 85) u89 89),Z3877,Z3877⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5918,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z6797 u68 68),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z7241 u89 89),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z5068,(R (R Z7731 u89 89) u125 125),Z5068,Z5068⟩⟩⟩,⟨⟨⟨Z277,Z5330,Z277,Z277⟩,⟨(R u32 Z1209 32),(R Z6204 u101 101),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R Z6934 u85 85),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),Z7451,(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z496,Z5580,Z496,Z496⟩,⟨(R u32 Z1432 32),(R Z6460 u85 85),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2253 48),Z7051,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3531,(R Z7551 u125 125),Z3531,Z3531⟩⟩,⟨⟨Z677,Z5777,Z677,Z677⟩,⟨(R u32 Z1628 32),(R Z6728 u68 68),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2411 48),(R Z7157 u125 125),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z4779,(R (R Z7652 u85 85) u101 101),Z4779,Z4779⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),(R Z5977 u68 68),(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨Z1865,(R (R Z6817 u68 68) u125 125),Z1865,Z1865⟩,⟨Z2807,(R Z7265 u101 101),Z2807,Z2807⟩,⟨Z5122,(R (R Z7772 u101 101) u119 119),Z5122,Z5122⟩⟩⟩,⟨⟨⟨Z308,Z5389,Z308,Z308⟩,⟨(R u96 Z1247 96),(R Z6318 u101 101),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2145,(R Z6967 u119 119),Z2145,Z2145⟩,⟨Z3223,Z7477,Z3223,Z3223⟩⟩,⟨⟨(R u75 Z541 75),Z5651,(R u75 Z541 75),(R u75 Z541 75)⟩,⟨Z1481,(R Z6512 u89 89),Z1481,Z1481⟩,⟨Z2295,(R Z7087 u101 101),Z2295,Z2295⟩,⟨Z3672,Z7588,Z3672,Z3672⟩⟩,⟨⟨Z720,Z5823,Z720,Z720⟩,⟨(R u96 Z1651 96),(R Z6746 u68 68),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2465 48),(R Z7201 u125 125),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z4867,(R Z7671 u85 85),Z4867,Z4867⟩⟩,⟨⟨Z1016,(R Z6022 u68 68),Z1016,Z1016⟩,⟨(R Z1948 u54 54),(R (R Z6836 u68 68) u89 89),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),Z7398,(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩,⟨Z5160,(R Z7806 u101 101),Z5160,Z5160⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z5242,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨Z1103,Z6092,Z1103,Z1103⟩,⟨Z2001,(R Z6863 u68 68),Z2001,Z2001⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z7420,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z359,Z5487,Z359,Z359⟩,⟨Z1350,Z6380,Z1350,Z1350⟩,⟨Z2183,(R Z6993 u101 101),Z2183,Z2183⟩,⟨Z3339,(R Z7505 u85 85),Z3339,Z3339⟩⟩,⟨⟨(R u75 Z595 75),Z5715,(R u75 Z595 75),(R u75 Z595 75)⟩,⟨(R u96 Z1546 96),(R Z6604 u101 101),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2349 48),(R (R Z7117 u85 85) u125 125),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3831,(R Z7614 u119 119),Z3831,Z3831⟩⟩,⟨⟨Z777,Z5865,Z777,Z777⟩,⟨(R (R Z1761 u97 97) u114 114),(R Z6784 u68 68),(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨Z2647,(R Z7228 u85 85),Z2647,Z2647⟩,⟨Z5055,(R (R Z7706 u89 89) u101 101),Z5055,Z5055⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5291,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1164,Z6148,Z1164,Z1164⟩,⟨(R u112 Z2061 112),(R Z6900 u125 125),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3075,(R Z7437 u89 89),Z3075,Z3075⟩⟩,⟨⟨Z471,Z5547,Z471,Z471⟩,⟨(R u75 Z1403 75),Z6428,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2226,Z7019,Z2226,Z2226⟩,⟨Z3455,(R Z7530 u125 125),Z3455,Z3455⟩⟩,⟨⟨Z653,Z5749,Z653,Z653⟩,⟨(R u32 Z1582 32),(R Z6708 u125 125),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2388 112),Z7138,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3881,(R (R (R Z7639 u85 85) u89 89) u119 119),Z3881,Z3881⟩⟩,⟨⟨Z921,Z5942,Z921,Z921⟩,⟨Z1827,(R Z6804 u68 68),Z1827,Z1827⟩,⟨(R u118 (R u117 Z2764 117) 118),(R Z7246 u89 89),(R u118 (R u117 Z2764 117) 118),(R u118 (R u117 Z2764 117) 118)⟩,⟨Z5072,Z7739,Z5072,Z5072⟩⟩⟩,⟨⟨⟨Z284,Z5337,Z284,Z284⟩,⟨(R u32 Z1216 32),Z6228,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2130 u97 97) u121 121),Z6943,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3158,Z7455,Z3158,Z3158⟩⟩,⟨⟨Z500,Z5585,Z500,Z500⟩,⟨(R u96 Z1446 96),(R Z6468 u85 85),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2260 48),(R Z7070 u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3572,(R Z7569 u85 85),Z3572,Z3572⟩⟩,⟨⟨Z693,Z5782,Z693,Z693⟩,⟨(R u32 Z1636 32),(R Z6733 u68 68),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2431 112),(R Z7172 u125 125),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z4825,(R Z7657 u85 85),Z4825,Z4825⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R (R Z5984 u68 68) u85 85),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R Z1869 u68 68),(R (R Z6822 u68 68) u85 85),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2847,(R Z7270 u101 101),Z2847,Z2847⟩,⟨Z5137,Z7779,Z5137,Z5137⟩⟩⟩,⟨⟨⟨Z320,Z5396,Z320,Z320⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z6323,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2159,(R (R Z6971 u85 85) u89 89),Z2159,Z2159⟩,⟨(R (R Z3258 u119 119) u125 125),Z7486,(R (R Z3258 u119 119) u125 125),(R (R Z3258 u119 119) u125 125)⟩⟩,⟨⟨(R u75 Z548 75),Z5660,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨Z1486,(R (R Z6532 u89 89) u125 125),Z1486,Z1486⟩,⟨Z2307,(R Z7096 u89 89),Z2307,Z2307⟩,⟨Z3708,(R Z7593 u119 119),Z3708,Z3708⟩⟩,⟨⟨Z738,Z5830,Z738,Z738⟩,⟨(R u96 Z1655 96),(R Z6751 u68 68),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2474 112),Z7206,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z4900,(R (R Z7686 u85 85) u125 125),Z4900,Z4900⟩⟩,⟨⟨Z1024,Z6036,Z1024,Z1024⟩,⟨(R u118 Z1966 118),(R (R Z6840 u68 68) u101 101),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2985,Z7402,Z2985,Z2985⟩,⟨Z5177,Z7820,Z5177,Z5177⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5186,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1039 u68 68),Z6049,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R Z1972 u101 101),(R Z6846 u68 68),(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R (R Z2996 u114 114) u121 121),Z7408,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z342,Z5414,Z342,Z342⟩,⟨Z1314,Z6338,Z1314,Z1314⟩,⟨Z2168,(R Z6980 u85 85),Z2168,Z2168⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7491,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u75 (R Z559 u67 67) 75),Z5681,(R u75 (R Z559 u67 67) 75),(R u75 (R Z559 u67 67) 75)⟩,⟨(R (R (R Z1517 u85 85) u89 89) u125 125),(R Z6556 u119 119),(R (R (R Z1517 u85 85) u89 89) u125 125),(R (R (R Z1517 u85 85) u89 89) u125 125)⟩,⟨Z2312,Z7101,Z2312,Z2312⟩,⟨Z3759,Z7599,Z3759,Z3759⟩⟩,⟨⟨Z748,Z5836,Z748,Z748⟩,⟨Z1723,(R (R Z6756 u68 68) u101 101),Z1723,Z1723⟩,⟨(R u112 Z2479 112),(R Z7216 u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z4916,(R (R Z7693 u89 89) u119 119),Z4916,Z4916⟩⟩⟩,⟨⟨⟨(R u3 Z146 3),Z5260,(R u3 Z146 3),(R u3 Z146 3)⟩,⟨Z1133,Z6110,Z1133,Z1133⟩,⟨(R (R Z2027 u101 101) u119 119),(R (R Z6873 u68 68) u125 125),(R (R Z2027 u101 101) u119 119),(R (R Z2027 u101 101) u119 119)⟩,⟨(R (R Z3047 u115 115) u121 121),(R Z7425 u85 85),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨(R Z401 u68 68),Z5514,(R Z401 u68 68),(R Z401 u68 68)⟩,⟨(R Z1356 u89 89),(R Z6400 u125 125),(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2188,Z7003,Z2188,Z2188⟩,⟨Z3395,(R Z7512 u89 89),Z3395,Z3395⟩⟩,⟨⟨Z628,Z5728,Z628,Z628⟩,⟨(R u96 Z1558 96),(R (R Z6628 u101 101) u125 125),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2361 48),(R Z7122 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3861,Z7620,Z3861,Z3861⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5870,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u3 Z1774 3),(R Z6790 u68 68),(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R Z7234 u85 85) u119 119),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,⟨Z5060,(R Z7712 u89 89),Z5060,Z5060⟩⟩⟩,⟨⟨⟨Z263,Z5304,Z263,Z263⟩,⟨(R (R Z1196 u85 85) u119 119),Z6174,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u112 Z2073 112),(R Z6909 u101 101),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3101,(R (R Z7443 u89 89) u125 125),Z3101,Z3101⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5562,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1418 32),(R (R Z6449 u85 85) u89 89),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2232,(R Z7035 u125 125),Z2232,Z2232⟩,⟨Z3465,Z7537,Z3465,Z3465⟩⟩,⟨⟨Z666,Z5764,Z666,Z666⟩,⟨(R u96 Z1604 96),(R Z6716 u68 68),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2404 48),(R Z7146 u101 101),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z4750,(R (R Z7644 u85 85) u101 101),Z4750,Z4750⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),(R Z5956 u68 68),(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1845,(R Z6809 u68 68),Z1845,Z1845⟩,⟨(R u118 Z2775 118),(R Z7256 u125 125),(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z5091,(R Z7746 u101 101),Z5091,Z5091⟩⟩⟩,⟨⟨⟨Z294,Z5368,Z294,Z294⟩,⟨(R u96 Z1232 96),(R Z6301 u85 85),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2136,(R Z6959 u85 85),Z2136,Z2136⟩,⟨Z3181,(R (R Z7467 u101 101) u125 125),Z3181,Z3181⟩⟩,⟨⟨Z506,Z5616,Z506,Z506⟩,⟨(R u96 Z1457 96),(R Z6484 u85 85),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2275 112),Z7080,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3617,(R Z7575 u85 85),Z3617,Z3617⟩⟩,⟨⟨Z704,Z5788,Z704,Z704⟩,⟨(R u96 Z1644 96),(R Z6738 u68 68),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2436 112),Z7192,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z4852,(R (R (R Z7663 u85 85) u101 101) u119 119),Z4852,Z4852⟩⟩,⟨⟨Z999,(R Z5996 u68 68),Z999,Z999⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R Z6828 u68 68) u85 85) u125 125),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R Z2891 u119 119),(R Z7277 u125 125),(R Z2891 u119 119),(R Z2891 u119 119)⟩,⟨Z5143,(R Z7795 u125 125),Z5143,Z5143⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5197,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R Z6056 u85 85),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1989,(R Z6853 u68 68),Z1989,Z1989⟩,⟨Z3005,(R Z7412 u89 89),Z3005,Z3005⟩⟩,⟨⟨(R Z349 u67 67),Z5427,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1324,(R Z6346 u125 125),Z1324,Z1324⟩,⟨Z2172,(R Z6985 u89 89),Z2172,Z2172⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7497 u119 119),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u75 (R Z564 u67 67) 75),Z5701,(R u75 (R Z564 u67 67) 75),(R u75 (R Z564 u67 67) 75)⟩,⟨(R u32 Z1523 32),Z6576,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2328,(R Z7108 u85 85),Z2328,Z2328⟩,⟨Z3763,(R Z7604 u125 125),Z3763,Z3763⟩⟩,⟨⟨(R u75 Z763 75),Z5849,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R Z6762 u68 68),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2483 112),Z7220,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z5001,(R Z7698 u89 89),Z5001,Z5001⟩⟩⟩,⟨⟨⟨Z158,Z5265,Z158,Z158⟩,⟨(R u118 Z1140 118),(R Z6121 u85 85),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u48 Z2039 48),Z6888,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3052,(R (R Z7430 u85 85) u119 119),Z3052,Z3052⟩⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z5531,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,⟨Z1360,Z6412,Z1360,Z1360⟩,⟨Z2203,(R Z7010 u101 101),Z2203,Z2203⟩,⟨Z3434,(R (R Z7518 u89 89) u119 119),Z3434,Z3434⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5733,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1575 32),(R Z6660 u119 119),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2375 112),Z7128,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3874,Z7630,Z3874,Z3874⟩⟩,⟨⟨Z883,Z5879,Z883,Z883⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R Z6794 u68 68) u85 85),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨Z2674,(R Z7238 u89 89),Z2674,Z2674⟩,⟨Z5065,(R (R Z7717 u89 89) u125 125),Z5065,Z5065⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z5311,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R (R Z1200 u85 85) u119 119),Z6197,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z2084,(R Z6916 u125 125),Z2084,Z2084⟩,⟨Z3109,Z7447,Z3109,Z3109⟩⟩,⟨⟨Z489,Z5569,Z489,Z489⟩,⟨(R u32 Z1426 32),(R Z6456 u85 85),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2243 48),Z7044,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3514,(R Z7544 u101 101),Z3514,Z3514⟩⟩,⟨⟨Z670,Z5771,Z670,Z670⟩,⟨(R u96 Z1608 96),(R Z6721 u68 68),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2408 48),Z7152,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z4763,(R Z7649 u85 85),Z4763,Z4763⟩⟩,⟨⟨(R u3 Z942 3),(R Z5963 u68 68),(R u3 Z942 3),(R u3 Z942 3)⟩,⟨Z1852,(R (R Z6814 u68 68) u119 119),Z1852,Z1852⟩,⟨Z2795,Z7262,Z2795,Z2795⟩,⟨Z5110,(R (R Z7765 u119 119) u125 125),Z5110,Z5110⟩⟩⟩,⟨⟨⟨Z299,Z5372,Z299,Z299⟩,⟨(R u96 Z1241 96),(R Z6308 u89 89),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2142,(R Z6963 u101 101),Z2142,Z2142⟩,⟨(R u118 Z3202 118),Z7472,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z510,Z5642,Z510,Z510⟩,⟨Z1473,(R Z6498 u89 89),Z1473,Z1473⟩,⟨(R u112 Z2285 112),(R Z7084 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3654,(R (R Z7580 u89 89) u101 101),Z3654,Z3654⟩⟩,⟨⟨Z716,Z5813,Z716,Z716⟩,⟨(R u96 Z1648 96),(R Z6742 u68 68),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2458 48),Z7196,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z4858,(R Z7667 u85 85),Z4858,Z4858⟩⟩,⟨⟨Z1010,(R (R Z6016 u68 68) u119 119),Z1010,Z1010⟩,⟨Z1931,(R (R Z6832 u68 68) u89 89),Z1931,Z1931⟩,⟨Z2962,(R (R Z7289 u119 119) u125 125),Z2962,Z2962⟩,⟨Z5147,(R Z7800 u101 101),Z5147,Z5147⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5221,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1096,Z6076,Z1096,Z1096⟩,⟨Z1993,(R (R Z6860 u68 68) u101 101),Z1993,Z1993⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),Z7416,(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z354,Z5463,Z354,Z354⟩,⟨Z1347,Z6368,Z1347,Z1347⟩,⟨Z2179,(R Z6990 u89 89),Z2179,Z2179⟩,⟨Z3333,(R Z7502 u85 85),Z3333,Z3333⟩⟩,⟨⟨(R Z590 u11 11),Z5712,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1533 32),Z6596,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R (R Z2345 u101 101) u125 125),(R Z7112 u85 85),(R (R Z2345 u101 101) u125 125),(R (R Z2345 u101 101) u125 125)⟩,⟨Z3828,(R Z7609 u101 101),Z3828,Z3828⟩⟩,⟨⟨(R u75 Z768 75),Z5861,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z1753,(R (R Z6781 u68 68) u85 85),Z1753,Z1753⟩,⟨Z2628,Z7225,Z2628,Z2628⟩,⟨Z5035,(R Z7703 u89 89),Z5035,Z5035⟩⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u132 132),Z5280,(R (R Z167 u2 2) u132 132),(R (R Z167 u2 2) u132 132)⟩,⟨Z1160,Z6136,Z1160,Z1160⟩,⟨(R u48 Z2048 48),(R Z6893 u101 101),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3066,(R Z7434 u89 89),Z3066,Z3066⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z5540,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨(R Z1385 u11 11),(R Z6417 u101 101),(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2223,(R (R Z7015 u101 101) u125 125),Z2223,Z2223⟩,⟨Z3451,(R Z7523 u101 101),Z3451,Z3451⟩⟩,⟨⟨Z650,Z5746,Z650,Z650⟩,⟨(R u32 Z1579 32),(R Z6692 u119 119),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2385 112),Z7134,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3878,(R (R Z7634 u85 85) u89 89),Z3878,Z3878⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R Z5922 u101 101),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1818,(R (R Z6798 u68 68) u101 101),Z1818,Z1818⟩,⟨(R (R Z2678 u114 114) u115 115),(R Z7242 u89 89),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z5069,(R Z7733 u101 101),Z5069,Z5069⟩⟩⟩,⟨⟨⟨Z281,Z5332,Z281,Z281⟩,⟨(R u32 Z1210 32),Z6212,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2110,(R Z6935 u89 89),Z2110,Z2110⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),(R Z7452 u125 125),(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z497,Z5581,Z497,Z497⟩,⟨(R u96 Z1440 96),(R (R Z6461 u85 85) u101 101),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2254 48),(R Z7052 u125 125),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3533,(R (R Z7563 u119 119) u125 125),Z3533,Z3533⟩⟩,⟨⟨Z678,Z5778,Z678,Z678⟩,⟨(R u32 Z1629 32),(R Z6729 u68 68),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2428 112),(R Z7159 u119 119),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z4798,(R Z7653 u85 85),Z4798,Z4798⟩⟩,⟨⟨Z967,(R Z5979 u68 68),Z967,Z967⟩,⟨(R Z1866 u68 68),(R (R Z6819 u68 68) u85 85),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R Z7266 u101 101),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩,⟨Z5126,(R (R Z7775 u101 101) u125 125),Z5126,Z5126⟩⟩⟩,⟨⟨⟨Z309,Z5393,Z309,Z309⟩,⟨Z1255,(R Z6320 u101 101),Z1255,Z1255⟩,⟨Z2146,Z6968,Z2146,Z2146⟩,⟨Z3228,(R Z7478 u125 125),Z3228,Z3228⟩⟩,⟨⟨(R u75 Z542 75),Z5652,(R u75 Z542 75),(R u75 Z542 75)⟩,⟨Z1483,(R (R Z6520 u89 89) u119 119),Z1483,Z1483⟩,⟨Z2300,Z7093,Z2300,Z2300⟩,⟨Z3675,(R Z7589 u101 101),Z3675,Z3675⟩⟩,⟨⟨Z721,Z5825,Z721,Z721⟩,⟨(R u96 Z1652 96),(R (R Z6747 u68 68) u125 125),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2471 48),Z7202,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z4875,(R (R Z7672 u85 85) u125 125),Z4875,Z4875⟩⟩,⟨⟨Z1017,(R Z6024 u68 68),Z1017,Z1017⟩,⟨(R Z1950 u54 54),(R (R Z6837 u68 68) u89 89),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R Z7399 u85 85),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩,⟨Z5164,(R (R Z7807 u101 101) u125 125),Z5164,Z5164⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z5247,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨Z1116,Z6096,Z1116,Z1116⟩,⟨Z2010,(R (R Z6865 u68 68) u119 119),Z2010,Z2010⟩,⟨Z3031,Z7421,Z3031,Z3031⟩⟩,⟨⟨Z360,Z5502,Z360,Z360⟩,⟨Z1351,(R Z6388 u119 119),Z1351,Z1351⟩,⟨Z2184,Z6994,Z2184,Z2184⟩,⟨Z3341,(R Z7506 u85 85),Z3341,Z3341⟩⟩,⟨⟨(R Z617 u68 68),Z5716,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R u96 Z1547 96),(R Z6608 u101 101),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2350 48),(R Z7118 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3832,Z7615,Z3832,Z3832⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5866,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1762 u97 97) u114 114),(R (R Z6785 u68 68) u101 101),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨Z2648,(R Z7229 u85 85),Z2648,Z2648⟩,⟨Z5056,(R (R (R Z7708 u89 89) u101 101) u119 119),Z5056,Z5056⟩⟩⟩,⟨⟨⟨(R (R Z244 u85 85) u101 101),Z5293,(R (R Z244 u85 85) u101 101),(R (R Z244 u85 85) u101 101)⟩,⟨Z1167,(R Z6156 u119 119),Z1167,Z1167⟩,⟨(R u112 Z2064 112),Z6902,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3077,(R Z7438 u89 89),Z3077,Z3077⟩⟩,⟨⟨Z472,Z5548,Z472,Z472⟩,⟨Z1404,(R Z6436 u119 119),Z1404,Z1404⟩,⟨(R u75 Z2228 75),(R Z7021 u125 125),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3456,(R Z7531 u101 101),Z3456,Z3456⟩⟩,⟨⟨Z658,Z5750,Z658,Z658⟩,⟨(R u96 Z1599 96),(R Z6710 u125 125),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2389 112),Z7139,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3886,(R (R Z7640 u85 85) u89 89),Z3886,Z3886⟩⟩,⟨⟨Z923,Z5943,Z923,Z923⟩,⟨Z1828,(R (R Z6805 u68 68) u125 125),Z1828,Z1828⟩,⟨(R u118 (R u117 Z2768 117) 118),(R (R Z7247 u89 89) u125 125),(R u118 (R u117 Z2768 117) 118),(R u118 (R u117 Z2768 117) 118)⟩,⟨Z5077,(R Z7740 u125 125),Z5077,Z5077⟩⟩⟩,⟨⟨⟨Z287,Z5339,Z287,Z287⟩,⟨(R u32 Z1218 32),(R Z6230 u125 125),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2131 u97 97),Z6944,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3164,(R Z7457 u119 119),Z3164,Z3164⟩⟩,⟨⟨Z501,Z5586,Z501,Z501⟩,⟨(R u96 Z1450 96),(R Z6469 u85 85),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2261 48),(R Z7071 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3575,(R (R Z7570 u85 85) u101 101),Z3575,Z3575⟩⟩,⟨⟨Z694,Z5784,Z694,Z694⟩,⟨(R u32 Z1638 32),(R Z6734 u68 68),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2432 112),Z7188,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z4827,(R Z7658 u85 85),Z4827,Z4827⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R (R Z5985 u68 68) u89 89),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R Z1870 u68 68),(R (R Z6823 u68 68) u85 85),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R Z2864 u54 54),(R (R Z7271 u101 101) u125 125),(R Z2864 u54 54),(R Z2864 u54 54)⟩,⟨Z5138,(R Z7781 u125 125),Z5138,Z5138⟩⟩⟩,⟨⟨⟨Z330,Z5410,Z330,Z330⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z6324,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2162,(R Z6973 u85 85),Z2162,Z2162⟩,⟨(R Z3260 u125 125),(R Z7487 u125 125),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u75 Z550 75),Z5661,(R u75 Z550 75),(R u75 Z550 75)⟩,⟨(R (R Z1513 u85 85) u89 89),Z6535,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2308,Z7097,Z2308,Z2308⟩,⟨Z3710,Z7594,Z3710,Z3710⟩⟩,⟨⟨Z739,Z5831,Z739,Z739⟩,⟨(R u96 Z1656 96),(R (R Z6752 u68 68) u85 85),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2475 112),(R Z7207 u101 101),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z4902,(R Z7688 u89 89),Z4902,Z4902⟩⟩,⟨⟨Z1030,Z6042,Z1030,Z1030⟩,⟨(R u118 Z1967 118),(R Z6841 u68 68),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2988,(R Z7403 u101 101),Z2988,Z2988⟩,⟨Z5182,(R Z7822 u125 125),Z5182,Z5182⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z5189,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1040 u68 68),Z6051,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1977,(R (R Z6847 u68 68) u125 125),Z1977,Z1977⟩,⟨(R (R Z2997 u114 114) u121 121),Z7409,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z346,Z5416,Z346,Z346⟩,⟨Z1315,Z6340,Z1315,Z1315⟩,⟨Z2169,(R (R Z6981 u85 85) u125 125),Z2169,Z2169⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7492,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u75 (R Z560 u67 67) 75),Z5684,(R u75 (R Z560 u67 67) 75),(R u75 (R Z560 u67 67) 75)⟩,⟨(R (R (R Z1518 u85 85) u89 89) u125 125),Z6560,(R (R (R Z1518 u85 85) u89 89) u125 125),(R (R (R Z1518 u85 85) u89 89) u125 125)⟩,⟨Z2313,Z7104,Z2313,Z2313⟩,⟨Z3760,(R Z7601 u119 119),Z3760,Z3760⟩⟩,⟨⟨(R Z749 u11 11),Z5837,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),(R Z6757 u68 68),(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2480 112),Z7217,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z4924,(R Z7695 u89 89),Z4924,Z4924⟩⟩⟩,⟨⟨⟨(R u3 Z147 3),Z5261,(R u3 Z147 3),(R u3 Z147 3)⟩,⟨(R u118 Z1134 118),Z6117,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R Z2028 u119 119),(R (R (R Z6880 u68 68) u119 119) u125 125),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R (R Z3049 u115 115) u121 121),(R (R Z7426 u85 85) u101 101),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨Z403,Z5518,Z403,Z403⟩,⟨(R Z1357 u89 89),(R Z6401 u85 85),(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2189,Z7007,Z2189,Z2189⟩,⟨Z3397,(R Z7513 u89 89),Z3397,Z3397⟩⟩,⟨⟨Z634,Z5729,Z634,Z634⟩,⟨(R u96 Z1559 96),Z6632,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2362 48),(R (R Z7124 u89 89) u119 119),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3863,Z7621,Z3863,Z3863⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5871,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u3 Z1783 3),(R Z6791 u68 68),(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨Z2671,(R Z7235 u85 85),Z2671,Z2671⟩,⟨Z5062,(R (R Z7714 u89 89) u119 119),Z5062,Z5062⟩⟩⟩,⟨⟨⟨Z267,Z5305,Z267,Z267⟩,⟨(R (R Z1197 u85 85) u119 119),Z6181,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u112 Z2074 112),Z6910,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3103,Z7444,Z3103,Z3103⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5563,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1419 32),(R (R Z6450 u85 85) u89 89),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u75 Z2233 75),Z7039,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3467,(R Z7538 u125 125),Z3467,Z3467⟩⟩,⟨⟨Z667,Z5765,Z667,Z667⟩,⟨(R u96 Z1605 96),(R Z6718 u68 68),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2405 48),(R (R Z7148 u101 101) u119 119),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z4751,(R Z7645 u85 85),Z4751,Z4751⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),(R Z5958 u68 68),(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1846,(R (R Z6810 u68 68) u101 101),Z1846,Z1846⟩,⟨(R u118 Z2776 118),(R Z7257 u101 101),(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z5097,(R (R Z7747 u101 101) u125 125),Z5097,Z5097⟩⟩⟩,⟨⟨⟨Z295,Z5369,Z295,Z295⟩,⟨(R u96 Z1235 96),(R Z6302 u85 85),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2138,(R Z6960 u89 89),Z2138,Z2138⟩,⟨(R Z3182 u54 54),Z7468,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z507,Z5624,Z507,Z507⟩,⟨(R u96 Z1458 96),(R Z6487 u85 85),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2279 112),(R Z7081 u125 125),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3618,(R (R Z7577 u85 85) u125 125),Z3618,Z3618⟩⟩,⟨⟨Z705,Z5795,Z705,Z705⟩,⟨(R u96 Z1645 96),(R Z6739 u68 68),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2437 112),Z7193,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z4854,(R (R Z7664 u85 85) u101 101),Z4854,Z4854⟩⟩,⟨⟨Z1005,(R (R Z6000 u68 68) u101 101),Z1005,Z1005⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R Z6829 u68 68) u89 89),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2946,Z7280,Z2946,Z2946⟩,⟨Z5144,(R Z7796 u125 125),Z5144,Z5144⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5203,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R Z6060 u89 89),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1990,(R (R Z6855 u68 68) u125 125),Z1990,Z1990⟩,⟨Z3006,Z7413,Z3006,Z3006⟩⟩,⟨⟨(R Z351 u67 67),Z5430,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1327,(R Z6348 u125 125),Z1327,Z1327⟩,⟨Z2176,(R Z6986 u89 89),Z2176,Z2176⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7498,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z565,Z5704,Z565,Z565⟩,⟨(R u32 Z1530 32),Z6580,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R (R Z2342 u101 101) u125 125),(R Z7109 u85 85),(R (R Z2342 u101 101) u125 125),(R (R Z2342 u101 101) u125 125)⟩,⟨Z3764,(R Z7605 u101 101),Z3764,Z3764⟩⟩,⟨⟨Z764,Z5851,Z764,Z764⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R Z6763 u68 68) u125 125),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2484 112),Z7221,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z5007,(R Z7699 u89 89),Z5007,Z5007⟩⟩⟩,⟨⟨⟨Z159,Z5266,Z159,Z159⟩,⟨(R Z1142 u85 85),(R Z6126 u89 89),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u48 Z2044 48),(R Z6889 u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3054,(R Z7431 u85 85),Z3054,Z3054⟩⟩,⟨⟨(R u65 Z437 65),Z5534,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1364,Z6413,Z1364,Z1364⟩,⟨(R Z2214 u11 11),(R (R Z7012 u101 101) u119 119),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3436,(R Z7520 u89 89),Z3436,Z3436⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5743,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1576 32),Z6664,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2376 112),(R Z7129 u101 101),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3875,(R Z7631 u125 125),Z3875,Z3875⟩⟩,⟨⟨Z894,Z5882,Z894,Z894⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z6795 u68 68) u89 89),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z7239 u89 89),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z5066,(R Z7720 u89 89),Z5066,Z5066⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5312,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1201,Z6199,Z1201,Z1201⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z6932,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3115,(R Z7449 u119 119),Z3115,Z3115⟩⟩,⟨⟨Z492,Z5573,Z492,Z492⟩,⟨(R u32 Z1430 32),(R Z6457 u85 85),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2248 48),Z7047,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3515,(R (R Z7545 u101 101) u125 125),Z3515,Z3515⟩⟩,⟨⟨Z671,Z5773,Z671,Z671⟩,⟨Z1624,(R Z6722 u68 68),Z1624,Z1624⟩,⟨(R u48 Z2409 48),(R Z7154 u119 119),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z4767,(R Z7650 u85 85),Z4767,Z4767⟩⟩,⟨⟨(R u3 Z944 3),(R Z5964 u68 68),(R u3 Z944 3),(R u3 Z944 3)⟩,⟨Z1856,(R Z6815 u68 68),Z1856,Z1856⟩,⟨Z2796,Z7263,Z2796,Z2796⟩,⟨Z5114,(R Z7769 u101 101),Z5114,Z5114⟩⟩⟩,⟨⟨⟨Z300,Z5374,Z300,Z300⟩,⟨(R u96 Z1244 96),Z6314,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2143,Z6964,Z2143,Z2143⟩,⟨(R Z3207 u125 125),(R Z7473 u125 125),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨Z511,Z5646,Z511,Z511⟩,⟨Z1476,(R (R Z6504 u89 89) u101 101),Z1476,Z1476⟩,⟨(R u112 Z2286 112),Z7085,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3658,(R Z7581 u89 89),Z3658,Z3658⟩⟩,⟨⟨Z718,Z5815,Z718,Z718⟩,⟨(R u96 Z1649 96),(R (R Z6744 u68 68) u119 119),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2461 48),Z7199,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z4860,(R (R Z7669 u85 85) u119 119),Z4860,Z4860⟩⟩,⟨⟨Z1014,(R Z6018 u68 68),Z1014,Z1014⟩,⟨(R Z1945 u54 54),(R (R Z6833 u68 68) u89 89),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2965,(R Z7291 u125 125),Z2965,Z2965⟩,⟨Z5152,(R Z7801 u101 101),Z5152,Z5152⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u68 68),Z5224,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1100,Z6080,Z1100,Z1100⟩,⟨Z1996,(R (R Z6861 u68 68) u101 101),Z1996,Z1996⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),Z7417,(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z356,Z5472,Z356,Z356⟩,⟨Z1348,(R Z6372 u101 101),Z1348,Z1348⟩,⟨Z2180,(R (R Z6991 u89 89) u125 125),Z2180,Z2180⟩,⟨Z3335,(R Z7503 u85 85),Z3335,Z3335⟩⟩,⟨⟨Z591,Z5713,Z591,Z591⟩,⟨(R u32 Z1534 32),(R Z6599 u125 125),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R (R Z2346 u101 101) u125 125),(R (R Z7114 u85 85) u119 119),(R (R Z2346 u101 101) u125 125),(R (R Z2346 u101 101) u125 125)⟩,⟨Z3829,(R (R Z7611 u101 101) u125 125),Z3829,Z3829⟩⟩,⟨⟨(R u75 Z769 75),Z5862,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨Z1756,(R (R Z6782 u68 68) u89 89),Z1756,Z1756⟩,⟨Z2645,(R Z7226 u125 125),Z2645,Z2645⟩,⟨Z5041,(R (R Z7704 u89 89) u125 125),Z5041,Z5041⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5287,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1161,(R Z6140 u101 101),Z1161,Z1161⟩,⟨(R u48 Z2050 48),Z6895,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3067,(R Z7435 u89 89),Z3067,Z3067⟩⟩,⟨⟨(R u65 Z450 65),Z5541,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u75 Z1394 75),(R Z6419 u101 101),(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u75 Z2224 75),Z7016,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3452,Z7524,Z3452,Z3452⟩⟩,⟨⟨Z651,Z5747,Z651,Z651⟩,⟨(R u32 Z1580 32),(R Z6696 u119 119),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2386 112),(R Z7136 u125 125),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3879,(R (R (R Z7635 u85 85) u89 89) u101 101),Z3879,Z3879⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5930,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1821,(R Z6799 u68 68),Z1821,Z1821⟩,⟨(R Z2679 u115 115),(R (R Z7244 u89 89) u119 119),(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z5070,Z7734,Z5070,Z5070⟩⟩⟩,⟨⟨⟨Z282,Z5334,Z282,Z282⟩,⟨(R u32 Z1212 32),(R Z6220 u119 119),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2113,Z6937,Z2113,Z2113⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),(R Z7453 u101 101),(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z498,Z5582,Z498,Z498⟩,⟨(R u96 Z1444 96),(R (R Z6464 u85 85) u101 101),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2255 48),Z7068,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3564,(R (R Z7567 u85 85) u89 89),Z3564,Z3564⟩⟩,⟨⟨Z679,Z5780,Z679,Z679⟩,⟨(R u32 Z1632 32),(R (R Z6730 u68 68) u125 125),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2429 112),(R Z7162 u125 125),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z4802,(R Z7654 u85 85),Z4802,Z4802⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R Z5980 u68 68),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R Z1867 u68 68),(R (R Z6820 u68 68) u85 85),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R Z7268 u101 101) u119 119),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩,⟨Z5127,Z7776,Z5127,Z5127⟩⟩⟩,⟨⟨⟨Z310,Z5394,Z310,Z310⟩,⟨(R (R (R Z1275 u9 9) u17 17) u153 153),Z6321,(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨Z2156,Z6969,Z2156,Z2156⟩,⟨Z3234,(R Z7483 u119 119),Z3234,Z3234⟩⟩,⟨⟨(R u75 Z544 75),Z5653,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨Z1484,(R Z6524 u89 89),Z1484,Z1484⟩,⟨Z2303,(R Z7094 u125 125),Z2303,Z2303⟩,⟨Z3677,Z7590,Z3677,Z3677⟩⟩,⟨⟨Z723,Z5826,Z723,Z723⟩,⟨(R u96 Z1653 96),(R Z6749 u68 68),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2472 112),(R Z7203 u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z4882,(R (R Z7682 u85 85) u119 119),Z4882,Z4882⟩⟩,⟨⟨Z1019,(R (R Z6026 u68 68) u125 125),Z1019,Z1019⟩,⟨(R u118 Z1962 118),(R (R (R Z6838 u68 68) u89 89) u125 125),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R Z7400 u89 89),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩,⟨Z5171,(R (R (R Z7814 u101 101) u119 119) u125 125),Z5171,Z5171⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z5253,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R Z1117 u54 54),(R Z6098 u125 125),(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨Z2021,(R Z6866 u68 68),Z2021,Z2021⟩,⟨Z3032,(R Z7422 u125 125),Z3032,Z3032⟩⟩,⟨⟨Z377,Z5505,Z377,Z377⟩,⟨Z1353,Z6392,Z1353,Z1353⟩,⟨Z2185,(R Z7000 u125 125),Z2185,Z2185⟩,⟨Z3392,(R (R Z7508 u85 85) u119 119),Z3392,Z3392⟩⟩,⟨⟨Z618,Z5720,Z618,Z618⟩,⟨(R u96 Z1548 96),(R (R Z6616 u101 101) u119 119),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2351 48),(R Z7119 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3858,Z7616,Z3858,Z3858⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5867,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1763 u97 97) u114 114),(R Z6786 u68 68),(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R Z7230 u85 85) u101 101),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,⟨Z5057,(R (R Z7709 u89 89) u101 101),Z5057,Z5057⟩⟩⟩,⟨⟨⟨Z247,Z5297,Z247,Z247⟩,⟨Z1180,Z6160,Z1180,Z1180⟩,⟨(R u112 Z2065 112),Z6904,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3078,(R (R Z7440 u89 89) u119 119),Z3078,Z3078⟩⟩,⟨⟨Z475,Z5550,Z475,Z475⟩,⟨(R u75 Z1406 75),Z6440,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2229,Z7024,Z2229,Z2229⟩,⟨Z3458,Z7532,Z3458,Z3458⟩⟩,⟨⟨Z659,Z5751,Z659,Z659⟩,⟨(R u96 Z1600 96),(R Z6712 u125 125),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2401,Z7142,Z2401,Z2401⟩,⟨Z4733,(R (R Z7641 u85 85) u89 89),Z4733,Z4733⟩⟩,⟨⟨Z926,Z5946,Z926,Z926⟩,⟨Z1834,(R (R Z6806 u68 68) u85 85),Z1834,Z1834⟩,⟨(R u118 (R u117 Z2769 117) 118),Z7248,(R u118 (R u117 Z2769 117) 118),(R u118 (R u117 Z2769 117) 118)⟩,⟨Z5081,(R Z7741 u101 101),Z5081,Z5081⟩⟩⟩,⟨⟨⟨Z290,Z5362,Z290,Z290⟩,⟨(R u32 Z1219 32),Z6294,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2133 u97 97) u121 121),(R Z6945 u125 125),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨Z3165,Z7458,Z3165,Z3165⟩⟩,⟨⟨Z503,Z5597,Z503,Z503⟩,⟨(R u96 Z1451 96),(R Z6472 u85 85),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2269 112),Z7072,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3614,(R Z7571 u85 85),Z3614,Z3614⟩⟩,⟨⟨Z695,Z5785,Z695,Z695⟩,⟨(R u32 Z1639 32),(R Z6735 u68 68),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2433 112),Z7189,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z4837,(R (R Z7659 u85 85) u125 125),Z4837,Z4837⟩⟩,⟨⟨Z989,(R (R Z5987 u68 68) u89 89),Z989,Z989⟩,⟨Z1873,(R (R (R Z6825 u68 68) u85 85) u119 119),Z1873,Z1873⟩,⟨Z2865,Z7272,Z2865,Z2865⟩,⟨Z5139,Z7784,Z5139,Z5139⟩⟩⟩,⟨⟨⟨Z336,Z5411,Z336,Z336⟩,⟨Z1307,Z6328,Z1307,Z1307⟩,⟨Z2164,(R Z6975 u85 85),Z2164,Z2164⟩,⟨(R (R Z3261 u119 119) u125 125),(R Z7488 u125 125),(R (R Z3261 u119 119) u125 125),(R (R Z3261 u119 119) u125 125)⟩⟩,⟨⟨(R u75 Z551 75),Z5662,(R u75 Z551 75),(R u75 Z551 75)⟩,⟨(R (R (R Z1514 u85 85) u89 89) u125 125),Z6536,(R (R (R Z1514 u85 85) u89 89) u125 125),(R (R (R Z1514 u85 85) u89 89) u125 125)⟩,⟨Z2309,Z7098,Z2309,Z2309⟩,⟨Z3715,(R Z7596 u125 125),Z3715,Z3715⟩⟩,⟨⟨Z740,Z5832,Z740,Z740⟩,⟨(R u96 Z1657 96),(R (R Z6753 u68 68) u89 89),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2476 112),Z7209,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z4903,(R (R Z7689 u89 89) u101 101),Z4903,Z4903⟩⟩,⟨⟨(R Z1036 u68 68),Z6044,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1968,(R Z6842 u68 68),Z1968,Z1968⟩,⟨Z2991,Z7404,Z2991,Z2991⟩,⟨Z5183,(R (R Z7829 u119 119) u125 125),Z5183,Z5183⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z5191,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨(R Z1041 u68 68),Z6052,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1980,(R (R Z6848 u68 68) u101 101),Z1980,Z1980⟩,⟨(R Z2998 u114 114),(R Z7410 u125 125),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R Z347 u67 67),Z5417,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1316,Z6342,Z1316,Z1316⟩,⟨Z2170,(R Z6983 u89 89),Z2170,Z2170⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7493 u101 101),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u75 (R Z562 u67 67) 75),Z5692,(R u75 (R Z562 u67 67) 75),(R u75 (R Z562 u67 67) 75)⟩,⟨(R u32 Z1521 32),(R Z6568 u125 125),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2314,Z7105,Z2314,Z2314⟩,⟨Z3761,Z7602,Z3761,Z3761⟩⟩,⟨⟨(R u75 Z761 75),Z5842,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R (R (R Z1734 u2 2) u33 33) u162 162),(R Z6758 u68 68),(R (R (R Z1734 u2 2) u33 33) u162 162),(R (R (R Z1734 u2 2) u33 33) u162 162)⟩,⟨(R u112 Z2481 112),Z7218,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z4926,(R (R Z7696 u89 89) u125 125),Z4926,Z4926⟩⟩⟩,⟨⟨⟨(R u3 Z150 3),Z5263,(R u3 Z150 3),(R u3 Z150 3)⟩,⟨Z1138,Z6119,Z1138,Z1138⟩,⟨(R u48 Z2032 48),(R (R Z6882 u68 68) u125 125),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z3050 u115 115),(R Z7427 u85 85),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R Z404 u68 68),Z5528,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R Z1358 u89 89),(R Z6402 u85 85),(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2192,(R Z7008 u125 125),Z2192,Z2192⟩,⟨Z3399,(R (R Z7514 u89 89) u101 101),Z3399,Z3399⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5730,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1560 96),(R Z6640 u119 119),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2363 48),(R Z7126 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3864,(R Z7622 u125 125),Z3864,Z3864⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5872,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R Z6792 u68 68) u125 125),(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨Z2672,(R Z7236 u85 85),Z2672,Z2672⟩,⟨Z5063,(R Z7715 u89 89),Z5063,Z5063⟩⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z5306,(R (R (R Z268 u2 2) u5 5) u134 134),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨(R (R Z1198 u85 85) u119 119),(R Z6185 u85 85),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u112 Z2076 112),Z6911,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3104,(R Z7445 u101 101),Z3104,Z3104⟩⟩,⟨⟨Z486,Z5564,Z486,Z486⟩,⟨(R u32 Z1420 32),(R (R Z6452 u85 85) u89 89),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u75 Z2235 75),Z7040,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3510,(R Z7539 u101 101),Z3510,Z3510⟩⟩,⟨⟨Z668,Z5766,Z668,Z668⟩,⟨(R u96 Z1606 96),(R (R Z6719 u68 68) u85 85),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2406 48),(R Z7149 u101 101),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z4757,(R Z7646 u85 85),Z4757,Z4757⟩⟩,⟨⟨Z936,(R Z5960 u68 68),Z936,Z936⟩,⟨Z1847,(R Z6811 u68 68),Z1847,Z1847⟩,⟨(R u118 Z2780 118),Z7258,(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z5100,Z7748,Z5100,Z5100⟩⟩⟩,⟨⟨⟨Z297,Z5370,Z297,Z297⟩,⟨(R u96 Z1236 96),(R Z6304 u85 85),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2139,Z6961,Z2139,Z2139⟩,⟨(R Z3184 u54 54),(R Z7470 u119 119),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z508,Z5631,Z508,Z508⟩,⟨Z1466,(R Z6488 u85 85),Z1466,Z1466⟩,⟨(R u112 Z2280 112),Z7082,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3619,(R Z7578 u89 89),Z3619,Z3619⟩⟩,⟨⟨Z714,Z5801,Z714,Z714⟩,⟨(R u96 Z1646 96),(R (R Z6740 u68 68) u101 101),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2456 48),(R Z7194 u101 101),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z4855,(R (R Z7665 u85 85) u101 101),Z4855,Z4855⟩⟩,⟨⟨Z1008,(R Z6008 u68 68),Z1008,Z1008⟩,⟨Z1924,(R (R Z6830 u68 68) u89 89),Z1924,Z1924⟩,⟨Z2958,(R Z7282 u125 125),Z2958,Z2958⟩,⟨Z5145,(R Z7797 u101 101),Z5145,Z5145⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z5211,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z6068,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1991,(R (R Z6856 u68 68) u101 101),Z1991,Z1991⟩,⟨Z3009,Z7414,Z3009,Z3009⟩⟩,⟨⟨(R Z352 u67 67),Z5453,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1330,(R Z6353 u85 85),Z1330,Z1330⟩,⟨Z2177,(R (R Z6988 u89 89) u119 119),Z2177,Z2177⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7500 u125 125),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z586 u11 11),Z5706,(R Z586 u11 11),(R Z586 u11 11)⟩,⟨(R u32 Z1531 32),(R Z6588 u119 119),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2343 u101 101),(R (R Z7110 u85 85) u101 101),(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨Z3826,(R Z7606 u101 101),Z3826,Z3826⟩⟩,⟨⟨Z765,Z5852,Z765,Z765⟩,⟨Z1749,(R Z6779 u68 68),Z1749,Z1749⟩,⟨(R u112 Z2485 112),(R Z7223 u119 119),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z5020,(R (R Z7701 u89 89) u119 119),Z5020,Z5020⟩⟩⟩,⟨⟨⟨Z160,Z5267,Z160,Z160⟩,⟨Z1148,Z6132,Z1148,Z1148⟩,⟨(R u48 Z2045 48),(R Z6890 u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3055,(R Z7432 u85 85),Z3055,Z3055⟩⟩,⟨⟨(R u65 Z441 65),Z5537,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1373,Z6415,Z1373,Z1373⟩,⟨Z2217,(R Z7013 u101 101),Z2217,Z2217⟩,⟨Z3437,(R (R Z7521 u89 89) u125 125),Z3437,Z3437⟩⟩,⟨⟨Z646,Z5744,Z646,Z646⟩,⟨(R u32 Z1577 32),Z6668,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2377 112),Z7130,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3876,(R Z7632 u125 125),Z3876,Z3876⟩⟩,⟨⟨(R (R (R Z904 u2 2) u17 17) u146 146),Z5895,(R (R (R Z904 u2 2) u17 17) u146 146),(R (R (R Z904 u2 2) u17 17) u146 146)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z6796 u68 68),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R Z7240 u89 89) u101 101),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z5067,(R (R (R Z7729 u89 89) u119 119) u125 125),Z5067,Z5067⟩⟩⟩,⟨⟨⟨Z276,Z5322,Z276,Z276⟩,⟨(R u32 Z1203 32),(R Z6202 u101 101),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z6933,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3121,Z7450,Z3121,Z3121⟩⟩,⟨⟨Z495,Z5574,Z495,Z495⟩,⟨(R u32 Z1431 32),(R Z6458 u85 85),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2249 48),(R Z7049 u119 119),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3528,(R Z7548 u119 119),Z3528,Z3528⟩⟩,⟨⟨Z676,Z5774,Z676,Z676⟩,⟨(R u32 Z1627 32),(R Z6724 u68 68),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2410 48),Z7155,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z4773,(R (R Z7651 u85 85) u125 125),Z4773,Z4773⟩⟩,⟨⟨(R u3 Z953 3),(R Z5976 u68 68),(R u3 Z953 3),(R u3 Z953 3)⟩,⟨Z1858,(R Z6816 u68 68),Z1858,Z1858⟩,⟨Z2797,(R Z7264 u125 125),Z2797,Z2797⟩,⟨Z5116,(R Z7770 u101 101),Z5116,Z5116⟩⟩⟩,⟨⟨⟨(R u3 Z305 3),Z5381,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨(R u96 Z1245 96),Z6316,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2144,Z6965,Z2144,Z2144⟩,⟨Z3222,Z7476,Z3222,Z3222⟩⟩,⟨⟨(R u75 Z539 75),Z5649,(R u75 Z539 75),(R u75 Z539 75)⟩,⟨Z1477,(R Z6508 u89 89),Z1477,Z1477⟩,⟨(R u112 Z2287 112),Z7086,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3660,(R (R Z7587 u89 89) u125 125),Z3660,Z3660⟩⟩,⟨⟨Z719,Z5816,Z719,Z719⟩,⟨(R u96 Z1650 96),(R Z6745 u68 68),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2462 48),Z7200,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z4863,(R Z7670 u85 85),Z4863,Z4863⟩⟩,⟨⟨Z1015,(R Z6020 u68 68),Z1015,Z1015⟩,⟨Z1946,(R (R (R Z6835 u68 68) u89 89) u119 119),Z1946,Z1946⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R Z7292 u125 125),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩,⟨Z5156,(R (R Z7802 u101 101) u125 125),Z5156,Z5156⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z5227,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1101,(R Z6088 u119 119),Z1101,Z1101⟩,⟨Z1997,(R (R (R Z6862 u68 68) u101 101) u125 125),Z1997,Z1997⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R Z7419 u119 119),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z357,Z5484,Z357,Z357⟩,⟨Z1349,Z6376,Z1349,Z1349⟩,⟨Z2182,Z6992,Z2182,Z2182⟩,⟨Z3337,(R (R Z7504 u85 85) u101 101),Z3337,Z3337⟩⟩,⟨⟨(R u75 Z594 75),Z5714,(R u75 Z594 75),(R u75 Z594 75)⟩,⟨(R u32 Z1535 32),(R Z6600 u125 125),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R (R Z2347 u101 101) u125 125),(R Z7116 u85 85),(R (R Z2347 u101 101) u125 125),(R (R Z2347 u101 101) u125 125)⟩,⟨Z3830,Z7612,Z3830,Z3830⟩⟩,⟨⟨Z774,Z5864,Z774,Z774⟩,⟨(R (R Z1759 u97 97) u114 114),(R Z6783 u68 68),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨Z2646,(R (R Z7227 u85 85) u89 89),Z2646,Z2646⟩,⟨Z5053,(R (R Z7705 u89 89) u101 101),Z5053,Z5053⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5288,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1163,Z6144,Z1163,Z1163⟩,⟨(R u112 Z2058 112),Z6898,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3068,(R (R Z7436 u89 89) u101 101),Z3068,Z3068⟩⟩,⟨⟨Z459,Z5543,Z459,Z459⟩,⟨Z1395,(R Z6420 u101 101),Z1395,Z1395⟩,⟨(R u75 Z2225 75),(R Z7018 u119 119),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3454,Z7525,Z3454,Z3454⟩⟩,⟨⟨Z652,Z5748,Z652,Z652⟩,⟨(R u32 Z1581 32),(R (R Z6700 u119 119) u125 125),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2387 112),(R Z7137 u101 101),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3880,(R (R Z7636 u85 85) u89 89),Z3880,Z3880⟩⟩,⟨⟨Z920,(R Z5938 u119 119),Z920,Z920⟩,⟨Z1822,(R (R Z6802 u68 68) u119 119),Z1822,Z1822⟩,⟨(R u118 (R u117 Z2763 117) 118),(R Z7245 u89 89),(R u118 (R u117 Z2763 117) 118),(R u118 (R u117 Z2763 117) 118)⟩,⟨Z5071,Z7738,Z5071,Z5071⟩⟩⟩,⟨⟨⟨Z283,Z5336,Z283,Z283⟩,⟨(R u32 Z1215 32),Z6224,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2116,Z6940,Z2116,Z2116⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),Z7454,(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z499,Z5583,Z499,Z499⟩,⟨(R u96 Z1445 96),(R Z6465 u85 85),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2259 48),Z7069,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3566,(R Z7568 u85 85),Z3566,Z3566⟩⟩,⟨⟨Z680,Z5781,Z680,Z680⟩,⟨(R u32 Z1633 32),(R Z6731 u68 68),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2430 112),(R Z7171 u125 125),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z4812,(R (R Z7656 u85 85) u119 119),Z4812,Z4812⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R (R Z5981 u68 68) u85 85),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R Z1868 u68 68),(R (R (R Z6821 u68 68) u85 85) u101 101),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2846,(R Z7269 u101 101),Z2846,Z2846⟩,⟨Z5133,(R Z7778 u119 119),Z5133,Z5133⟩⟩⟩,⟨⟨⟨(R u3 Z318 3),Z5395,(R u3 Z318 3),(R u3 Z318 3)⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z6322,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2158,(R Z6970 u125 125),Z2158,Z2158⟩,⟨Z3235,(R (R Z7485 u119 119) u125 125),Z3235,Z3235⟩⟩,⟨⟨(R u75 Z545 75),Z5658,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨Z1485,(R Z6528 u89 89),Z1485,Z1485⟩,⟨Z2306,(R Z7095 u85 85),Z2306,Z2306⟩,⟨Z3684,Z7591,Z3684,Z3684⟩⟩,⟨⟨Z724,Z5827,Z724,Z724⟩,⟨(R u96 Z1654 96),(R Z6750 u68 68),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2473 112),(R Z7204 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z4888,(R (R (R Z7684 u85 85) u119 119) u125 125),Z4888,Z4888⟩⟩,⟨⟨Z1022,(R (R Z6028 u68 68) u125 125),Z1022,Z1022⟩,⟨Z1963,(R Z6839 u68 68),Z1963,Z1963⟩,⟨Z2984,Z7401,Z2984,Z2984⟩,⟨Z5173,(R (R Z7816 u101 101) u125 125),Z5173,Z5173⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z5258,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R Z1119 u54 54),(R Z6100 u125 125),(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R (R Z2024 u101 101) u119 119),(R (R Z6868 u68 68) u125 125),(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,⟨Z3035,(R (R Z7423 u85 85) u89 89),Z3035,Z3035⟩⟩,⟨⟨Z378,Z5507,Z378,Z378⟩,⟨(R Z1354 u89 89),Z6396,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2186,(R Z7001 u101 101),Z2186,Z2186⟩,⟨Z3393,(R Z7510 u85 85),Z3393,Z3393⟩⟩,⟨⟨Z621,Z5724,Z621,Z621⟩,⟨(R u96 Z1556 96),(R Z6620 u101 101),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2352 48),(R (R Z7120 u89 89) u101 101),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3859,(R Z7617 u125 125),Z3859,Z3859⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5868,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1765,(R Z6787 u68 68),Z1765,Z1765⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R Z7231 u85 85),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,⟨Z5058,(R (R Z7710 u89 89) u101 101),Z5058,Z5058⟩⟩⟩,⟨⟨⟨Z261,Z5298,Z261,Z261⟩,⟨Z1191,Z6164,Z1191,Z1191⟩,⟨(R u112 Z2067 112),(R Z6905 u85 85),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3080,(R Z7441 u89 89),Z3080,Z3080⟩⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z5558,(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨(R Z1408 u89 89),Z6444,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u75 Z2230 75),(R Z7026 u125 125),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3460,(R Z7535 u119 119),Z3460,Z3460⟩⟩,⟨⟨Z664,Z5752,Z664,Z664⟩,⟨(R u96 Z1601 96),(R Z6713 u68 68),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2402 48),(R Z7144 u125 125),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z4734,(R (R (R Z7642 u85 85) u89 89) u125 125),Z4734,Z4734⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R Z5951 u125 125),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1843,(R (R Z6807 u68 68) u89 89),Z1843,Z1843⟩,⟨(R u118 (R u117 Z2770 117) 118),(R Z7249 u101 101),(R u118 (R u117 Z2770 117) 118),(R u118 (R u117 Z2770 117) 118)⟩,⟨Z5083,(R Z7742 u101 101),Z5083,Z5083⟩⟩⟩,⟨⟨⟨Z291,Z5363,Z291,Z291⟩,⟨(R u32 Z1221 32),Z6298,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2134 u97 97) u121 121),Z6946,(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨(R Z3179 u54 54),Z7459,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z504,Z5603,Z504,Z504⟩,⟨(R u96 Z1452 96),(R (R Z6480 u85 85) u119 119),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2273 112),Z7073,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3615,(R Z7572 u85 85),Z3615,Z3615⟩⟩,⟨⟨Z697,Z5786,Z697,Z697⟩,⟨(R u32 Z1642 32),(R (R Z6736 u68 68) u85 85),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2434 112),(R Z7190 u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z4848,(R (R Z7660 u85 85) u101 101),Z4848,Z4848⟩⟩,⟨⟨Z992,(R Z5992 u68 68),Z992,Z992⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R Z6826 u68 68) u85 85),(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R Z2866 u54 54),(R Z7274 u119 119),(R Z2866 u54 54),(R Z2866 u54 54)⟩,⟨Z5140,(R Z7786 u125 125),Z5140,Z5140⟩⟩⟩,⟨⟨⟨Z340,Z5412,Z340,Z340⟩,⟨Z1309,(R Z6334 u119 119),Z1309,Z1309⟩,⟨Z2166,(R Z6976 u85 85),Z2166,Z2166⟩,⟨Z3264,(R Z7489 u85 85),Z3264,Z3264⟩⟩,⟨⟨(R u75 Z554 75),Z5671,(R u75 Z554 75),(R u75 Z554 75)⟩,⟨(R (R Z1515 u89 89) u125 125),(R Z6540 u101 101),(R (R Z1515 u89 89) u125 125),(R (R Z1515 u89 89) u125 125)⟩,⟨Z2310,(R Z7099 u101 101),Z2310,Z2310⟩,⟨Z3716,(R Z7597 u101 101),Z3716,Z3716⟩⟩,⟨⟨(R Z746 u11 11),Z5833,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u96 Z1658 96),(R Z6754 u68 68),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2477 112),(R Z7214 u125 125),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z4904,(R Z7690 u89 89),Z4904,Z4904⟩⟩,⟨⟨Z1037,Z6046,Z1037,Z1037⟩,⟨(R u118 Z1969 118),(R (R Z6844 u68 68) u119 119),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R (R Z2993 u114 114) u121 121),Z7405,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,⟨Z5184,Z7830,Z5184,Z5184⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30485 ok30485)
