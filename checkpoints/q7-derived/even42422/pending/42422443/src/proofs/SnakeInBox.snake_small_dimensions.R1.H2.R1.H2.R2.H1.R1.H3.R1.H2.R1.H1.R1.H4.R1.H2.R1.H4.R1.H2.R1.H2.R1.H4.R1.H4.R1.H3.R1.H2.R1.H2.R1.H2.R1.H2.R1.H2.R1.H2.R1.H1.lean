import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s33455 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17249050817) (lf 1099000915765919782) (lf 57349)) (node (lf 6510092321) (lf 107215269134376) (lf 7969885233938512265236) (lf 6510092321)) (node (lf 127008023109831) (lf 138548666662936) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274535) (lf 8265006136212335362102) (lf 7047274535) (lf 7047274535))) (node (node (lf 83572078723204) (lf 3359035) (lf 122608700489796) (lf 83572078723204)) (node (lf 8633859947400709554314) (lf 1135014320695902262) (lf 127550328799268) (lf 8633859947400709554314)) (node (lf 133605361377491) (lf 8855364982673246896156) (lf 133605361377491) (lf 133605361377491)) (node (lf 7449927759) (lf 138552827412566) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161191059) (lf 3408225) (lf 127558314950736) (lf 14161191059)) (node (lf 11289920815357227327522) (lf 1080987068958376032) (lf 9002956961756329164850) (lf 11289920815357227327522)) (node (lf 66526426882133) (lf 16912449576) (lf 66526426882133) (lf 66526426882133)) (node (lf 139104933028053) (lf 860280996443275272) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1946378251) (lf 837748699420712976) (lf 7969741112153366380552) (lf 1946378251)) (node (lf 68723839311917) (lf 131951059927056) (lf 129749620588624) (lf 68723839311917)) (node (lf 1827035) (lf 8043708252224643252268) (lf 1827035) (lf 1827035)) (node (lf 16846119099) (lf 122606686879780) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1335431) (lf 3178761) (lf 1062954526829281322) (lf 1335431)) (node (lf 1368227) (lf 878301994438541356) (lf 9003056024455457079316) (lf 1368227)) (node (lf 15772278987) (lf 837755296490520604) (lf 15772278987) (lf 15772278987)) (node (lf 13282160193960349040680) (lf 9298113878533520130106) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 13624500363) (lf 3195205) (lf 1098986069003329604) (lf 13624500363)) (node (lf 130304812884139) (lf 954870336271843392) (lf 9002812839971183280166) (lf 130304812884139)) (node (lf 64327135158341) (lf 864785690750451752) (lf 64327135158341) (lf 64327135158341)) (node (lf 62129722695761) (lf 9150548944137946316878) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 86321931657363) (lf 3342697) (lf 1098993770618060882) (lf 86321931657363)) (node (lf 2007229) (lf 6420169578360718196752) (lf 909830484996472892) (lf 2007229)) (node (lf 123709622509721) (lf 1117015860944044072) (lf 123709622509721) (lf 123709622509721)) (node (lf 16712130775) (lf 972852292678778888) (lf 16712130775) (lf 16712130775))) (node (node (lf 33537319477269) (lf 878287699444989976) (lf 8560172030501967134728) (lf 33537319477269)) (node (lf 12953559197) (lf 6420169582758764707864) (lf 12953559197) (lf 12953559197)) (node (lf 1153045214564909216) (lf 9150593961442522431532) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 139105067180221) (lf 12818448420) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 13221568645) (lf 3490077) (lf 1062954527366152242) (lf 13221568645)) (node (lf 127005875364007) (lf 1135001675037114412) (lf 972870983906312228) (lf 127005875364007)) (node (lf 100949364644900102929432590) (lf 8855211860285916020764) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906726091) (lf 8043735284817523802176) (lf 15906726091) (lf 15906726091))) (node (node (lf 1171471) (lf 3490127) (lf 1062958376529264710) (lf 1171471)) (node (lf 855780147877691534) (lf 16107462768) (lf 1098969576328790054) (lf 855780147877691534)) (node (lf 134704470319301) (lf 963865983540641832) (lf 134704470319301) (lf 134704470319301)) (node (lf 7852679219) (lf 8855419057754612645974) (lf 7852679219) (lf 7852679219))) (node (node (lf 3691192343) (lf 3252619) (lf 129749620613212) (lf 3691192343)) (node (lf 2039991) (lf 6715389541134645952528) (lf 891820484533469252) (lf 2039991)) (node (lf 67626072694859) (lf 100067101294636) (lf 67626072694859) (lf 67626072694859)) (node (lf 13872528070710259417176) (lf 860278798225293332) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 778273) (lf 1008913529116033048) (lf 747678904554389524) (lf 778273)) (node (lf 1564847) (lf 6420241640352802766872) (lf 1564847) (lf 1564847)) (node (lf 1990887) (lf 9297996778346138517550) (lf 1990887) (lf 1990887)) (node (lf 974943) (lf 129749620613156) (lf 974943) (lf 974943)))) (node (node (node (lf 13355835527) (lf 3162411) (lf 122608163717180) (lf 13355835527)) (node (lf 7046766601) (lf 1008913530592428078) (lf 1098981670956531748) (lf 7046766601)) (node (lf 1513271052884099088) (lf 9150422815860589019164) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 132507057873069) (lf 117661569302606) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 13892706439) (lf 3539287) (lf 1044946171204460618) (lf 13892706439)) (node (lf 3020234769) (lf 1080980471888609364) (lf 8707709972986590625834) (lf 3020234769)) (node (lf 48934106488855) (lf 1116994970222805032) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007157) (lf 107764958093380) (lf 2007157) (lf 2007157))) (node (node (lf 48929945329673) (lf 3441023) (lf 6936642379230459625480) (lf 48929945329673)) (node (lf 103916399583387) (lf 8264925050528321617936) (lf 9002956972751445442630) (lf 103916399583387)) (node (lf 68725718605909) (lf 7600923344060025405484) (lf 68725718605909) (lf 68725718605909)) (node (lf 8389615731) (lf 1004418175557320724) (lf 8389615731) (lf 8389615731))) (node (node (lf 1237135) (lf 954870333855924252) (lf 8707628896098669903892) (lf 1237135)) (node (lf 1459221260487139394) (lf 7895990173451506008088) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7315693637) (lf 9150539919346505515054) (lf 7315693637) (lf 7315693637)) (node (lf 1827007) (lf 91265841102886) (lf 1827007) (lf 1827007))))) (node (node (node (node (lf 548869) (lf 17248952545) (lf 1004410480452206634) (lf 548869)) (node (lf 15100813469) (lf 119857706909736) (lf 945837291111841812) (lf 15100813469)) (node (lf 1035941177349128326) (lf 9298113859841822457880) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15638257863) (lf 131953610063926) (lf 15638257863) (lf 15638257863))) (node (node (lf 2885804043) (lf 3244349) (lf 972885278027612228) (lf 2885804043)) (node (lf 3020251173) (lf 927848738104918074) (lf 118753430536228) (lf 3020251173)) (node (lf 8043744303020015894674) (lf 8043744272225569259548) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16175194319) (lf 138553095848026) (lf 16175194319) (lf 16175194319))) (node (node (lf 14161436819) (lf 3514795) (lf 134153237332048) (lf 14161436819)) (node (lf 12282388627) (lf 1117024662070427760) (lf 9003074055346641010738) (lf 12282388627)) (node (lf 66526426882073) (lf 1135020364117164072) (lf 66526426882073) (lf 66526426882073)) (node (lf 139104664461525) (lf 882810539452432392) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10537361555) (lf 13087408144) (lf 6936741458422261956616) (lf 10537361555)) (node (lf 11658900736126696767532) (lf 7896161305839299887120) (lf 9002984000946279481426) (lf 11658900736126696767532)) (node (lf 53332555800657) (lf 9298086849239174463532) (lf 53332555800657) (lf 53332555800657)) (node (lf 70926889558077) (lf 122607492284452) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 1597579) (lf 3326217) (lf 882810542271004722) (lf 1597579)) (node (lf 10773348923201055662114) (lf 11544059948) (lf 882796790993436708) (lf 10773348923201055662114)) (node (lf 1663173) (lf 963856087935942684) (lf 1663173) (lf 1663173)) (node (lf 1117024664621465828) (lf 9298167921729048674362) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1286283) (lf 3342661) (lf 1004413780866187334) (lf 1286283)) (node (lf 1433647) (lf 1008913531800387648) (lf 7748479278952925855782) (lf 1433647)) (node (lf 64327672078421) (lf 963864884028997672) (lf 64327672078421) (lf 64327672078421)) (node (lf 7584161873) (lf 8043744303011894837332) (lf 7584161873) (lf 7584161873))) (node (node (lf 14295408787) (lf 3260781) (lf 118753631895640) (lf 14295408787)) (node (lf 1499191) (lf 819734300642836496) (lf 972880879511273532) (lf 1499191)) (node (lf 136903762026649) (lf 1135043453861691432) (lf 136903762026649) (lf 136903762026649)) (node (lf 16577781975) (lf 1044940126038065160) (lf 16577781975) (lf 16577781975))) (node (node (lf 85837127663781805736280084) (lf 783715955561054232) (lf 74772965359624) (lf 85837127663781805736280084)) (node (lf 12684992669) (lf 8264843990133075312664) (lf 12684992669) (lf 12684992669)) (node (lf 876647) (lf 9298276000423524368428) (lf 876647) (lf 876647)) (node (lf 139104664527037) (lf 115455096930340) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1105927) (lf 3440927) (lf 1099000916571226162) (lf 1105927)) (node (lf 1035923583015338118) (lf 864786796906020910) (lf 846774590507466788) (lf 1035923583015338118)) (node (lf 131405532684431) (lf 6862972507520915324956) (lf 131405532684431) (lf 131405532684431)) (node (lf 15772246187) (lf 8043744292016778559552) (lf 15772246187) (lf 15772246187))) (node (node (lf 3154239499) (lf 3260753) (lf 1099000917913403462) (lf 3154239499)) (node (lf 8781505959233624260750) (lf 16913031292) (lf 1098969576328888358) (lf 8781505959233624260750)) (node (lf 119311307415701) (lf 1135002771930857512) (lf 119311307415701) (lf 119311307415701)) (node (lf 8255332403) (lf 9150593984532266614870) (lf 8255332403) (lf 8255332403))) (node (node (lf 10268893319) (lf 3506553) (lf 134148203995228) (lf 10268893319)) (node (lf 1581209) (lf 7600833256674315042832) (lf 107758314192964) (lf 1581209)) (node (lf 104576584825608357357961242) (lf 8264961094718503436332) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712130793) (lf 1004396185324437524) (lf 16712130793) (lf 16712130793))) (node (node (lf 188431) (lf 1135014318682636312) (lf 972858889278357524) (lf 188431)) (node (lf 17248559293) (lf 94568200896536) (lf 17248559293) (lf 17248559293)) (node (lf 1925315) (lf 8265006131814288850990) (lf 1925315) (lf 1925315)) (node (lf 2105583) (lf 134155384815652) (lf 2105583) (lf 2105583)))) (node (node (node (lf 7305658333200028598407) (lf 3506479) (lf 1062952873400983612) (lf 7305658333200028598407)) (node (lf 58827831877675) (lf 1135002774548742190) (lf 1062957271447273508) (lf 58827831877675)) (node (lf 63228026216531) (lf 8855301932278463594524) (lf 63228026216531) (lf 63228026216531)) (node (lf 132507057823917) (lf 136353267253326) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1140973577) (lf 3277145) (lf 1098989367538212938) (lf 1140973577)) (node (lf 7583670289) (lf 1008923975214694486) (lf 1062942977796210730) (lf 7583670289)) (node (lf 103367511432038939215151126) (lf 981890277923356712) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 112434676557187077582389332) (lf 118760074371160) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10330573015638421438472) (lf 1597475) (lf 765686706262540296) (lf 10330573015638421438472)) (node (lf 9224227824150620029098) (lf 6863008529720864587792) (lf 972888576092667978) (lf 9224227824150620029098)) (node (lf 53332555767837) (lf 8265006130714777223212) (lf 53332555767837) (lf 53332555767837)) (node (lf 8255332411) (lf 81370236551188) (lf 8255332411) (lf 8255332411))) (node (node (lf 1826959) (lf 1116999920441557020) (lf 7231970434992514236436) (lf 1826959)) (node (lf 11953940565910645915652) (lf 9297942723055982067736) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6778560549) (lf 9150548926545760272430) (lf 6778560549) (lf 6778560549)) (node (lf 8658067569) (lf 972882534013272102) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162371) (lf 105014769614890) (lf 77978150488493595035746308)) (node (lf 12953329809) (lf 131952334995496) (lf 1098959680724140052) (lf 12953329809)) (node (lf 50033081278475) (lf 8265123213309972791320) (lf 50033081278475) (lf 50033081278475)) (node (lf 16577781927) (lf 9150449853951027707962) (lf 16577781927) (lf 16577781927))) (node (node (lf 1171595) (lf 3375425) (lf 122608700588100) (lf 1171595)) (node (lf 59926403964965) (lf 1080971125435793466) (lf 127550328897572) (lf 59926403964965)) (node (lf 1744981) (lf 8855419025868775440412) (lf 1744981) (lf 1744981)) (node (lf 16040911055) (lf 136355548954736) (lf 16040911055) (lf 16040911055))) (node (node (lf 15944596496389) (lf 3228003) (lf 1004421478253002834) (lf 15944596496389)) (node (lf 8929061901273685835922) (lf 6346364587667236257808) (lf 8560172059089269456956) (lf 8929061901273685835922)) (node (lf 66526963769369) (lf 1117009263874179112) (lf 66526963769369) (lf 66526963769369)) (node (lf 9298276040563618513108) (lf 891787499385962504) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12550627475) (lf 963877532305375248) (lf 7305757404690416893960) (lf 12550627475)) (node (lf 106115557187757) (lf 9298113855443775946768) (lf 1098997064119582808) (lf 106115557187757)) (node (lf 106390194929471084095537232) (lf 9150539918246993887276) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 68726792364093) (lf 107758515421220) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1409359877) (lf 3277077) (lf 97862910869554) (lf 1409359877)) (node (lf 1368103) (lf 963877534184423468) (lf 1044926379994693668) (lf 1368103)) (node (lf 1695823) (lf 1134992876326158364) (lf 1695823) (lf 1695823)) (node (lf 136355549880550) (lf 119859653066816) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 11611119761) (lf 3260743) (lf 945864779774967878) (lf 11611119761)) (node (lf 7449468967) (lf 1135014321366990912) (lf 8707709970787567370278) (lf 7449468967)) (node (lf 64327403610133) (lf 1116987273641295912) (lf 64327403610133) (lf 64327403610133)) (node (lf 1153054011731837160) (lf 8265123246295321624660) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10268876933) (lf 3457393) (lf 1062968272133914712) (lf 10268876933)) (node (lf 11437512784544503480342) (lf 927820693310341136) (lf 1098981670956695612) (lf 11437512784544503480342)) (node (lf 9150593986187843240088) (lf 95669054717996) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 2039929) (lf 1062924286098661384) (lf 2039929) (lf 2039929))) (node (node (lf 10537361557) (lf 10200834072) (lf 945830694713180168) (lf 10537361557)) (node (lf 1564735) (lf 783709901133512728) (lf 1564735) (lf 1564735)) (node (lf 942187) (lf 8855256906177794457646) (lf 942187) (lf 942187)) (node (lf 1153060609606910140) (lf 122610042732580) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 4764803079) (lf 3195173) (lf 1004411581171810364) (lf 4764803079)) (node (lf 22542605918217) (lf 13087653934) (lf 891816085010481188) (lf 22542605918217)) (node (lf 1071978770998018190) (lf 8264925057125391384604) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13429788193594314408036) (lf 8855419045659984740416) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5301985295) (lf 3195219) (lf 945866978798223434) (lf 5301985295)) (node (lf 7583686701) (lf 1008919577168183374) (lf 9002812842170206535722) (lf 7583686701)) (node (lf 972894631594852500) (lf 1116992771199516712) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16443662547) (lf 9298167939321234718810) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429642899) (lf 3375485) (lf 1062977070374420584) (lf 14429642899)) (node (lf 136352328237208) (lf 8264916043329066860560) (lf 9002956971651933814852) (lf 136352328237208)) (node (lf 1126021967331868874) (lf 7084387488397454164012) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16712114409) (lf 882810540257738772) (lf 16712114409) (lf 16712114409))) (node (node (lf 1319063) (lf 878297595318222876) (lf 1098959680723779604) (lf 1319063)) (node (lf 581699) (lf 8855211858086892765208) (lf 581699) (lf 581699)) (node (lf 1597603) (lf 113261375242286) (lf 1597603) (lf 1597603)) (node (lf 2056431) (lf 1004400584578973734) (lf 2056431) (lf 2056431)))) (node (node (node (lf 9740061023700435124228) (lf 3195187) (lf 891820491177246788) (lf 9740061023700435124228)) (node (lf 90068884532266470469812234) (lf 13087719478) (lf 1062958370958917668) (lf 90068884532266470469812234)) (node (lf 102158438020455122562727954) (lf 117658213859356) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980484325) (lf 123159530176596) (lf 16980484325) (lf 16980484325))) (node (node (lf 87970662170760) (lf 3490139) (lf 122609640030288) (lf 87970662170760)) (node (lf 7583834129) (lf 1117010368419266646) (lf 1098971775352143914) (lf 7583834129)) (node (lf 135804116164807) (lf 1135012667535654952) (lf 135804116164807) (lf 135804116164807)) (node (lf 13724936101522781798484) (lf 860268901815189512) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10268876937) (lf 79167521841168) (lf 972852292208590856) (lf 10268876937)) (node (lf 1548349) (lf 8855301925681393827856) (lf 9002983996548232970314) (lf 1548349)) (node (lf 12839366271999406669852) (lf 113261241024556) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16980599027) (lf 1044957719029415956) (lf 16980599027) (lf 16980599027))) (node (node (lf 2214830097) (lf 107213926793256) (lf 7748479269057321205780) (lf 2214830097)) (node (lf 1630279) (lf 9298023787849274884120) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 8855446057362144362542) (lf 16443613413) (lf 16443613413)) (node (lf 8658034785) (lf 122606687322150) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1004421475568648234) (lf 1335429)) (node (lf 303139) (lf 138551552344104) (lf 972858889547218964) (lf 303139)) (node (lf 12175328513094792527882) (lf 9298167903037351002136) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 66527500754985) (lf 138550948364346) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11476787339) (lf 3506497) (lf 1062957277017636932) (lf 11476787339)) (node (lf 7315365933) (lf 12886237248) (lf 1099005860212703268) (lf 7315365933)) (node (lf 48933972369429) (lf 9298239962830412316700) (lf 48933972369429) (lf 48933972369429)) (node (lf 1974385) (lf 9298113889528636407886) (lf 1974385) (lf 1974385))) (node (node (lf 10182981046451145187346) (lf 3178857) (lf 1044950569250971730) (lf 10182981046451145187346)) (node (lf 12685041813) (lf 8855121781696298680336) (lf 891816086486958140) (lf 12685041813)) (node (lf 123709622509781) (lf 1117010363385823272) (lf 123709622509781) (lf 123709622509781)) (node (lf 7986798647) (lf 105012487913480) (lf 7986798647) (lf 7986798647))) (node (node (lf 8043618171440365453450) (lf 1080953530431176720) (lf 8560136001704948105224) (lf 8043618171440365453450)) (node (lf 12685107357) (lf 9150666003643397701648) (lf 12685107357) (lf 12685107357)) (node (lf 106390194929471083827036192) (lf 8265123224305089069100) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 114852675792889672121417788) (lf 122608834625572) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 4630683653) (lf 3424537) (lf 1004421476105519154) (lf 4630683653)) (node (lf 56628540203047) (lf 1080958479508570156) (lf 882798990016725028) (lf 56628540203047)) (node (lf 61028197556295) (lf 7084324429206577840156) (lf 61028197556295) (lf 61028197556295)) (node (lf 7315742763) (lf 138551351017536) (lf 7315742763) (lf 7315742763))) (node (node (lf 1286277) (lf 3244363) (lf 122608834805830) (lf 1286277)) (node (lf 96218744414351) (lf 14631067738) (lf 972868784883367974) (lf 96218744414351)) (node (lf 64327135043605) (lf 864786790262095912) (lf 64327135043605) (lf 64327135043605)) (node (lf 140753663541480) (lf 9150593983432754987092) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 14295474325) (lf 3228021) (lf 1098997064119607384) (lf 14295474325)) (node (lf 16577388711) (lf 1080943082922639376) (lf 9002983988851651575868) (lf 16577388711)) (node (lf 67626206978131) (lf 8855220876281263800364) (lf 67626206978131) (lf 67626206978131)) (node (lf 113643749955258445950943320) (lf 1099000913752653832) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12684861589) (lf 963859940656201752) (lf 1044909887320719368) (lf 12684861589)) (node (lf 516143) (lf 1008889885857480728) (lf 516143) (lf 516143)) (node (lf 1990885) (lf 102266258800686) (lf 1990885) (lf 1990885)) (node (lf 1056863) (lf 127556167467044) (lf 1056863) (lf 1056863)))) (node (node (node (lf 10134560903) (lf 3326245) (lf 1004418178241675324) (lf 10134560903)) (node (lf 57727112241161) (lf 963877534318641198) (lf 972880879511109668) (lf 57727112241161)) (node (lf 62127843434513) (lf 7084387479601361141788) (lf 62127843434513) (lf 62127843434513)) (node (lf 13429788191944845590572) (lf 9150666030031676768320) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 13892722831) (lf 3359063) (lf 1004421477716131914) (lf 13892722831)) (node (lf 4362461201) (lf 1135020368882270286) (lf 846770193803214890) (lf 4362461201)) (node (lf 1098997070629994644) (lf 954865381221548072) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 16846315731) (lf 122604673818632) (lf 16846315731) (lf 16846315731))) (node (node (lf 7896026202252887867526) (lf 3539325) (lf 1099008059235991647) (lf 7896026202252887867526)) (node (lf 67623924949035) (lf 6715398548333900709904) (lf 1098986069003305028) (lf 67623924949035)) (node (lf 9224371956382669815962) (lf 8855274919476792344620) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249018073) (lf 1004413777510744084) (lf 17249018073) (lf 17249018073))) (node (node (lf 1269911) (lf 864780749122306076) (lf 9002758786880050085908) (lf 1269911)) (node (lf 1630403) (lf 6862972505321892069400) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 136351119769646) (lf 7852597349) (lf 7852597349)) (node (lf 2023647) (lf 1004410480183771174) (lf 2023647) (lf 2023647)))) (node (node (node (lf 84122371432581) (lf 3359031) (lf 909834883244310596) (lf 84122371432581)) (node (lf 102816082649227) (lf 1008913531129298998) (lf 1098989367538040868) (lf 102816082649227)) (node (lf 118211795902611) (lf 136349911810076) (lf 118211795902611) (lf 118211795902611)) (node (lf 7584211047) (lf 119861129461846) (lf 7584211047) (lf 7584211047))) (node (node (lf 5570453523) (lf 3277149) (lf 6376095824) (lf 5570453523)) (node (lf 1466419) (lf 1080983770423492698) (lf 9002893911361545863218) (lf 1466419)) (node (lf 9076798002144061472918) (lf 14630469672) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664576213) (lf 74773166325768) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14563877001) (lf 774708755769425936) (lf 1098953083654012936) (lf 14563877001)) (node (lf 33539064438813) (lf 116557896908816) (lf 1098993765584617552) (lf 33539064438813)) (node (lf 778331) (lf 123156845821996) (lf 778331) (lf 778331)) (node (lf 16846315739) (lf 1098983322371915796) (lf 16846315739) (lf 16846315739))) (node (node (lf 4362346521) (lf 107214597963816) (lf 7969876226739257507860) (lf 4362346521)) (node (lf 12027664488512300269574) (lf 119856968712216) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1892455) (lf 9298239972726016966702) (lf 1892455) (lf 1892455)) (node (lf 8657838145) (lf 1062954526560845862) (lf 8657838145) (lf 8657838145)))))) (node (node (node (node (node (lf 90117) (lf 17249018097) (lf 860285396771553322) (lf 90117)) (node (lf 10805813401) (lf 1335336) (lf 9002902902068126203924) (lf 10805813401)) (node (lf 118211393151111) (lf 8043735262827291246616) (lf 118211393151111) (lf 118211393151111)) (node (lf 6912794663) (lf 9298023804341949300790) (lf 6912794663) (lf 6912794663))) (node (node (lf 83572548509830) (lf 3391803) (lf 945863686705791044) (lf 83572548509830)) (node (lf 8633913990596238000266) (lf 864793393975787578) (lf 129749620490276) (lf 8633913990596238000266)) (node (lf 120410953375891) (lf 8043735265026314502172) (lf 120410953375891) (lf 120410953375891)) (node (lf 7449731119) (lf 123159932829786) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013723795) (lf 3440993) (lf 129755190755408) (lf 12013723795)) (node (lf 11289920813158002606098) (lf 1117015863829921888) (lf 9002983983354093436978) (lf 11289920813158002606098)) (node (lf 48934106603545) (lf 1008919572671741992) (lf 48934106603545) (lf 48934106603545)) (node (lf 16980582645) (lf 1004400582565707784) (lf 16980582645) (lf 16980582645))) (node (node (lf 3959660571) (lf 837748700024881168) (lf 747672311108517896) (lf 3959660571)) (node (lf 68723839311901) (lf 136349106503696) (lf 134148203970640) (lf 68723839311901)) (node (lf 1827031) (lf 8265069181109560524844) (lf 1827031) (lf 1827031)) (node (lf 9298289549712696230074) (lf 105014769303588) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1597575) (lf 3211529) (lf 1062972119015325738) (lf 1597575)) (node (lf 1400995) (lf 837764099630121004) (lf 9003074038853966594068) (lf 1400995)) (node (lf 129207314800843) (lf 864776894657396764) (lf 129207314800843) (lf 129207314800843)) (node (lf 13282196222757368004648) (lf 8043744288718243676218) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 10537279627) (lf 3227973) (lf 1099000917779185732) (lf 10537279627)) (node (lf 15906218155) (lf 981890282822516800) (lf 7231970444888118886438) (lf 15906218155)) (node (lf 46734814781461) (lf 11543085096) (lf 46734814781461) (lf 46734814781461)) (node (lf 7584194665) (lf 9298122896727891165262) (lf 7584194665) (lf 7584194665))) (node (node (lf 10268876947) (lf 3178861) (lf 1098993765584724050) (lf 10268876947)) (node (lf 2007189) (lf 85771570872336) (lf 8560199080687033729084) (lf 2007189)) (node (lf 136903762043033) (lf 1135030259721961512) (lf 136903762043033) (lf 136903762043033)) (node (lf 16712130743) (lf 1004421473286946824) (lf 16712130743) (lf 16712130743))) (node (node (lf 51129505521685) (lf 107212584583192) (lf 9002902895471056437256) (lf 51129505521685)) (node (lf 16980123837) (lf 7084252369413516525592) (lf 16980123837) (lf 16980123837)) (node (lf 843877) (lf 9298167914032467279916) (lf 843877) (lf 843877)) (node (lf 141304224719085) (lf 6375997476) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1220741) (lf 3522845) (lf 1062972119552196658) (lf 1220741)) (node (lf 127005338427527) (lf 819750800632234030) (lf 93464662720548) (lf 127005338427527)) (node (lf 131405532717255) (lf 9150359765465805717532) (lf 131405532717255) (lf 131405532717255)) (node (lf 15906726059) (lf 8265096213702441074752) (lf 15906726059) (lf 15906726059))) (node (node (lf 1140973575) (lf 3178833) (lf 1062958370959122502) (lf 1140973575)) (node (lf 1071961176664260774) (lf 16107724912) (lf 972868785151868966) (lf 1071961176664260774)) (node (lf 117112149942421) (lf 1008901980485435432) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986896979) (lf 9150566962934502342742) (lf 7986896979) (lf 7986896979))) (node (node (lf 5838675991) (lf 3375481) (lf 129757338239068) (lf 5838675991)) (node (lf 12953510041) (lf 6862963493724590800912) (lf 9002902928456405270596) (lf 12953510041)) (node (lf 50033349713947) (lf 7600878308063751618604) (lf 50033349713947) (lf 50033349713947)) (node (lf 13872528070710125199448) (lf 747678908379611156) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 221207) (lf 1080971123154092056) (lf 765693303332306964) (lf 221207)) (node (lf 1581121) (lf 6715389545532692463640) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 105564793733166) (lf 1892547) (lf 1892547)) (node (lf 115457138689183988937637950) (lf 129757338239012) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 11208417415) (lf 3244331) (lf 1044957721713770556) (lf 11208417415)) (node (lf 1400875) (lf 1080971124630487086) (lf 107757508788260) (lf 1400875)) (node (lf 1513271053890756624) (lf 9297996768450533867548) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16980484331) (lf 119860592590926) (lf 16980484331) (lf 16980484331))) (node (node (lf 13892968591) (lf 3178841) (lf 1044957722653294666) (lf 13892968591)) (node (lf 7583670313) (lf 1117009268907638868) (lf 8707746001783609655338) (lf 7583670313)) (node (lf 65426781003847) (lf 1135009369000722472) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727597867123) (lf 122608834625599) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10330320810210796666888) (lf 3506559) (lf 8559955857719852957704) (lf 10330320810210796666888)) (node (lf 138001394393259) (lf 8855220860888101011472) (lf 9002983994349209714758) (lf 138001394393259)) (node (lf 51133398294557) (lf 7822284272944942678060) (lf 51133398294557) (lf 51133398294557)) (node (lf 8389615723) (lf 972882532805312532) (lf 8389615723) (lf 8389615723))) (node (node (lf 1564823) (lf 963877533110681628) (lf 9002776801278559600660) (lf 1564823)) (node (lf 1459212463387459588) (lf 8264925054926368129048) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7315693605) (lf 9298113871936450363438) (lf 7315693605) (lf 7315693605)) (node (lf 9445859000902036996286) (lf 122606687223846) (lf 9445859000902036996286) (lf 9445859000902036996286))))) (node (node (node (node (lf 90119) (lf 17248952513) (lf 891817740988891178) (lf 90119)) (node (lf 10805780625) (lf 119859854393384) (lf 972858889278717972) (lf 10805780625)) (node (lf 1035945575395639430) (lf 8265105198911463276568) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257831) (lf 105565599039546) (lf 15638257831) (lf 15638257831))) (node (node (lf 5033287691) (lf 3277117) (lf 1004421477313478724) (lf 5033287691)) (node (lf 4094009387) (lf 963877535123947578) (lf 1044953867785797668) (lf 4094009387)) (node (lf 8929188018558074372242) (lf 8265105201110486532124) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175194287) (lf 131956428636256) (lf 16175194287) (lf 16175194287))) (node (node (lf 7748434236364146507923) (lf 3539297) (lf 134148203995216) (lf 7748434236364146507923)) (node (lf 12550824083) (lf 1135039060579942512) (lf 7305793462074738245692) (lf 12550824083)) (node (lf 66526963769429) (lf 963886874261880872) (lf 66526963769429) (lf 66526963769429)) (node (lf 16980549861) (lf 882780300131205128) (lf 16980549861) (lf 16980549861))) (node (node (lf 10537361547) (lf 927831143100301328) (lf 8707628889501600137224) (lf 10537361547)) (node (lf 11658900734477227884572) (lf 8043735258429244735504) (lf 1098993765584699474) (lf 11658900734477227884572)) (node (lf 70925010313305) (lf 8043735273822407524396) (lf 70925010313305) (lf 70925010313305)) (node (lf 68727329366109) (lf 105015977410596) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1597587) (lf 3178773) (lf 1004410480989077554) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 13087637548) (lf 91264834125860) (lf 88255274378863047984037892)) (node (lf 1941707) (lf 1008892084880736284) (lf 1941707) (lf 1941707)) (node (lf 1117024664621465828) (lf 113262583201856) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1417355) (lf 3162439) (lf 108864469598278) (lf 1417355)) (node (lf 3154468903) (lf 1080971125838446656) (lf 7969840207837843128358) (lf 3154468903)) (node (lf 51133264076821) (lf 981879282806915112) (lf 51133264076821) (lf 51133264076821)) (node (lf 111225898279995991999184976) (lf 8265105231896812109908) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 86321931657349) (lf 3309933) (lf 122610042765400) (lf 86321931657349)) (node (lf 30239992635415) (lf 837748699420753936) (lf 103360267681852) (lf 30239992635415)) (node (lf 136904298930329) (lf 6715398563727063498796) (lf 136904298930329) (lf 136904298930329)) (node (lf 16577781943) (lf 1044909887320743944) (lf 16577781943) (lf 16577781943))) (node (node (lf 10478164998020239958042) (lf 878297595049787416) (lf 1044909887320621064) (lf 10478164998020239958042)) (node (lf 16980091053) (lf 9150287705672744402968) (lf 16980091053) (lf 16980091053)) (node (lf 942183) (lf 100067235512366) (lf 942183) (lf 942183)) (node (lf 1153060609606975724) (lf 122609640030244) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1006706695) (lf 3490079) (lf 882810542942093372) (lf 1006706695)) (node (lf 1035927981061849222) (lf 864786790463569966) (lf 1062947375842476068) (lf 1035927981061849222)) (node (lf 1071978770998051014) (lf 95667980976156) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1941613) (lf 8265105220901695832128) (lf 1941613) (lf 1941613))) (node (node (lf 5301723147) (lf 3293521) (lf 111063492853834) (lf 5301723147)) (node (lf 3154485289) (lf 954876383787122766) (lf 8707908129171172032550) (lf 3154485289)) (node (lf 134704738771093) (lf 12214255656) (lf 134704738771093) (lf 134704738771093)) (node (lf 7718199347) (lf 9298167937122211463254) (lf 7718199347) (lf 7718199347))) (node (node (lf 12282175639) (lf 3539321) (lf 134155384815708) (lf 12282175639)) (node (lf 2040001) (lf 7822194185559232315408) (lf 1098986069003206724) (lf 2040001)) (node (lf 104576584825608357357895706) (lf 8855256905078282829868) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712130777) (lf 1004400583371014164) (lf 16712130777) (lf 16712130777))) (node (node (lf 778263) (lf 89620666974236) (lf 81370034765844) (lf 778263)) (node (lf 1153027620231151776) (lf 7822194189957278826520) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1925283) (lf 8855301942174068244526) (lf 1925283) (lf 1925283)) (node (lf 2105567) (lf 860280998456541222) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1122313) (lf 3244337) (lf 1062972120223285308) (lf 1122313)) (node (lf 90067113590792198824411146) (lf 1135014320159031342) (lf 1098986069003108388) (lf 90067113590792198824411146)) (node (lf 102158438020456222141603906) (lf 9150449837458353291292) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16980517101) (lf 138552290541646) (lf 16980517101) (lf 16980517101))) (node (node (lf 5435957257) (lf 3359067) (lf 1099000918181838922) (lf 5435957257)) (node (lf 4362412049) (lf 1008923977362178134) (lf 9002956957358282653738) (lf 4362412049)) (node (lf 103367511432038939215052822) (lf 1008911876090232872) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13724936103172250681444) (lf 12818571356) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 84122774184073) (lf 116561319460899) (lf 846751500763168776) (lf 84122774184073)) (node (lf 9224227824150620029082) (lf 100065222246416) (lf 1098989367538090058) (lf 9224227824150620029082)) (node (lf 68725987057693) (lf 8855301941074556616748) (lf 68725987057693) (lf 68725987057693)) (node (lf 8255266907) (lf 122605479362580) (lf 8255266907) (lf 8255266907))) (node (node (lf 8191210140627507527822) (lf 1134996726765027356) (lf 7305757411287486660628) (lf 8191210140627507527822)) (node (lf 15369674949) (lf 105563317338136) (lf 15369674949) (lf 15369674949)) (node (lf 15906709733) (lf 8265123225404600696878) (lf 15906709733) (lf 15906709733)) (node (lf 8658067553) (lf 972868785353195558) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 93464864358442) (lf 1106053)) (node (lf 15100813457) (lf 131954482479144) (lf 7969939277134040809492) (lf 15100813457)) (node (lf 58829174300683) (lf 9150566928849641881624) (lf 58829174300683) (lf 58829174300683)) (node (lf 15503777959) (lf 9298023806540972556346) (lf 15503777959) (lf 15503777959))) (node (node (lf 1269899) (lf 3408193) (lf 1044942878508122180) (lf 1269899)) (node (lf 59927477723179) (lf 1116999922454822970) (lf 129749620588580) (lf 59927477723179)) (node (lf 51133264076883) (lf 9298140883638609985564) (lf 51133264076883) (lf 51133264076883)) (node (lf 16040911023) (lf 138554572243056) (lf 16040911023) (lf 16040911023))) (node (node (lf 46731190542357) (lf 3260771) (lf 115455097012306) (lf 46731190542357)) (node (lf 1548467) (lf 6420151563962208682000) (lf 8707746011679214305340) (lf 1548467)) (node (lf 12691900407449987498068) (lf 1135023662652096552) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 2023543) (lf 1004411577682149384) (lf 2023543) (lf 2023543))) (node (node (lf 14698111123) (lf 981891930814890000) (lf 846751502105542664) (lf 14698111123)) (node (lf 106115557187741) (lf 8855401004873196158992) (lf 9003074076237361938520) (lf 106115557187741)) (node (lf 106389051217826615441096736) (lf 9298113870836938735660) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 114852675792889672658419804) (lf 122608700391460) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 2483101701) (lf 3293461) (lf 122607492530226) (lf 2483101701)) (node (lf 30239724216359) (lf 981891932693938220) (lf 1062940778772611108) (lf 30239724216359)) (node (lf 44535523139655) (lf 6420241642551826022428) (lf 44535523139655) (lf 44535523139655)) (node (lf 136355549880548) (lf 123158187999296) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 1286289) (lf 3342663) (lf 1004418178912763974) (lf 1286289)) (node (lf 25841409253391) (lf 13826023502) (lf 9002857875967457067046) (lf 25841409253391)) (node (lf 64327672045637) (lf 1135001672419213352) (lf 64327672045637) (lf 64327672045637)) (node (lf 1153054011731837160) (lf 9150566961834990714964) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 117108257235077) (lf 3482023) (lf 1062968266563772504) (lf 117108257235077)) (node (lf 12282388647) (lf 963849490866176016) (lf 945859282015502396) (lf 12282388647)) (node (lf 1117015867454570648) (lf 7822203208151649861676) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 66528440393833) (lf 1062972116733624328) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12684861595) (lf 13087473688) (lf 9002956938666584981512) (lf 12684861595)) (node (lf 532543) (lf 837753097467265048) (lf 532543) (lf 532543)) (node (lf 106994141370981130044981282) (lf 9150404811357684154414) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1139548161054703804) (lf 12818546724) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 2617368583) (lf 3227941) (lf 909832140706365500) (lf 2617368583)) (node (lf 57727112241189) (lf 927848737299611694) (lf 909830483788398628) (lf 57727112241189)) (node (lf 8781650092016033906830) (lf 8855220867485170778140) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 110016824881924623630630956) (lf 9298140903429819285568) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 9731956875) (lf 3227987) (lf 1004418179181199434) (lf 9731956875)) (node (lf 4362461225) (lf 1008919579315667022) (lf 7231970447087142141994) (lf 4362461225)) (node (lf 1098997070630109332) (lf 1135007169977434152) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16443662515) (lf 9298239996915272777818) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282159239) (lf 3391869) (lf 1099005865245966440) (lf 12282159239)) (node (lf 1531963) (lf 8855211853688846254096) (lf 972885277826285636) (lf 1531963)) (node (lf 999919527894007962) (lf 102266124582956) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 16712114393) (lf 882786897200971796) (lf 16712114393) (lf 16712114393))) (node (node (lf 1319055) (lf 878301993364799516) (lf 6936723450620822208532) (lf 1319055)) (node (lf 614467) (lf 9150359763266782461976) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 117659421818926) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2056415) (lf 860290894061338662) (lf 2056415) (lf 2056415)))) (node (node (node (lf 9740061028098481635332) (lf 3227955) (lf 891820484734795844) (lf 9740061028098481635332)) (node (lf 102816082665643) (lf 927848737836482614) (lf 1098987168514752548) (lf 102816082665643)) (node (lf 102158438020456222074355730) (lf 119857237147676) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980484269) (lf 131955623329876) (lf 16980484269) (lf 16980484269))) (node (node (lf 1204243) (lf 3539291) (lf 118753631862864) (lf 1204243)) (node (lf 11216124835161132335144) (lf 1135024766928781398) (lf 846774592655032370) (lf 11216124835161132335144)) (node (lf 9076798002144061571270) (lf 13825065000) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13724936103172250566740) (lf 666607518017028104) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 119307280490633) (lf 89619861667856) (lf 74772964999176) (lf 119307280490633)) (node (lf 35738222026797) (lf 9150449830861283524624) (lf 1098989367538188362) (lf 35738222026797)) (node (lf 12839492374438441861148) (lf 116559775957036) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16980599019) (lf 1062954525352886292) (lf 16980599019) (lf 16980599019))) (node (node (lf 4362346525) (lf 95668450738216) (lf 846758099980615700) (lf 4362346525)) (node (lf 56630687948871) (lf 113259898847256) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906676933) (lf 9150593962542034059310) (lf 15906676933) (lf 15906676933)) (node (lf 8658034753) (lf 1044940128051331110) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 1597573) (lf 3293443) (lf 122606955757610) (lf 1597573)) (node (lf 319523) (lf 783720904101576748) (lf 8560262109091584475156) (lf 319523)) (node (lf 12175328519691862294538) (lf 774704900767809564) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 66528037642281) (lf 8855364999165921312826) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13624270987) (lf 3522881) (lf 1062957271447494724) (lf 13624270987)) (node (lf 59927477723173) (lf 13087801408) (lf 1099008059235991588) (lf 59927477723173)) (node (lf 51132995625029) (lf 783720896249823272) (lf 51132995625029) (lf 51132995625029)) (node (lf 62129856913489) (lf 8043744299713359953998) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10182981044251920580612) (lf 3211625) (lf 1044957723190165586) (lf 10182981044251920580612)) (node (lf 16443220147) (lf 9297843639466133225488) (lf 8560181066288524214332) (lf 16443220147)) (node (lf 136903762043093) (lf 1080983764853276712) (lf 136903762043093) (lf 136903762043093)) (node (lf 7986667575) (lf 74773166686216) (lf 7986667575) (lf 7986667575))) (node (node (lf 1286173) (lf 1080971122617221136) (lf 8707709954294892953608) (lf 1286173)) (node (lf 16980091067) (lf 9298239956233342550032) (lf 16980091067) (lf 16980091067)) (node (lf 140752589668568) (lf 8855419034664868462636) (lf 140752589668568) (lf 140752589668568)) (node (lf 114852675792886373586534460) (lf 111063492804644) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 4630814725) (lf 3490073) (lf 97862910967858) (lf 4630814725)) (node (lf 88859811120685952419553314) (lf 1080971124496269356) (lf 891806189405683748) (lf 88859811120685952419553314)) (node (lf 43435743043599) (lf 94568469331996) (lf 43435743043599) (lf 43435743043599)) (node (lf 7181262891) (lf 7896134310629814681664) (lf 7181262891) (lf 7181262891))) (node (node (lf 1417349) (lf 3260747) (lf 1044943978019749958) (lf 1417349)) (node (lf 131403384971431) (lf 14631329882) (lf 91265639776294) (lf 131403384971431)) (node (lf 119311307530437) (lf 11677319208) (lf 119311307530437) (lf 119311307530437)) (node (lf 140753663525096) (lf 9298167936022699835476) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 14295408773) (lf 3277173) (lf 1099000919121363032) (lf 14295408773)) (node (lf 9076653868811560468630) (lf 1116971880478474256) (lf 1062952873400959036) (lf 9076653868811560468630)) (node (lf 51133398278171) (lf 9150368781461153497132) (lf 51133398278171) (lf 51133398278171)) (node (lf 13872528070710259515496) (lf 105013292859412) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 846764701413228692) (lf 963877532842246168) (lf 1098953083654471688) (lf 846764701413228692)) (node (lf 1581247) (lf 1080947480969150488) (lf 1581247) (lf 1581247)) (node (lf 1876163) (lf 7822257252446690033710) (lf 1876163) (lf 1876163)) (node (lf 1056831) (lf 127550328922148) (lf 1056831) (lf 1056831)))) (node (node (node (lf 11208302727) (lf 3162407) (lf 972882535489667132) (lf 11208302727)) (node (lf 2751766537) (lf 981891932828155950) (lf 103360267517988) (lf 2751766537)) (node (lf 62128917192721) (lf 102265050841116) (lf 62128917192721) (lf 62128917192721)) (node (lf 13429788193594314358828) (lf 9298239982621621616704) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 11745222795) (lf 3408215) (lf 111057050501194) (lf 11745222795)) (node (lf 7583834159) (lf 963886881576763476) (lf 7969840210036866383914) (lf 7583834159)) (node (lf 1761367) (lf 981886979388424232) (lf 1761367) (lf 1761367)) (node (lf 16846315699) (lf 12818571300) (lf 16846315699) (lf 16846315699))) (node (node (lf 1253401) (lf 3359103) (lf 1099008066416705644) (lf 1253401)) (node (lf 94905178124558541550665754) (lf 7084333429808762830864) (lf 9003074065242245660740) (lf 94905178124558541550665754)) (node (lf 53332555817045) (lf 9150422824656682041388) (lf 53332555817045) (lf 53332555817045)) (node (lf 16712016089) (lf 81370236452884) (lf 16712016089) (lf 16712016089))) (node (node (lf 1269903) (lf 10940022812) (lf 6936741465019331723284) (lf 1269903)) (node (lf 1663171) (lf 7084333434206809341976) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 138550143057966) (lf 7047258181) (lf 7047258181)) (node (lf 2023615) (lf 1004411579695415334) (lf 2023615) (lf 2023615)))) (node (node (node (lf 684626317392527492) (lf 3424567) (lf 1004413780731969604) (lf 684626317392527492)) (node (lf 129205167055019) (lf 1080963977066709046) (lf 115454224498724) (lf 129205167055019)) (node (lf 133605361361107) (lf 138548935098396) (lf 133605361361107) (lf 133605361361107)) (node (lf 7584211023) (lf 123159664394326) (lf 7584211023) (lf 7584211023))) (node (node (lf 10134659219) (lf 3293533) (lf 14966030416) (lf 10134659219)) (node (lf 32439284424723) (lf 1117012567442522202) (lf 9002902918560800620594) (lf 32439284424723)) (node (lf 9076798001593970114710) (lf 15033172008) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549875) (lf 122604673597448) (lf 16980549875) (lf 16980549875))) (node (node (lf 7969714099905612644488) (lf 878296495001272336) (lf 6936723444023752441864) (lf 7969714099905612644488)) (node (lf 68723570860077) (lf 117657408552976) (lf 118753430536272) (lf 68723570860077)) (node (lf 778327) (lf 131952938975276) (lf 778327) (lf 778327)) (node (lf 16846315707) (lf 1098959680724262932) (lf 16846315707) (lf 16846315707))) (node (node (lf 6509830169) (lf 102265520603176) (lf 882786896999645204) (lf 6509830169)) (node (lf 12027736546106338197510) (lf 123155503644696) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449944167) (lf 9298276001523035996206) (lf 7449944167) (lf 7449944167)) (node (lf 17249050873) (lf 1062972118746890278) (lf 17249050873) (lf 17249050873)))))) (node (node (node (node (node (lf 155653) (lf 17249018081) (lf 860290894329774122) (lf 155653)) (node (lf 10805813393) (lf 1597480) (lf 7969903248337021779988) (lf 10805813393)) (node (lf 1035945575865442498) (lf 8265096191712208519192) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040927463) (lf 113261912113206) (lf 16040927463) (lf 16040927463))) (node (node (lf 83572548509828) (lf 3506491) (lf 945863680263340100) (lf 83572548509828)) (node (lf 8633913991695749628042) (lf 12483584058) (lf 134148203872292) (lf 8633913991695749628042)) (node (lf 133605092909203) (lf 8265096193911231774748) (lf 133605092909203) (lf 133605092909203)) (node (lf 16175194347) (lf 131956025983066) (lf 16175194347) (lf 16175194347))) (node (node (lf 14161207443) (lf 3473761) (lf 129749620613200) (lf 14161207443)) (node (lf 11289920815357025861650) (lf 1117015865977405536) (lf 1098976173398655026) (lf 11289920815357025861650)) (node (lf 66526963769431) (lf 1080977167783411752) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712114405) (lf 846751503112175624) (lf 16712114405) (lf 16712114405))) (node (node (lf 6107144219) (lf 864780748316999696) (lf 8560036922513145774088) (lf 6107144219)) (node (lf 68723570745373) (lf 138548129792016) (lf 1099008059235991632) (lf 68723570745373)) (node (lf 1827023) (lf 8855364991469339918380) (lf 1827023) (lf 1827023)) (node (lf 2072701) (lf 122606955348004) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1204363) (lf 3260681) (lf 1098983323848310826) (lf 1204363)) (node (lf 1466531) (lf 878304193461829676) (lf 765703198936973348) (lf 1466531)) (node (lf 8634058124478159274122) (lf 10469310492) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136905372803303) (lf 8265105217603160948794) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1187979) (lf 3260741) (lf 909835989198389318) (lf 1187979)) (node (lf 15906349229) (lf 981891934036115520) (lf 7453331373773036159014) (lf 15906349229)) (node (lf 64327135158293) (lf 927836086473162792) (lf 64327135158293) (lf 64327135158293)) (node (lf 8657969261) (lf 8265123242996786741326) (lf 8657969261) (lf 8657969261))) (node (node (lf 117108257235091) (lf 3195245) (lf 1099000918718709842) (lf 117108257235091)) (node (lf 16443220117) (lf 774698303698042896) (lf 8707773033276978577468) (lf 16443220117)) (node (lf 136904298930389) (lf 1117024657037197352) (lf 136904298930389) (lf 136904298930389)) (node (lf 16577880279) (lf 74773166784520) (lf 16577880279) (lf 16577880279))) (node (node (lf 51131384569877) (lf 774708756306296856) (lf 9002920909869565952008) (lf 51131384569877)) (node (lf 139101174472877) (lf 7822122132363240767512) (lf 139101174472877) (lf 139101174472877)) (node (lf 876645) (lf 9150666019036560490540) (lf 876645) (lf 876645)) (node (lf 141304224719037) (lf 14965932068) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1613957) (lf 3359007) (lf 1098983324385181746) (lf 1613957)) (node (lf 819750800901554310) (lf 878301994572759086) (lf 1044928579017981988) (lf 819750800901554310)) (node (lf 113813078204559) (lf 9297933718055750565916) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943787) (lf 9150539929242110165056) (lf 16040943787) (lf 16040943787))) (node (node (lf 3154255887) (lf 3211601) (lf 1062972120894373958) (lf 3154255887)) (node (lf 1071961176664260750) (lf 16644595832) (lf 8560262118987189125158) (lf 1071961176664260750)) (node (lf 134704470319253) (lf 1080959575597105192) (lf 134704470319253) (lf 134704470319253)) (node (lf 7986896947) (lf 9298140915524447191126) (lf 7986896947) (lf 7986896947))) (node (node (lf 5838921751) (lf 3424633) (lf 134148203970623) (lf 5838921751)) (node (lf 16711688375) (lf 7084324422609508073488) (lf 909834883042984004) (lf 16711688375)) (node (lf 67626072629275) (lf 7822239236948668891180) (lf 67626072629275) (lf 67626072629275)) (node (lf 136905775554793) (lf 1004393986301149204) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 221199) (lf 1116982327987077144) (lf 846758097832935444) (lf 221199)) (node (lf 11806492703664705601568) (lf 6862963498122637312024) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1892515) (lf 7822284274044454305838) (lf 1892515) (lf 1892515)) (node (lf 2105595) (lf 134153237332004) (lf 2105595) (lf 2105595)))) (node (node (node (lf 13355901063) (lf 3326251) (lf 1062952873400721468) (lf 13355901063)) (node (lf 32438747504683) (lf 1116988376039227438) (lf 972885277557686308) (lf 32438747504683)) (node (lf 1728595) (lf 105563585773596) (lf 1728595) (lf 1728595)) (node (lf 139104396091621) (lf 123159127523406) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7600842263877932630150) (lf 3211609) (lf 1062960569982378058) (lf 7600842263877932630150)) (node (lf 4362444817) (lf 1135023667417153620) (lf 9002893906963499352106) (lf 4362444817)) (node (lf 47834326425623) (lf 12885426216) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727597867109) (lf 122609640030271) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10330573015638421454868) (lf 3539327) (lf 9002677715489687502856) (lf 10330573015638421454868)) (node (lf 102816351084699) (lf 9150368766067990708240) (lf 1098987168514932806) (lf 102816351084699)) (node (lf 68725718605853) (lf 7896071249239915102252) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615707) (lf 1004421474092253204) (lf 8389615707) (lf 8389615707))) (node (node (lf 1826967) (lf 981891931620196380) (lf 7748434233061047418900) (lf 1826967)) (node (lf 1459221259480481796) (lf 8855220865286147522584) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7852564549) (lf 8043744282121173909550) (lf 7852564549) (lf 7852564549)) (node (lf 2105473) (lf 945860936248999974) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 155655) (lf 17248821441) (lf 1004411579963850794) (lf 155655)) (node (lf 12953329817) (lf 123156241842216) (lf 81370035126292) (lf 12953329817)) (node (lf 8486466157489704943750) (lf 9150548914451132366872) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911047) (lf 7822284280641524072506) (lf 16040911047) (lf 16040911047))) (node (node (lf 2885902347) (lf 3326269) (lf 107764958068804) (lf 2885902347)) (node (lf 7315234859) (lf 981891933633462330) (lf 1062968266563715108) (lf 7315234859)) (node (lf 8929206032956583854226) (lf 9298122869240100470812) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16040943823) (lf 136354475212896) (lf 16040943823) (lf 16040943823))) (node (node (lf 1220629) (lf 3162467) (lf 134155384815696) (lf 1220629)) (node (lf 16308986035) (lf 1135043458626453624) (lf 882808886426894396) (lf 16308986035)) (node (lf 53332287332377) (lf 981901273039798312) (lf 53332287332377) (lf 53332287332377)) (node (lf 16980549845) (lf 1004410478170505224) (lf 16980549845) (lf 16980549845))) (node (node (lf 12550643867) (lf 927848735286345744) (lf 9002812823478508863496) (lf 12550643867)) (node (lf 11658900736126696652828) (lf 8265096187314162008080) (lf 9003074072938827055186) (lf 11658900736126696652828)) (node (lf 53332555800609) (lf 8265096202707324796972) (lf 53332555800609) (lf 53332555800609)) (node (lf 68727329366077) (lf 122608163455012) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 7158066364012550996100) (lf 3195157) (lf 1004411580500721714) (lf 7158066364012550996100)) (node (lf 10773348921001831055364) (lf 954870334929666092) (lf 972868784883023908) (lf 10773348921001831055364)) (node (lf 1941701) (lf 1080949679992406044) (lf 1941701) (lf 1941701)) (node (lf 131957033582820) (lf 116561118134336) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 10537279621) (lf 3211591) (lf 108858027147334) (lf 10537279621)) (node (lf 3154468879) (lf 1135012670153392192) (lf 846767995585265702) (lf 3154468879)) (node (lf 64327403610181) (lf 1008900880973791272) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507192107241) (lf 9150548947436481200212) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10537345173) (lf 3342701) (lf 1044953867785855064) (lf 10537345173)) (node (lf 65424633258023) (lf 864770297587630096) (lf 1044938474622943292) (lf 65424633258023)) (node (lf 1117015867454570708) (lf 6862972516317008347180) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 16577650871) (lf 1044957718224109576) (lf 16577650871) (lf 16577650871))) (node (node (lf 10478164998020038606868) (lf 878301993096364056) (lf 1062924286098538504) (lf 10478164998020038606868)) (node (lf 16980091037) (lf 9297861658262689251352) (lf 16980091037) (lf 16980091037)) (node (lf 843843) (lf 7822239238048180518958) (lf 843843) (lf 843843)) (node (lf 9445872513900345131196) (lf 118760074313764) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1543577607) (lf 3522847) (lf 882808887433527356) (lf 1543577607)) (node (lf 8486322024707295297670) (lf 878307492130979886) (lf 1098976173398310948) (lf 8486322024707295297670)) (node (lf 999912930287337614) (lf 7822203199355556839452) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68727060930667) (lf 8855401031261475225664) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 3154239495) (lf 3342673) (lf 111057050402890) (lf 3154239495)) (node (lf 4362461229) (lf 963883583041880142) (lf 9003074048749571244070) (lf 4362461229)) (node (lf 134704470204565) (lf 1008906378532012072) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577896691) (lf 8855446081551400173658) (lf 16577896691) (lf 16577896691))) (node (node (lf 14429659287) (lf 3187075) (lf 1062977068226936936) (lf 14429659287)) (node (lf 2039961) (lf 7895981161854204739600) (lf 7969939303522319876164) (lf 2039961)) (node (lf 120410684874907) (lf 9150404810258172526636) (lf 120410684874907) (lf 120410684874907)) (node (lf 141303956283625) (lf 846758098034458644) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 86441664369572614215221262) (lf 107212853018652) (lf 1044916484390027284) (lf 86441664369572614215221262)) (node (lf 1597507) (lf 7895981166252251250712) (lf 1597507) (lf 1597507)) (node (lf 1990851) (lf 9150449847353957941294) (lf 1990851) (lf 1990851)) (node (lf 2105535) (lf 1004396186532397094) (lf 2105535) (lf 2105535)))) (node (node (node (lf 22541666230281) (lf 3326257) (lf 1098981670956818492) (lf 22541666230281)) (node (lf 90068884532267570048622626) (lf 878304194132918326) (lf 108857020432420) (lf 90068884532267570048622626)) (node (lf 102157552558725185994768402) (lf 113260167282716) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 139104396091565) (lf 117661971955796) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9731956873) (lf 3391835) (lf 115461539381328) (lf 9731956873)) (node (lf 7583834153) (lf 1080981571400237142) (lf 8707836073776157229098) (lf 7583834153)) (node (lf 119311441748167) (lf 1080969471201902632) (lf 119311441748167) (lf 119311441748167)) (node (lf 13724936103172250681428) (lf 127558314950719) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 10268893321) (lf 878285499884830736) (lf 882780298319003656) (lf 10268893321)) (node (lf 9224227824150619963546) (lf 7600896307069098344464) (lf 945866978596896842) (lf 9224227824150619963546)) (node (lf 68725718556701) (lf 9150449846254446313516) (lf 68725718556701) (lf 68725718556701)) (node (lf 8255266875) (lf 1044940126843371540) (lf 8255266875) (lf 8255266875))) (node (node (lf 1318945) (lf 1135014318951071772) (lf 7453331363877431509012) (lf 1318945)) (node (lf 14295801989) (lf 8265006119719660945432) (lf 14295801989) (lf 14295801989)) (node (lf 16443580645) (lf 9150566940944269787182) (lf 16443580645) (lf 16443580645)) (node (lf 8658067521) (lf 1004421475300212774) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 122606955659306) (lf 1138821)) (node (lf 15101075617) (lf 136352529055784) (lf 945837291782946836) (lf 15101075617)) (node (lf 12175328519692063694914) (lf 9298140881439586730008) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 9076870068535266164902) (lf 119859250413626) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1400971) (lf 3440961) (lf 1044942872669577284) (lf 1400971)) (node (lf 4094009381) (lf 1135009371618508858) (lf 134148203970596) (lf 4094009381)) (node (lf 48933972369477) (lf 8855446047466539712540) (lf 48933972369477) (lf 48933972369477)) (node (lf 16040714415) (lf 138555109113976) (lf 16040714415) (lf 16040714415))) (node (node (lf 10182728842672787832836) (lf 3309923) (lf 122609640112210) (lf 10182728842672787832836)) (node (lf 1466517) (lf 83572547584016) (lf 7453376421863937851452) (lf 1466517)) (node (lf 12691792317210438565912) (lf 1008923970718318632) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 8121147479) (lf 909832137216704520) (lf 8121147479) (lf 8121147479))) (node (node (lf 12550627467) (lf 1008895936393117712) (lf 7969840191345168711688) (lf 12550627467)) (node (lf 139101174472891) (lf 8265123208911926280208) (lf 1099008059235991644) (lf 139101174472891)) (node (lf 106390194929471084095537184) (lf 8265105209906579554348) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 114852675792889672658419772) (lf 108864469516324) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 4630585349) (lf 3326229) (lf 1004418177570586674) (lf 4630585349)) (node (lf 30239321546759) (lf 1008900885470511148) (lf 1098969576328445988) (lf 30239321546759)) (node (lf 61028331806795) (lf 6715389547731715719196) (lf 61028331806795) (lf 61028331806795)) (node (lf 1925227) (lf 131954281152576) (lf 1925227) (lf 1925227))) (node (node (lf 1417361) (lf 3162443) (lf 1004421477447696454) (lf 1417361)) (node (lf 61026049810471) (lf 14228676692) (lf 7969876236634862157862) (lf 61026049810471)) (node (lf 51132995510293) (lf 819750793317302312) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507124990184) (lf 9298140914424935563348) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 14295441557) (lf 3178869) (lf 1062972122102333528) (lf 14295441557)) (node (lf 12282388631) (lf 981863889644093456) (lf 8707809062073997606972) (lf 12282388631)) (node (lf 1117015867454554264) (lf 7895990184446622285868) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 70926621122665) (lf 1098983321566609416) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10805813397) (lf 927848735823216664) (lf 8560262102494514708488) (lf 10805813397)) (node (lf 516155) (lf 864774695634141208) (lf 516155) (lf 516155)) (node (lf 1892581) (lf 9297978763947629002798) (lf 1892581) (lf 1892581)) (node (lf 1153060609204256956) (lf 6376095780) (lf 1153060609204256956) (lf 1153060609204256956)))) (node (node (node (lf 4765048839) (lf 3260709) (lf 1004413780195098684) (lf 4765048839)) (node (lf 2751782921) (lf 954858784151855150) (lf 103359462211620) (lf 2751782921)) (node (lf 62128917192783) (lf 9150368772665060474908) (lf 62128917192783) (lf 62128917192783)) (node (lf 13429734148749317144620) (lf 8855446067257749012544) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9731956871) (lf 3277139) (lf 972888583004946506) (lf 9731956871)) (node (lf 3154452497) (lf 1080977171206242382) (lf 7305757423382114566186) (lf 3154452497)) (node (lf 9002984002601856041108) (lf 864793387331960872) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577880275) (lf 9298276025712291807322) (lf 16577880275) (lf 16577880275))) (node (node (lf 14429642887) (lf 3416479) (lf 1099005860212703327) (lf 14429642887)) (node (lf 33539064487979) (lf 9150359758868735950864) (lf 8560262135479863541828) (lf 33539064487979)) (node (lf 1126021967331868826) (lf 7822257251347178405932) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 141303956185305) (lf 1004410478975811604) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1564833) (lf 837759151358033948) (lf 747678907372978196) (lf 1564833)) (node (lf 680003) (lf 9297933715856727310360) (lf 680003) (lf 680003)) (node (lf 1876069) (lf 123156980039726) (lf 1876069) (lf 1876069)) (node (lf 2056383) (lf 1004406082137194534) (lf 2056383) (lf 2056383)))) (node (node (node (lf 9740061028098951421956) (lf 3309875) (lf 1004411581708681284) (lf 9740061028098951421956)) (node (lf 96218878664843) (lf 954870335600754742) (lf 972888576092618788) (lf 96218878664843)) (node (lf 120410953392339) (lf 123155772080156) (lf 120410953392339) (lf 120410953392339)) (node (lf 9298240007368016167084) (lf 136353669906516) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 3422724115) (lf 3178845) (lf 122610042732624) (lf 3422724115)) (node (lf 11216124825265393434640) (lf 1008926174237950042) (lf 8707709977384637136946) (lf 11216124825265393434640)) (node (lf 8191327264458147414166) (lf 14227767336) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104933028083) (lf 1004384089891045384) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14563877013) (lf 79169333821456) (lf 1044909887320260616) (lf 14563877013)) (node (lf 35738222026781) (lf 9298023783451228373008) (lf 9003074068540780544074) (lf 35738222026781)) (node (lf 1826911) (lf 117659287601196) (lf 1826911) (lf 1826911)) (node (lf 16980599003) (lf 1062930883168428052) (lf 16980599003) (lf 16980599003))) (node (node (lf 6509830173) (lf 107214061027368) (lf 8707709960891962720276) (lf 6509830173)) (node (lf 47834057990151) (lf 116558433779736) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443547845) (lf 9298167915131978907694) (lf 16443547845) (lf 16443547845)) (node (lf 8657969249) (lf 1044926379995160614) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 1138823) (lf 3326211) (lf 1044940128319766570) (lf 1138823)) (node (lf 352291) (lf 878297596391964716) (lf 9002983966861419020308) (lf 352291)) (node (lf 99740291233317385788735498) (lf 783712100156768284) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13282196226605860044900) (lf 8043735281518988918842) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 11476885643) (lf 3547567) (lf 1062972120760156228) (lf 11476885643)) (node (lf 11068532865973856059428) (lf 954868685058244672) (lf 6936741474914936373286) (lf 11068532865973856059428)) (node (lf 64327672045651) (lf 819749693805658152) (lf 64327672045651) (lf 64327672045651)) (node (lf 7584211049) (lf 8265105228598277226574) (lf 7584211049) (lf 7584211049))) (node (node (lf 10182981046450943836164) (lf 3228009) (lf 1062964968028889170) (lf 10182981046450943836164)) (node (lf 16443138197) (lf 702640709391581200) (lf 8707755018878469062716) (lf 16443138197)) (node (lf 119311441764505) (lf 1135026961187029032) (lf 119311441764505) (lf 119311441764505)) (node (lf 16712130803) (lf 122604673957896) (lf 16712130803) (lf 16712130803))) (node (node (lf 33537051025429) (lf 1116999919636250640) (lf 9002857859474782650376) (lf 33537051025429)) (node (lf 139100906021021) (lf 702645107438092312) (lf 139100906021021) (lf 139100906021021)) (node (lf 123709958062240) (lf 9298140892434703007788) (lf 123709958062240) (lf 123709958062240)) (node (lf 139105067245805) (lf 111057050353700) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1122437) (lf 3375389) (lf 122607492628530) (lf 1122437)) (node (lf 88859811084653856798556166) (lf 1116987276527599660) (lf 909820588183601188) (lf 88859811084653856798556166)) (node (lf 61028197523471) (lf 8043555121041219354652) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040960235) (lf 8043708263219759530048) (lf 16040960235) (lf 16040960235))) (node (node (lf 1417373) (lf 3342667) (lf 1044943972181205062) (lf 1417373)) (node (lf 131403384971407) (lf 15033720928) (lf 1044926379995037734) (lf 131403384971407)) (node (lf 134704738771155) (lf 927837185984806952) (lf 134704738771155) (lf 134704738771155)) (node (lf 1990771) (lf 9298276022413756923988) (lf 1990771) (lf 1990771))) (node (node (lf 7822122132367603810436) (lf 3309941) (lf 127550328922204) (lf 7822122132367603810436)) (node (lf 1581239) (lf 1134986279256391696) (lf 1098981670956793916) (lf 1581239)) (node (lf 67626206978123) (lf 9297942734051098345516) (lf 67626206978123) (lf 67626206978123)) (node (lf 13872528070710259515480) (lf 81370236092436) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 270363) (lf 981891931351760920) (lf 8707908112678497615880) (lf 270363)) (node (lf 1564859) (lf 1116976278524985368) (lf 1564859) (lf 1564859)) (node (lf 1876131) (lf 8264979110216524578862) (lf 1876131) (lf 1876131)) (node (lf 1007735) (lf 127558314950692) (lf 1007735) (lf 1007735)))) (node (node (node (lf 13355786375) (lf 3211559) (lf 1004421476776607804) (lf 13355786375)) (node (lf 7046766629) (lf 1008901984982138926) (lf 1044938474622779428) (lf 7046766629)) (node (lf 1513271053890756686) (lf 7822257242551085383708) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 139104396091627) (lf 9298276011418640646208) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13892706443) (lf 3424599) (lf 122609103241290) (lf 13892706443)) (node (lf 7583686673) (lf 981901280086278228) (lf 846770194608521258) (lf 7583686673)) (node (lf 48934106587207) (lf 1008908577555300392) (lf 48934106587207) (lf 48934106587207)) (node (lf 16309182643) (lf 122606687084582) (lf 16309182643) (lf 16309182643))) (node (node (lf 13745439023113) (lf 3383707) (lf 666607514057605128) (lf 13745439023113)) (node (lf 94905178124558541550600218) (lf 95667175669776) (lf 972886377069412422) (lf 94905178124558541550600218)) (node (lf 68725987057755) (lf 9297996777246626889772) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445854497302812360920) (lf 122605479264276) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1564827) (lf 13087506460) (lf 765693305882492948) (lf 1564827)) (node (lf 1728707) (lf 95667712540696) (lf 1728707) (lf 1728707)) (node (lf 7047258149) (lf 8265069182209072152622) (lf 7047258149) (lf 7047258149)) (node (lf 1958111) (lf 909832139229970470) (lf 1958111) (lf 1958111)))) (node (node (node (lf 684626317392527492) (lf 3506487) (lf 107764957970500) (lf 684626317392527492)) (node (lf 6862972516324592599178) (lf 1080971125167358006) (lf 118753162035236) (lf 6862972516324592599178)) (node (lf 120410819158163) (lf 8043708243428550230044) (lf 120410819158163) (lf 120410819158163)) (node (lf 7584210991) (lf 131955757547606) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403094675) (lf 3318163) (lf 127556167467088) (lf 10403094675)) (node (lf 63225878470707) (lf 1135026965952036954) (lf 9002920932959310135346) (lf 63225878470707)) (node (lf 1777753) (lf 16107044904) (lf 1777753) (lf 1777753)) (node (lf 16443662549) (lf 860278797419986952) (lf 16443662549) (lf 16443662549))) (node (node (lf 1269787) (lf 878297594512916496) (lf 7231871349203642138632) (lf 1269787)) (node (lf 68723570860061) (lf 119856431841296) (lf 1062968266563715152) (lf 68723570860061)) (node (lf 778319) (lf 136350985551916) (lf 778319) (lf 778319)) (node (lf 16846250203) (lf 1099000914557960212) (lf 16846250203) (lf 16846250203))) (node (node (lf 4362346513) (lf 107214866432040) (lf 9002893894868871446548) (lf 4362346513)) (node (lf 12027736550504384708614) (lf 131951596797976) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986815079) (lf 7084387493895012302902) (lf 7986815079) (lf 7986815079)) (node (lf 17249050865) (lf 1098983323579875366) (lf 17249050865) (lf 17249050865)))))) (node (node (node (node (node (lf 286725) (lf 17249018049) (lf 882810541734133802) (lf 286725)) (node (lf 12953329821) (lf 117660831105064) (lf 9002920916466635718676) (lf 12953329821)) (node (lf 963883583311200390) (lf 9150539907251877609496) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16577798375) (lf 123157516910646) (lf 16577798375) (lf 16577798375))) (node (node (lf 1138699) (lf 3522875) (lf 1004418178778546244) (lf 1138699)) (node (lf 1417261) (lf 13087752250) (lf 1098993765584617508) (lf 1417261)) (node (lf 8929206034056162730178) (lf 9298113862040845713436) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16175194343) (lf 136354072559706) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161240211) (lf 3490145) (lf 129757338239056) (lf 14161240211)) (node (lf 12550856883) (lf 1135030264486920288) (lf 9003056040948131495986) (lf 12550856883)) (node (lf 53332287348761) (lf 1117005965339246632) (lf 53332287348761) (lf 53332287348761)) (node (lf 16712114389) (lf 1004406080123928584) (lf 16712114389) (lf 16712114389))) (node (node (lf 6107389979) (lf 878307490117713936) (lf 8707610875103090622472) (lf 6107389979)) (node (lf 11658630518499585654812) (lf 8855364976076177129488) (lf 972892974407680082) (lf 11658630518499585654812)) (node (lf 1843297) (lf 9150512896649229615148) (lf 1843297) (lf 1843297)) (node (lf 70926889558125) (lf 105015306240036) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1335435) (lf 3293449) (lf 1099000916034355242) (lf 1335435)) (node (lf 10773096719422698307588) (lf 864785697394393132) (lf 846767993437601828) (lf 10773096719422698307588)) (node (lf 15906463941) (lf 954848888546983964) (lf 15906463941) (lf 15906463941)) (node (lf 136905372803301) (lf 8265123232001670463546) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11611119755) (lf 3293509) (lf 909835982755938374) (lf 11611119755)) (node (lf 129754989961386) (lf 1008911880586788928) (lf 846767994779959334) (lf 129754989961386)) (node (lf 51133264076869) (lf 954857684640038952) (lf 51133264076869) (lf 51133264076869)) (node (lf 7584194641) (lf 9298140911126400680014) (lf 7584194641) (lf 7584194641))) (node (node (lf 10537312403) (lf 3244397) (lf 118760074346584) (lf 10537312403)) (node (lf 134153036513428) (lf 783705503087001616) (lf 945859281344397372) (lf 134153036513428)) (node (lf 123709622493337) (lf 1135039055815114792) (lf 123709622493337) (lf 123709622493337)) (node (lf 16577880247) (lf 122604674056200) (lf 16577880247) (lf 16577880247))) (node (node (lf 10478164982626875818004) (lf 878296495538143256) (lf 972852292208951304) (lf 10478164982626875818004)) (node (lf 139101174472861) (lf 8043483061248158040088) (lf 139101174472861) (lf 139101174472861)) (node (lf 942181) (lf 9298239971626505338924) (lf 942181) (lf 942181)) (node (lf 141304224653501) (lf 115461539381284) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 13221666949) (lf 3408159) (lf 1098976173398679602) (lf 13221666949)) (node (lf 1035927981531652258) (lf 878304193596047406) (lf 1062942977795899428) (lf 1035927981531652258)) (node (lf 131405532717199) (lf 6715398554930970476572) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846250155) (lf 9298113881832055013440) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301739535) (lf 3244369) (lf 1098987168514957382) (lf 5301739535)) (node (lf 1071961176664227982) (lf 16912769148) (lf 1044926379995136038) (lf 1071961176664227982)) (node (lf 134704738771141) (lf 1116988373152940072) (lf 134704738771141) (lf 134704738771141)) (node (lf 8255332435) (lf 8855446079352376918102) (lf 8255332435) (lf 8255332435))) (node (node (lf 10268893331) (lf 3449251) (lf 134153237332060) (lf 10268893331)) (node (lf 16711606425) (lf 94567664025616) (lf 9002920942854914785348) (lf 16711606425)) (node (lf 104575551798932480008470554) (lf 7896026213243641315372) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 136905775456473) (lf 860280997248581652) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 778267) (lf 1116999920173121560) (lf 81369229459476) (lf 778267)) (node (lf 12953559201) (lf 7084324427007554584600) (lf 12953559201) (lf 12953559201)) (node (lf 1990891) (lf 8043645202929371578414) (lf 1990891) (lf 1990891)) (node (lf 2105591) (lf 134148203995172) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13356032135) (lf 3457325) (lf 1062954528037240892) (lf 13356032135)) (node (lf 32438613270539) (lf 1116999921649516590) (lf 1044942872669356068) (lf 32438613270539)) (node (lf 50033618231379) (lf 8265006121918684200988) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175177957) (lf 131955220676686) (lf 16175177957) (lf 16175177957))) (node (node (lf 1187857) (lf 3227993) (lf 1062972121162809418) (lf 1187857)) (node (lf 7583834157) (lf 981902379597906006) (lf 93464663031850) (lf 7583834157)) (node (lf 103366625961301253300994070) (lf 963875879145439272) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 68727597867093) (lf 122610042732607) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10330573015638421454856) (lf 107214061027363) (lf 747672307484622856) (lf 10330573015638421454856)) (node (lf 7010609527555859234970) (lf 9297942718657935556624) (lf 9003074066341757288518) (lf 7010609527555859234970)) (node (lf 68725987057749) (lf 8043645201829859950636) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389615675) (lf 105013293318164) (lf 8389615675) (lf 8389615675))) (node (node (lf 1564815) (lf 1008913529384468508) (lf 9002812830075578630164) (lf 1564815)) (node (lf 11953940565910645915652) (lf 9150368770466037219352) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852564517) (lf 8265105211006091182126) (lf 7852564517) (lf 7852564517)) (node (lf 8658067577) (lf 1004418176765280294) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 155659) (lf 9482761497348356702400) (lf 1004413778987139114) (lf 155659)) (node (lf 15100813465) (lf 123158389325864) (lf 1062930883168305172) (lf 15100813465)) (node (lf 1663051) (lf 9298122867041077215256) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 8265006138411358617658) (lf 16040911015) (lf 16040911015))) (node (node (lf 5033517067) (lf 3350935) (lf 107758515617860) (lf 5033517067)) (node (lf 33538124898341) (lf 1008913531397734458) (lf 1098997064119549988) (lf 33538124898341)) (node (lf 8929206034056095482002) (lf 8265123215508996046876) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16040943791) (lf 138553498501216) (lf 16040943791) (lf 16040943791))) (node (node (lf 15944596496403) (lf 3195235) (lf 972892981051457618) (lf 15944596496403)) (node (lf 102816619585683) (lf 684626310882066448) (lf 882808887232200764) (lf 102816619585683)) (node (lf 66526426865689) (lf 1008922871206674472) (lf 66526426865689) (lf 66526426865689)) (node (lf 16443547861) (lf 891817738707189768) (lf 16443547861) (lf 16443547861))) (node (node (lf 14698127515) (lf 954870333050617872) (lf 7231970428395444469768) (lf 14698127515)) (node (lf 12953559227) (lf 9150539902853831098384) (lf 1044953867785830488) (lf 12953559227)) (node (lf 70925010313297) (lf 8855392013067104190508) (lf 70925010313297) (lf 70925010313297)) (node (lf 68727329235005) (lf 107764957872164) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1089541) (lf 3227925) (lf 1004413779524010034) (lf 1089541)) (node (lf 10773348923200854310916) (lf 963864889196724268) (lf 91265639432228) (lf 10773348923200854310916)) (node (lf 15839346884) (lf 1116978477548240924) (lf 15839346884) (lf 15839346884)) (node (lf 136355080093924) (lf 117660629778496) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1187973) (lf 3227975) (lf 122608834707526) (lf 1187973)) (node (lf 3154436111) (lf 1135012667535679552) (lf 8560136018197622521894) (lf 3154436111)) (node (lf 48933972254741) (lf 1080958476085461032) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303419347177) (lf 9298122900026426048596) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 117108525703317) (lf 3285391) (lf 1044957723592818776) (lf 117108525703317)) (node (lf 11437512784544503578646) (lf 9664004112) (lf 1062952873400860732) (lf 11437512784544503578646)) (node (lf 1008925627905638552) (lf 7084333445201925619756) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 9150697582724241866934) (lf 1062954524547579912) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10478164998020239958036) (lf 878304192119652376) (lf 1098953083654373384) (lf 10478164998020239958036)) (node (lf 9298023808194401632412) (lf 774702701744554008) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 843811) (lf 8264961095818015064110) (lf 843811) (lf 843811)) (node (lf 1153060609606975676) (lf 118753631862820) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 2617319431) (lf 3178789) (lf 891816085010505788) (lf 2617319431)) (node (lf 2751782949) (lf 11678277678) (lf 882808885621522468) (lf 2751782949)) (node (lf 1071978770998050958) (lf 8043564128240474112028) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 68727060930605) (lf 8265123235300205346880) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5301723143) (lf 3162451) (lf 122609103142986) (lf 5301723143)) (node (lf 3154485265) (lf 981897981551394894) (lf 6936777505910978658346) (lf 3154485265)) (node (lf 1098997070630109380) (lf 1080963973643681832) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16846332147) (lf 9150593986731289870426) (lf 16846332147) (lf 16846332147))) (node (node (lf 12282159251) (lf 3219847) (lf 1062977062656868447) (lf 12282159251)) (node (lf 16711688345) (lf 8043555114444149587984) (lf 945863680062013508) (lf 16711688345)) (node (lf 138003407855771) (lf 9297978762848117375020) (lf 138003407855771) (lf 138003407855771)) (node (lf 136905641238745) (lf 860290892853379092) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1319067) (lf 878296495806578716) (lf 1062930883167944724) (lf 1319067)) (node (lf 565315) (lf 8264916047727113371672) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 9298023799943902789678) (lf 1990819) (lf 1990819)) (node (lf 2056439) (lf 860285396503117862) (lf 2056439) (lf 2056439)))) (node (node (node (lf 9739988966106397196292) (lf 3162419) (lf 1099000917242314812) (lf 9739988966106397196292)) (node (lf 90068884478223274941366282) (lf 864791194952532022) (lf 972886377069330468) (lf 90068884478223274941366282)) (node (lf 102158438002440724053245970) (lf 116558702215196) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175177901) (lf 119860995244116) (lf 16175177901) (lf 16175177901))) (node (node (lf 10805715081) (lf 3440987) (lf 115455096930384) (lf 10805715081)) (node (lf 7583637521) (lf 1117010366271782998) (lf 1062942977796309034) (lf 7583637521)) (node (lf 135804250415315) (lf 1116998268757737512) (lf 135804250415315) (lf 135804250415315)) (node (lf 13724918087124272316500) (lf 127556167467103) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 88520954912905) (lf 878287698908119056) (lf 74772159692808) (lf 88520954912905)) (node (lf 9224227823600260169882) (lf 105562780467216) (lf 9002956974950468698186) (lf 9224227823600260169882)) (node (lf 12839492374438441861204) (lf 9298023798844391161900) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8255135803) (lf 1044916484390510612) (lf 8255135803) (lf 8255135803))) (node (node (lf 2214830105) (lf 94568939094056) (lf 846758099175309332) (lf 2214830105)) (node (lf 1026937276495052932) (lf 8855301930079440338968) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638241477) (lf 9298140893534214635566) (lf 15638241477) (lf 15638241477)) (node (lf 8658034801) (lf 105014501277734) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 972882534281707562) (lf 1204357)) (node (lf 8265006124671490523280) (lf 138549404860456) (lf 9002956945263654748180) (lf 8265006124671490523280)) (node (lf 12175256455500754599946) (lf 9150593950447406153752) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1908841) (lf 131953878499386) (lf 1908841) (lf 1908841))) (node (node (lf 1663115) (lf 3473729) (lf 1044957722250641476) (lf 1663115)) (node (lf 7315234853) (lf 1135014320964337722) (lf 1062977062656868388) (lf 7315234853)) (node (lf 64327403610195) (lf 9298167905236374257692) (lf 64327403610195) (lf 64327403610195)) (node (lf 8855513644349823500462) (lf 8043735292514105196622) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 83418980732527781374738436) (lf 3342691) (lf 1044950575089516626) (lf 83418980732527781374738436)) (node (lf 2007219) (lf 8264825971336519286800) (lf 891816085681651772) (lf 2007219)) (node (lf 12691900407449987498008) (lf 1080981565829988392) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 8121147447) (lf 909801897895477256) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698373275) (lf 1008913528579162128) (lf 846751502910849032) (lf 14698373275)) (node (lf 12685107373) (lf 9298140877041540218896) (lf 9003074085033454960744) (lf 12685107373)) (node (lf 106390194929471084095471648) (lf 9150548925446248644652) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 114852675792889672658288700) (lf 108858027065380) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 2483200005) (lf 3375385) (lf 972882534818578482) (lf 2483200005)) (node (lf 56628540153895) (lf 1008913530458210348) (lf 846770192460890148) (lf 56628540153895)) (node (lf 61028331806791) (lf 6862963500321660567580) (lf 61028331806791) (lf 61028331806791)) (node (lf 7315742795) (lf 136352327729216) (lf 7315742795) (lf 7315742795))) (node (node (lf 11611119749) (lf 3195211) (lf 108858027245638) (lf 11611119749)) (node (lf 91277957943849737030778894) (lf 14362894422) (lf 7969885243834116915238) (lf 91277957943849737030778894)) (node (lf 64327672045589) (lf 837765192095219752) (lf 64327672045589) (lf 64327672045589)) (node (lf 140753663541484) (lf 8855446078252865290324) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10537312389) (lf 3195253) (lf 1098997069152944216) (lf 10537312389)) (node (lf 12282290327) (lf 1008885487810969616) (lf 8707836083671761879100) (lf 12282290327)) (node (lf 51133398278219) (lf 8264925065921484406828) (lf 51133398278219) (lf 51133398278219)) (node (lf 66528306077785) (lf 1098953083654496264) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12684894365) (lf 954870333587488792) (lf 9002983960264349253640) (lf 12684894365)) (node (lf 516151) (lf 10200875032) (lf 516151) (lf 516151)) (node (lf 1925349) (lf 7084387489496965791790) (lf 1925349) (lf 1925349)) (node (lf 1056887) (lf 14966030372) (lf 1056887) (lf 1056887)))) (node (node (node (lf 9597689991) (lf 3309861) (lf 122608163618876) (lf 9597689991)) (node (lf 7046766631) (lf 954870335063883822) (lf 945859281344233508) (lf 7046766631)) (node (lf 53331750412305) (lf 9297942725255005323292) (lf 53331750412305) (lf 53331750412305)) (node (lf 13429788193594314407980) (lf 9298167925027583557696) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 11745239183) (lf 3342675) (lf 972888576562495562) (lf 11745239183)) (node (lf 7583686697) (lf 1080977173353726030) (lf 7453331375972059414570) (lf 7583686697)) (node (lf 1098995421161226388) (lf 12482723880) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577880243) (lf 9298240000213807661152) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429905047) (lf 3506557) (lf 1099005867393450088) (lf 14429905047)) (node (lf 32439015923739) (lf 9297933711458680799248) (lf 9002983993249698086980) (lf 32439015923739)) (node (lf 1126021967331803290) (lf 8264979109117012951084) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 17249018089) (lf 1004411578487455764) (lf 17249018089) (lf 17249018089))) (node (node (lf 1826977) (lf 878304192388087836) (lf 7969741118750436147220) (lf 1826977)) (node (lf 1614019) (lf 6715398552731947221016) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 131953073193006) (lf 7315726437) (lf 7315726437)) (node (lf 2023663) (lf 882810541465698342) (lf 2023663) (lf 2023663)))) (node (node (node (lf 84122371432583) (lf 3326259) (lf 909834889686761540) (lf 84122371432583)) (node (lf 129205167038635) (lf 981891933365026870) (lf 1062960569982205988) (lf 129205167038635)) (node (lf 133605092925651) (lf 131951865233436) (lf 133605092925651) (lf 133605092925651)) (node (lf 1957999) (lf 138552693194836) (lf 1957999) (lf 1957999))) (node (node (lf 5570207763) (lf 3244381) (lf 12818546768) (lf 5570207763)) (node (lf 11216124835161132302352) (lf 1008926176385433690) (lf 9002857882564526833714) (lf 11216124835161132302352)) (node (lf 9076798002144061571222) (lf 14362001448) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712114419) (lf 105012487553032) (lf 16712114419) (lf 16712114419))) (node (node (lf 10805780617) (lf 107212047712272) (lf 1062924286098178056) (lf 10805780617)) (node (lf 68723839311931) (lf 113259361976336) (lf 972892974139195472) (lf 68723839311931)) (node (lf 794719) (lf 119858310889516) (lf 794719) (lf 794719)) (node (lf 16980598971) (lf 1062972117538930708) (lf 16980598971) (lf 16980598971))) (node (node (lf 2214797329) (lf 100066497314856) (lf 7748515297854340235284) (lf 2214797329)) (node (lf 12027736550504854511682) (lf 117657945423896) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1099008067021611204) (lf 9150666020136072118318) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 8657969217) (lf 1044957720237375526) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1044928579018416170) (lf 1204359)) (node (lf 417827) (lf 819749701120606252) (lf 1098959680724238356) (lf 417827)) (node (lf 14698537163) (lf 819740897712603164) (lf 14698537163) (lf 14698537163)) (node (lf 108807751488355205487820840) (lf 8265096210403906191418) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 13624369291) (lf 3178821) (lf 1098986074036666436) (lf 13624369291)) (node (lf 12684992683) (lf 954868679756505152) (lf 8707628905994274553894) (lf 12684992683)) (node (lf 51132995624981) (lf 837764092583575592) (lf 51132995624981) (lf 51132995624981)) (node (lf 7584211025) (lf 8855401038958056620110) (lf 7584211025) (lf 7584211025))) (node (node (lf 10182981046451145187332) (lf 3309929) (lf 1062972121699680338) (lf 10182981046451145187332)) (node (lf 1548437) (lf 6346382602065745772560) (lf 909830484191166524) (lf 1548437)) (node (lf 136904298930391) (lf 1080987063388209192) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712130791) (lf 1004418174752014344) (lf 16712130791) (lf 16712130791))) (node (node (lf 51129237069845) (lf 1135014318145765392) (lf 882780299929878536) (lf 51129237069845)) (node (lf 12953559213) (lf 6346382606463792283672) (lf 12953559213) (lf 12953559213)) (node (lf 140752589668512) (lf 8855446056262632734764) (lf 140752589668512) (lf 140752589668512)) (node (lf 139105067245757) (lf 122609103093796) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 10000343173) (lf 3391773) (lf 1044957721042681906) (lf 10000343173)) (node (lf 100617059360903) (lf 1116999921515298860) (lf 93463857414180) (lf 100617059360903)) (node (lf 100949364644900102929465358) (lf 8264916049926136627228) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846266603) (lf 8855365002464456196160) (lf 16846266603) (lf 16846266603))) (node (node (lf 774704907479498884) (lf 3359055) (lf 1044957722384859206) (lf 774704907479498884)) (node (lf 131403384938639) (lf 15033983072) (lf 1062940778772955174) (lf 131403384938639)) (node (lf 119311307530389) (lf 954858784151683112) (lf 119311307530389) (lf 119311307530389)) (node (lf 7852679251) (lf 8265123247394833252438) (lf 7852679251) (lf 7852679251))) (node (node (lf 1237015) (lf 3342709) (lf 127558314950748) (lf 1237015)) (node (lf 1499289) (lf 6420241635954756255760) (lf 8707908141265799938108) (lf 1499289)) (node (lf 51133398212635) (lf 6863008545114027376684) (lf 51133398212635) (lf 51133398212635)) (node (lf 13872496543863466164312) (lf 122605478903828) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 270359) (lf 1008895936929988632) (lf 9003074032256896827400) (lf 270359)) (node (lf 1564855) (lf 1134990677302902808) (lf 1564855) (lf 1564855)) (node (lf 1925351) (lf 9150422825756193669166) (lf 1925351) (lf 1925351)) (node (lf 1007711) (lf 129755190755364) (lf 1007711) (lf 1007711)))) (node (node (node (lf 11208351879) (lf 3326247) (lf 105015977672764) (lf 11208351879)) (node (lf 57727112224777) (lf 1008901980485607470) (lf 1062952873400696868) (lf 57727112224777)) (node (lf 1513262256791076880) (lf 8264979100320919928860) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16175177963) (lf 116562057658446) (lf 16175177963) (lf 16175177963))) (node (node (lf 11745222791) (lf 3490135) (lf 1044946177043005514) (lf 11745222791)) (node (lf 4362444841) (lf 1008922877850550356) (lf 8560136020396645777450) (lf 4362444841)) (node (lf 65426915254343) (lf 1080966172666970152) (lf 65426915254343) (lf 65426915254343)) (node (lf 9224480056519836713138) (lf 105014501302310) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 18143619751945) (lf 3408255) (lf 6124985639985762959368) (lf 18143619751945)) (node (lf 103916399648939) (lf 7822203192758487072784) (lf 945864779573641286) (lf 103916399648939)) (node (lf 53332555816989) (lf 105564659515436) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056315) (lf 945860935041040404) (lf 2056315) (lf 2056315))) (node (node (lf 1826971) (lf 927848736091652124) (lf 765693306687799316) (lf 1826971)) (node (lf 1613893) (lf 7822203197156533583896) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 8265096203806836424750) (lf 7852630117) (lf 7852630117)) (node (lf 1958079) (lf 1004413778718703654) (lf 1958079) (lf 1958079)))) (node (node (node (lf 79174032212100) (lf 3522871) (lf 107758515519556) (lf 79174032212100)) (node (lf 8633913991695816810658) (lf 1116999922186387510) (lf 6174670884) (lf 8633913991695816810658)) (node (lf 133604958691475) (lf 8265069172313467502620) (lf 133604958691475) (lf 133604958691475)) (node (lf 7449960527) (lf 136353804124246) (lf 7449960527) (lf 7449960527))) (node (node (lf 12013707411) (lf 3375457) (lf 127550328922192) (lf 12013707411)) (node (lf 11289668611578869858322) (lf 1080987066810892384) (lf 1098976173398556722) (lf 11289668611578869858322)) (node (lf 53332287348821) (lf 16643981352) (lf 53332287348821) (lf 53332287348821)) (node (lf 139104933028069) (lf 1004393985495842824) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1946378259) (lf 878301992559493136) (lf 747672310303211528) (lf 1946378259)) (node (lf 35738221912093) (lf 123154966773776) (lf 1098997064119550032) (lf 35738221912093)) (node (lf 1843423) (lf 138550008840236) (lf 1843423) (lf 1843423)) (node (lf 16846250171) (lf 105014500835364) (lf 16846250171) (lf 16846250171))) (node (node (lf 6509830161) (lf 105564055535656) (lf 891794095449096212) (lf 6509830161)) (node (lf 98531217821735768159698950) (lf 136349643374616) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047274567) (lf 7822284278442500816950) (lf 7047274567) (lf 7047274567)) (node (lf 17249050849) (lf 1098969576328912934) (lf 17249050849) (lf 17249050849)))))))
set_option maxRecDepth 524288 in
private def p33455 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16042a945578b02155a2cec57f0b39166e2bf859a8b3f15fc2cf440d87b21032a3ac3dd28e951ae111946a8ba31744a4143a7840e0e9a9eac58327a9196e110865aa9931a2c35c54c781e2531602f8248a987060c0d554c182ca52fe4818839928e20e2162c2450496183c16254bd80720f9aa2ac11d28aa0f9aa5dc0f718d552e643e88df9212237a43dc94710f552de34586b2a96b082c07854b38dde52c61f388a7127952be10383caa95b08341e554ab906624f215fc7e3057e07aa206c0670c261032a54c0df01b600b21f3c3cf07cd529e2e18023049152962bb87f90b29528e17082e316e15286a508497096212b48fb54a1a942129425091f8a943484c25c934c96e70b8c16582e11cb237345b9949f8782035c9e3549d894a4d3a46dc7f10af6525423388eb11da25744aa88ff11b6514c0df84e8a93717ac31754998fe2142c2b4948d03ea242c0d48843913a210aa4bd497164a0b9c59c549785ca0bc46575495830e1dbc2338548a9271ddc1b445998aee166268ac50b0a0234521f7c04107dd4e3e2c1857f0a594d56305862e9817143c28585011815486e9aa921b096a4e3aa48c6870d0a174aa47c903128b251c4a2548d8aee07d42b48594a917182c3155489a3fa4d5c24c93509c23487c9ac84a3271531ae1e78039023651541f34c619c2231ac63083731885521e3fe866d0f5952167be91250946428a708ce111ada0dd46ad54838b86008c125436b877a0daa432c88f10c95206080848ca8ff006c011807aa8fb1844a3b547b8b0615fc2985479862200b413c819506d951de02d824aa8eb16042c184868c23184430787e28607087c1814e1186f20dfc708448b87ba040424554738eee0daaa0ec7fd283951c61ee848aa8df247c413c8fd104d4d2e1ec860908114d0e9a1934708664d2aa36c2210c16091a1b6c3bd06d951ae32480a105050b1e1e082c6a8d3176c311546785865196349868f0ba50f8e1e783e2a8c714242838e8ca8c3176c1f3545f8fd21e5aa2ec14d09ed516e0e781d902f551661de86cf0da60da2a2bc21d011e09c21f4c5e107d1229e47e88a6906723f44195455915220d64478834a36346c48dd84a1233d4e8e30993a2a8a7142c2ca5451901a167aa27c8010f615136406821507950e9e1d3944b90020f2aa24c7ed0789511e2bb87f508b6165aa22c2110795510e1e785e107c94ee62ef93b88ee31dc43fd87e2a8830f642c28583081950ae109942a8b4320342d0543f8e921d5c3f1543d82c212c408d426f811e09ba437c94d10dd4d6e16b82ed16b516862bf82150b4149ae93585e70bc64d6a935d2690bbe49aa914c25b04aa48a2a1dc109091d0cbe1db832e80df00d41f2806f2873208c4505437806a0f92a1ac4ff0a0e3022a19c02d031207aaa18c901107f255441f542f8a224f123b8c7730ee2174aa16c2112857035c0784249844209229d1c221274550a62f687510c55509e3ba87b0a84b06142a5444f8b0a038c22754238ef211ec2aa54219132241e4848906a83f010c07d802ca83b1a143f1541b8b020ef43c087e2a8331c043d753f38b664fcc32c5417897203d408e54158bba08b2a09c60300aa0ff2a08c22b281f01c4a06c8511047253c411540b8d161adaa04c051280f056c03954058eee1f8aa01c22b0cae50064938852a7ff19442d886f0a7fb086412f822ca7f723644ae8836a7f3097c11553f79026227a9fac25d051208aa9f9c923129a243240bc81710a54fc63c584b70de14fbe35093ed8c6e19529f5c219051e08ba0dac0bf036206d40f553e987ca196445189279282249a9f3c25719454f963c686f0a7c71a8c3104819903224ec37848b5916a253444f53e19146205e40b892727bf1a8c32a416f916a2534427416b82de05ac0f553dd8bca00e425c83e8a7b71abc35687e2a7b3129407b811ca7af179c11753d58e5a055c27b53d383ea07342ca884512ba23fa9e8c11d108f2154418c92f10611d360e688ed12aa211a3a2c7450e9a1f8a9e7c1430e2a4f360b38741279720ec4848948a7931a2435b53c78d160b1a9e2c3b702821c5c19887558e8221e44ae8942810b025405f4083810a004c04147478afe168235dc7470eaa1f8a32dc60b066e018c12546578cb6169432b46b58d6a1f2435d40fd8c6e196207dc0fd01f607aa9e0c28d27754ece2f785f3252d216e9e0885a889f1a54227524387820b123dac29324851ece3d987c50f690196032802c8013002400193b290bf1614227481f903e217a455c94d1169204e40988aaa787001c000860104794f064a68918a77f10b49414861929a21829dec8ad116d4eee00380030c7209ba9dcc78d0cb14ede0a681ea91ab206446a53b58012000448dc5ff07f5205640a891a915b205445653b38c6e1062438c8b91282234a42ec85d129e21c29d8c8b5129a248a160c3c105814ebe26493aaa75b253442d53ab87ae0fba9d4c87310c7250443153a782a20554016414982a6053c01641478292051c01643cb87760f2a9d2c6b70bd61ae29d1c067049530362c0841f089d2e3e1c9820707952e36286850b09fe30325c4cb8f171a14145c4422b843208aa9cfc7cd0f8a06341b54987a73e2aac4c382dd14994e7e9cf8a6305b2266a9d0c6a70d524cfa9cfc2db05e225f29cec495094e48529cdc3cf095e0f8a9ccc2010789) (ReplayFast.packedGroup 6 0x496aab7c1db01e153d63ba94f4aadb19b435b556ba3364ac4128925e82d307d4286811302d25232ab4c4cd2755559e060881c89cf141c0a1859909ce559646e8902aac723b4480556190822262aafd51507cd55763ff94faa84b2024a12555b8ffa19b4a055535aa1209cc1e581cf03a654d2aacc23f061e00b2aabc80b28890d760c1835caaab06240c5802caaa706440f5435d86fa0d72aa8c14102cd512e108944a82d352fc0b4554f8f8e1f3c3d8554d8cd61ec2aa5c7250fc555263bd836b0daf1b5c3f15547840e551640583caaa87188caa0c81510a154fe44c953d920e1662a9dc18306ea06aaa9cc37d0e3154de2b587eb0b2d52b640094acaa1309cc3e287c906da076ca845535aa121f441b6553383060d763b3835caa6320242cf552f8c8609faa96c5f527554ede2c193b6aa572024a7d552990161ae2095c93b1125048609581210059549e132835ca907520c20f80e101ba154c23e802caa4b245446e84eaaa471dd4a90c18f29e9547e2cc94bf02cd54763ff94e08d1f0b04163868f0505546e2f4951980760f84a8bc22d2a2b21644545513841e1d1aa6fc3c529be059a220c0d1088154463c085588cd319a42e9550f828a13aaa86c66f0d691c660c1856b03ea53aa33cc86f121a0c0c38c86791225542e06b950984e6490aa83c1970aad54163cc950390862562a80c21301b203c2a7fc1d303c205eaa7ec05b049153ee104859ea9a31a2406c86b9274a534422854f9831e155aa7bc7650a9553d620f8556a9e7107ca78c1970f02155aa77c7d709f1225e06b924290cf219c44b54ed8ce21c243d554eba86206aaa74c0d729b1539ea108596a9cb0364a4154e38bda18baa70c2130b3d537e41d8898a9bb51e403f54db81ae09cca6cc68b2485535e34a9242a9ab182ca3b54d38bde5346304862ea99f235445254cd8eca1522a51c5950f32525649d8900a913244c47f547d903a23faa3cc05700b207aaa33c81b109551862f5862aa8a7073448b54518d121142a24c0bf003a01ea2d9c92f0b65253e3b2894ea87b1faca1bc56b0b295096337940aa83b1a2c16154198f2e177c3cc5417844a51e215fc3c1057d06d602181b4a7a715dc9e953e9879e4fa2162c2210589236e38a88daa82b0f04a3353f5844251f2037c3cf00dd4f3e28493ce96e70b7c5b953f1a94252229f5c03128794f5e3f89452a737177c9f853998bce4f929adc2df294525962bc949492c700d4a3047738ee650724b0c2ef26b5257e2bf945092bb0ecca2443e9879e0fa24aac3cf286d09be31d826e92a7202c35b494f8af2509248dc3d11235253601b93d6928f179c9f5494184325052499c039282d24263fd941891fb17749fa42ff843e0bfa113c219044d09b610e826c84e30874138441d87a610722cbc5770b2d0fde1e883f687fb0f441fe4331876e0cc211dc21b047508f610d823c88330f4c20c42b787720ada116c219045908a610c822884d70874135422f843208ba182c21f06090c0610f830091e30ecc9cc43c587660f121f2c3cf07c9227601c939a87c30f3c1f0446f87aa11ba1fcc3d107f10fee1e883fa87ff0f441ff446b87aa11aa239c3d508e511b61ea846c8a8f15e42a3454b8af2152a21fc57d087d212644e88489137227444d4887913a221a43fc89d10fd073648481cc9083242442048c192122302447c90911e120ee484883a8023223c008488d911e2232436c88f10d9216644788589053223c4144877911e21da40dc8fd103523ee47e88fa919723f44654931926624c2433c93310cd23764a388dc927725544a948ed92aa23b2441c9551105244e4ae8912903b257440e48eb92ba23aa46cc95d11b122fe4ae88be91032574440487992ba21e2497c92f127523e649788f891d324bc474488b925e222a47bc94111ed231e4a088c69173250445c488992822222435c94110d523964a788e4918b253c462490d929a2432408c94d1021233e4a688ce8f8725943e1495b92be1f0a48bc9630f8524564b087c29227256c3e145b3922616ca488c9110b65243e48785b2921b24342d9484d922e16ca425c9150b65073642581cc909321340e648459092073240ec8450399004640e80109037206c0084811902200421adc3b506b50d761da835c8a9315e42a444e98af613a2273c57b09cd13ae2bd84ea888315f4220441787a6105a20dc3d3083510561e9841488e30f5423845958aee16522c8c5770b21164e2bb8592a73b12bc9ce54a584025292a49c3bd29250fbe1eb83eea8ef0884a3b545d8b065172a39c3bd28e552061ee9480a88f07fca2354578c76515aa1dc6dd28754f761e793dca99708243a3541387a2504aa11c58128454f1e1e093c6a75f17bc9d742c387820b0a164c3c10591114e2c2845284fb088c13e428184460a0213fc22304fd15462c08550884b0f6c212444d8b0a1132225c585089511462c2845086770efc19d448787ba121a1b7c3bd06dd0da61de836886cf0ef41b3424b8442092a123c221048d0936110824c8507088c141448f87ba123a244c3dd09110916110824488170f6420544fb8b0613ea27cc58309f113de2c184f6971f0ef45c74311844a0c42142c223050910261ec8408880b0f64202440787b2101a246c3dd091913ce2c184f289eb160c27a54838d1230322acc5810ab115562c085548aa7)) (q (ReplayFast.packedGroup 6 0x37f46db82a32b5a0ab47e54aaf9e820c8c18a8fcf063e3f4c54f83bd07762abcb238ca119aa0d541518fca955f03247f9825d1efd2a7e54f8f7e81933dfc0648a9fac5a1bae143963e871b10b47fc40cd83360ef41dd81a51fa60a941d740c99efe03242f18ff90bd210b47eb40c99efe1bac01b83bb045e215c42a888b2caa3ff4b3280c92cba03341c68fd307560eb461c40cd9efe00dc1178853124e03347e9881b834a3fba066c7a91ff2515c32c40c99066595c7bf803704323b7c1de83b1077e0f041dd811b023a07bc0668e471c1a37146ff8a9f0e06060c0a08e450192579a066c8331efe00dcb2b811d023607bc10c8edf077a0ec41df83c107761c1c3868e5d155e384c7018dcf2bce060c0a080c990fa073406680c910355996b2a8ffd1efe1bac01b822f10ae20ccb2b83bd07761e14b2e811d06423f4cb31c37d1c1559867f484ab1fdd597637596551ffa59747eb84910bda597e02293aaacbb12442f684af09463fa47f2874f2cb71b44388565986423f4ab2acf7f0dd600dc1178855125e215c41996572c863fbc25b9654ac871b04b218fceacaf03dc07a8fe52ca63f3ab2acf7f006e0efc1dd86ef02361cc40ad8350aca70ef41df964f82121b741885643877a0efc35e86bf062204247f246eb9e820c7c375562d85123f2a375c6eb062a3f3a9d7c047275d515e31c96431f951bae7bf94571ff2178c7e9964b2c9e1f543e683bf07820eec19181711ffa1eb4b2383510d821e343988d6f1b9e1bac15382d71272590c4938652a8af3f4cb1682a328ad59461918ffca8af3f4cb258f7f1f960d542168fd70bd200ec117884f10c2515a9d4c003000a09c49d48304ac5b592c1de83bb1aa25924b16564b9efe0a1c14d828f2c95593e7bf8efd0066096c113884f10c23f4cb26964f1f960a9c1aa9457a8ae10ac7ee564f9fa659347bf8efd0066096c1138853124e0ef41e083bb054602547fc82850bc6590c2df85b72c8e593c67886530e061a64315564f8f223fbab23cff91fa61f543e683bb2c8e3ff2b26c3bd07763544b16963f877a0f04b1f564b9ff23f2cb24c3bd078254bab23c7ad0f1a33c2b22c5d727bd590e1de83c10c6a18dc14280a11fb955a60239568ac8317bc9d5563f812a09f2423c11b108e2502b1ec5ff00a20ff2b1dc0372c73046c423822cac6f17fca34448b89da122ab1ac6cb01f211bab19c5f5098e0fbaab4c5f52ad158c611786ef2c5f24bc42a562d86aa3f2ab15c4cd2c53011c9d556278bea0fbaa5cd4b909d558962f783eeac470efc1e0805b048957de28495f6ac430ed43b38912ac3f21e4448561dac3a587c732845916fd587e22d845516ed58765c08e6708ae3a2ab0dc03b2c330f84a8a822a890b170420484848db7088c11082c2890b121427d46d78db61b5a3ccc7670f31560e01694a92b05585e01b8226ac2b2024a705613842620243a3561183a6217ab07c14d02f558363e387d70d655036039940d0459582e027803500e650e41f1406583d604140325609832e1e042aa54958fd65252069c0d301aa00b2a65c8052995062e0c581892c0f01e403b802cac0b1ffc2cf435b83061d9c1ad5603842a257ab00c72b067557fe38d8145066157f6163868f0f922e3aafdc38504ca54caae1c38506fa3562349c0d72b861a4ca1655f98ad606aaafbc1430e2a13a2afad25f04b6466a441c88312b557ce17c86e1064d57c68de825b252d54162b59504abdf17a41f3550586fa5412af6c385035521fe43f890aab870cf404a822301ae0844ae183cb0f8a1f2416385d1285a00f402d9477005a16fc05a828303220c2c1b555c3812a035c1c7839f0d1e0a0c2df95c2a83f0254111941eabd715942b18ebaabd3115463b54eb83ea06142af94eb0b29579e0a0871706613aae284850f1d5557965fd95e3a8c639eaae5d5cb17fd56063b29580abc31c54ae98949120e237c2cc81bf09d1577e2ae856b18795776aee85051d0e157474a55dd98e215ac74055db82ae13eaa8fc1fb2a3d2eb62ae8bacabb307ec0b355d7abaa39fc2888bf6abab14142838bfeaba71c5439e4d478282050c6a355d18282571a082c107020a07aaae7c041010157362868e74ab97142c5fa55c9802a007404055c78fe207ec288951e8d27490c1608693067a51daae2c3a32895570ea3b942cab830ef40c681eaab7f06341b655bd97063a4422c8e68ab771f143bd877f274a174aadcc12f02f556de34a80e308a1564e0a29592ab6b0254ad9557daafa0f92ad9c643050156c604a8280ab5f3a34319cb8308ae39a2318c6310b6a18caad6c1450e36073443e832e8267037c11f82c6824b0494099802cab5700f405f55a988ea13daa3ec5770a0e050ca3e8598ab2b1a54aca55a78c8e0a0aad2c7650f31568e41d887cab3b159c0fd959cab43055c27c559f829a13e2acec50d292b1654a4a8796ab3721fc3e15599a9520b1aacbc3dd07b6154aacac0e3058d564e38d832eab23113ca3594d6ab1b107cac6558f832607aaac6c7c50f92155cac5c1db10bd5626a8181aaaa0b060c3b395050355561e41c8844ab0b010c05f558384ea490aac0c1850a9155fe0ed8556aa6b184c033840a87230e44a9a54d781c6535aabec6232af720544505549877a5522abcc03f2aef51e40165575a8f201eaab9d4950b2955c68cb92ad04a2) (ReplayFast.packedGroup 6 0x205c114441999022e1c2ee82191e5210647dc804508523c3c1e885ff21be08ac427885310a2249c40a90fd203a432c87b863701fa24343c586cb221243b42fa84c1275543f67dc8c811e522e1c2ee90df0456214440a8f0f083210b47fe91029e1f1064214842d1f723ca46408b870bba032476f90c12156429435086370caa24b442c822b04be588c78750df970e0974640501d8bfe1a843104ffd8bfe3c627dcce0308313c56038946f0c41380e1ef8fb91901106679480c90832380c78a96231e113c6635486209e2b2e1c0648edf20e217fc64085dd04be0144115884f10ae21444098827102a0fec038862108b241f2701c4191e5232045c385dd1c0632045c385dd045d1066064962308313c067fe83e488333ca480e80c9050e0e346408b870bba3b7c1f2889f1156437c7878f0105223cbc2158f151e32023c31d84330831437e45488591e5232045c390bb84be250280ec0c92cc232027dcc29720413ca66408033007603247949623085a3c2271fc0c9170e320401993df0076000476f842d20e210ac83b8e3f20f93ca60649623190200cc01d8b8701923b7c7848f0f1e5e10a478c8e1b1e2938fe21983fa970f0324b11966f01923b7c85d8c810fbe079c1e083bb1e5200cc9da8b87229a10b4215909308a6437c87e8fa10866374471588a910b20b341174b87990259bc0648b87050e0a447dc4b87acde3ca49da8b8721263e844548859190200cc7ca4b87acde38fc0648edf21763ca402883df085243f486f8433170e4074047965108312e1e064838d016a2e1ab28c0c9077e0f0445b88ad07f617e412353b5990259bcb2885e3085a45327dcc38d20393e86640803307c93e5612d822a9c7f18e431b901d1ff2437a70dc43300124ef49da4c81ad0259fc3259671000259bc0648edf077a1f7c0f387cd07763ee47ca96651f1e59e42148f8308a23e843588f9b071a0a7c3508433017a3e2c70d8e3f06ea3202b40d623019159feb3880c92cfe588cb32567f9f1e10b47df4b87acde424c5c3842921bd59f616782e51b952e1e3ef80c91dbe079c20784530f9a59bc32586b321763ca487e86a7086603ac5c3461f8d46187ab3dc5ff0c4159c6b38966f01923b7c1de83bf078209141238049003a16fc1428fb91f2a3e0c7c79679885210b47d08f9b1f7e18dc219808f12364ef420c56718192588cb38567785ba0bc46e1567599ca0b6465d56738e620d42b38c3df2cde032476f96511f723e5477b805104c22554454882900e203ac7d0566f81920efc1e0946ca0430324143838d051259842169020acdb17b426393aaacd71e2c7e953e98f164fa2b34c7911fa5599ea8b83e4accb00ec01a8ef6acc30a1c144838d200d597607a80f71f0e594c7d35659806a0f9ca1c8070acaf380c11548b1903222c21c6c3bd077e0f0413f838d04f9595641395acaca359442ee85db1f1d594684985e91f71593664d82d91941592e803828f2095591e1de83bf01fe0c42b21c1432ba658b69e58164ab5b014403955438da204042629470aa7b12441f35457812a0a129efcedf077e0f042fc85ff049a016c7874ffd915221644a04ff9877a0f047f9c64901420a127f7c03312813fa649a939a9fcb55043104fdd8c7224327ebc63b08313f3ea9e887c9f97144475f4efd8bb23bf27bfc5dd2a862502767c5071d9d3d062be80d10399211e07a88469dfb1b0472e4edf877e0f04375c61300ce09321c6c5bf003a0932064cfcf1fae3dfc2168ff90bc6515c76f80c91156248c375865881933f3c7eb8f7f071a10b47fc945703ba1f5421485571fba00cc77e80031fde03247a0841b0a6e3f9426194810b720fba1c6cfcf1fae0e347e78fd71efe10a47ee8edf1fa61bae37582911f953f4e2f1822f280203f276fcfef01923d043c587911dbd3f3e7f780c91e823f3c25996509f9f3dfc01d85e901923d041f388a910b208bcb25831f1fa53b7e7e983251ff92abe2f4803b1c892a7eaaf822e819b17fc1fb40c9819203347fe84b71fdd033606484912cae3dfc01b80cd1fde12d47eb85f507de2a7c42b8833155e04526fec4ed055b017420540cd819259840ad83bf07761d4c1a840c99fde3dfc01b80c904320ab47fe85e7019a3b7c4a640cd855a3ff4b218f7f0bce595c01b885710aa20cc497811d27361bc40668ff8855b595c7bf8037055a2a7c42b8833155e047254fcefd1efe2a7c12d9616855b3dfc01b80c9055a3f5c2f48dfd10ae08bc76fc2df045937f67bf85e9006e229c1f342ad8faa07742fa83ef0e0e131c2608fe91fca15541568aaf834a5962156d6571efe00dc08e882b105e233c47b84291fba14dc2b8846d0a0a3a1a064c2ad1fa637f47f78f7f01923fcc2ee8a9f155e00dc1178855125e215c41996572c864e6c25b8ff9023a1bc4066c7850199397639b84b10ddd39161178e0390ae37fe45383e49bfb0c847fe481b83361e141d742ad855a3f3c7bf80c91fe6177454f8aaf006e08bc4298927077a0f04b26881b06aa3f2c1518095050a3fe431a93de90372abc7bf80c91fe6177454f8037045e2154445881b070d0ab615683171ff90ab61b88f7f01923fcc2ee8a9f155e00dc1178855125e215c419884f119e595c0868edf077a0ec41df83c107761b84b21832705f2594c7f293d9094a11bc0ce81a10de24e641be8ff91aa2))) (q (q (ReplayFast.packedGroup 6 0x3241de81d503ba0f043c2808d21322e1c803908d03760d540d0c1a518c5023601b8ee10bc60a6c778884f10aa214c430886f1116249c04690071e6a0e32046c0f501920ec41aa863904da09c4182838907160bfc32982b50566023436286c90fee068419594529edb003c1824f3b807617a47788857114e3b6e2f4803b07c930de1438a9e9273226c4a5408985ea3e3c76d8f8b1f0e30dc79d83231f8a17943608f7301123e0cb1f8b87071a0a1c7df86350f1a24e277bc92f125102261918fc51ee61b042f28f8b1eda001477b80889edb0d54360830510de24d47b64f7389663eca7b6c6f11def1e3c7d94c379f0e07540ee810d064e06ec61b4edf8b4e0f9a43bc30510ee213261bcc37096a3eca157c0c907620abc158945298c70aac6244c5d84aa3bda62cc2ab019130de7c583bd07763b7cb1f8f8306aa30dc62c870d18ba0dfc7064c59877a0eec7b68c63070231627b6c3bd07760dfc1c28e12986f0ef41dd8d55186e354438683831ab93b7e07a8f8b01920ef41e082871dbe3e0c1aa82ab189206947d94edf970e0e347df86350bc23b7a76dc2f51f1e3e1c7b683bd07760c7c1908f3b1f8a03d401c86c11db63e6c49e8833023a066c7b983ae9f37179401c83bd07761bc43c283af0336515276dc6c10bca00e41b883cf1db6032414382a5053e3efc7c1863905563e849cd8f9b11520f9a7cdc0f501920ec441a886510ee014c08e811b04da0c0c0c181ef02823e6a7d0c03929613e6e40e883d03553dce7e286c10bca00e43c28089a9621bc2029c21b0112014c0084f6d863e0c8479d84b91f893d7e2db85c70e213cd631a8658903f14dc238454b903e22a220cc23b0b560c0a17ac2f50a96106276fc039077a0eec1f388a9114620d4493811d0cb20e0cb31454b85ea152cb298fa71f1e3dccb238f3b1dbe3e0cb1f829f170e3e2c7af8fbe9dbf0bd47c7854b1ee6591c79d83bd077e0c4407996531f4e128435f8f351f363efc76f8f6c9ee7594c7d384a10d7e171c1c68f831ee63efc7d08f9b88563ecc7cd808f0c7614dc238887108353e86b2e83151e753dce2e3838d1f0618e4b298fa709421afc7b98f3b06323e2c3c6829312731bc449c892727713dceb298fa709421afc784893d0de21e347b6c3131f153d7e76f8f359e1224f2774d3ad0479380e37794ab0239152e17a854b0bca3e3a2a5c2f508330c5c7e242f585ea17a42f3841885eb0c5470182f51dd2152a797c3e711522164787c03b1de338fc1164ee9aca63ba425184b9062e4482774ce3f2a31152e01d9653077a0efc7af83171ef2128435f854b0622005c00f8ee9007603241df83bb06a2056c78781791de2013c128940c9e1f078c0ea807f02f53ba639894b28a97594c7af83171ef212842e3838d1e8e00ec064824f0512586217ace03062a0bd471f803b1e1e152c774822d10ae3c2645393dc9dd30c5c07396530192448479a84a31e11152e787803b2ca60c5c7748eef222e152c8a94ee980763cbc26a8f6d226e3ba4887854b8a9608b27b6c4af19e93c3eb298f6d1ebe0c5c7bc84a11e1e3bc479784d519e93cbe1df83bb02f21d6c1a84f0faca63d7c18b8f790942039c0648f09809e596271fc24f0191380e18a8e031ea1152e35f84a501ee0f54064821b0762213c42b8855119e20cc497846f08e24f6408d86ef0de2142438a81430eca15940c281ef0fce1d049e78949009e223c0e688110116152a701c0370192093c70182870456214c4938e3f200e0a7c5c3838d2096426431a8f018cb21e448464edf894a1afc9f24e3f8192093c01b96532106380c143822b10aa24bc42b8833109e233c43080f70436098c155826f20ee38fc25286bf27b21bc42388565211938fe84f831b08560a9a701c0c9078258fc8038289055634c240bc24f04590e361de83c128ad0bd617a803b0192094c78042f58192094c17a8941045200dc1438f512c7e0c64b2542f5909e215442993ad125e21ac40b8f0905ea0e3484c42f5807a2e1c8038e03019218041298289055608f417a804901ce01fa701c6a920f9205e42793ad01921804129804f047a205c84c8b8719030aac8034b87877a0f043219456902f2154497838d871a106618b909e871b594c84186bf06260c548258f51094a4e62064d0df102e320420c80c900764082064c0c908320a1c1c68c81170e177471f894110ae229c1f28e03200d38fe20c82891901106640b8c81170e177420c91030452213c42b8813114e38fc21683e520f9106640b8c81170e177476f8419006608ac427885710a2204c41388151ff1106640b8c81170e17747878037083238fc85288b28833106406483bf078241047978f7300b6591c2e0824c9e1f2e1c40b8edf19021774787822a9dbf32045c385dd01923b7c860822910ae214445388151f424f7c78c4fa199022e1c2ee80c91dbe3e8421690709ff317fc028862100e211641fd4f0f90a220547fe481799022e1c2ee80c91dbe437c7878ff9052e205c80886392016407449090a590b208a2808cb870d4232042ee8fb8902f437c7878ff9202218e440b4f0f99022e1c2ee80c91dbe3c3c85590a50d4218dc7dc828705220e348054fb984523ca6a0086549e1f32045c385dd1e1e4074490885904520a5c6404f0f990203248658637102e0a1c148838d2021205e5c38c810bba) (ReplayFast.packedGroup 6 0x1b1c489489d87be3f1424885830b0240147b88039204a0f74a1d903f01ea2272812c4fd09a140168028fc4a0432064452501d9f8a454408a842d026a425c8ab84910b0616047b884d700724f741ee943b115240fc41a80f502353f168a885830b023f1488d8f0f09123cbc7b880f322ae44fc25b842d1ef2425a7e2d13f22a201bc87185371f8a126c808c42d212d402eb148f70a00b04d408a5003826a3c3a7e2c5811cdd3ece2618f0e980b03dc08b406f8b0616042c2806f223630147b88101091e171c7d3c09708493e862e3848e980b160c2c083db00de446ca1d903f01ea10ac8a88429227e425c25a85e118d501be2159151085244fc84b85e1093601bca5d8f7080df3b042c285810852025c21285bf180a44fc84b849b085645442f085cb0fba1f2c358910107b604543e981731e5a01bc7d087b1064a1eaa037c57f0b0a0494024961d01ce01ba7d0d151025a321c3c8878b20c60c948ab4c878afe16046438eb50abe3aea7cdc5810b0a3e1e050864908493e0e24d913e9ef300e41ab93dc9ee71394271843b0872514a7b3c57f0b0614ba60ccf0f2235033e06580cf10212e964a28740822b045489f857f0b022e945c381d703be306419181ba98330c8408a412b82561e5208ac1151ee2455c89f857f0b022e945c38139063e3c3c831911b0f1e12746044115a2ae44fc2bf8581174a2e1c0cd81d703be043425b81bb06260e8481f8fbd01ea1b0401b85e7022a20ac419886f127a0c0c37783292ce530462c185811de1301e2c185810b0a101420385bf003a1092602c5830b0a44bc26e8405217d300e128960a974b44fc3e987cb03ae077c6018c050f5e0c8c0dd8ba4980b1e1418987a9063e40fc8ab8f711f7a03d436084b70bce00dc08d94ab0de1300e3e987cb17e31ec419087aa9757075c0ef85811826157c2ad8bab180e0eb409c81ba963715fc2c08b8703ae077c2ae855b181204e40dd80bd01660e845ea8b1b05ca2fc25c3cb87180630442b58c149807157c2b28c18974b15fc2c185810e1a1c0c37d94750a62446c8978493180630142af8ba4913b22741abc35711513aa62c185810aba159c7544eaf8b061604757855b1d893d4628a88e591ca2282760cec11e9f1f743e586b89d833d3c2c18e7d0692160c76082ed19ed3b062c18e2e9d3715fc2c185810b0a3afc76084551d353d3e2c18bf69e8f1cc42bf85830a22578a79dc05b01013cd6080848e9e1f160c2c08f0e9e5f1b44a3a4f0f82021222778c3dd28753b8619483029b77228440a88a9105217fc028862105d201c2641c05d080d1e6e3f5879a990315746414c638f02065c1b64c598d921d9c1824c378aee159c37393d7291e1cf25d6c39b28e52e9eaf48c6c970f2e9c5d68ba894ab13041f74a4b8ffa5012439d57b0c4121ae13093e290c70d4c141485d80aa08f241ec46f001a0ff240dc7370a25205e3ba85508f0f0e6c141470b8bae4074362d541045519e629a867910061f8a33cc5350e4214ba329c5ff00a20fea1d8c33304950d663bb87ac86af20d408d432b8e161eb2179c72d2bb508de01d95ee811b08dc04680890bd200ec2488f2e856717a478742af8fe609b61e2826792721cf211dc297045d08de046849101120bd406490291ea208dc195832d0476099c13690990d8a00dc17a902901ea222c8038291045e215c419811d023607bc429886b10aa24bc427886f0c720dc477080c904360ec41e083bb0d820c14378939b06ae0d643c3865303560abc525883d049e19e4179426d81ea03241528321213e1b04127881a84cf179c362423ba05203247a8823701ea00dc825823b1de216942d385e321322e1c803828f06aa585c182823310e6218c136423ba09640a47a880f5006e08ea11bc0c9049e00dc11b904b04ce0acc113426781ea08ee2488857106604740d2908c846f00dc07a80c9102e08ea046c08d046e099c7a844198bce1b04116830310de213a11dc419109e08b42d385a30606217411d4419a75a21bc20c42678112099c36284b72119205e4458c8084cf30dc17a90290192205c445900701ea0dc410d83bd07820eec6dd8dc506420bf484f8267050e0a941d483ab129a42646268de3109e07cc3c5886f0ca5099e2f383c114aa0ef46dd8037019234cc40d826904ce08d261bc88b153f3164803481b806e179c40d822c902f222c80380c9077e0f0440b46c58642427a11bc08d01120bd43624235843608d411b9466902f0aac6d646c58d8a205c25a8a9e902f1b1440b8f66953f12cc1908f78902f12e419091468d8b222c3628f471116400c07a85e90076032454f8321204a1b0440b881b877a0eec42b8855106624bc08e881b0de12a7e2f4803b186d222e14f963e8d8b03241e0824f055632fa329c30506ae06acab0895c85ff03e417f461f8bd200ec11743898bd200ec54f42ff8d9611c2046c089011a412c01d85e91de2215c453838920ce0fa417f8f4e871b3d0448b4389807617a4778884f170e401443080c904360a24155826f0856414a17fc4b520bd023604482f51e760232159c287051e58fc803408d9ea200dc81480c9064e023415990990bc60a6c778884f10a2218440a82ff200e0e342db85c70e22093c39887512126180430f42ff81920d5431c82ab04d90ace5c3900706aa03241de83c1049e0aac65b408d9ea2)) (q (ReplayFast.packedGroup 6 0x1034138864305460254141831f06d509c62ff902d08563cb42d585a9201a023c18f905106aa0a3c13893a910c2213c4a35153a75a20828a8c25304be3bfa8a6c3151e91424e2c185852125451e2168f92a2431d4c890503fa1ea40fc85a4ea7905222ca74bce970ace3a9a89fc3231e9144860ba9120a25f14dc81f5121899651ea88dc03b2ccd445e2628f0ea21309740294f4980a6410479f85dd1e923ddc2168f5500760f9445088151eba3c662ee825d1e313d260298f3f0bba446c88b8f7d22123d647cd84291e923d541488f6b00764fa2884cf3f0432445c02985dd1eba446c8208f7d22120f4c48889270d4219443c58f6aa22f446c88b4fa78b0216147d3511b8c6e18e47ac8f9b1e91445e0298f3f222e3d8479784c109223d5414b85dd27c20f8288bc64b1e7e014c3ee87cb0b02445c7aa8f6b08523d6429b86b11eba1a8474251178bba00ec1f288a910b2097414b822aa213160c2c086bf0d823d847788f4aa207161488f90f121a642cc35091018866399a7eec21d0bae3f72837d15b22961e4483750fd81f21b2c43b50f790861f0a876d57b28d1438e3c586e89b37366c62050df9da6157c76b50cb8afe16042b295df1b31366e2bf85811b3e157c6cd50c188660fea11ec601009e096411e50bf8bba4fe2855c5dd04554296862840d1ff5425e3218282a12718042ff908d9f0210347cc50638afe160c82fc1790a6541062c185850c0217fc7a2840d1ead31e663c855f1d1940fe2c085850866398a805c5830b023f2e25d90409f7b005c9d54f8389223dc62bf85830b023a1c7468e7f1cea57542af812f18f13cd62648c589e5b160c2c286010bfe3f7c20690a8907b20dc0b3458d8b6216a441e458b8866443229fc5830b0a18042ff853d9fb2103483a44df8a7e14f4a29443b8afe160c2ba85810b0a39a47468e871cfe10ec21c858d0b1614fc29e84e109be514a776c5830b0a3fb420690b49d5b00fc0b88f3a9d57160c2c29001081a4322752c5830b023cd274dc1750a6531660ba8f66916b160c2c286010bfe3fc420690b88a5f190c33a42ff8bea58a2037c53705fd014e029852f116a44bc037857f0b06056c38385328e731ce460cc945122923ce2bf85831cf6115473e48b5a27e306445a88a9106a13f447990970a5e12442c185811ee2134401c83dd287640fc07a8c5920c6069408e4c598642014a60cc32300a522d647990970a5e124445a83e291e714bc029806f0fba1f2c26084c7099a44fc88d912f1ee20584796889d217e1374214842d21c61ac488085371d3523be477857f0b063ab42838eb891df15fc2c185111d5514be029852f212e17d480580530a5e425c2fa806f11e644bc0b083ef1e5914be0298f2f22363e0c29743fb80aa180c1fd452f80de056c2bf85830a5e39b47388507225d014e8ab87d30f961604029909711de44bc89f8c190976446c214842d21c6417c8a84c1991de44bc479c06f02b63d9a477c053212e455c3e987cb0afe160c479842d11dd23ce3ec87cb09fa1d74037857f28c523be89f910122a21eac2c4878b1d95014e8ab805309223062029c053116b00ec7de4357a91e1d02029d15700a61afc1ab85e507ce229449786f1227e14dc3c590e308564542029c35722ae17941f388a5125e227c43788a900de3bb42c185750b02446c1ee943b207e1b040298f711e1e3b3c89786ef227e455c360806f0a1214442bf85830de2159409c8c8a80a71b0441a85e5079e24cc07a86f10dde07bc0c28c59060a0c0c2b2854906fa050447788f310f6221c42495e700a654ca1abd1570bca0f9c452892f115220d444f886f079e01bc77685830b020d5c88d83dd287640fc10f86c1227e22d47678f71126603d437781ef033e0c0c752856b0de13a962bf85830aea16042c28ebf1d4a0514afb80cf11ba2112767c4bf1e1d22d603787cb0afe160c3ec8581225e1d7445a8ecf1d8522d62bf85830b0214247e546c78d821bc21f9c14303f6141c3f594c10b290d5e8ab85e507ce227c46786bf08e203dc7b882ff062a40fa08ac7310a6501be03790e30d8e18dc1f99097227e045488d85370936400c1ab91570d7e11c40078005083622d41f44357822a446c89f806f21c614dc1f9909709361b1c80182ff207e0d5c18e8f70a00718dc46988d51172229420d800307d10d5e1f99097227e045488d849b0d8e00e407b8356822b44fc36383f3212e160c2c083dd287640fc08a8f71007212d407a835786ae0fa208ad0030229420e02e9440a0fb03cc6354c198972128460c8f70a0e320d408b4fc58a6e1e2c75a43f387e6446c7e2915700de438c363864b0fa61f2c2c0913f20bf1eac829c5370f163a22760c6370a6e10521f9c6c71f8a455c2ef83d700de438c31b83d3022a3b040f2858303ae1604a1d8fb3207e3dc410f86c101ea414c24884bb227e05ec9cd889d126a24f485f88ab121a20cc1f980090235414e2c1858120831224a3a9025802e16e49d54fc59f8a446c80ec4c11e5d3f167e2912f2023131c802c753271d3f162fa81151d8207940eb84fd09ba42fc44e962b02f522762c1858519051b1e8a89011203a1b847e2849100de438c08a8ec11dda15fc2ba85810b0a22748978529097a132c88d8f71227e03dc01c853707c63a1c7418e63113e1c543f888cf22021ce423884351286) (q (ReplayFast.packedGroup 6 0x124462c890f0b563aac35f83d50b5e2134019825f0bba2c6c29f85750c2e213c42b885510a2233c41988a7125e20544b186210c4614f434e87370e663bb426487351e91248601985dd10d60a5c4908859217d21f62c18585214916ae30b913f0b56124443e90051dd916ae4318c59121e16bc426803304be177472e84fd062e16ac423822d02ba213c43788cf128d39762d7884d04be218c01985dd1dda0584b1c4c598b5e2134019825f0b06160430b83dd287616ac62c8eab1e5e445c24884bd1e92211c0b08eec98b3160c2c083dd287616ac62c8e5d092212e42449475204a14f272ec5af109a097c7f78855125e3bf477680330d8217742bf85830dde211c398815b0a6531662d7884d04be160c2c083dd287616ac7f78855125e1b042ee86171e92316476786ef0e6e3bb229ec5830b0a14f262cc6171e92160c2c284911e1e243c62c840d1cba3b8c77090749dc7185c7a484911e1e243c2c2858318b2103417f8e5d9d56127485c4c598c2e3d242488f0f121e3974755849718b23bb272ec6171e921244787890f008639747ec8ee1892a44847764e5d892254b2609c4bd1e5d251e365830308de57fc38d94b890c703dc07a8863121e1b742d5487d892212c424c887c8b5f2274857889d1f3222742d790510d5214fc2ee825d052a3f9411445af913a16bc7cc853f0c2e0c947a480370c31218e2c1858101e603dc247890e8b5f251c2e18eab10c622742d748638b06160435f86c1121e50ec2d545af9f3208647ed805b1d5617644a385c50b8617042df853f0c2e16bc6098f4904ba00fc7528fa7121e42a41ea890d0c76403404a802d01e603fc43185aa98273e6475580371fb6176412e822d10aa24bc72e8eed11de418c83a873109721bba2d7cfdb0bb2227c49a85af006e397477688ef20ea12e41f34947928e3e0c2d548639f3642a41e982f9043e0254609829f10de087c48683050c6a218a609c0951f3642a41e987d303be41441b582950452213c48686350c6e0a0c15190c4928f420c7ed9477128e3e625d5c33f0101251e2d780f506523f6c02d85830b02177401b825d045a106442788571d5621bc4198bab0d7a1b2c4878f2f091e124400b811b105b056c04046198bba097478c9541045916be7ed86171d5a3d222d5c5830b0a251a29fc5ff0c0217e430b882d1dda186429f85af1fb623bc42685ab1e6a3d22477c17900823cea2d5c5ff0c0223bc755882d1dda186429f8b1b0bfa17ec2d185ab0b0615d42c0803121264ff4427885710aa233c419892f0e6a3f2c487473581ee1294237811b08e21bbc37881430e6a1d94a9248ef8c3214fc2ff8601105a404477646198bfe18044778619092212e4251887d9d563cbc487461991de17fc300882d1dda17f42d185ab0b06161430c8eab0ea6304c206889d109a21f418b8fd0982723bc01c85a30bfe18044168eed0c323aac3a983e7113e21bc2fe85ab0bf23f6c5d59477109a21f418b902c90fb00e41f3889f119e21bc776857f0b0603d4635830302b60574198853110fa12f446f890f09d611ba5d5c329066640b407a83028c3323bc01c861921252c6e2c185851dc6103476e46198b4616ac30c48ef8bfe18044168eed0b4616ac30b8f4921263b3c890803b121e3aac2508619a9660f9c30c9516916b58bc116482d91de17fc300882d1d561cdc27e87d90c2e1f2c3ae8f2d16363d2484988b5026a05c4688825f10992c6e47785ff0c0220b4755873709fa1f6430b87cb0eba17e40868ee1116b1604609857f182e22d45d58b1a9dc307940eb817b067e2274a3b8fda91df17fc30085f911de0584770884d1f0722747ed805b076123be30085ff0fb213f430b87cb105a1d7479688ef1d561cdc7a48f8311693b862ff8601105a3aac39b8f2d0b4616ac377893510de17e40b0884d113a3f6c816947701ea3b82416cf2d0bfe18042d185ab0bf2160c2c09157121e0f74a1d91171e5e130436890410a7e123c01c80f3003e0f9c6359441113e05847ed8f13205a21bc9d44823904620b29ccc0370235455e8ab84651e5a17fc30085a30b5617e40f281df06460c5c8499041021600dc07b9399023620ac418886f10aa08b412f884d113a3f6c81693a99dc251da9ccc3d70fba07a40b0884d113a01047ed822100b653f401680952485455e8ab846509fa4e3e19184d0a2af14fc7968617116a44fc2d185ab0afe03dc01c8c6b07ce23bc44f88a9119e20d42378471023a141c38195ea9e5b17fc30091571e5a3aaa8abc4a911693cb624885ff0c023cbc48784931169251e816840d1fa1243e2c185851fce1034859484d8b061614789840d1dfd16be2c18585080909c62158271229a44fc02987dd03d2160c2c28eab0bb216bc32182a3012a0a04216884d081a0b1a426cf99215e41d401d83e52af63c622d7c0531d5617642c185850b5e10347cc90a9205a403410c83d30d8218ec48788151e3242ba2d7c0531d5617647c08fdf1fb63f447e6821907a61b0431d884d10b216b444e8efe8b5b097c7f74271a29a44fc7a480530bf216bc2d685a30c0217fc8498eab08563cb41388fdb1fa25104024801d00ba454477f80331fde213c42b8827114e01c407389471f9a023c40880f91fce3ecc787953d0a7d251e02187d303be190c1518283010a06e41b5427180a61f4c2c181df0b0a) (ReplayFast.packedGroup 6 0xfd420c84130bb631ac079843b0a8f03dc07a903489c3342c2828d0e8877160c2c086d1091d0fd608a83f500b6160c2c0843b0da2123c00b882c88771064209831b0bb600e41f388a910b210ec2d58fb08877106420982710bb600e41f388a1102a138428484dd087658da270c4130afe160c73d84e10b0614443838e7e89c315fc2c1892087eb1064209831b0bb600e41f388a1102a22a442c8829106a227c086857f0b060fd42a3874d09c21344490ce6d0a0e39c23a6c74d1e464ff47d8474d8b021b442c1848f01e6058408e81a506423c1a2a3c3f5063644ac0b08f2689c3204c01c85db063609c479182611ff243d21fac10d0636075c0f2817b04e2106420985db00720f9c4548829106a227c2bf85830b0216145fb8bf517f22fcc5fd89b11242251c1fa80f722221c1caea43f587ea0f4408b80cf102207d40c2841109c23c8c13095ac89c315d427084dd1dca1d342a349478b02160c368907d091d248608685830b02157c26881170da203cc2474419863607942bf858303ae16048458419021a104c4908f0d02f605845fb8bf517f22fecaea87011802157484849218832160c2c08947210e1b442478f9301e6005c20985dd006e248408a805b1059251e20c80f71f2600dc2ee82710636422c26e84130b0639b43838e7f1e8e248612e96388637185c18d913e90fb00dc9e8822c86370c6c8088f93006e14fc30c90808e6758a47a444c591b2250a21dc25d1f550c6e138831b087600e42098c130ea613148318f1e898b176c1f388a1102a22a4414889f102609847fc90f08877185c21d44198c2e44fa18dc617087613142ed8413007203dc1f3889f1152233c41a8859023a1ccc215887d045a3e7c7db841900de0c6c7c4487d84ba0c8420c47339f8616ae12e822c898b185c8908f4901ee0c84262458d8fe253aa262c61722423d2401c85db08260f9c4508815115220d408e84c504ba1062262c53f27c510667db81a51f19045630b84191fda04547a48ecf1fce13148909001093a3fc2262c4191fda185c08a8f491f023b3c7f385dd043209c41e8853f098a400435f858d1fb221f41f3889f119e24347f886351f4e3f7c8a6806f1fa116368008ecf1fce1f4c3e58581099210a42168fdf1fe23fec3d58fc4898b10647f68617022a10ee8908f48822b3fc408a84c5200104562c6841308763f6443e85db07ce229449781151fce248420c8fed0d7e31ac377815b0e6516367f8843b022a043426b84c5882609c421d8fd910fa176c1f3889f119e22ac08a8fe7124216347ef853708e216c426284148b1b104c08a8fe708763f6443e82710bb60f9c44f88a3124e0f4429f8f9b08563e9c7e68fe31ff618d47ee86a10ca21b2c3c88fd106363f5221dc1151fce3fc41388fe3225e10ea252c57f0b063d9c1a6852c822b104c20c8fed20163f642ed887d20163f642c1858107ba50ec7e889210afe129425e90010d82045463544a5a0163f642c1857f0a5a3cbca3a873120021af4a59441984e207943e5857f0b06075c3ec861709fa12947ec858d021a104c20c8eff02f605845fd8bf517ee1374aea8fe709821d722c6c5830b0a3d247d984291fce3f7c26e8e61098b10cc7f144a584e213f429f87cb0fb2185c2ed887d0b563d247c082190b1a3f9c78784c509223fc43ae84a51ee116361e884dd092a0f9c44f8813119e163448686bf0d96400418e8fd08b5716ac7f849218b06160407b80f51fce3bc47e845ab90fa09c42ed841307ce22a441a889f102614fc2bf85830b0216ac73c8e7b07fa157c006804900a231c408b8eff017202cc487c15b00f916ae43e82710bb6104c1f388a5125e04341ef84fd0afe160c2c084dd1fce0f74a1d85ab1fa2136407a8c6b0e0e518a43ec03b1f01218e00083e68b57160c2c0861707ba50ec7878f2f1fa23d2477e90008833106421dc4291fbd10661388edd1fe210ec20c9000887713f43e587d90c2e1b8439b875d087510662148fdf0b0616042fa8ff114aa10647f344a5a0021cdc7f6441989ba14dc73c44138922104c7978863006e17742d582710afe160c20c887d210e3c3424c825f27fa1294845487d89223cbc01b85dd0afe160c25784a322223c7c12f93fd094b1d4c42b8531104e502220cc49108263cbc25284af0946106488844a58922104c79785ab210e126484584198afe160c3a981790a61104e43180370b561244138853f0b0616042c2887d1fb2428c252908707ba50ec2449475205603cc01285c10d7a171c212907b08263c34a3b832904ba106243ec863006e17742d58491021a160c2c084b9290a40041ee943b091251d482480f3003e170435e887d06060ca412544138bba08641e8805127fa213c4098811121a104c329487d9bfe21d2431c5ab10c63e4c25c8fc890c7218c2488f2f1f55218e2d584a31f2516ae2d584910b7251d42fa887c8b57218c24885ab200a21f643e914b094a445243ec4b7093e4492431c4910b0616047de84888b5712442d58f2f0e6a452c258912a8e6b12dc255913a8b5716ac2d7c4ab093e44422d5d115093244aa138c2710a7904560ad8115296514f62c18585211909c62d7884d0a7e185c2ee825f18b2243c2d58eab0a7a248443e82710d7e00cc43184a5045a58e442a815b02c224bc77686ef0e671cc4a3d453d8b5e213401985dd27fa))))) (q (q (q (ReplayFast.packedGroup 6 0x4f92871c7170e812e9614c8d7e866b1c5c5d240ad85321f248718da7195e43f43c680ad1ad60f2c106821117a22d4c036808322f102b665785bb0b721f7c3e887dd07060bac1698c4116a634e4adf818d040a035c9d481eb06d648d419a810304aa45e40569479282d438e14c87c921c61e443c69294a7cb1f443e487ad24c24f949f453d7806a4f5a9f2c28d246e16dc04a82810576489c3e493f528020f2ca5782112b5645ac12a93e51a4d50063e493f527ca349c16f8e5aa7fb01749a553f985ca0b8467653f585ce0ba432782e3167a511467853efa7ee25529f4d3e51afd438e65990e305da51146b753e58f16496a9f0c4571b093b867708b4505da2c929efc34b0c614f666af82ed19454f5e038943912a9492ea478598a2af06341b550e399660bbc5ab436586560d942f6929690eb02cc632478981ae0b021b2c7d10f921eb492f85bb0b6e1e241459247012a2c6c9d48281246621d49f483650616455c9f282df21c5455e1459247012a52bc34995ab22ee09549f050e38fbe1f74676935b04aa45dc01e80ef2aed21d63e482e321c64f7a3c4c7d10f921eb4195925f0b761f7c3ee929b0f12369c65790fd10ea35ac17582d307062d4c69c8c4101ae56fc102818d275209e40f5836b2466040c12a9177015a55da43accaf079608341088bd116a601b48ab4789a4be1f243c483c305da438c9eb4789a4be1f2433b88752466357ca2683cb041a08443c4825522af020c8bb4789996632b459287890f1e511c22d8f09920a24c435548758fa21f249d492471abe0f2c0e7836d22ae492a182c353060a3c2443a53c385b234e29e0c0d7040a03c29dac03522a7013c11e915300e1492e87a8c9f06aa492a68dc05d08110ec630093c086574ed4354832b07620a646bd43b18d5216dc2ea83b1051a48dc9d48095244e0a0430082570552346c92793c18c42246448f93ad114e4f0c1f24d1b8852346a1d8c6a90b6a32bc12b8261244e45ac9d494fd246e0aa431c9645124624ac43088a72782087492984292886493a195c6a90fa21f2492f83b10516491c9d4923304ae438c61683850656349a1d8d25f0fa21f24657825704c248cc9ec83b10dfe1eb29f4c7d10f920dac0e7818d07964f9416f8e5b070a31a29f2cd27070233b29f1c6951dc521ce43983e4a75316dc2da93a8a7c3349c1c28c2ca7bf0b9c17493df0796084459e83851639346e3e887c90f62496c92f86a3051a48dc04a8b1b05020aec913825721c6349c61685652a0e346a9efccf1070a308a1d8c5b70b6a45dc02d94fd07620aec96c924b248e0d546ac861b1ab54f662db85b50f9245dc02d94fd07620aec96c924b248e43f48ab835505da35429ebccb318360e0c65053d185d635aa9dad255276a0a6494153b5a4aa44ac9da50fd9b4e356487e8377295e35aa9dad2830d46369c3c8927ea7530aec124801d05014b663e8836906d60aec04e8280a2af0f2ca5790fd05de084458f8b4306fa2d5a8a6d28305324952897c257245544ae3e887c90655440e16b8d7aa1fb3104ae18da6a1eb16e42da83330762007c18850e38166525ca578ced165a0ba465050cb87aa43f285fc5db2af93ee62f18fb8a14b1424b2150938db6560a846c5052bc1420e3e895baa0fb07eca3e5063844a55622c9c55b0b2541462ef90e2986f1f9c61b486b8bae21aa820c5e92c35211e01b8846a07f07d4afc50258fd6567246dc50511b53f36b1193f498173f747e649bb83ea26ea5c6cc0b1719251e2af89469ff3066c8654413893e104a757c5db2979292e1de8a4a9d533aa47574ff78bae4fba7a0c3b91e813fbe28895cc9fcb1fc4a174fe3806642fa52ac5f514a90d6e1be835a891712fc245495f83ea54da137c21112bd087610e826e929b08644a648f18ff223c254ac2a32b6927ae06c9450822b04547fb49d59fc6275454a837513d527561bb838313a93f8e5418aad06fa27627efc29505124b627eec2d5059e27ba7eacfd5059a0b4c4f74fd593fe0b2c5134fcd92e60b2c4bc4fcb8bb625527e2c68f04f93ef639695a09f4f17b43a793549f07181430387e2986f142c61b432f8e2e0cba7b8c0950122490a7b3c4751e692df67418b7d08ae398a79ac18f0aa93cb6104859c9e0f080cadc4efd8fae1f4436f94909dcb10942174485803e05442424ee38c1a1022770c2f11abd3b761a082469d9f0c5418981ba9d93161406c81ea9d5707e40b249bb8abe16524dcc9b91376174a581c7312bc91d36282874c91ef23dc4694aef95de141c5814e518aee15ec7644e3d8a1a15a490c4c179c7a11547284b8d971a305c5c685031d9139761d2944a9bff1a342e94d0b883e3166ac6859f039e074c2ab8c138fa2217a58dc095050526c63fd875c92c71604ac74947830a20b22c9c4ff12ca558c2c948f383ea06a2416c1f50355207e0f9953a8e9b1fc4ae945aba1d63e6c81344198d820c0a1fac57f0b023a0c639856b1d110c6e1fa901d04e20c6c21487dd0f96160c2c28617085a1ac420c90fb222a43748a186a10866137474f441988321f743e586170d620fc42c185852206137429b8e6111e6433a20cc5830b02106426e8e7888331f743e586170d6215fc2c0911f21e21a842c48ecc86370c6c1fa912b0852436480e91110a6e09c41f88429207e4362209c0f7103d0fd630b913f062e) (ReplayFast.packedGroup 6 0x2d4c69cd3c31ad506f60de8ced21fa35ac1698d389cb343f46bd40a38b7a028a72ac03b07cd359e9f2967a82b303ec0ac4d61815e05226a8c50d0a223642634d58702c930e629a84750a650ffe30183fe982f065c0c8848c97df209c03849638a221fc44a3c16727961cf2498c6371f712416774884e90bb007c03e482d873a1ec23aac03b2cad1c2631c8655124624b44308859277608aa355c60310b917de3aa95fe858b51bca3442bf83e607161c1895c837b33b487e8cae835f115465640a381460b143e48211079616dc2da86930d2e0364a00834906960c84318947d0bed028e16281af014502b60c295892b49028e0518ced015a0a2414b8295058a06f40e29563057e097412782df04b6395463486ab014a03bc01e80d70d2a1c24a2092ca8e1316ec3ef87d10fba1f249d48fcd00b64ba40a48341067e00b472c8bef12c614442c68c168d57462c9d49186857f028cab18cfc838b0a2414b829525c24ea4958824f19fa0b9c6758c230fa21f243d8933b0ad633c2051c2c5014607143e482110b3d071605180ad057e093c12e81c51b3e0d241a5833d17a236947f28d4a8c9b0d3c31841c5857e0b5c69882c50d26028e16281af014506f605982c4835f1f24a70416f8eb618c2051c0ad057e096c162816f035e35ac6cf82d304021fe469c818106e2028c1e28c41113221040de881f073635620dec7d10f9215a43d587091b1d06be17690fd1ad206041b880a3187207d487e86951ac211543fa80d70b761f7c3e887dd0f92029405794ed1ac615a40b48597281a24041058147107e07ac0be882c83031f443e487b082df02b415f82c502de35ea051c5b5014505be127825d0baa19dc17690fd1ad235bc34a87f51ac211540598c3912be07d447f8901120a22fc41f89310d5619340d783712a7e40fc4a38037038a0604117843f02de106a0d7c67721fa1a546b084550fea257c48289310d5615ac0d7837d0f1a35442db93830bda0c5c96c92c6835f257c480883f11fe22fc3e88677207e251c0e2817d1ace10fc2078556835b06b40de81ae857f0b14adc80b318361f2410883cb06e232bc33b95c506960cf41c78cb31962327464f87e90e2e0edc0c18767040a167c65642058aee43dc81f40a381ae081405181b307320afc34755b9a7b232baadac1c3035152be1d094ae91071d9c44155a183061d9ca5942bf8fa21f743e487d728a20afaacec5270b4154fe2b5895f285f50c40d753d1aa7e328a162c3931dc216d43e887c9067a0b14009801504964f4419083170796073c0e9836b0d1d4f46770833d07260b14022834b0c6217da64dc4b907110e4e5b18c9b195e2d4c16a8d38858b16dc2da82c507420e4c05f801d01b650ba162c7df0f920f2ca5781d3010a02fc160801d05893b869ad8ee1195e4f445a953e3a2ea019c9f1558f8fe6537a5b8cb7105ce0ba41688b5aaab3018c1255441a88218c2a6fc1f929bd519e049946687272c6c1c98084a7f30d240414b6396c60ba416882e3164d4d6e9fc935b05ce0ba4596547d807a020402e947ca883035c3e887dd0f9203bc01e94411f9a016c1a38080815b02b4ac7955899db33b417382d105c632e2ac7d57b2b0755f467e82cb1bad55f616882e3197555ee3499438aaef50b4a1cd4392ac70b9cab0c2e319c9372e0cb836e99db372c67682cd198945d60338248a2cf459c12b9174a87333f416f8e3480eb50e403a545180c65142916d17104aa48b2aacd54101594906946828d24815506a8b82e905c62cbaa9fc2e9165d502606d940890b7180411e885b0c4154f614691688d4b1fcc0fc86a4aa774a0c146923eaa6f0f1449c8740aa67013c9eb55258e2e30da5b1d52516720b2c5b15525859e0b84662551799fa0b845c055079fde572a5b8d67d16e20b345b14dcb85be0b2c6e553f9a7f24d6c59c51538062454a581cb031d7153ae288858ca97b14446cf54bbab920a02a5cc38f07460e8419e8d591b4e31046a583b503061d9c3f394b38e2e0504a2954b1a516095c91654ab8cb607aaa4bc05b00b20ceaa47d17901d64a12a42c7f103f614442cc547d88521132056c0ad1af551ee5e78505179951be28885091b2951a65e98da10a0e365aa33c1b3017d326e64d82d705de2cfaa2acbc105ae2ebaa00c5b70b6a5002a20c7df0fba1e24a2a808102da07ac04e9440a8ab1f7c3ee801d28f25106a208788a8a30cdc1254c9b964a0b7464d53b3a7664a5c3549282a88f05e40b684f8a8830d843475421912a21ecaff53e799460bbc5a346a5abce587c1e240ad815a0c8418f93d907460d2c19e83490d4a2ebc16b82ef17821a4c58846a58c621a9294cc81307f91a963e887dd0f9217dc3528fcd25324ece35386a325014a669d993e724651a962fb94210d461a9494c91cd22ea0584a2082551afa4f146a0544199661e2c9485421a76650848bb543b806245b2a17c24b058150861308ca2a7d307e49f4541796220bbc5d7540d975e0bb45e35409812a0b02a02d4c10b314fa628893e8a80350b407880d90d2d4fd6a52942111e14fa63fc953f11e14f96a378070a1fb357c16d8d30974b1dbca44436586ca0b7416d8b4486cb34bc1788b3e8657041424740ad865602b41b2435786ae1662056c0ad21fa17b492e87d10f921ec45d250fd8bda49743c89290815b1f443e487ad015a)) (q (ReplayFast.packedGroup 6 0x3f7464f837d0e313f7616a94311a551c6638c8c9e93e3287416a89f094373f7450d54b98d0a1f441b5836d044a0c341408029292152c63a194b8a48319ac3d541c38f9252bc0e14d51a4822f4c6a88da0a4834904a588d8cac9b353c6c981412751070e3a1947d163e33743f894b103ea52e466681a78ad2523408993a91202070c41f81a69a670cf45a04ccd999a34caa5cd4b9175d592ea5f85949a8b35246a295d51a9d591e3a19440ac8b588464f56438c7a19d2b1cc6452b6158be3e887c90f5d58ae0f785951206240441c883f2b6b56d40b255f98c0a18a26ffc6911bfd578e29a93d48a8b151421f553b8a3254eaae9c30d06d556963f386e70e7950ce0a39432ab43143c6b94b8f8f9219dc5c783a7178a58845ea4145928a051437095d2ab271f443eb84770dfa1b7a518c3dd07b228c41798a20aac7010c09e553b88ee055627b84f302aa1022a81c3dd07b213ca8a9d15321c5530e11283dd0dba174aa60cd7908aa35c2a58d2411aa22f2aa0bca3d147e174a962c03d0101051638d81450fa21f5c46e887b25894f660fd85112b8650c448153a98a1a07ec08994c129191d0e3458d7b0e864f62945c25b25151d0e3498742a5db088c11087888f6f1edca5852e9a74e13e23dbc25d0f6d4b16274959308ca0be436f52418a1e142c5e747b7849e4b123a1c68b24811cfe3a187b70e7d49069f38d7a92f325ec4bc85d29b7349041668d029b5736e4a9d40cb9b5634c2051c0cb01464af6345961f2c31490668182cf16dd36ae16c8b469a07370c1728b5c81970d240654ceb99d60b841658b6499d7331c1678b3a99bb530c6564c1b85aa327a58fcb1f183533365a582d5194d30aea0b8cb297c713e49d484f284d3026414040cb81462f8c065826897c7028c34580cb2c312f765ee8be3059a0b2c6784be39b9e0b7c6644bdd9a7a32cc1698d6e8197558cae280ca94bf56c45dc40cb8196297c6bf82cb1a01297e051868b2ac6032c52f4bb9a5da490252fd5c51bb5032eab180a32c2a032a443c765030a1e5ca8181a885fb2ee41658be28197028c06592bd0d162f741658bb685f70bec1658cea85f7372416f8cc28197032c95e80a304d31a2cb0f423587022572065c0a32b4a558c0519557257a1a2433b8dab01960b2c0b1c3b91a0634842be87e729da0cf41c78c2b199a568466e40cbaaae1a2434585d50cee37cc6ee8a5f0fce15f4a76833d071e31446d78cc31b7a07bc0c183b702821c5c3b39621122a245c3e1883710f6073444395e7065e032c1ae825505fa0bec1348163022208d26d5d2e91b5555ceab98798a5d34af416595630146555c34483b90fd633cc67f94ed067a0e3c0688511184a332caf18cd69b57558c05195570d1619dc6d54db985120a5c9744dab83f61fac2bb8cbb1bb2144419e838f1b5636e41db95f897b71d9c48a4bb5976a0b7c1658bda976b2ec41668bb499d70b346754cef99de0b7c1658dcc99df331c1668ceeac3f587c16f82cb1b85587e65d82cd19c957fe29995ff0a694bb6144829725d94af605192bd1afa569631395a4a30b050419e8d4c90ef097412791848ec71d8c11c8876ac3712ec27d52bd81461a2c95e9619994655866af93c585a634c295ed5630f920f0c108859f278944be89792bca81b08cc3b3940ca78b357c5e4956101461ad430b87e70d1635e42888ca3067a34c49e28d40ac2f0cf464e55ff88ea0bca95ed281049e4af2a63d4fd298d57e638b95eb8ece50c448a55a181a207bcad054b3830652ca897c25d225d57a665695d5194d578e2b595e1830605049e9523184c2095412d9230abb70a248c555d583f630dc37387bd20495736b16873cab971c5cb1055c38a2256ee3f88598ab4b199c35a4b5bab4a56ecae182df05962d6aae1cb4505a62cfaaddd5a5164a2c9c1668b2cab4b569417082eb05aa34baad2d64d05ca0b3c65c556381461a2cab195a52b732d741658b2eab4b028cab1868b059e561e1708cba82af055c19d557d842a58129e2c2332789558e6518b4701461a2c16a8d30a39b096c8e655618cce028aa9fd43103062112a76c3a12a8d539e910825d23a1530e5a882d51a6d1e6e0f787e70ad61444ab9879aa9732c4416a8bc0a8fb32c45aa82d51a752c7e58f82d51865505e5ab82d51a79028e05183492775028ea0b80a327762f44a3e869317cb2f941658bbaa8fb2c641708bbaa82f4eec1a480a32776505c3499455a8aa0b8c1688bb0a82f505c17182e9161d5026a04868ea863050441c894502ce09848715153a2a65012a00c45b08aa2d22753d4310b291a5e028963d1d4e01c2051d3bb0146513434b94010cee0e4c34a834b2a2e2d4c6d28d8503ee15f406394b881471a5ca00815b014617ac1c980830d2a58747e78cfca8031a5c9f3d3e727a30b8c9e8469781464eec0ad82110b6e16d4349869701b2500401e842b010251be02e844ca88355f465182d71a6150361db871b2b3657fa9ddd3bb287235ea9fdd3fb02cd4f0e2b5838327e94eee9dd82e727b14eeeab093d8a75305442465267860e2eb28d0d26704b646827e7cfcf04c209748b752d983b20cea8d5c141065d43f60fa8379298543de2ab8551032651c27e7d28104b646aa7e6c7f929ce23c27dcc7f11ad53ba638a84ea9ad707ec5b845b38b661bc25b8d5e70a223f3a1b2cb7106ca) (q (ReplayFast.packedGroup 6 0x25d45948b2b04ca060c0a0817e856f058c5e595c5072508e62bb8ba5137505fe38b83b901a23d044348949122e0adc871873d0ed21db411c85d90b65058e0658719059619dc0bf86c90d121b94aab81631a451b9606582cf05962cda364c17f01961c641658bdb1a3d05fe0658719059e0b2c1dc8bdb1796028c3e486770aee07ec3f8851102fe52bc3648fdd0dca555c19e8313183e30c44e589cd18421c5ca9294910ece24546139593028a30a2372c7c9295e2c8a364d4af185905fe28887f103f6032c38c82cb07722f6c5e580a30f9219dc0bf821107960cf4190831306e20e3c0d386c90d121b9450c8a171a12334c68994911dfa03440a0847b16423472372c7f1059615ac2ca88ff110257ec2c68cd913f627f466d949108f63bf2364c7f10aee0ee46938ccf19be1c5c44195fa82ff0e4c0518fdd0d12032c16782cb0cee0cf459e85110fe207ec2bb83b90ad6165448188ff10f6251444095fb1302260c5b48b6d0e2e46ac06889130e7a1b24372817e96bf065ca114b218abe06149e94a6987ba582457e47199796032c38c83a72b8a2c8460d8b63034e269c5af82e1197d290e8e1828d239d1c665ed8bcb014619dc38c8a4314d253b47ee833d188e315c6288c1d18920edc38b87e70aee07ec28895ea94d31f2410883cb0742314a521c7c90e3208441e58bdb1796028c33b8b610d120cf47ee83210626290c52e8a611bea37746d78dbd29223bf43f3857d076e1c5c5e9876708ca377c48a959311ba57dc6f34a4383de1fc428881a7148636d45358a691bc63324a488efd286211ec48189bb1bdd290e28887f103de19dc2b58595120623fc46e88eb1856310461a89f32862290a620c7f10aee291cae58a44986b524477e959308ca11ecafb95811bc930ae65f94311b592d860f78df11bf21fc4288856b0b2a0cf44818db12862331238ccbdb1796032c3e4871916c253b45904b61a95e314a38cc33d0196028c33b81ef07261a247ee871916c237d46ee8daf1b7a1f9c3b3857d018e0edca594b598ad63a9c81f47198a221fc40f78c2b164e2d9c38c8b5898570b846648cbd196a32dc2b580c7076e578260dcb6105c2330a590cb2105c230720d3c7f1034d2f6e5e59440834f14440fd81a697ab58b43a04bd38fce07bc28781130dce286a5e5cbcb0d162f36a1c80ca97971a4c3458bcb2a2e032a5e5d3d101952dc60fd95c31206251428887f102822dc48a995d0978b0a3491b4bc38df61eb25e0c297051247825cfc399171f0c348ab474382265262065c7432c320d2c0654b41a4fa093c95c4b3fa2fe096c9154b1f8c0a18b251bc0210811032e0658a36927307fc22b859881970d24065432f84b64602065c0cb1791070e0f9838312ba24e4ad240cb9afa070c065952b2c8e1d0c3e4832f1a7253845a9432f87425132065c1c3065e1f24a708d5f0e86032a51ac39b12f31a143e8830d14691d8e08981f9070615b44ae8895113220e442095b4865f070ca2683a3167e070ca2696470e861f2433b833d071e35eca708b1f185607bc3f3832f076a1d9c0c187631682351c2bd87150a12588448b8915106e073464f80e902cd1d8e34386890fae1464a81953b12f10cbe5a18c1b1a5905fe38b814107721f9c0f78879103a244caf3832f02fe1d8a5a0cb4d19520b5469a4b3f838655f40e18b412b421a1ca268743067a0c8418f82472c2a2c7c6668c2b03de044c3f386e7167e327450dc1410e2e57324bcc6870d0a1d0c0518979143652425a0c1c30e860e4ca8e9647038651346c78caf014657e462081131b4e1b9c190831f29cd28fe38687ae934f1c344d341c3838628de3a19618946b52e41b48943832a0a020e1c1c32b8a250a4f8c6f9134f1f443e49240928727c45e98bcf0fe215dc05189a72c8e2f444d294910e862f043e481c304220f2c33b8bd5067a2f0c38b89431fba0c4cac98baf178a50345e6494397a62f3c3f885771aa22f2c61b95a503ea250c5c78b9e93e3070c4f88a352b8a36a251ac9f1067a35340a08da10aee028c51f96471b4a28f4a4887431a761f240e18211079619dc3f58a351b223f7418995931962356ca068d96946b1fac9d494ed188527c60e196470e86028c4f88d9f067a57146a486891b0615f451b8a35292234dc3e48211079619dc6d187e716823f74189959302c6355ca068d94969307840784b418fce352438b86771aa23634ad289432c420e3c6ab4b3fa3a2093c8ec49f18f92070c10883cb06e2591c3a180a30cee15dc0fd87f10a220cf44f8868929da57147ee831316822cfc6a78c451a7a36246598d5d076e0504068953e967f14443f881fb0aee1d0c0518677167e2d242ca856b18752d2638b890311fe50c4b224b3f8d1230d46958d431a7e2cfc2b583b901a2060cac98d4727a52d063f88d45168259346224b418e2e0edc28887f103f615dcaf495d528622f6c6aa4b3f9442287ca4849f18a221fc40fd8d4b2b8a0e846d38caf18821c662b59431120616520e1c74316b61d0ca3e874319ba1f24a5781c30e8652c458f851103f61fc42bb874301460e4c344833d1fba1c6459f8b4116862d2464f83b90282060c06888448e33028c3a183931fba1f443e48a1b13e21c64a488c2b0dfa0e8c33587ac9fbb1f241c794b9039e0f2a64fcb2528622d0238cc5110fe207ec2b585951206) (ReplayFast.packedGroup 6 0x53427d4c4b9cf6140c5fd4c4999fe33ec2828cf6988f33fc67d8511176d311667f8cf50a1633ea621c04f188300cca07822c986b49a4971828f262501d64aa803500e92e9618b87ac8dbb1b745d24c2f806e3f4a616c5e124d52ea68cd933f24be4c4c1bcc0351f96545485d437386e631946af83791c1521d65d4887497e31f443e48bf086e70dcc1bf83751aa50dce61d837318b530ae29a89a9ac3614ca43aca3510e9269e4d389a91cea140c73f4c29a42a12848fd48f3830a157c4794c1d9c66307471a4c1f8abe2ae215bd507056e2fea60ec4551c55306e0898e3c97ff107c2264bed814a35824a1d493128651ca5f4cd790a222f225d4ca3503f207cc5d44be797ce0ddc1c18c5e97cf38a41ba8c9697cb14d423c8532872f09cc1cb82a697c3226c4784bd789fa2f5a5dfc7f10a0a492c3a64ba3977e0bc45d14bdf8dce142c2b3949497b71f9c288943697b304340b24bd792e226025e5c6a90d4e4e5a5e1c7d10f9228fa5dfcba305b237e25dec39706d92ed6100859896cf2d9c5ba4ba1874a2e825d9c93b0f252e86339944e92eb1f444ba866d174252421abc7f10e2a14141ab4ba5821212325d1ce5b05ba373a550c71715412e861d5912a973b17a43aa43ff80aa0ffa5cdc03d00f92d9e5b382db17352da65ce967716d12e765c08b6f05b62d7215bc15b2a0e0adc2878e70971b0a9c1e58095039e19125b6c6a91fc92da66eb82d91c692d861c180ac96bf07cc5504b498ad655ca598c1fb12c52c8601d803723f12c4e3f983c49607319c707837d1cad2ac6080813c95530ddc62d4aa581b21132550c7f32a6d035606a80688c8b1f4414f836b0c892996019941094bf00cca07822694bb014402792b6949311e427b4a35840207d40fd8ba293e33bc426949a98a1e142473649a797ea2fdc2808bfe8c8b191414249838abe15a4737460d8c1a10124c0d5d72bc925e61c18e8092eb0eac37d948692e3540c974488383a22d2243acbed03de319a434cb8d2a0e2c0a3b6cac5157e141455b47438a0a374a049c5051c5d0246049809103d51c669f395168d930184204468786922d6a0d3c1a7059e56e217ed5db22ed06b63228280828b06b40a280cb069250e20d6c14506924af20bfcd1b288d058e2828e7c828b032c5e58163028a51545f241458d9258540658bcb02c60bf40d686c9028a2ed4aab94ed071e571419e817f17d22e845ef8bd703ea54920a2c6c90196058c5e581ad01962ed4aab838f2b8a0cf418980cb176a53b4051817f135226aca489593028a14145f041ad97ce0b2c5de41458aee032c05186770fe205fc4d489ab17d22f845ec8bd729221c541da8767028a24520bfc2cb173a2ecc3b48bbe82c71b245e580cb0f922f6c0d682cb02c606f469294e102fd0c360e7956e82c70c340b180cb035a0b34a768e36861b058c34480cb035a1b245e582cb19de30bc68395572b8a0e3c0f7833d1a52338466895fb030605047a08884856f3fbc746416382c6269c15b8163019606b41668687061a1a140658bcb0a6a19ac52f46878d0e058a372cfdf24aa0a2c91f4687aa3a1b2215bc1632afa05fa0b1c0cb0d9206b41668163056e21d2186c5110a1e390a0b1c6c92c2a028c0658bcb035a0b340b18687061a0bec05180cb179606b4166868717ba144406582cd0596028c3e887690b1a1b943a1871929211d0e11182251546372c541471999aa2d7c67446e587ba0f6c2a88aa48d0f1a14343837106f20e145588aad1c2625e42e9430d82c607bc06581ad059a2f2c051830d1cae2a9c5548e430fce15b437394910226221c7278bd3214a380472584812bc50c3634280cb059a028c3e885110dca2a745508e4729221da4706858d061a39040cb95b106dd1b9628887f103de044ca468569285d06b60d68bcb17b6375a0d6c1ad0dca571436446e58e321b240d68bcb014637ec3728a6714ca5244aab83710fa21f5c3a18de12c0637cc3f586fd06261db436f847b1bd91db65338a65292219dc7ee833d062636fc6d99593076a37a4283871b04711d0e3a196151be51d0e089856d0fd61434b1547198d9206b4b0a817e835b2f2c6ec86c917961c640d6866b0d921ad430b951d179637540f7866b01961f443e487f10a221d0c1bf83c5112a25143d586e10e7d1d0e33580a30fa21f245248a4d292227c46e2874306e22f0a3a1c0a3149a2924a488743030628d46db41ad979637640d686c917961c660598c4a86b71d9c1bd9024835b1b245e581ad2c2a07bc0658dc91bea1fcc11a88951132224446e888f0b66377c051888114ba2984a4886891bba15f433b87191b7a58841ad871505f2564c6f3471994ba2984a4886fd061a2d7c61a85651bd506b65e58ddb0a221fc40f780cb01460e142b585951202242c41f889b0b1a08d46e38a49149a52440d68b5f21fa36da0d6c1ef0fe214442b585951216226c11a8901107e0e146e2811303591b2606586c90e320b3c1658b0e8ed315acafd8885108243f238ccbcb0d92032c58982e117611b265e586c9056e33ac06546e5a9da3152364c0cb0d920b3c1668b6e8d93340c06545b38a1e1d8a15bd60302fd069eac38b5c82ff058cae280cb0e320b3c1658b37056e058c38c8bcb074e032c16782cb163a0cf428887f103f615dc344878501960b3c16580a30cee069c7ee8b3112e2)))) (q (q (ReplayFast.packedGroup 6 0x175401d8de92232040401f8eef1db6229447c889f115616f42dd857d0af215d42bb802d227a021c20b90e1013e026c48784b30ae205ac896819b097d243e76d88a511d215ec2bb84ad121e145272dc2e9129937a62508e7e805f396c7dd400181ce0004024805d0afa15ec2bb8ded08be230c40983f91f2d000607385b90afa15ec2bb8ea7095a12e4250802f1bda117c46188c510262284a21800107f23e5c79e8fa909163eba017c0e70baa15f42bb802f1bd20f92753c0e70baa395a73fc3e7299e39b62bc857b0d7e11aa017c03b005e396e2f58fc09caf15f42bb845f11460f82017c039005e16f42dd85751dde3dbc07780ed01f6029401648f78af215ec35f849d1cae23dc2354e578af215dc3c5849d0add384e04b802c9be700ec2bc85771be60fa445288f9216e383e3c5856e9be712cc85b4de78d4e117228bcde72142145c46188ab085a45646f7842921d137be2be85790c6e105228bc5171c1e4552295c0711052233228bc52b1e6e15f42bb8517115e231c075845e8a2f379c85085ef0a563cdc6f98f7b0afa15ec2bb8def0d32117446488e90a2e4d543178fff0c12504c86345178af615dc398875b2272058428b4def9c2618b430490c68a5714ac46188131bde23244748de7214201046f98f7b0af615dc040815b02f244e428a84ab229103362be857b0199393e020807e8a57379c85080410afa15ec2bb845d08be1a640738e0f22aa17bc6d980830c5a18c46708d1302da14ac6e98d3f1d39391e1f28e41914238f64628e0c9c2715f42bd83f70bf218b2700c5790af603dc23648f5915623d26f9cdf322b2379c21690a09be7379c8508e1322aa17bc6f990e9008e4eac2be85790c6e105445d88d51c0223d42bb849109864524891856f00de1e44823831920d938a6350845c9c27379c8508df321d238044618e0f8afa15dc706c6a908b938062be85791156105431b842d22b137ee2bb857d1cc937e60e884f49beb20242cd4df39bce10a48504df180a20fe26f6c57d0aee37b26f7c57d0af6012402e83f9218d37b676d8de99146117a6f3cfc70bd215f42bb8edb1b6a2284462845f05d20bbc3aa4db58afa15dc6da43038d960c0a391c6370835148e2918d568cd308047e64661877e1c8c3f144098cc219a2033c06708113796b08859c9bc3083c2ce4ddd875a1eca6edc6270c4a174a6ecc0a32749102630984089ba71ca427c436386c6569a6dbc68b278e36dc1614dcf8b7e16dc3174dcb84960ce43f14dc78bce58c26e2d4ab278d36fe161924301be092a36cc01d01b6092c9e346d58db21b543f14dbd8e4a1f8c36c84fa9b6f036c1414db59db6228c22e4db382f2020a364d34b0c121b2403393c69b63182c12548a3918e228a6d7c6cf0d9a1f8a6d6c1f12bd9365e3b285610f253646401940a91e73b2c1bb8e248e3f0e0c479471d8e3e1c742e94d898e2a14243a04d67869a18c26b0c8090d7135760a185091dd116663fa81ff08b616626abc72109f135561cc95be9aa70114b2046418c82109265ccf830c512cb659682f105b62c9a596ccb905ba2cb2306d535058e1a543064d518db600b4a54805b058d0b2611082c89a9f0064010807e9a931584233938a9a8f02cc7704d4587b60f5c2e485bb0cea10ba243c6d1090d28de2e28a36945328a4515802c8dfb136426886fd091d1c6605e80b32a561c622dac5b50b7e19d26a1c33f049534fe03f805700ba114238cd3e70e3235ea205c5610dce3842030c40b00c2217a69cc05d00fd34d638687b29a531c0c693c3ab0f65348e3e887c50d6d347618d80528a57083c29588050e8d047e40186b88233047c00281189a2718243164d098bd616fc31f943f0c55175e02886a30bae09846b34c2186ee308266ac39f28992f9e6118cf106fa3352581cbe71605341e7478e33070631d246dc55b11b530b63258c2c971f1dec5c744418d061102242c72509092e7e3bd8b9e9a071dd4a7c4cef8c2645d226fc57909bd33ae2be8f7280cb0f640324cdfab2e520a62bccdf18ae3a3427f8e7e99d3183c9f14a638d5a298a5f8c4fb0a650b16a3482c528f52bbe3f88594949b29345f849c5802e007c04049bf937e2bbc4e249bf99d226fc2848ae899d3144428289b898af337c2858c5699c318142f7862c99bf39c473a85051cd9337600c80210101336e02e8ee299b34fc4a5084af092a485a629cc5319b2375c1698e3499b30b5c1768dc28a9b027c2a6819899a717a488d41af835e32ba668c3a32aad32fe46289250cad32de65f8cb704be094496342478c1e091a2cbc7f51e12165a666d4c11af5332618b833a835f06bc6524ca999524b2c94b8251237932a6654917704a6461a654c25f195133160478fd68c3f545430f4cbfa30645cc12991b8997b12cc1c44cb7a52209649174c678556319a43bd23110ee459a52fc25b14bd32a69198259252d327e1998326993b183c1244ab184a63dfa25fc4bf1561319e12c93b4988709446214c5f925e316e35f86f0979b2f348cc916b04a645ea5e6cbcd24ba09649134bcd84a2097c9574a4d8cd6571452683ab17992aae0498e3694c718142f5862c949b19ccb178703028928065008a6315560b5c5264a6385da0b4c5314a01942627d416d8a0098af140473d4c5591060c340788ec90d91314e65d8ce505b633f2628c5350a5a) (ReplayFast.packedGroup 6 0x15f42bc857b1cf2398c55c847709f2217c200863a8bab187424585170af2166c40287ff0ba9239624581d30b3918ee21085d28917122c2bc85770c763a0a328c44b089a1f5c0f084fa8c7718ec32888c7091623942bd857709da39ea472c63b0ca222ba466c57b0aee39ea463c44b089a1f44abf48af8aa2154c3e8958a8c7715f42bb848b1cc917ce0cb95108917122c6f3865118b2144c245c5170a3e17cc000809b0ca2146424588af0c7623342be88c6919b217c22581d30802167c4048628915f145c000809b0a32147c2f9863b0c0a18ba245c5752c0a18ec0e988af119a122c42f48cd8afa15e473148c7918e39a23bcc7790efa174a2f9c09b09fa1464290851f0be52326344885e8be739d42be8e5f17ea17cc03580eb2a022de240dc5e7093a1e3c62d46518af615f4328841f1cc2194420f857d1036232428f8e68919315f42bb8651083e399240dc651083e026c00085170afa232489e881b0c76397a40dc09b08ea206c88c48c98ca2107c6fd8651083e15f428c8e5f0aea000439888af0a2e15f4463c6e71cd522beb0287ff0eea07549208cb88ca313f42bc8de70ca2187428c8521115e2fe404d85170af21754743955d18e6044c3e081c103961ee45ea48af8a3200ba40dc09b0a2e23dc215914e8e6f036422847258af23a0a328cde70af215dc28f8e828c7744f425984b7212a58a47b7461d8af215dc74145f38f8207040e587b9279917567378e890dce3a1a245c6892bf1117630387250ba510763fe86b687df1a842f9409b8baa107404d86a10a2e15f42bb83ef08ba124425d91131cda18ec468445d883a0fbc04d800119790fbe04d86a10a2e00042be857707de206c22e88c911f2040424884b72756011c79e43ef8002145c2458491096e0fbc723448b8a2e176404d86a10f16040447c88fb125224f49ff441d8a2e026c20e908f0a2e026c20e88f7210a18742ea86a10afa15dc245845d0b8223346fe88591e1616b47c8461d8a2e026c20e86a10afa15dc328861d20e5194604d86a1000215f42bb865107de11744618813019a3c4440d8f968ca3175404d86a10a2e15f42bb849109763834461845c8c3b033445788c708b9175628b809b083a1a842ec80010afa15dc472873708ba232446288cb11d2249448f85d50c3a124425485a90ca21e344738cbd87de3c9440d8fb491cf17542588f53063e4132472d1290a2e026c20e90890d4217643c58cbf0852435a2b7c04709864eaa20ec5d91bda231445088e48137145c720841d2136026c25991408137176484d809b22660f8444f8813119e033473690c3223a13b46f98de6883b3904473841d085638a220ec42b0a2e17642be85790aee396c1f0889f115222944508813119e216447c88c5019a39b422e8699197a436c20e90a721a215bc3c285b51bfa3c5c2d68f9c997b32f428b4e5b896632f486d44bf8afa15e425f48e79c82239c28b490f921e422272bc4a9211d239e2ec842b1cae026c84784a911cd395e8448cbd21ad39062168e409c8f58a47794e4188524394707ce0f1f81239e2be857711ce175271ec57d0af615dc7508e9d100a166a706c813119e033473690b0997b17642be85771c8e15f42bc85770006105c71e88b68c77231422e441d850e436c65e8f9c811f15f42bc808f0c76107265fc6371bde4ec432848f59bde23d4080481b8d4215f42bb845d119a21642d645f38afa15dc6f7845d0ae7231445b4001800215cc2f985ef0d6a1aa42be85790aee399c7458d0b1d0917562bd8577103515ce00085ef1f7617cc8a785d50a2e15f42bc8577008a10a489e90e10f1637bc45d88b7115623e446289230ae6117c07e819b01ce0a1c1488085203d000600085171c1a42542f5909b1f22423c3c5857d0aee1a9c14b8cbf08b938360008e410a2d239e47388c71c1939068478e290b72122c215909a9c533e4483c8e0f8afa15e42bb86a908ba230c46588ab123e10542d48f189bd3231422f448b8afa15dc35088f708ba421446188c9102623e4066810120e612dc2548f5309164222000c5171bd200026f9c42f083e144a6f6c57d0aee38a26f4c5d50afa15dc72088e49bcf15e42bd8e7891cb3b6c1f084b31f69144e2be857b1cc112fe45788131172227c20b800307c9026e2bd8577095a1cdc1f088e50a25000628b8001097e17ac04d8de686031b041804de78baa25547988ef90076510a04dc8a511f2026c7988f250966040204dc89f102616e42ea857d0af600d46f4809b095a12cc25c912922263da42458df1216d026e2ea809a897f1754795913d0966026e0758e568003000428b402f8af239ba000c02f0baa15f42bd80010092017404d83e1113e229440988f907f2040485b409b80020174024802f0afa15ec259809b113e204c1fc8df31f2d026e76d8fb4800300bc00085d5013600fc03e815b02e6379c1f084bf1149379e256890f896644a225fc8f911d215ec2bb8515020244a204dc02f0afa15dc04d8f3d27ba22844628de6820315e42bb8e0e813700bc3538db4805f00042ea802f007637a46f68edb1b6a227c45488ab10b2204c04d85eb223a12fc0808e5b1ee904062de85bb0afa15e401f8101005a021c20b809721c912fe2be857b009201741fc90c2813700bc76d889f102622a442c857d0af6396c7b7809b009201741fc90bc8137)) (q (ReplayFast.packedGroup 6 0x110c85c8433085a450cb0e80b50d4e3612221c5830b0a09b2211c42d0d6d10861f79091085a1f743e586b687df17a401d8e450603111421083011e4e0fbc84885e90fba07a42c18585152a0b1c12d840d217201449eb80eb21f50c062c283012172160c64143018602108c68e805304a614fc1f790910bd23b6c44f88a1275a205435582d10c41108e87d83010bda0fbc848803d052e450c21590dd08663b6c44f88a1102623141fd8ff10c16016c316807f0d32039c230430186021086144901a86030c041f7c297060b10b48a14301812a108c1439091060240f41af909708890c06180914b07de10841438445060a425a180c42322960a1c3ee81e903ae3dac2218053088a190c04a81b9152a2c6cac282c706a60d7c216903d212203c4a6a8edb0652227c43783008893179c45a8c5a8887110c222c2972285110e29f842d212243ec01d861888470a5483043ef81ee03d41f744218d821afc1f7d03d1822445213bc6bf08e109ce13991e709424792139c4b909464c020e5c9050455070640586b2825733bc0718066813715ac0fa9494808f15844b2402fa9221ae2000c0472c060004a9580bd1a8d0006023809b04ee1484139802f0afa04ac0e0800118d90706017857d1cbd04ae017857d17e50006023809b04ee147c000802f0dc21f042be81c103961ee40958e6884ef00bc28942738136011c017857d0af61464730426d8c12101204dc02f0afa15e473180470b4200bc2be85d504e609dc0e7820f0b3609b4402809b08ea397c7358e2b1cd216cc5f942778b3a011a139c02f0afa011c7968c6c8137011c2ea85a1005e000437087bf0afa07043dc857b1c763a8c1c1859b1c7a202404d8e9e84db15543e2859a838700f4709412b8226143cae640479bf600be017958d008d026e353812b162500be2bc85771d0615e42bd8e79008e20242bc8e85008e1ffc0e18731005e000404d85190e2217c42f686a70d52453a04dc02f000215e413685f50be21a9c04d870f1cdd09b6023857915721f1ca81802f0f9237942ce842103a6108c2e941c3838618720e3c2130b39070e02388050af23a1a017c0470af2071c13b88051d0e011c13b87ff100a00041f786e10da6071c40684fd04da146401788090af238c42bc8e890f821ee4370873d1296226c0e08b1306e215e40e1838106ee110c5c79459192230f413982db189d110e2bc8e1484db1f042bc81c10f7215ec7628e491d86110c13643ef838e0fbc6f344438af215ec1b8838306ee32249cf8e2287df011c13b80010da21f1c47342778c3a071e00086d1008e1f243e2841f0896111442f40478aee011c0e38724808f09dc0e380470aee107c45784751ce109de46681c7838e166c28c80470af2342c73741c79a16379a023c3ef04ee1cc40238491000215e42bd85771d7e11240e38c8b08861c442fa85f1083e10ba221c6cf0da23cd20e3c57b0aee3b2c24885750ada3bac0e386891b5e110c38841c78af615dc2bc8ebf0f7e071c0e08ec71d961b84a798e2506fa5624a2f4449808e00042bc85770af63afc3ba8491083e43dc36888ae888f065c3c0836a84ef011c1f78e51000215ec2bb8ae915d615e475f86e10f7e07043dc87050e061bdc1a58ecb1bfe392c13b844712b2226c4ae444789221e54325841f2cbe10ba13bc57b0aee3b2c5748aeb0af23afc1b888f30702365463182770e3a506a1f7cd0b07dd100630482ac87df379c023c579008e074c20083ef0c3a1d1c28f8e8687df10042bc857707de3a0a221c5f10bda1ac21f7c04703a61d1c27e85210e620fbc200c04703ce15d400084431b5e076c2488577083e342ca7a844b07b21004223849100021c442f885ed0d6200042f685f10bea15dc7468e8b0892426c8a78fc10c36334a224c0010bda17d435084772129111e39087e30efa13c421785f1157a174a221c0470892111c463404789163034245804717fe13b422188ae8917011c245861c89e317d49d580190ba5122e28f852109fa0fbe2bc83ef17f112062f6871087df15e474380010dc21f040e081cb0f720fba211c691080211421f7d5cd022653ec6394047808e166c30e409b8922426c89984af092a3dd4a40911c808f3034023841f07dd011e000809b0da21f5ca81868d0d22011c2e943ef800217d42f6842308ee41e41f7909488ef11dc6f790e11f3a1a846da44779156227c45b88c51bda3b6c7dd4423800217b42f890e51c1e453a04dc7d709e613dc2218558808f15dc6858abc8003122c211859b0002122c23b84230ee61f1c472863b0a2e15f42408e5e8003122c23b84230ee61f1c472863b0136000428b857d2756004c023859d03a213e49a584f11cbd239647295a88ee715f42bd8e610c77108c685847689e344b42588f6e8903243c2568e56884715f42bb8e6508ee122c00085170aea15dc31d83dd119a11d42408abd1ce237fc47d84f108021de42e98423089e217c6ea81e701b21f8c5bf877305ba3a2a3b9c5750aee1dcc4018e8f0dce3a3247dcdff0896114421181e11ba6174a47bc689163d18ee23b841f115e11da2acc1d903c2304c2ac444583b611142ac44f389ea13cc0f087d708a111de30e857b0af239e431d848b08ee239e27b88e583a2167231dc48b0f8e166a2eac7ff0b3511de30e848b000223942ea859b0b3a1f1c3e481d107ba) (q (ReplayFast.packedGroup 6 0x100e0f8895f080627f41778a9092bf20fc480895f141e0bbc5804e2987ae0f6c217866f1c4a2c0422c8ad29c4b115c22d8ad69c47274c17989e29c2b0f6c1ee95970aa2076c3e892429c270f6c1ee95970aa2073c3e283ca9b97157c57e4a8f90161a2c1c883c10b9a008c2e485c32a8a073c0e981d72b2e4f1c3c18dca910f2bdc547837d110d383e70785650ad62bda707c9e70aba2792706ce0d0ada15ac56f4e0d93c2159c4f34dfd829a13d2390c7212a0537ee09c84d69be754ac01483d700360f6c217866f017d37be38684ce8f330df43cc481787b60f7440b4ded8d2a0f641ed80e308a5379e0ec81d1037537961eb83dd1b6937861ec83db0d12114a6dad38726a612849c847b59b6a1ed49494dc187ae0f749c39353094648626dac28f05364bba6c2c6890895351ea9589dc9a5f063cacb4d1f87b20f6c33b867b08a62b2a68cd52b19e302f46a24ae38a22141c6788ae30e422b6a68bc3d907ba05040a18a7499e313f4283950315b5331e101812d037529d653a82f315b532f60c481270375131638a95f7098a1cf25edc207074206ea43fc1fb17b621fc8d54cb9a7465652648cb2f05ca3392645c2032b8132265a382eb1abd320e1bb8bde98db0bac7194c63869a020a62ec34129a92f5667e8ce505e22cba048c09117a9228e451846098a7314c5c082eb1c690246048833f2745024604883c1113a0174aca8ee3058e076c0e980d7007a537262cd25d04ae489a629c2ed05de2dba627c2d716b9024602e8091007a01fa61ec6b70d721824a4d4ba5974a347a609d3c318492ffe183833a97ab01749624b3b89da135a048c05d01224b1251bc1790f6d0ab622a8cf2812302441a48c5281232cec15695290d6a02446728dc30cde0b2cab040918786024462982ad16761ae2048c3c317aa33bc04880b50e35024615686b501da1f343e380790416227402e83d9085613a451b8c83029a02445ff802c855b2f5444e805d07b218c430493fd16760ab431780d909d216f49d287c70f9a4b1407781c317ff04140bc945c813f027c2124bd597aa0d2c6294bd590062cec35c86b727fa2ec621584e896771a2466d49f3942227cc16d89fe96672ccc67382f116752e9659b82dd198518fe31e863f0fc51c6e38d81bc972714440a095d8971f27fc4b982d913e52dd65d882dd161d222e44583ca8e373b840a2871a9677393468b82eb17252ba615c9553212d2ae6a3285d30c86490a54fd21b04ba144e28991c8949318f4321889692cb2d4c9f08d9e92bb0d8c1e487e2929b049c492c3a9064d247e3908a488dff1bd437f85d2921f3dc4ad54905a97a2f4247dccc705ba2cea479c50b09fe34621acc80106b1239e8fe84a923f523961d294ac919b233412b825d2465233694b824f2595232616393c7116b028cb2147bf8c861efa457c2a12b65222e0e982c690c300e41f243b18bb60ec240dc095054d1f063e387d70d711efe84b827f01320b1a30fccd31db60b8c30f47b98c860a8c33a477d8a12050c9fd8d5c8e37035c16344e981b22322207c40f0e36543c27483f10a82114c33b89128ee719ac35b47258c860a8c58d470983fe56ea382c66b0ffa52da37bc5271bc11b4e0a5955882af1cb40ab46cfa1da3f2a313c6270e391a36125946d00be490a31dd65510ad100e0c1837d035502b62b280ac85671a24201845084d709ac59e82f119e109ae17682ef16e9068614885e3049e0aac353870881fb03f481b81a1062a3d8a0d0cfad01fa40dcb29910f224e127c0d0905b034a03dc01b811d106624f440d8317226d068607e8313206d03f67d682b3224e0754135905b01fa405c1aa80c9077a07741e08f6303760682159c323224e1f34135905b01fa405c1aa80c90faa0ef41e091370f5e1e3c1558dc081fb0acc143826b20b603241de83c11fe6435415191310bc6093c1148853124e449c3c880fc85670accb1f9016856709ac82d82b301920ef41e08355055634b2159c29b051e44c4b24901684d70c7c159826b1ec63eb43468321226e253442a892f0c761b049cd91268d1b222c80b82891f5918ee216913085670acc1ef832301190ace89b8fad007617a489382b30966557a315c5832a95187619e824a8c3318bca5b45d58b8216e4317459d88ea58222acc8090cde1ada0c9c19308fa154a28fc3b70282212228bcc5d0191144e28984b709564a3a289d29509624a220f1c1d503c605ea279c2590e8113c63bd95d2891716d4a304477848e51b435c430381f20c0a0acc15903d511162df85b70c550bd62e285bd0c550b2611182c884d70bd41358477088a0a9a23bc0c905ea3e3c127888b20960a1c13590990bc608a4429892707820ef47f990770c6e3c0217ad63f04d642648038a9f051a11dc1e083bd1a5a0eec69787d50f9a0dc41bb83551a7a2e94814426b877a0f0423b826b2c92401c54f828b1a5a0d5417a902884d709ac1518a9e84d711dc13582a3200d09ae0648f8f049e0a1c17a808d20520d54191909f0bce1b04114884f10c221bc7b6826a88ef412c222c31f0119108640186b687df1d3ca7143058e9e14b2180cfb721f61084029830107de424422290b9113a3c9c7f18853124e10a486e8ff706091116210910900a60fbc848842921ba0c04216914321f6386c385442188420fbc848842921ba0c042bf858521f6) (ReplayFast.packedGroup 6 0x26f40fd8403070208d444a8893128a24ec217873d0c961ef43ca4403937234bc2ae820714b602cc16784028c9f04343f58113017a28ac327859503fe07ec059896c8c9f34bc3f58901121624ec44d876d03f608d454d83a117b60634751864f1d421e5c1bd954715211db669789bd0eca1e5c1bd8381135e2a6c390c18d17b5140624885011a5e04e43b6892b137247cc1d48720937334bc2ae80bd146524ae69787eb0dc224ac2ae8afb137a07ec08983d907ba429450d898795ce0bcc53b492b850e00a42e491f307320a0c8e5828923bd1db669787eb0dc2044c01485c90eda0a1c1bd8381040e2a6c1408bdb031a2a344d787650aba07ec8ef85950526221e5d989008edb34bc05e872187ae28cc2ae88868a03124428084cb06421c8204dc113013652540fd89a08e431fac2c383d907b60f7439091ed23d63d348f891f30ad6383c4d095970aa207ec0be81d903b61f3c3af87d109f6114c4f18ceb13bd1c863f586e10b0e044c1eb87210e8a47ec49589a113ca07ec3b28595120224ec3c982990ed924ae1eb91fb070a1db2443d1fb0edb0e248e547218fd6044c1ec83db07ba17ccacb855103b21f3c27d876d06fa26844f4872113c51db63f58113152626bc54587218e2a050c0fd95cc8c330e141bd89d68a03261c089c3d707ba13f40898c5f0a0218647098ae28c33140427e811318be1c84736450189fa0f641ee811309ea0744a8187c70e8e317c39083d713822c142878e8d099e14043868b068a070e9c54d450187ba0f5c27e811318be0f6427a81d12a061f1c3a389c10e422c142878e8d099e134418e810d0dc20f6c3e7855103b21e143f386190e8a279c19281ef06d6221a089c76d09fa044c2808e3b157d140608985030a022ada3b6c5870eda2adc27f811309fa2b5a281c3dd09fa24aa089c4fd0b9a16ec2e485c31d4e140c4dc8aeb0226532c30c8af10a1e2b6a089c4fd07ae0f740898e13a71e133a089c50313c617242e185bb0b9a26e401583d700360f7456d813d02264e748fd849323ed140e27e8ebf1c26140a75fc9b30a122b12753cea7156d2b5e56b8ab496c30f641ed8455154a2aca280cac50a022ad23fbc1f30fee2d82753c507136539b62868e6c95c72b8c4db4ea38f263a863b38765151929861d983b9040e298274fc67b0cfa3a765698ded14c1140e4d985031569165e22a867b0b2d3a365718ade9cff031c4c74e6d8a16271a72dc2f105ba396a734c34906ee2a6a56bc3d707ba1c1c56b4e5f86922a6a72dc20714b1389666a8a9a9bfb37b452b4aed956637b4528499195da555c4c84dc18eca1fb43cb4c5f87b20f746fe4bab83be1f8a4c3c98707ae0f7419184d11569261e19183d707ba261c6e0849f096a4d32572c25d2a35261e1eb83db07ba47e426892052426486429b849b130d2b5e09a84d49253317c4944a13831a0d9a239c57b0af211ca495c3d71255261e1ed83dd15ba205cacb8d2f0aa22b940e787c50e8e3832495c13509a10f965d58aaf142602d41ec926f07b649d493e84331756284c4c3898d15ae1a64337928d0bc218dc32a8923125622ac453800907c92b5e1ec926f07b649d493e843315ae389456985a105e22a6a4c3c3d907b637b4585844b089a1f240e989871caf0e7c1e54bab87ae49941eb80b10046170c00d8a05049e4ad45d594769ca300cc2f18f29045528a630181ca816302c41038a510056008c014801b1c9a28a41658a049c9b392c720ce411409392e05a89889c931fac5ac40b1940a0cbc17582ed05be529c4c48ac3145653a4a6d80b1150e27741ba829f1c8f496412d91949b7700d42ed8dbb1f95391616782e51c79390617582d51c7b081c5284931852e24c271dc8052a250cbe916824f065d38a62f4822a9c2b4fdc1f3454b8d56152c76d4dcba43a128c9c44d8585e62bc2540ca8105e62bca66cc45716162aca201c56b0aba100a654c3b7077229125d0c4fd19b12c2e1ec83db1b0928660a68a188e8b383c3a289ec95f32934a854207840e1a4c54d4a8f867a2a6a4d6c33d135929e61ec83dd0aee15ec2be8ad3136a2b342908dfc94330f641ee852109e9284e01580230052006c514497f87b60f7454385f31575257e1c7944c8feb29e41798aea8d770e94a26466192fe0bcc4c84207840e2622201c96f1a5e264a103ca9b040e100a30fc61f160a1fd4584461f8fde1fc4580461d995232dc3c88bcc8c330f5c1ee813909a117465098af91602157465b42078046170c30e80bd005257f40ed82070b9252bc1d08ecf0f924e7c14182c288072a6c6f685cd0052172400d80bf07222774b018e2912be187c35d87831432383c18084030d16202c30c8a8f0cc20a7c2e8941c94331aec5d0874515ca28641a786191615286650c83d707ba51fc4e4806d23612e862e685bb06961c4235dc0230b8620045d083a507961f440e9861d058d187e54d8029003602fc4af960313ba0f5c1ed86bb0c3e1d14339842e8e8b372c583461f953600a400d80bf13ba580c4af86bb1bda38a43a2861e961728641778b0a8c3f0f5c1ed842f269219cc93f861f1615384e1eb83dd0e0e133a3a2c66f0c322b241d287010f651aee6f68e2907220f042e685c907ae0f743c287831c1e0c04201868b101619bca5b86190e8a1aec267495f9c260a7c70a46198b76170c405866f0c31)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d408983d707ba2aec2ae8595120625143a686e109ad099e4ee801104ce2afa1f9c3d91bda27ac500426782264f0c72f41a98a3a317a087c3d907ba1c5438b87f48023004455f81a9021e27740898023003601f40588519021e2b246a383f307ae0f7409c84d704ce26cc0fc960315350fce3f487e71611099e697826707b20f6c1f981db080619dc2298ab2880734bc13384031312031457644039a5e103c21f843708062b1438a8ab687e708241f9443f87660ed41dc820715361c8452344378af615e4573440f8eca2aea201cd2f04ce08241ec83db07e605f40ed9453089a26d40a18acc87e70c840dd42678afa26cc5628ac3156e262455d81430fce1c5433d8459018e07dc3b28235122e514c46f88c12bee150c21f423587660ee471e41a9ac2a06a2087c011021e2afa0e4c3d907b62a920d4c0b51a89057606380c51d39043e08780b51be63894561811185e22622087c19b0052006c05f96151a89030e40486b681170f0c1038a47067a29b44fe82332bcd00464d98ac90806057400882671536022c57d81130ad61fac0fa85951206251443d8839067a29dcaf38b9321c60964505408b822615ac3f581f50b2a240441f83d707b20f6c1ee85f309ae565c2a8810d02fa07643e781a909f60df41f98a8a8023044c00893c31535004600883710fd6044c0fa818516b100460c281130fd607d4008838516b100461e18207046a0444087856b0eca044c3f581f50b2a23fc47581850a92253c48188dd0aee12441e68501086e0cf4654861d0182072404580c5018e030c4b38a4514a6004443f840f11ae58d230ec1f5022615ac3f58595121615dc28f8a70886f044c2b587eb03ea165448385771c9610da30cc3d907ba29cc1798acc8ba30f641ee8660886f0f0c103897b086e555c51d45018786081c2e685bb0b92170c53394170772140406287608a03044c0fa8595121615dc1ec83dd27a6147c0a18d8514fd08d6089856b0fd607d42ca8903107208d43f5856b022607d42ca8901107e1c7c5474437943a0ee433e89170e2a1c5c518440382ba0f5c1ee84031bf62682201c15d07ae0f742018dfb13d1100e0fd8ac90fd605742c3857702260f5c1ec83db07ba100c41b883911b2240ca42859509ae04e42e88e0f0be6565c2a888c713ae07643e789df2c4213ec21b8d5d13c5100e0ae83d707b20f7420182f31bf6161c08989e30286576403585330161100e0fd83d707ba135c089810d027205940a089d2846b05940a08a70838b17cc54b415d82261b840ae8b0d0fe2071411a80bd016635144cf8b0b12722b620e2c15d161a272437081c513d908d64818945046907160e2820714d6100c4a4823488071fc40fd811307b20f6c1ee890713762bf4acb8551118e05f40ec87cf15b23d0427d814315e508d63f8811307b20f7411a41c58fe207ec08983d907ba071411ac73d0e9a1c5c54041c5822625244a58907113626ec1e28a6906ea2a5a0aec6e10922044c3f58501080608d40ae8ded040e071413389cf0ba2277c39e8949120e24e405a896e84cf044c9e141c587b60f744f483830ad6026c3af87650aa22bea0aec50108061fac370858702260f6c1ee82670aa21d140ae8a9b146a529448189011216251449d889b038a27a457d83831b81071608981c50c3105761ee83db0aa2124411a87eb0dc215dc089815d101618744e389bd134226ac4e1876513760ee433e88ff12261c5c4d6461d90161fac2e685bb0b92170c30e941714ce2c2416e8761816a267230ec11303f6165448189450e7a1c5c19e8a7088e30f641ee8a4505e629620aec6e108e21fac089861d03f6165448189450ec208d437084710c3a0dc43f5819d288a044ca3f815d0eda25dc4fa80c507724f4a3b6d47f02ba044c0fd8595120620e43b6897d00da059a3b6c3b9022607ec2ca8903128a1b84a3f815d27a6030406280d1133a263439f8de10c36266a0aec3d702ba467c1c491728c3b0dc43b689aa84cf1b842c3875f0f8a099cacb874501360dc430e89a113560e0c54d876da88a268c16a896c8c3b1b843af809b06e21f143f5811303f6165448189450eda0e0c54d861d14ce511450a82d5133918763f586e1022607ec2ca890112761e4c3258903128a1cf437081130e2a1c5c39f8617288a529ca3f861d07b20f7450382f313f11db6089876193d2186639e85d187b20f7438a87171c45099e3e8875f0f9e1fac2bb83d907b60f740be81d903b613ec22982670ad626844f489d113c6277c0fd83b902861c541c6426787b21f3c1ee81d909f6073c3e2875f0dc2044c04d8267153652941c1890313d2278c4a2874c84cf0dc401185c3067a0934a22954528fe50a465b8977139a27d4133837d13f9099e2c383db07ba17cc16e85d0846b1b8430c87eb0b0e15dc08983d907b60f742b58e0f134227a42f995970aa207ec4eb817d03b2076c3e7875f0fa20ed422984fb13be278c0a18715071a2744103826704690e36341838c8c330a1c3f58113005217241ed83dd0eda081c54d828108e20e143da86191342192c2f981fb13ca16543b2888688e30f5c1ed83dd01361d7c3b387650ec215445468afb13ca26f41c7879b021e4c3c9909333200611c23b6c11304025294485889b0469193e0898bb907c9100e28086e10fd6044c1eb83db1a5e193c2ae89b915f6) (ReplayFast.packedGroup 6 0xac1eb801b07b20f7413283e5069204f4298809b05e60d54188827325f1011e55f8007156a34bc56281590b9a16ec00380d10e220d4c01580290b920f5c1ee86e70ace04fc7088047040e0c44142930525e20d540dc933c827f1d9c1008c82808f2b140ac87e70ece0ed4003811307b20f741798437008e04fc56f8add15b6061c0b38acb0352226448b868314ae081c1bb88f08353241c46f888f0b2a1644a7b81bf086613aa0b3c1131bda07245858a57131e2b842cc867d2911011e1ec83dd05e610dc56281590fce1d9c2e685bb000e034438883b507b61b9c0b38aeb021e2bdc0238467111e4dbc9b0891708723a7c5698b0b1601059e0ac8ac50dce0f641ee82f306521f9c3b3816715ce061c0d4837b17be1e5c1008951040e2204a9384708353001c089852d07c9059e21b8159158a236c0b38e6911b61c5437387e70ece2f7c3cb81ff040225444c982072c42072452d8683159d059e0ac8ac50dce001c0898531137a0d6c1f2415981a22b22062c0d11592001c062856d156903160ac8007018a26dc0b381f31cbd059e062816714f205640038acb027e2b143f381ab14ae081c0e6867b0cfe1a040d4800702b22b84103896b06fa2b143f3876702260f3448589590b2a1e5ca0c879915be1b8c4889615124e263c172865483530df40c181a8839b1f9c3b383b50f86226c15f41ab86fa1d9c0c183b50d061f0c0d4c8430355059e0ac80071bda07245858a57131e0b7457040c582b204fc56287e70ece060c1da800703de345c0b381a914ae07345658235039203144c7423582260f641ed83dd27a62b7c6858651089610dc33b9452839b15f41c641a9800e345c0f78ded040e2b2c15f857d1132073405a8e7e82cf056409f8ac50fce1d9c1a983b5000e00a42e48283145a059c52b8ded040e2b2c15f82e50afa22444c7891301ae347ca748ae082cf345c0f781832bf622144208f411b5a2b2c0e4898e82b32b142e685bb000e034438886e70336044c01583d700360f746f28e1102ea04f2068c8170116034209fcac5000e0f641ee815881170f5c1ed808b085d034620180d08223001c55a40d19586187c003811115ba2bdc0688acf1bda072452d82dd132503462bb83b502260f641ee8455027e27940fa8183291a2404485883f02ce081c54d8a5b069203444de907d0a3e261a0b3c569103d04fe28182f105ce264c05a8a3282232afc30f8ac5000e044c0888989039204fc33d867d1596294c46d855b040e1864a5289030d3a0cd209fc007027e2ad20acc7150e2e29d209fc61f0222262409f84550ede15e41da8ac502260f641ee88db0ab6164447f89130e2e29c41798ab6827f07241da8ac5000e044c56588db0c321c5c11c80b313bd04460c3876f0af20ed45628007022607fc22d859911fe044438a8593027d04460888ac4827f244c33d867d1bfa2b2a088c5791cb6044c2cc890b11fe07fc1ec83dd0222059c489871309f604fc42480c5018e05620b3c67b0cfa056630c8ded08e10446089859911fe1c5c489867d14a20bc410340c18e263142045c02900365574a8e80118ce602fa003cac50116001c2018010800f0f641ee815905e6044455f80070022205c1ed865102ce030407387f1102e044c0d494850b2226f42af80b3134106a647f88bf120625143f88113136629c455981410e2e35ac87195d102ba13cc0188b710d2e11020b3c7f10aee58740b3898911fe07fc4d98ac3157608d45388ab3117e050438b867b018e20742a28912830b0e8c3d7416782265214384896c82bb07eca024159822200441eb83dd0a6637ba088c00700221ffc55b83d907ba14646fc874681832d845614007800e022e00883d707ba1c3409a84d6800f26cc0088007102e2aea003c0110e1a050c20787150af6044c1ec83db0a86001c08881a901160ecc3f9958f02ce1df41b88837107221e40ac87ff17861ebc3af8777122a057440e80c1087a114c544837513bd05760c28500811706a40a18113107a2a6c1d188010776081c0d4870d028615ec26d88170056008c01483d707ba21e4045815993ce29844cb818502ba2072088c007002215240a187150af61e1424881130fe607e40b389470efa4f3c41b88390bb22364afb846918b624d42ff83b307860f341f98969121a1dac48a867f1565001e2a1840f0e2a15ec00887850922044c1e6861d106e20ec46c89492bee357423480510222039c2a483b30fe61cf43a082610bb217fc21f86f1126a24f449b8827102a01c4b3d80070cf624343b5891682232364afb84691aba044c38a8785092205643f9873d0e8209842ec86f1126e2054088967a82b306a443c870d028615ec26d88170056008c01483d707ba081c54d83bb10020e8c330808b8afe085426b87af067a1ddc6548199011605640c395668c3b00443868143081e044c1eb83dd0c3a06a45ec84d68cc3265c0368a0e8c3b044c008870d02860f5c1ee85491d56043426b45498022571454d454380221c3426d85870a660f5c1ee84ce8a4f52fc57740b180fa02c2280c17d030e275c5d6926705f246ac4e9443f8bb222c448d440f80220f5c1ee870d1bf5100e1eb83db0cd610ba0d4c1ef03ee25ba008c3d707ba004409a81a90a4e1342133c0d7296906a65648abf04ce2b1400881a90402397a0d4c01103522adc69780110fd6)) (q (ReplayFast.packedGroup 6 0x302c0e4427382861fac38a89632bb21e3cb2542398b7a17143164029844600a211ac5cf044a16f42e582210b8a055c19f8341137d07360a685228393072452781cd25da25ca0e6c1cd01ce0724527822104461b6c16087c903a627fc1e58027003252bc1cf80be839b293c1788ac10442088ca0e41c9949e0884111941d149e073497681c9047208d44cc845715a908e62de85c5044218b489741c9949e4bb40e48aff05de265211ac1c9149e073411c8235132908e60e48a4f039a116c22c8ad0846b11544c54207944e2ab41bd8a82840314942cd41cd81c61a5416441c9949e1b6c11182210582074c3e4859e838b2f1492f40ad84460a9c32580ac837f088c33982a6832f4acc93082512339006e0cb801a83571c5c0a0883910f625140b291ab0e7a0434af941a989da54d20b3c36b06ce191cad841598a36355a09ecd1509c1044e7478c750aca3a0a088c6010bba094c311410f84a6211a068d4a127e22e846e540c1800e1dec3bf8dda8163307c55e409b895a125c9a7408b8952129c24993508047158c2b685691da1006e11282230f020dba003c0071c9a28aa003c01b1c82022c5028ac31312008c2e1824b293e001c04d8a9a800f0d2c003409b85a62942045c341000d00ae14f8362805319bc153401191563312003c011018203440148ac30cd6001a014c0c1003628ac72e8af915360b6c528401b85c62812003c08b000e00a42e483d907ba02d400d87d70d163144140864e8037107406040118162004400d80c1005602f404d8a24803739144c44011818200a41eb801b07b6004421740d180562a1a058c08b000e044c011801b0a6a02c2045c08b01832b240878ac502b215f43f387650b9a16ec003871102221b9c2b091450182365c4a8813d01a210e4489871702ce29c2060c0c102221584087413d87b24d92060c0c1157e044456286e702ce008c2e1813d040e09342e685bb000e1c440688637022217342dd80070e2200ac1eb83d907ba4d649b2938b1c224b242f083150436180c8659304827b059c1e1813d14320d4209ec111158a1b9c09e416782222b1437383d907ba0bcc09ec1110b9a16ec003871100560f740b3938a81832b240608765021f00ac4bf40c1958a044c564810f0222159c09e87f103520f641ee80c105e6240449d85870b9a16ec00387110f2e1e4c29681c48183044c562810f02222b242b3813d1206251401580c1035629b2060c113158a043c0888ac90ace04f4481894503560f741ed85f302262b1408781111592159c09e8901127606a43f88a770eca1e5c060820707060e044e980bd144103062e685bb000e1c440d48ac50fe22b240888113021e159c09e89011276365c3b28797038a241c2c381590afa0f641ee8ca9148a1a0c060891683532b140d4811082b3044456281a902b22afc088810f00562b1408987f11592159c0df813d120224ec6cb897e837f00ac4bf8113158a043c0888567027a240449d8903128a1fc40ac85cd0b76001c38887650f2e07140df8110838b044c1f2829b251d06fe562800702260f641ee8c510e2656920d5c7172b4905660888ac502b234640df41598222043c2e685bb000e1c440158ac507ba2b240b386e726f1043e0038ab5021e07240ac85cd0b76001c388802b158a00a41eb83d907b60f740e684330356071410086e7094212e454b8ad9242a10bc5858aa5089a112c3dc958503b61f445de4201821e07240ac85cd0b76001c38881cd086606ac0e283dd04024e2a0e2c02b000e0f6c1ee87451c1a0712100c1c9021e05642e685bb000e1c440e684330356044c24d8de5000e0f641ed83dd047214b20d5c5cd0b76001c388802b158a0f740df81ab159225fc6a48ab6839b0f641ee81cd096612849af41cd87b20f740e6410f9a32043a0e6d36109364d92087c1cd040234bc0ac85cd0b76001c3888ac507ae0f641ed83dd046a298457b842f0ac2102c6a481b90c964e2c575810f047319445594235839a08040ac85cd0b76001c38883d90ace4d9421982351565043e21a854108ce2b24000811307b20f743f38d9712ae254448389130e2e043c22b8455294a174454d955713220bcc53e41c9839205642e685bb000e1c441eb83d907b60f74697820126b24d0c9a88537159e08d65858cf084032b1437381cd816602f468c899f1a8a336458341c982b217342dd80070e222b141eb83d907b60f740e481cd04021b9c4f68a690ac64d3c9a0846708662bcc3288ad884030f5c1ee935926a214dc4f2856d14d107362e685bb000e1c440158ac507ae2a5c54686e70ac24d620e4c5cd0b76001c388802b158a0f5c1ec83db07ba17cc4638a9715121b9c9a141bf87b20f6c1ee84db0ca2286430c8ad913be2f4c4da41598b9a16ec0038711158a0f5c1ed815903524d1a0d5c1a915890566562815903531b9c56441598b9a16ec003871107b60f749b7849b02b1059e55b846712fd05661eb83db07ba4d149b684a126e504f63f8859081a30f6c9b940c58e2e1cf204dc18d073a331a023ca4d0d6d00ae0158719018a2772015c047018a2b140ac89e7000e278409f820700520d4c2e4828515361b9c2e685bb01a21c4401583d700360f7404d92eb25ca128c8f183490279026e0628ac502b2279c00389e1027e081c4e88a9b0dce38343b385cd0b76034438883530226) (ReplayFast.packedGroup 6 0x1f4c0ef85811d6a0dec3718e1c88cf1a0405e869508ce1a0c82b44678afe160c2c08d951b32119c6c646838cfe1a5434181d703be06ec3e9857f06f61be429b85610d2e387c7cd8d548df31f4c2bf81df0b02389c371c31506d51a5634081d703be06ec78790f08d0319fc0eb81df03763c3c059857f0d021a5482c86ff0dc61be475d46ff8afe160476886f98f1e0c8c89246e38afe158474746958cfe02cc340857f0d2a39c234ec78b0f1e41aa34bc1df03ae06ec82a878f064643aa34ac6810d0615fc2c085850ac22df2341c57f0b0616047658ed108ce3aea340c5850d02156c2ae8e9908ae2e42340c5810b0a1a0422b8e968d032e2c2b38b968cff075c0ef81bb1e1e02f405987d30f9615fc2c287b1085619ac216961d0b02415c867908121e23e9429b849b052a362a33ec7d30f9628fa33dcf9f0a6e3eaa331cf490eb63d92330d0d90a6e444232ac13917b5194637c83f28c9f007403f464582860572313c4d91d4a133a311d01905123ec230fc5d90bba3f2230ec7fd2ad918665548c648be7197c33383f28ba719cc69445d18cc619c428045cf807a55d2270c7fd0cda138435b45cd8776202c36a45cb85b20bac66141b79cca39842838bf2810b0a7c0db80848b930374070812487d303dc251846e87b71794259878b20420fa2164ca0303920b544b981c905920b4c1ed45c3828e05ea2dec5eb0ce90616400870d030902860508649050116ee11886110c1634722cfd2cf24920a4497a459b81c200b22cac36f03d60ae4a6245938786587c17280d7165d1646677856d889e019a2a4c05d1c9d151602880eb27ca3ff22a1c297173915062e285bd0c5d14c62e2860b0c1201a40164525831e02e466f4007800e2ae2291c0070dfd147e00395988a37001c31341c3800e070a28cc0070ef11176003845c805f001c0174517800e3542281c0072aa91406003871c89db001c6ed4409800e1022275c00717d9138600389748943001c6ff4497800e3bf2238c0072c0d062e003818a88d3001c84940d3800e034a090c0070241049600381248883001ca0f443f800e519221ec007210510e60039062886f001cabc4435800e5242207c0072829102e00387708293001c0a44147800e051a201c007274d00b6003802c87e7001c2e943e5800e0f047b894332b550f763c5865687b700641cf898487b3231423043d783ba2eaa0dfc1f5037d0f360fa8e4887731fc49ec409b8952026a1d9c961165906ae04a81aa84032014100438d807638a21b4c51b123d0d8e3fc8bb486b738fc28b42b381c20aca1aac80b281500ae04a802a800300047ad4335800241fa196c0011e350bd600090fe85e7000487c42f180023f8216dc00120610b460009012859b00047d142b580024412132c001219908d600090ee844b00048854207800242b2102c00121e507ce00382a9039252a20dfc7eb169106ae322963882fb1fc484640ad81b2217a014c511290a06ac48140278ffe509a00dc7fd0ee5006600c81c9004e512c00d8c0a804f07247ea801b837e00660138019015a0a1c10380bf003602b40e480292c2a05f41328a8482fb16f42e580ad050e19d40f9822302f900a61038205158e00a411289d90ad62a9a112c0ad059a0722103c0b3015a00a40e482cd059e2612102c01b015a00a40e48205059a2a0a102c1f3015a0724111826525b9006e05681c9059a006a0bed237052e4b8200dc22504460d9c0c6802913b22b1c00d8aa30aca0bc453781cf02fa0da43e2875f03e607241dc82210b3e4bcc96e92ad154e0cb415a87eb040907ce56380ad050e00a4112822307020e141038a1313b102b601481c91faa02b405e89da815b02b40148ac705a2055c11a818303e62a0a11ac029015a066c4ea8ac705a2055c0f989ff154e0b6c3f581f50ad620fc48085950392088411a8a6f04664ab20f9c1c904461fb40f982d3054e27ec506864b2a090b6e81f8aa685a32b1c01480ad05a20b6c54c82d303910b6e0e482a913e50b46014819b13aa202401485bd0442171416889ff05b615b4b0a8a9d1a9e2f34100862e85b727fc11092ad24b658541288d4f232d0b4601481c905520b4cb0a8b8e815b00a40e480ad155a0b4c50b40ad844a088c1b3818d0052072405682d105b600a4112822306ce063405682d10706289c0e482d5016a2612168c9ff0706272a056c02903920bcc1688233015a27ba179c2f1039229bc16989f685a300a40ab82d1015b08941118367031a006c4ff8a0913961fb40f980ac85a300a4112822306ce06340e482d105b70b4c4ec42d184424ab4112822306ce073c1b487c5003615ac2b2859f15e9055e7ea81c88053089411180292aae02d4179815705a229043f482f506d21d7c16d42f585e600a405a82d114821fa40ab955714461d9c16dc1c913de08cc33e83b904420d2c1a482f5147a269430d87172bce3fd4acd415783920bcc0ab82f105ae27da0abc0292aae02d416d81c905e619f401480b507720894110815706860b444f78a41134a288c51787e90ece15ec1a28a3d0e2a24544a2861b1b110b4616882f38052555c05a81c914220b2c51c42f1844a0884111836906ce1f3c96c42d185a2072216dc1c914f60b4450f402985920b6c178802904420d2c17a887685e30b2401481c912e60b7450842db804200641a4807a8593))) (q (q (ReplayFast.packedGroup 6 0x86c116830504763e7c6038f9907a2180c42588a727ba10a47c9423b9f920c1410d8fc3075208ea182c6bf0d820c147d543a98b0616142fc8603080a3e6211dc3d3045a3f242ef890d1fd108b631b86391f3e3e6c7c2411d823a178c2f3915a823b1f2c3e987ab022a08b4800915b04760a5c608904901ea00dc0118491071208bc8518857097620cc89d811b023a056c0b08f39010602d47fc8d7e847700dc08680230afe160c269875b0a66110c0ad817921923ce412882970c7608aa116c10d022a008c248857f0b0608b423280f70d7e134c26b875b0a66056c9cc882b1066233c49e8413273610a4873422d806e08b47f38ffb18223f44360939b127e216411d422d806e043408a8023092215fc2c18581045a136426b83a90eb614cc12885d502b605e42478f0d01e63de2116c24f004600dc248822d10aa214c49789270a5a1e2c88f83b1097603d436091352c763d1c377452d8046124437885b10d820ec414b8658894b06ec63d43b18b0616048218ef1223d0ea6011849109ae3044a8c822d2146427481588550f161b0440c4229853608a442a8853125e249c37885b127710e3635e86bf1d4a3eaa182cc111f1104567a7811500a607a43ee82c7060a0ea412b838d152a10ac1d890811f4a40541448b9c8763095c0f4857f03ae1614b0e86a901e202d4059889d1b36129414482ab07623e4a252c585201e4404806438d8afe16142178f9b094a587435480b50166366c1c68fc30512408a252d0811f4a36ac5ce43a980a61f4c3e5857f0b023d3c21687ab07523e9488382970d461e2c6d38ed71da602f42af8c98875310b421481e90afe075c2c2961d0d5203c405a80b3113a366c1c690e7220243121c6c7cb0fa61eac2bf8581052e1e2c86f87d30f961eac7e186a30f163262182c0530c3e3f2418290a31e9e15fc2c2842d221a456cb0e8bcb052e02d40598d9a860b097401184911caa00ec454885911fa0e348138297152a456a17fc61918f5050e2838e8080470ea40a180230afe160c381852c82870ea417f8d1d00a6095c1d4830505fe347411881430fba07a416386950833422c7d88b9d0c460a5c54a9134864b1d44318430587521c0c01142ff87521d4401187d30f960c843d8866b0c61050e1d480230fa607943e581d70bea106417f830502f6050c24983251e461d447d882511fda0c84aa6948a8927014c2338d1c864b15fc2c1875110d10c16b1383a882870c140a1857f0b020c9217fc2ff0751119e118915104b23bea20cd00507510c966138d0f0abe3432182c3a90afe160c192849f0926106423383050bea58a47b24467875210642fa8325093e1cca22ad02f206610cc816441988320c963e980230f9611543d883a91e5e119c84384b5064a3d82233c3a91e5e17d423396291ec1119e1d48f2f202216ba22ac3a91e5e1154233842d210d119e1d48f2f08aa12d42538f612242444222ac42d0833127c24d849307523d54890908a87531f2c3e9802307521eaa011c1430046119c64340238afe160401184190ab6158464b44198b0215fc0118c930ace323a1d4c1430afe160420c83a908aa129401185690cd63b32252c58118e511562ad85610ac6325c3358c94875310642bf85810752158c2b48e82875310641d481430afe129422a8c74894b15fc2c0858518fe156c63e43a9894a43c4787910d096e0ea2252c49d221910663e987cb0286119c64387af0cd619cc2bf84191b1a0e8c75b82e71c85119e0a1857f0b02119c6408c8488cf15fc2c0856b0aca3ac220cc5811306050c63743a988ce10620a1c14306420ea2244c03715610ea625283a888cf3df424e84b31ec2402c7aa43a988ce0ea439a8f7d083312a47b243a983ae119c05982c9017202a40a18313091210642e1833f075a0ea42bf85810cc61a0489d86450b0615fc5c482e102791a060cd815b023220cc49e8831114a1a049ee939b0d2a422c34bc42d22691a562bf858318ad198e23385851e7e3d247be85e72c4a4ff4a6a86811eaa3d5c7a2803b07b639547bb889f0856204c7ae90c11eb1122623380b90f961f64398875d09123cfc3318f7d0bce12a434086ef127a229c72a96411ea912263e587d90eba1cc40cd867f0956122434a8fc9006e047441888a50d2e57bc85146978f961f643ae80b92c811a5624484ab03361a04341811d27d600e401b8efb2c4a3e4a341c8311066229449e93dd0dde41442f391471f8512262c1858101e612242a346818d7a1afc3609475206919fe89d8fb1207212dc2f3803701ea1b04701441982860c4c1d08467033615fc2c1886922763d947d89039096e00dc07a811d105621bc1a883290831191675c8eb30aba3af2233c31f02850ea60a1857f08ce191433f856107520eb46d1467f8c8a050c2bf858107523662322c467028616041d483ad030d119e0a1858108ce0ea46c544678286119c32283a91b2519161d6814288cf050c2bf855d075236321bdd03509ba40b20a1c581017a19fc2338143030e364c2ae8d8a830f159c2ad8d9c8287077c0eb81bb0cfe1a042338ea9021a16040a185670ab613fc6638c150c8a1fc43fc8ed50696394a0a1c1df03ae06ec33f868108ce3aa482b80b306f615745c885851d32031c0ff81df198e30240a1943503ae06ec08687d30aea3b3c322836b0f7638840c38c6886f7) (ReplayFast.packedGroup 6 0x131c25e823b1eaa3f6483a8f0d210e056c01b80f704a256b441288312731043e0d1810f019e02c40298443022a1d4401181e50afe160c0eb8581211642d479184cd203a3d940bd842907b619845fc8e8702be39e41ab8e828347043c06780b100a6110c08a87510dc21f740f4857f0b0615d42c0855b1fda422c77390b5203a4444163824f19ee33fc67c8cbb09c614e415887390fe233ea087c0cf0162014c22181150ea215fc2c184fd1302068c0cf8c49203a043c1bd857f0b06160426e8e791cf614dc2c4831a834713f401181e50afe160c0eb858102f63c1caa184cd210e41d426e8e791cf6157c63840cf822a02c402987510bda008c24881e50afe160c0eb83df0bd20f8444f88130912033c27e898102b6067c0bd9117075201446018fe70c5e13742fc83fc833f008c2c185810b0a05c46e786310dfa005c012801f00fe109421780b30b55033e0588053019e156c0cf40cf87be02c402980cf02b608ec20940cf8912045405880530ea2033c0cfc3d51fd9033e01184910bd20f84454882900761b8426584bd019e3bfc12d95ac819f008c24885e907c222a441a889f102600ec1e782190afe15d42c0941307f6300c76c8ef51e3e106407b84e50336067c0d180cf108a251439f8618891302c40298443022a1d4401184911fb6122485a855b04763c4c0ad8c028913008c24885e907c222a441a83df0afe160c27e898102b612240b88c031e25122601184910b06160437e8f5701e64e6220ccef5180a3c7a209cfed21160f562f48023092214b21bdc24f1fcd0c6e21490ce821f093c7ed40b1822a104c20c8317203a008c2638037021a0c6c248857f0b0616042a380b1021e40e481a83d506f640b473c8e7b2826157c83888b287ab07940eb8581113a301c0bd902f0a6e2fe2058d01d0046131c1f583ed063614fc37080b1113a301c26885dd0a7e15fc2c185810b0a3c8c330848902be310c7418e631cf2115c5df40b18a8e00dc2ee831b04a614fc30b8219004612443ee87d90c2a16bc88890390162250443e83d50d960084427819b121a0fd431a86508b5f14fc268cf47091102c62a381e503be043408580370bba094c10c8023092215fc2c09111216a250443e83d500aa213c0588811010e00b2209c419021a045418d8023092216bc2d884d11822187c8458f470825187e12980230922546a2d7c1150636094c01184912a3615fc2c181150ea614cc0ad802308320c6c24883170825106608a80230c2e3d2426684cb0636094c2d787310fba07a42bf8583058e312420c45af8c2e16bc18d461998f23a1a2d8c53f091116be029853f091244fa209cf93021e40aa1d4cf231dfe3c7c152c4dd2825047632187a9054219d208ac115023a104c15283a90bd6008c20286270b8202cc31685ab8cd60fd62bf858102260fd42af855d18f515a63ad817506a1158e2b18efb049e3bfa2b1c25504b63e021d4c11d022a0a942098023092210142b083a91e3a44348408fa50bca096ca8c456182e2020a1d4c1e90fba0b1c011813907520cbc20c42a58826045408e802309b2156c26b8c110fba07a40eb82c701e20a94343823a854b0a94193455b82f208ea296c24f2a31104e216811c87b715fc2c183db08664364869858909ba39ea1edc57f0b0216147328e630b1219821e9c57f0b0a3e7c7d884330b1239921d4c57f0b021614b0e85890cd6044a11dc57f0b0608b63ad8532823b04542c185850752047413690c8823b0ea4116811d0f961f4c3d58115004612442f383d307b6110c7ab90c51f6613243c590b3216a1afc11d86e9126a22ac4678429215214dc391800f04ed0f6e2c1858504da41d21e9c3a9022a160c2c283d30f1609b486243d3845a179c01184911caa229449783df075204541d883d309ae101426743d38b061614608826d20590ec62f386c6875308b408e8115004612441d483b107a6179c1ed84051eaa135c72a8c1108261b047a543db87a2008c31386bd0a5a180c7fd8fd900760f6a296c5e70432008c24884131caa42743788935121a18dc31c907b1f364022209c5e720410f4e08a811d045a0ea41e88219004612448008f7d22b6428c3018c2d1caa227c20286270d7a0f4a202c57f0b0610121d8c115023a15fc2c1841307623df2209c115023a15fc2c1878b1eee0ec61d884058eb63a6a1d8c11d045a0ea41e882190046124431386bd076230b43c590012146180c72a889f07a7243431b86390b550ec68ad878f063e41aa1d4c7cb0fa61eac011857f0b060ea47bb8fb30992447c89a84dd076204ba1d4c0230f961f4c3d585810752132425d8f7d0f163a247b0853708523d621d4c7cb0fa61eac2bf858307523df489d8fb3025e449426e83b18762157473d43b18b06160473c43a98b021e2c0978f651f663a242148660825f008c2bf85830b020ea47628ecb0abe16240a18c8d025e303a1d4c0230afe16047478e890b12141c2af8c0118f604be0978f5c871b3a5411dc58304761414740423b8afe3a3a116c11d0f961f4c3d581150046160c2c08fc91f023f0c79f85df071a086c3c5822d04763e7c1d483d31096229c2218f9907623e4c7d984c91f5619ec7d884dd1d890ec6011849107c108ee7e48fc30f160e342ef8f9b1f0a08ec6038f98847708b410d83d10c060a349f9411d823a3f247c08fc30bbe)) (q (ReplayFast.packedGroup 6 0x25c2199c5ef0c5d018e031805f033d0c0e35f83e881ef03dc01c83e7113e21bc635815b07d60ca4199830325e90faea6a933f07d64cdc02d83ed2b9e4c4a1f6d25f095e2b921f5c05b02f24b120d8c1b1033d0f961f283eb242e12cc8fb43eb893612748fe43e59852487a1edc60b29aa1abc21e83f30e4e068a1eac5110fe2438c9e58b9286af1a2c40583bb0422035c1ab832b0d710d5ea7495570d16202c1dd8361013a0d5c84b8283296e1d246e74023804616521e9c0230b990f3e01185ce8763008c1f243a980462ba21c6c0230c7d0dee0118c8a86af008c4ae4347804636f2195c0231b890c6e01186d4860b008c6d7430180465372158c0231a1105ae011816a854b008c7c142718046292a12fc0230cf1095e01186d680cb008c032423b80461102082c0230209087e01184368433008caa441eb804651e20dac023036907a6011861083cb008ca1f41df8046102a0ebc02327b503ee01180fa8347008c3f1419f804607aa039c0731a2105f601186d5065505ee21980510a561182029c6a700a5008e011830082bf180c486412f84b6310208ec25119a5045e62584ff0a1a2fda087c34d069638bc2838bea819f197c35b40878be20472039c8f31a41014e14b825b1ca1008e011857f0b0616140398231081a021c067810f1dda09c402990af0b12045c426825b19f5045e756811709b217b43a89354822f53541f683eb1e760d1c9aa410f810e01cc011812f0f0a043c0af811702fa05ec02d8e4f01660fd20bdc1e50afe160c0eb817b130244ec3c5869682fb04bc01187850345045e011807302be021c08b415f84621f843e987cb0b763474387862e821f021c0118707025e1e14087811783461362087c073010e1f2c01187070fb21d74305812f04421f4c1f5862d021e0c7c18a8fb3022e1b7c2f9410f80461c1c0978785010e067c087817d1ec9043e09780230e0e01cc04387cb0fb21d741a094d5085a057c305824b003e16042c184d3091e1af4087819f06260d343988585081a15fc0db845503be162c87541df804612443c58f7701ea1a0c9f5415f9e721e2c79941438c1618b2097c12f063e021c011832109b21f2c3e98143085a1eaa0a1c023025e0c7c043832109b20fac1f68313019e01cc248815f02864d541c68053227640e41d880f5127a24fc4198859273216b40ad8f3b1e45050e043812f063e057c2bf8583069a05f47478143180105f6398808706420c4c33f819b07e904be01181d703be19f4097817d021a0694252417d804619f4043817d02bd068e09c83f482fb008c09c817c825f008c33e808720ba068c086812e834701cc1188023033e3474387870726a9067e04380230b0616044f8832682fb19f41fa415f825e3d9208bc69d20dd033e08b815f1f26021c03982311f9214f40be8fc30f16033a0bec42707a63e92067c11702be3e4c03980871f62033c79f802309a630447c480f51f920c141f687d30f961eac7e1838d27360d3449e8f3b10664fac77d415f822e021c011849107be136431386bd1f9217941f088a5125e1bc43c7831f1f19045e03982310fc21f4c3e58116819f021c7d88073046214f47d980ce822f16ec68e81158bda1d44317410f8b0616042c2801d003e3e8421240b184b6334a043c073004615fc2c185810162021c477805b02f23ab429989c509ae123c2e083410495021e039810f0162008c3ee87d30f9615fc2c08585010e12ec214842d0d621eac1fa80b32c3a443487890cf20a6441a043c073021e014c0588023022a176c0438f3902be043408b84d718223c0a0afc073021e014c1188271022a021c01184910bb60f8445088150afe160c7a481751df614cc398825d2c6d021e08780530a7e01cc058857f0b06021c7a481750a661cc40af408780a6008c24885db07c222a442c810d09ae304404385ad1f11021e232805300e608c413880230922176c1f0889f1026194cb1e803500a2228440a83d10a7e16042c2821f01ea2044043811702fa43ac320886b22b505f611882710a7e15fc2c0841108663a0c0be815f84c21b3a08bc02309220f84452892f115220d436089330de2066c3c283f4822b043c0298073046209c478680511f26014c12f80330a7e15fc2c189411efe215c3988827280e14ca087c0730162008c2c185810eb608ec305840526aa17542f784d7091e007c6a140b184621f843e987cb0b760fbc68e40738afe160c08a807301621d4c82f40b181623e04039889d1f32180c08a802309223ec40878f93022e014c2ed83e1113e204c1528fab222e3cfc01c815f0e62095c85f415f913a3e6401184910bb60f8444f8813054a3eac21d80f3222e3cfca09857f28c631aa08bc0b100e63ec408781150afe160c3a8819f1301043e0588073113a3e6408a901d019f3eac26e857f0b0639ec2c48fa480e702c47c08115004612440f2857f0b06075c2c08efb009e033c7d8810f1f26133480e8f3f02f63eac07b803102c226043808751170e124c0cd80731046045a087c0b1019e3ec477d8f81022a008c24881e50afe160c0eb803507c6227c409810f00a61d4422189811f3205ec15295431f55043e01184910a7e119c3678f472c15033e0588115004615fc2c184c70ea614cc0ad8f931f023bec01184910ac6582a058c1150046124405880530886033c0d1810f0996) (q (ReplayFast.packedGroup 6 0x4b5c2198d04841b00f41438b632a8a551c1069448844f013c3008f1482cf00f402d8166838f00d40bd4167ab6202542df816704f900462ed8ffd0866004448c417d8a0606ea0b3c019005a09340c8830f02cd05de02b946e82df1e841524159ab3e104a08cc3dd168d024e28c855081031f1c3eb86b6804305f405a817d010600843378d668043020c0bb96251b6605f414393fd010201640ac833300ae101400f801d004217bc21480bd18c618bc31886050c3a254c35b87c50f9a07ac04984c1064215440cc835301061bdc0ad849102de0fd408c81a526f64aec0e3927e823304644178831111221541c58441088600dc127822687eb4c7c995932708324ca2049c17d18c618c42f7862f0c0a254c30e8dcf0baa5894010810d01020ccc02b840527fa01640ac8db3017a10a400f84d3091e53c4a2b8287054e0dc404186f702de12240498c4926f64da493e937d26fe1e2c617409396820b541758dc9012637320bec0810666015c202817d27f22d6a1eec3dd1ae108b63a8862f06a2181c664417d810201dc9fe805902b2007c010810d2c4a17bc21480ef07ea08b4318862d19c21d443a487570b82134c0be848f03d61f542ab422dac4a4ff4040805902b201dc1fa84e3085a02cc2f7833300ae101400e81ad0842200c11644218c5e2604302860712a60d4419d830706260dcc20843f58eb618c4b0a853287bb115c6bc433380b6182c19943b38bc6179c911400f9156233c391800f08d90d3e3538930839b0804b0e410f880613d2010c021010605e4087416f82de1152087c021021e589404186f72c3a4ff4040805902b2015c02d8405039a0ecc1a7816f87ba115c0b743dd8b9638ca1a7c0830bde0d3c405862f0c0a108a1d9cb7f0c2e020c5978b7b16ba11541a7834308162e0c5b5858f02971c5c0a541cdac4a008404186f727fa020402c8159021e015c02d840502de07345bd8b7f08aa14141a78632839b115c6ea82d519f5071e1278c4882df2ddc67982d51ba1008605a842d004205ba0d6c281035a373a010c0810042589402b805b080a17bc0e384cd069606f440183b30d6d071e03b862f0c6205143038953039905be0b781c7085a02d4040807727fa01640ac805700b6101400e83dd1b9e260414091c923ae2ee41278ca287bb020402d8057080a02d4216816f0eae1d243a880ef07ba33840de817d077607aa1eec757045b1adc065834b2c3d05be04093fd00b205640b780772c2a08b21d9c4c3062a125a067c685019d06b6ad98281035a16fc13bc4210c59073618a949706a10566b1285ef02b20fd431784bb0c0e13ea087c08100ae016c202801d039a043c8ea91c7049e09dc05a8ca284ef0a54144829723de4774457920e821f0204b1284c9038e130c26680e700b61244087927d26fe4dec9bb8b4104ee1e143c7846684ef179c2248c5b000a24d4467842904ee14dc9b4410fac4a13240e393fd010201641fa80770166130c26680e700ae016c20289810e921d5c1a583150766043c2e981bc821f4ff4040805907ea016c23389810696341c2498c7112f2043a1d9d3fd010201641fa8981004217bc24b86b7018219ac337837308cd0736040805700b601649fe9625010604d40e642d9892e1ada0e6d1c7080a020c27291d52c4a093c0e683b316b656740bc82d8876717bc31786050d32589424882870cde156490782d9098e12ec908920d07ba482216cc3f51892482a0e6d1d5049e47fc24881cd0a520d3c9058b2f05b2137426884a507664832272c631069e2da2202d3c719c20b1a1d9c7310bce2d6c5b483b3050e19bc202920e85b32ccc67393c705b23302271c6f7038e020a268c4cd09824822252d37909864842233c46727fa020402c83f500b612242528b4119f6020402d8b411a0230942b5937a894b020403b805b27fa26042498e811cf631c42b58669069638ba249c4a50a0e30042498bb6894b33ec7478493892649b426e927b14aa4a1493f878b277d124e127875125824aec3c5842d257d1226041848916f62e145918b7f0ad614145c1834f0cd22dba233c467010112265a08b2e88cf02cc041805900ae0dec02d801d017a0d243478b5a88ab2d745b782d3165d05f60ee808100b2015c9fe962507ea134c0be854f07ad110e95f92a70f224aea220d28324fe1e4492a443d965e115c679443b96d6115c7024437970a39ac22b8e8e883314dc62495dd1bd60b545ca43dd8bbe1e2c49483dc877b18bc6e782a5077a0a12202c78b07ba3bdc37940c1877a03040d143fbaaae193217dc3bb10160a92040ce4f016a393c02083fb2cda589438386312c260ccc305949f0102082c30393fd2b3e1c342e280b30c0a16fc21695b101da02942148423028e00b40c987cd10160c840cf819105f62ee42088b03080a102c6514405abbe2f7217dcc4908262dcc17d82cb0e850fee02080811ace393c020808102f20cccb1285c5026a181410583fb01da1012209cd7d1aea14146bc4411a5b64ca492c92ab03424cda206c56b0aba31ca205d2c3049e4a22202c0a509a6041401643fd832a064401643fb8f9a108a199c04101020d3419943eb8bde23dc02083ea87eb374c6ab83328467096c2a1414b846617da098c3bf0296067a091c123026207ca1f6c20b01ae067a1f5c7371a7d0ab667e8b2f19f61cdc15643e988ba) (ReplayFast.packedGroup 6 0x54d426d85e920ca41a40b38edb27ae4cec99b889f11420034026804b0352233c462933508be118424d846d08de163c34f85390a761b0ca2941679db64cec45085891bd103de2f482bb01ae02541e0803d00b603bc28b823b020a47d499a84a301ed044607f8297052a0a2403a92e100220a1c0889595265e0f6498980210852466c99280eb038e2ddc364816687b34ac41279595055217a411e919b009e0ec607593d6847b4ff42a5931c8223006404a82b905760444afa919b265e03ac66993130852113c992806716ee059e219931c822300f402d82ce81ff0a5c14a807500220aa4143933f04ba059caca92b101fe035c16381450e6208f49d68919022108f611e86ab2336336c98e416781fe0a5c14a828900ea4b84008933f0bba09741d8919b0066059c989919b267e4cbc2a2931d085215b21ded3d700ce014498e416782ce0ec615d82b9267e097404a83c1007a016c28b86b501de4cbc11d81050d5247d499a83b1262610a499d9325093e14dc73981931d090ec6251951a81ff01d435a80fe859f56ac5cd82030761059e1ef8ba881ff01d40088295052e4cfc997828701fe4c4c214844f038d03fe354825d052e0a5401d82cf0bfe4c74048919b01d62ce203ac011050e059c1ee868b00ea1abc07f82f7a93e4f1c445820d836a164c67241b585be0b845b740ff8d5e17ac04a87250d16190c1e080190572182c1ed83f3060a095c10c81d9061a06d4193407580220f7434586b90f8a059c3928075278e076c1b5842b03a60a1c04a949f085a1a6432182950552199c1de94f101fe08349519311231e177442d420d80763b6c4548829041a4664957932d01d6013c038420d859e17e430094c322f64a9c95692a5255203ac29b8b3481ff006401e95ab01fe147a03ac3dd00221a2c35c87c50fca059c34c829505520a1c215842d089e0ef41ec807523324cb4991803301d605ec033931a80eb177403a930d231e00cc2a28067261501d62ee803b059e3b6c2d485ff0bfa17ec44f88a9115621b4033931726324c54827919101d64f5c03a82f70016013402581f904190f6615c80950e4a0f0400c803d00b600b40c8836b02060ea407780bf06f601ea1dec29505c209741de9311265a4c8c0488edb2636228421983d887bb0044143954101ae0f74172428d851a19d2172c01905c90f7600881672a820aec04a83c100320a1cabb803d01de016c9628517028e0ea2098c0d701de016c96294770a2e0644098428d87820aec305828c877b097412d919885cb23241638671028a10fc37a962e851b18a428081de849b1e8c18240ff81fe06ea106c4df0835059e14482950022535c21592d702ce53a4a6c941d03a6019caa292d50dca10cc5bb82e51c55059e0088019050e059c00894d7050e1b940e3d61d289a3b820b3ca49112e1e24051814501db590c30785232c5d00461438011038e587c1dd880b01da58e4ad880950b6e191c0f283bc81db059c076808902ce03b40e24167952a071cb0f955702ce551ca2680ed0dca19ac106828b22d203ac5918385170908368b5925b01d62c8c5bf856b1709071e0088287038e33b45b185eb0c5a512c2da41c7802203b4143820d05160a649238fbf038d08360768011050e3e2c92f828d246e071eb1c95b10b7e16dc32381e50c51059e143820d16b50046076801102ce0a6494b824d22ee098435a93b319f9059e0e380ed0022093492f828d246e0a1cb1c81c116c60844ad885bf1f1631540b3424d81da0044143824d05160a6492380a12c7256c493b85bf07ba07045b180ad27664a0c68d910124e109360768011050e497492f86a3051a48dc05096392b6216fc0e381c116c602b492a8d1b080a399a0e3c01107b9059e00880ed050e49748b5925f24aa4944075828d0bae48dc70d824c81130a2c14c9246802303b4143816701ce2a54216808904fa0044b0f82112aae512c2da86e50856315420c828b248a45a491e81c72475106692e916b24a649440e3c6a904c2071a008c0ed152a10b413e8167050e03bc372961f2aae512c1e585b50f9210ac0568d1b29fa00441459245247a48ec35491008023497491b925324a231640084405a4a610cc92843f5870a38e2167c5db10e50936050925282cf03b46dc8a95041a0934145924522d209840b3424d9b722a5437280ed049a497213ed24f051648e2126d44d01da0a1c1c9820d2a8e45ac335826101d62cf4126925a81db0a1c14a8289052e03b4167827d01da0a1c2f5961f0422555ca2583cb0b6a1d5c314427d81da0a5c1448295050e09f4167d2e120ce58e4ad885bf0b6e191c0f2862e84fb36e454a827d0dc9059e59782cf197503b614b8289052a0a1cb0f83bb289a059c108955728960fd454a95b1265e4cfc2df825d0bba03b48cd8c550066151498e40ed81da587a1fac6e525be1aa40598c7725ba3a2c2b58e9282cf059cb0f43dd8d6a33b21c5c0eb165d09f61448297052a4b84a26828707260834aa391890cd6096c0758b3d25ba093659b856b1639059e076944d05120a545b186b52a8a551ca948a95039e1f4437292df23120db4335825d01d62cac59e8b27166e1da458e40ed852e0a541438091041a03bcaab80ed07961f24228824d01422a540b39325265e4c74466843327423412126c29705120a5497086e525be4b5421586a904ba))))) (q (q (q (ReplayFast.packedGroup 6 0x13aca4d82cfa6aa58020e4c2872c3e0b3c4a9407581ae17ac5248a63058e225c9aa802b039201d2051c0a3163d077e31280c103be0eba0d6d5b10b6e06b217ec47101a652d217bc5e50bd230b494d42e9836a487a173c30506361352172d5b11b550b8e189831f02150b863048dd2852f04a4016429597ca042a06dc0db2b060a1c14b8294859f0d2c0a241c3976e33ec6128c1b19e9041601e80970386100c08284f6857b593c26b42bb871a1e0a14ec7fd0d650a6601e9467079d086605280b3005a0ebc0c88218838f202c1dd838f06920c7c29a853309ae11d41e981c6852f0d2c0a29528852b036cb0f413d8026519c0314073827a01ca13ec0630489095e17e82972a79036e12b868b01b653a4a94801084af55ecaa040ed800e0a1c12088010f420f04161924300be03b2120c5b5116a36fa0e0c25705c20b8c58c4111803a044206dc29504fa036c12082bd03825502120c241050e001c13e838f28110906120827c852b1a4c13e428d86260cea145cc4919ca0a266808c1319f509f6a1c80db0d69084e1a08337101e084c0cf4257961e0ba45dd41c98d160aa40e483c1100614040d140ed83d2092a06dc00701da0e8c143838f212e036c464824185761a4ca94954083db5594afb41bb97d638dc7198e392baa38b2081c21706a20cdc0cf40ed850e001c0b182a903920254392839928721a2c076803d121e044408192c481db50e412b80070e4a0e6419080ed0856001c392835f050e058c0158557012a0dc415c80110d161ae440187c71ac21a64215844f085a0aa40e480af296a0d440338bd7048204cc2f9802d090a1b7c299847f03da2a7c0dd4257863e001a11ec4b507c908ee1f284b91c210866185836e8223004c088420d8c561ca41f941ed98de315c73a8e710b1a39ba0e3c4ef0f06068a0ddc51324362c842ee894110a22054b3d9363037648020e2d5b71f0d06ce1b081b3075d06ee25c84b726a506d625784b109564d620d4c72b0e4e0fca0becbc1148505ee3f787f11d15059e3df82c282c70d8404e909682632db47dc41218e961d640d141038782051c1f640ff949a590a05fc1d503ce03c2044cbe517e1012e3fd87ac802306d46484007800e022404a801107820a1c07f80bf007a012caca81032b561c64b0e93c703b6074c1804111803e145a081c011009602fc06b80ef293e0b1c3e483cb2871012e05f803d000e022404a801100320a1c15c82bb00b60b3c003808900220aec05f803d012a0a1c02586b51b22182c09880f79b9e0a0a025c0bf007a001c02580f705ce0b8c9d98f3b07f6339207bc0ef007a001ca1c944d07963a2c3e3880701223cec74881792b3e058c0e240bf81fe001c00880bf01ee040c9e383550419040e0089595050e071a07fc0070096453207bc011017e006414380d7061a502416387d10146574c21f40bf800e02240258011057602fc35b83550ffa03dc0da80ff22d60e2c92a40ff853245dc94180eb01fd03de00893c1000e022415c94b5061a039c05f82bb0d6e20243fe87c706aa36446918699009607b48b5925f24aa03dc081924f0852155c92d844f0226103473541038bc2228c4aa40f7800e022404a804b00320a1c2188067080a19242128167015e30e45eb81c4817f5504abb8010800f004400380f7017e1a2c35782f681ef001c00880bf0d1654a4076d49f041a4f1a05fc00700220a1c0bd9540806b076c0e981ba800f00441438007006a016c3458f71017e53a40778102806b001c02d8011050e03b47b88035017f00f400c807d017e080c090817c806b3dc401e851700b60f0400c828701de225c1d481472589001e00880350bd6182c07b86af03521abc008868b0782182c00c85f3060a095c7b885eb0222001c05c81d300be32f4016411180221a2c7b882872b0a0c9a07bc03500220064143807501da535c3728897038d00d6216804b02221a6410c916b249e495492e803501d6176c130854524a203dc0334219802204443459529009610b438281ed278206d41458f710d720a1c32f842b0172113c033821905061b9413e9169248a48ec01a85db0a89086600c939f173e0c2c2f98243005907b60f683f518c907b61c0837f18f50446325804b00220a1c076811122d6495492e80eb0d522e0406b8897285650b407882631d1638d40f6829d0ff2219c1e24111850e03b4216804b002210ac22780670222071c9318fcf22de4a046dd926c822310ac2278287149202cc44b942b285a2c6c08894f105ce30747198e3118ca157c93f41c580964a3414c92588113012c04481c4800f1a2c00c94d9000e1c940c682188353006406b80070d1653a418682190e4905ee06b82e481db006405181450c7a03b2081c68b1ee200f428b83c100321c941d481910292040ca6a836b0f8a1ae20b3c0950c9251acb048424822331dc1bf8e3481ff2e141c08b6e81ef10c44518fca80eb17ac321828c8097004400c8287052a0a2414b807525c203fc08880d700964ac4163824f014610fc06b80951f8a565407b931300420c3427840f7a562565407382a90bd208f4a99919a8097004408880e701fe0a5c14a828900ea4b840259313265e0ccc8cd95f5285a00cc214844f264a019c98e843302f60b9c715404d804202441f5404b81ee57d48cd85e90576035c073932f01e207b41de843108a2) (ReplayFast.packedGroup 6 0x8c0bc8d610182001c3db84130186024410940c38046030400381790f6e104c06187c102fd030e5d886b481830d34011406b80c60922011c023000e032c03540af8da20c9a035c1450182001c139861700d60c3444180b3014a02bcb0a833d0586373c2a080ef1a46030ca74949f047e2c6c016830f04f20dc418f82e3052a036c7de81e881b70b0c00380672a6a539423c80da818703040a2827300d6220cb0a833d058603bc69180c31b9e001c05280b3061a185c0d680f719de27ac0ef836d02aa57fc77241559f7a0dcc0f440f784e601acb0a80c1028a029444182c301de02040618541015e0cbc19d85330a6a0c5c18a8309005a2cec06a40ef8a82373c2ea83bf0bd61abca4d9355035230f4152832f17fe57fc3c140db83ba0a040c38288818717bca69935505320cba03ac0752306093c8b9406b80d6016c962406ba93e09cc035814501820efc00382c32b92271466e80db01ee02044a980c3007a03bc96280b309d6055402e81eb17fe0664aff8fbd02fa104207bc273028a03043578c3d067a1abc06083bf028a33746e785eb03522714ae482c301ee001c07792c5016613ac0f5949729c22ffc1168199062a57fc26c828c82fb0b1443a817c8577098412e917084e705141618d61000e54a46bf8d791abe4f0c0598c3a82fb2c0c630817d178e35bc1398d6483bb0a049fa8288838f063c0ee414586820306b0a82d305760b0c06080071abe555c1ab83a328da0b7c19785350a66555c40583210a82373c0a28dd9187a220c22e89a9038d0b7e00382bb1af20b4c30b806b179235f41ea8d4085a70aec0608007028a54a46af42bb8182001c1a58d5e804719ac01140c1878603041a8417d85a60f0c5ee93c318650306060949f05750306401822108ee53a43458d91149253249d280c102f90aee00393c4826f35cc6bc850b1af9049e0938137005907760ee83d7031a0aea165d16b155e463a0f4cd7d03d21c546ba413d9afa357c6988d41027a35d2161c00709fa584c1474195864e0654188415989fa056214cc5330e5a30aa147cbe91af907a66af8d7d16be30ea0f1c0c903d103f63ed81e301fa4ff40ac428d9afe2f246af8c3b0ec635ca0c3d5df030e364a144cda3179e36846c685b3187d0a066b48d6d178e35bcaea8d62838317640e0427986d609e421c427f8aae044e089840d18f6157c74442599a0233ec2b58c2484af1faca514227860a1c4210cc3471ba60fca109c7290c2902560a88094831701e49db83490315030628080c0837706ec8bb415782ae48ca0b7c16f05220a6c94e41bb8376462a0efc3af060e0dba0e4c1c922d20a4c8b541c985220a6c8c441c38292051c1a841c184b2089a0aacf3b02a9062e03b818b07fa0eba0ddc28f233506de1f694c6836711842b98414832310cc0db416fa44a0a4c9134157a53e0a3c9584155ab92052414640f781ee00820a5c64704fd04f63f9814a81ef534c1f540ed8c8e068a06dcdcf29750236303872e808f0274141828103221a2c28b402f8db209fa011c7fd008d00463fe8665005d001e143800701b6008c0ab801116c64d6c04680f7068a298c07640f780460044143800701b6055c046935b100e2d8c1e085eb0592190c297850102dd033e0aa81e110bd02163ad949a8023055c06d86ad0046001c143801101ee02142f5949b26aa0bec015941c810b0eec0428345019e04f46d841a783c2196c163415782ae0d24008417d850636dc30586d882af008c06d8007050e055c07b83c10eb60c7c0d38bb902fa00441e383450532095c0b081c129b2507406f8db0834f001c01180db078200ac0f2868b06964d6a042c1d329b24f1c1a28085002636c20abc01101b603dc143814502ae0b0c00383c700460eec09e833d1b61055e0038011050e036c6e7838f16350046011801081ef008c0d340cf8782079401582c281472024a89408d8bd6122ca4587a70e360eec046409588f213d2046c0cf0915008e0468349004501d612d8255245d008e046820b050e036c003807519da028c1e08145088a1c6c44b8b1b0c16196c015836106be008a03ac28702ae036c003809500ea587a04ac08d0416036c003828703660f0406b94e90d160cac04a81c906c203da0d9c08d069a0a1c0a2841d050e001c0ab808d01b602bc05282fd1a46007c0d68218811b0a1c00380db011a06cc0dd81c30147028c0e4c3c1112e00ac0f241c3828a111444b8f710f0d06ce04686930376023406d82870366028c44b41b3800e0a1c04681bb0366036c1e0802b014607920d9c0d70782051438d8351112e0ce401581b30426068a0ddc08d25da0f0406d8007050e53a4a4f868b005602540f281bb0bd629240eb909707b606a4a168350837702341e080db0d16001ca74802b03ca527c32d80952c2a4bb414380af01660d54a0583510ffa04cc0d9802d05c6001c1b881bb05be311c14441bb97d631940dd8e331c6e11f4a758e3082df1e8453181a2819f05bca30408dab0607240678287000e036c21687490d5a1abc2f5834b063e055c04680b303bd033e05981c90602334406d86af015e029421680cf04de036c19e946d000e0c7c19086ad0d5e526c2a085d5187a071c303897109b22f5c0e189c528e2034467a82cb081631346ef856b1bc5070e19781c28603036c0e48007050e055c1a883130bd6)) (q (ReplayFast.packedGroup 6 0x3b847e79451017e513410a8163033d02fe7708393000e0d8419e828880d7192c003835f016608ec61d842b00d6190c54a8b1b285a53c41408cb3195e32840be8caa80d70d7c11d80bf061a16d40de806b035e05c443b406b819606f444b821100d506be003835f175e08ec06588970422039c2da8caf0c9602cc215842d1876531c056960303e207bc6528cad035e165c95d934925ce319c8d443bfa4ce0d421dec77710590b1640594b6849b1ff42f6879d0cba1ab412682c4824b315c4c0812529fd0ebe1189594875323b4a6643a38fe21fac6d4439986be08ec07843958a2207ec293816482e305c42de438d86be08ea03fc23b06be01fa11fc0cb047d0e1662b89a709fa028a00bc017003e01fa1c1c66d00bd0e06ad191aa86eb0bac5bc41e183b6078213eccfb176e33fc66587f1005108fe11f8b5a809700644d8827d0ba2012a0e0c03103810a06003828085830b0459f4373800e35ca1afc0b506bd06f600d81bc86bf0d2419dc01b27750bde17b926a85770d7c2974137857604da0f8ccb30ad632b20f0c1e1021603720a4c1ef03e1018e164814900c60cea148c29125a5086610c924e86df48a48b6824f22f90c1e18391a0804734f46198d2d004634da12bc38504ad026604c812484530974130915c84171e34114409d89fa02720c3c1870415062e0c5852486b30e541ac436d8592006c56043698592006c51c40f78b8a03da116c5ed045905660ac828e8453177c114401180221ad21b0c96528022d4422c8d8286bf190c4a1952e81c3113c67780e086af172422840e580ce113c0724347885a017e02f823b06920bfa1a2c01710b90ce6987951b24b50cde06e845083e709d40f9432b97462d9a188c60d01be038c20342c78b464a64410405f816a017c9ef824685830954127916e8543096c5ce4123858e048ca7f4147828e00b202fc2ff19aa02d405e842b0ce60bfc143833d05425874133828900be21da150c2a11f9e09620d6c1ad08fe07ce0f982c0819f033c27b423d847a333a187c7f10e790c1e130825d22d90bfe05a824798a62f52122c0a7016e00b2072d53527aa1baa070c44d0896038464e406380c60cdc072423f83e6490a060c2ff018208fc1a9837d05fd017e6778245048e017c2294267965e33f422d8cfa81bb03742cd421984a24a8a0e4c2a528c1026e0a4833a8117022c04d40c1818238e2045c08b043212cc0e442198116099c9ab40c984624e8c06484f90f8e086204dcdb501364d6424a938a8603063c2a94107820e153217ecb9d25f10bee1a6823a839312749a640af8dba02bc246401d803a425a077c0db01dd03f607e83ee828f051c03441bb839206ea014c1fb00510bb60038b4681db58fc0768b1a83e307c458b429584024eaa0a2c14505290ba62f18f29045d07a634581e8852b59d459741b58d1606d208bc11705290186030826c85030a046af42e381961ada170cbb70a1e33fa16fc43d19f505360a68fbd1ba6092a169d4d916b50b3ea9c81a8858b0a941f942c38b122fea15ec60b0d190ac62f78142852f1bcc2d386ec827704ec14b42698bde344a0aac0d704d102760aa809c85434d24557927e8477020c05a808300362714ae4803d019608ea07ec79f0549027e2178451013d025604a83e5096e03f214ccb7517750a564908bf4837b032c44b81bc851b17743624219a9de0862144ccb92b6d0a061768d7a84fb1f3c3e2875c84e709cc7f9423b8a2e08ea13cc71702822cc2139c4471f0d099e24d9388812711ec0494249974e31d211fc3831c1508ee0038d312206328a109c23b042508f616e8cb4847708ec16b82ef16c908ee6fb82d51731084e47d8d24841b1284228420b887e0b1a0f4c13308d1078e204960c83bf0e7c1a841dd8036032ca948b5a837f001c55741b7800e297a07fc01b01fd03163f980c482f31fcc0bc41b58db6147a0d6c187081d06a60fa943c83330fac0104195831617ca0b1c2a102c505460a883688317006c1644187a5da0b220bfc23103c505f62b287f682f3142426241718c7a0ac20b6c4bd2cb5032e00380ca82d7358c65382eb16950396072819e82ab129c0aa409d813a06d4473409da6a64d5c25b91f88133026404e816a82ab12b4174414588aa0b541758dc2827b00543274137a51646d2082c2cf0c5d03f624f823d26a103de30386090a6a14cc20184fb08f214c2077c25919f619a467240db984a34041c18ce481b30534acf87db0431034e0698be707060dd467140d39862308461140c3857a0c9a060c3751c310256708823b293a0f9200dc0b5003501de10681a2808f001c651402386fa06fa00dc0071946008c00d804700ee182c36982310192082c18681b680f31ff43d84077a93e008c1a480c0808f011c19f8022808f008c00d8267008e08c406480230416006c186827c808f21dc00dc047149a006c023c023012a05b419f9623004601e403b824b048a16fca74804707d90256011809502f2584a060c0072ac10256011834900460304061809501b20cfc06940d9804605e4105807701b205b4170817f29360202069c0070c2e527c09e4095800e008c0bc80c1018605c4105807701b203f49a5816d1b9e15042ea8079026e104c0ac80951f7a1174069802d0bda067c0c5819481b3150406c84e913d61004a6887c70f9a0412061c0070196) (q (ReplayFast.packedGroup 6 0x328a049c5c1012503fe0fa814881fb0e346d9409f83b6027a064c221019103c63d280fc812716e404940618c120182032c18f06da548ca90841f1a16062c74987d10faa0c040c98e8b02221fac078846508ea03fc5c08e7d08a607fc1f880650406139c5fe406586da02e40548064822302ccb0e9521083e1f440c98c0d01ff02e406e40f1883e02b206bc777073a2422051c1450036001c05a8e58810f06a4a9c8e0a80d7306439d404b9dc20e3403580a501ae021c151852f0222028c025864302aa0d7cad990970d260efc0e780f081470a8cb24852f01fe18c40f2814301450446151806b0a5e0e6c392406b854619c403540d781ae0e3454a83c106be19cc186942d01961c943bb8121077d035e151806a810f17c43dc85f10c86088c04386fb07e5021e33985f10b821e8c3ce817f01ae021c18b82ba81af035c0c340a38eee059c0a5408b800e05aa014c69108961824056844f01461a4442f81d308961824056844f2a1a184c304809110ee2da41a58b691cae084c5b487e5101a0f245d2826716d20cf41a4808b00520a6206ccb811bae0b5467e40a383ba0e4a02ed5950c2656da020c05d0082474202ed1d104b6097406c4041800e04ac8e8842d076601040519165242217bc088814323b2013c075812e808304f48b28041244210b491192110d4210a403f92072422044402e81772202480a09ec13d01d6484209ed221085a488c351800702c62e04088d1d10222459412d8007027a0ecc019822b10a6249c911869902b24fb4903415982b210a48fe41598222459409e8233244504f609e811122ca095413091d9244202163058085003904f600391d1085a04ae5ce91fc8223028c08891fd085a1ad2088c11119a64742088c0a329cd03668b280a324410346088807e8147028c8e840cf828a06d412340a3809a06fc8fe4099815200b2045c23d165101c671c8d0105d62e12033c06703ce07541cc406780ce0f041dd8b6880cf1f7c3e680710d6d01662638d5280af05cc1a28b9b0a6a558c02c8057041206c202ac3112b6d0076337805500360074041813500aa006c00e80710cbe022c3e7866b085a1abc35682e700cd015600e82fb0036007404180a3002e01c432f808b0cd610b435786ad0bd60b242ea8c3d044e0364a388055027a020c00b875f0592192c04c80cf0ac20342067cd7316f239dc7388c6f03fe15ac12b40998f9e071c101821f01a20dca033c13d010600f4ad5807f038e080c0f5401d80e2197c0458067003a0654305801b019e0b2427687cf0131033e1978046813337d4003815880ab315c05189a6803b01c432f808b0d5a17543bd8055003a059a02ac5d500360152045c6af0bd6006c16481d7054a146c317401d868236c400e82bc80e30f041dd801b0cde2d6a033c6090bd618bc33787490d5e1ab4045807100ce109c18d80cf00c1022e304819480e31ab435786090bd618bc337875100ce0c6c04584cf06e5019e003835b194501561a58b5a807717d4263965e80134934033803b25f204ac033924d00aa4c1c2ee80092542180412992ff0d42188448e8927249a00ec97c8055260e4bfc0038ff702e1019e00492a100aa4c1c300924d04a64bfc003828d1e31015602a806701324bea02ac04300a9019e00492a100ce4634027924d04a200cc97f81a125f205f40388821102643040b8417d80ce05f48c641a180ce06ba04cc0092542019c8c6804f249a094497f809925f217a41d8409980124a849268067231a094402a92ff275e4c0c98285890bde534c14a8cfa80cf015497f800925424934822838d007e0b2403392f90bde589401088f7085a4c240d092d103e2017404c807c83e30b2401f8357068a0cda0f7c38d1a7101568f38055092207bc8c6838d2c4a4be42578db3260507be00492a1249a09440f78cd325f107be02a84911aa5015600492a1249a001c127805520824be202ac05503de0e342a441efa49a4bfc8c6842925fa10b498481998c6e014a02ad24d00124a84003824f20824be402a85e30255015692692ff25f6001c00492a1049e410497c805503de06648c641ef800e03ac532406780124a849268051849e334a004d24d00a24c1c12e85dd000e019c004812b885a4c22004d24d00a24c1c12e80070256002497d92ff0e16386c0b8400982564bfc21492fd249a0144983825d000e3fdc4918009125904ae9268051260e09742ee800700cf1d5497c40099156216403390ab08620022028c1ef000e493412d812b25f601440f89309085a0bf20f8d24d04b6001c2f18a6502fb03ac97f412ba49a096c0be8007194633bc0958ce9053e490a0bec17d064d07be8c6805b80b6067e01e807e82fb010c0be918d00b601fa0bec17d261210b40cf92f8837b13740288a65058e01c20bed2f7000e49342f1817d25f20ccc97f918d260a1a9c019825b0f22500a0bec17d1d5a46320bec1bd249a00ec2f1800704b608ac42b88530c62229c493869927da05f497e41bd98ba06be8c6819f800e0a84926417da49a00cc214944325f105c621492fc82c7006c05a8d7a817f20043fe8ee080d701ac1c98ee1017e0cf412040bf80d63b841c985b50196001c32185bd017e08ec04881112b6e011c1a1824b146e44bc27e85a106c102fe32185bd017e21dc02340bf8b6a190c2de806b000e328c1c982b90782) (ReplayFast.packedGroup 6 0x6000806a8093000440e403f8002256a01dc2d31dc1004e1d6803b064e004c1d380351bba379c01f842d018606341bd80d7077d00fe05983a7085a0e0c2158d030dba0254045403b802602cc1d3803b025a19cc1a8800d1dc1004e00980b3059200fc0548126807f004c1d68327061202e405982c90131004e1d680b3074e004c00f8ddd2c5e04cc54a8673047d00ee0dc87b280631fc4588851103f60504018803b12062bbc01f8b57074e30ec9d4855f16962d3c3ba8184807f2bbc38b8c37035215745a58c3b169e063c32a403b8e2e05043f88511107221ec4a295d9066213cc59240318e2e05043f8851103f62d1401f8049007620e443d8945016205948d58331018a438c279804f00621b0425b85d90de22fbc49e403b968a00fc5ab8057169e1dd419485110e6207ec164889512062c4c1b180cb06e200ec03c87fd0cba19940ac87af0d7201dc366808c80af2d14024803f16ae14440fd855f1876015c481836300761ff433582e280af050441c887b128a059408683ad00c901260a0851127ea52941ca837112060434024403f8e2e14440fd8c3727862d2c61d8139007e2d3c2ae93f5294a0dc4481804990f62514032403f8a224f0c61d81fb0e2e30dc5a5818f009215547b3803f08ca2d340f694a48093000438b8141076e1fc428881fb0ebe1e045a1837727d223c4a6f8aa1055e1a9444a88911072244c0b2869b038100fe28893c31876063c2aa8f6708ca2d340bc95f70f1e2f84470403b8b0e2d4c1b28361075e04c2006c12f0cde032c08f400b8bda058c1f9400180020814006800b0c120fbc047400d807e0034166837905e9003604785790aee00340248ef906463c9477984b5046e229447c8571034a0c84782400d811e003401d9633066900ee006808f00763c2a006c20500030b340058057009200047958609022a023a000c001007e12bc0b0800c80af0124000803f095e015c0b08ae51df1015e000803f095e00e42bd85771ea2062a024c03d03de002e0058206807f0cd400082f30afa10b4214803f056a0994760887100fd00362bd85771ea208da000c08f06460002005c00b00ae00342be857b066a081415a85e1019a00f41c682f3094e0f84080889f02b6204c1fc804900f5002e02b800d0afa15e42bd842b066a08141798265094e002c2d285a3082a4ef41fb400b8afa15e42bd84bf032a0fe40058416819b003419a832d0bc24fbc0bf4057819a204c44f8056819b023c0d080cd035d015e00683351db60b32006c00d007f023c2fa965f098208d2006c03f040a003402280cf011d00360068334807f015c24c8001007e03e40c94057801a0cd402b88d311720bcc2be842d0852061c15a403f91a622e446888ad001a15f401f842d056a0bcc21481879d82099202bc00d011e38040009569066900362be85790af6015c24a818708da11ac002800c830f15f42bd88d111aa22b445283f707f2168c4314057830e126c89481870936128c0d180f911a222b402b41938326023a0d1cf69011e0c7481d4187830e227c40988cf02fe068470081a2830f15e42bd818708da11ac0028ede830f2344456817f0342061c0d1c1a300af03340d0808f03620bd43a78fa7071a3d0c2658056836305fc196418791a222b40d0817f0346061c46888ad0342023c0d7c2f11f4e0bd20d1cf2100b63faa006c00d0b4e38541fc4193863a0b6a03fc49f1c0100fe2be857b02fe0fe47858049007e01fa07cc6cb01f211ca0c5c5db07cd061e0c38eae820315f42bd85770a2a238c4748813114a064a047c225011e0ad417981a3035e0cd408088f9114a062a0d7c2f30346023c15a8225085223d413241a3811e0ad4112878b0bbe12cc25484b7066a081400093af05ea10a413286a3197d06862be857b07fd06562be857b116e22ac456889f0327218c1fc4187a7ee0332047c225030e10ac21682d104ca0cd4179808f096622ac44f818b846e0b320c3c007152a0a8c2be85790856113c6c094f10e4905fe2be857b1be105f60038f94814f080c1af82c9014e170a0b9c8090d6505c600d863080cf0e04aec405780ce015a0b5c0670499018e033806282cf019c0e440f180ce03c203bc06700ed040e033810282c7019c182415f80ce097a07dc06701f5056603381a282ab4cac990933b069e496a06cc5d50901033e263952c816307e4aa8402580ce079200ac015004901968d595f30189009601281f280bf47348b1405390ee08ec1a48877007a005a028c0d905de313a00bc23b06be005c067404b809647d48e291ef00be01448f6863700b6014c8b0405180a210a48f4405fa3a64714127805123d247bc02591f5238a10a41a791ec80a3014402f805b22c101468e980512389017e05891c4809710b4025866f0096017c00d869923e6001c6bc866b1afe15742b3856b1aee35cc61d8065023247ba02fc04b00365134088404b82aa513402f804b01963b8444b80a28097017c0aa944d00950556215815523de5874218800723da113c54a91db198a22f4432821d055603848e94155a3de001c05a842b019602b4666414b806606f203ec38d00f904860908c348293364405141458f1a195c77b82968287048c1a8413d9c5a0dd467a412f8eb60072050d46b0142111c0e2412b87a2057a090c12105360a42090d2390526493a088c0071912)))) (q (q (ReplayFast.packedGroup 6 0xac0018009000a10b469380bd073e1564077402b801200146a9842d00ad00866a985ef0006002421680450042009605a800a80430094015831f0eb6134c1a582770c1618940d68b68801310b42f7860519c218bc1a581488007001400180090c0a00640108d53092217bc216842919c218bc34c801b086a1a14345873104021af416f804d00ca051402793be801310b43d98021000a000c6a984910bde10a402b804d001602d402082b10c5a18c42fc873106960022020c42d12a60172004c04d000e0024020405d885a1ecc002800b017a036a02bc05700361adc40482de80af09a4318820100ad01369979255000e013202bc1cd01ce0ab2027cdc7006646b2026c20b2326055498f80332cd501069df932f235a4e0495f85e7009e00cc3c781cb05520caa014c15101b900260a2878d04d50016002804d058210b42f7860b26aa0ac4401940b1db900160268d53085a10a40228009275e130c09c8129000a00a400d80b5014a0ac411c8ce104d218c401680ad06960c7c06a8ccd049230743d981d906fe154c08995708053002c2168009062a0b242f78d53275e001409a84c3009a10a402280ab00520cbc02094d31b9e0fa44c04041859217bc398875705b209a40078078805317bc1589355092e348c0124009809a000c6a9842d0bde10a40058d27017a00249aa863129a618bc00786050c0e02d416480ab085a01142ac80751a4610dc3c5878f2bea0c4c14f809b00ee01ac25d945b04fd00266a985ef04021cc400580b5059202f42168d27009a10a43ab80090c4a502c76e86b7086a024c0898074801317bc316802900f100166fa82010c61000e00480030082001402b842900ba019c3ad834d176e0584947834f26e1019e0b8838a80bb0014001804100ae17bc6a98067252a01749aa825524690176100875b069a0174947406784b6001202ec161058500260028057085a10a402285ef25364dd40048251259a4d542c880e10cb60a543ad834d26ce355c0c89392801310b42149375272a015c02285ef00124d9c2198cf3001f23dc22540098bde534c14a875b19f616249c94005885a000c02691bf0852469431b80070082015c8bc80370d4e0ba2001c0071aa6130c214813500ba003c8d9842d237e46948dd849122f214dc9d791b70bc6002400180050e4622ec45588d5124611b49f684dd0d3209a48d140098bc63f4c1178791109e00248ce400f8852354c09a805d09864ebc02b8491085a001c007803300ce01bc2c4807b271a03ac12d81b70296013c9b380e5259901ee01985e3045e215c46586a701d6118a037d38927264dc42f18fd3045e1e4442793390013233c0044067a72a06649b9400fa52a4a3c93c929b250e162431b85370d4e523c23181b3118610c4219800f24e6136c13640579aa61244216842926d64e149c1928500ae130c09a937900ba46bc01980070bc608bc7e9884f0f22233c998800980de0c64004405d808a00840bb807c80af10b4214936b2706354c020805d250a00dc9c285e30bde013418991af001205f407a8491109e215c467883300de046c02b937880bb10b49c29285008200dc998829b08524e0cb34936a80af15bc25d804102c24dfa023c75b003900c626c813c805f1a2c01e80d0803b00bc00e8d90805f1a2c08f40238c120fba005c07b0696001c651800b00460d7c04c800b00f6001c3499455005e08c401882d71a6e34ec0988094806301ec349802f04620d7c00594550132001c6588cad0262585a017c0071946002c34c863100a5008e17782ec8017011c0038369004635ec03d895f00f60d240038bc900f6202c1a4801b0696032c003802f16aa368416a806d067a0e3c69d8d4d1116015c0a086b90c160af413d828f2936002ca8f8359074500be03d83490036001c018807b1016032c00382d500da00bc69b833d1a560f5430b86b8805f01ec1a5802f00af01ec405801b01960b8c35c805d293500be03d834b00f60cf4065880b071e222c118834900ad008e03d8007004630eca76807b000e008c61d80b316a600bc1a580071b4a0d2419e94af17a2352c406806d0e2e05045988d9e805f00440038da70696369437086e71b1e04e41a4833d295e0e845e88d4b101a0c9c03681411b3e241417c8066804701ec0038349179201fc0458099005e01ec047880b0336023416a800727925644325866b0045023603d834b000e0d240188b54805f001c03f808b013201ec1a4808d005e00c65a880311a6500be04c808d05aa01ec40580cb0d720cf403d834b0196001c08c8dcf005e36dc69b83b91a5500be305802f0579023603d834901fe023c1a5800716aa356c6c3806d018e060c1da918501190266b01807a812b0cf4695408f80f613f42d0807b000e0d241a5828e811b012441e408b800e35ea03fc007003601fc6cf826f00f501fe003801b1ab2060c1af8bd100f60d2c6d285112b8a369c1be83cc80f70cec088405d800e017408c403b80764574127915e80bf08a402f4079839a56f2017c02f050501de0ef82a680d715440894065850e0b9202bc007179235f46a08fb91af100ee12d82552381004e0b78156802302f400980b305920e9c37d87030076015c0088ee080af1e743d1816b02cd00ee0098323075a00d4aa78181017a02cc1d3806500ae00ea032c0bd016602fa02bc3bd01d9) (ReplayFast.packedGroup 6 0x580c01540058032002400280170022002c051801d0046005418f868b034e0d4418981050bde0eac007805700190016008800b0146509402b80110146006c03884fd0016003c0148005004e2cba00ec0211b21005e00880a30016006c05e80168037556c0054017802e006400880a3008e00840058397284a13f400f8005027a147414540198032004200bc01101461a2c0058033003600dc00b401ba84a005200bc01101461a2c017801d001601340918231067e00841648173002e00a400d8031051500ce0518011005e002c18f94ff053e5362018caab026d0036018800d003d00be008802f014500a65bf8c6d19f5009e01382eb184a0b3c66b4027810e3192011c01101465094005401f800a339467f8d0119f604fc66b4005800a0bac7198c651c160b3c71c401b8036007c5c28b2300aa2dea00fc2eb03fa33fc06d8cf728422c4a00bd3a3002d006e66582eb16d5005e0a680612b3e090c0f14011848e0cf41a583490022005c67f87ef1996002c59782dd19760e4466b83b5176e580c0fb8141188e33ec13395c702ba1664074810d120623fc43d8945009200cc0c18c24802f002c008834b05de18c45c180530c3608c419e8b6b06922c540ef8fe5289a2dfa008c01b000e35ec71a8011073e00841534011803638d40038d7b19fa0d2c7488b81002e3a4c00886bb11ca0e9463b817b1d162ff403681691ce6008469a40179702006c71a8cfd00420d2c3188e91003e0dc4a268e8b0692010419e8bfd1c12005c036878d04f1007e00d8e35000e35ec67e80510722385c1318023003e2212011c35d0045007e420801b1c6a001c6bd8cfd00a20e4470b801f004702f463b401f830640fcb018e8a80370f0c123401980421ad200bc05d2be1004e1cf82a6801f00841cb400d80260274004800f002e002c170800d06960bfa009c013013a0024007801709220d340218c44802f0c1c257805e8027003c04e80090922004c4d38117001a0d2c051942b048d004e010835f069a0d2462b80a3048e1a2c0b9400f8016008404e832110360064248803d001e004c00d834900b6005a00dc2fb134d004e27e8091021d003e010800b013a0c8401e82a71036006424884fd0da2003c00d8091003e004c24189710fae145a009c01328e1007e17d83210032002427e8021050a16fc7af94fd004e014c039954f12e1006e04e8321092202bc009c01f033d003e3688321062e13f460b844706d6121c3e7809117c50026192800906420d2403580a28013002c3a885ed26aa0024011800f064a202411681d10e8d003e19280230ea20d442f69355045a0764009801b042e003c18b862f0c0e0c84010806b103602ec03140238ea217b431786050042254c318400f862e1d442f6935506420084192800b2b2a003c19080210016206c3a885ed26aa006411680bb0385004e3a885ed064200649aa832529da0d441168153029e091400540098bda1d3c02c83ef0012373c318802505921754010801306420c5c0b68323004610bc05080bb00d609cc0f0820c8027181430382711636556ca2b400980121d3c06c80f1004200a2004c0210e1a12f426584c701fa1d3c2f6802307de18c49aa831706420024b0186f72a6207441164009885e025c2488009017200d401c80f68013373c30280130c6200244a980c08027582404f83668013002412c83388013012cab5800900260b2c10c838907c6178491b9249008a489a009c1bb0242004c2cf804f07c6178491b8045a4ae494444f86390d96011202ad421057d0086010805480cb10ec7034055868e002a021c20f0a42583a01cc12d06be0b2466380350312051a019c5110e2e46ac18782f90dc22492015c66f058a0e7c00a4029854e002a007c00f12a50056035868b00160084691801500aa5654a6b8289056609d40148c9f00360b240ba813b02bd00a600a95950042002c023940b2a12015414480e101c60204032868b034e006c27b80bd020e0cfc081401580160084040804700d61a2c0d382a9050e006c16486c9005600bc27c8029002a4f1c06f8039065e0b7c9bf927d234e4ae49ae937d0bbe00cc52e8a2880530084005940b2a120194035804700364d5487a82a70572010c00f8db1064e253419f8028808700ac01786c9008e4d54010800b2816542487a80810d16069c27c806500d6019c193805700860a2c06081e91c8e0d4409a838480571b24005802128165424040806500d61a2c0d3804700564d5487a806f064e010c0f4856880df007c044833f1b6100ae07e86c900160084a0595090102011c032806b0d16069c033801b278e037c05e80bb08d203cc044815b02ea000c19382f702123144248806f0582034c015406f81820b7c0258c6b06dd00ae0259255058200acb1d406b80ce0c5c2f6868b034e011c0059355020a4f1c19181db03a6037caa2819f028605b408580bb0369019e005801b05921382032c68b10160d54042888a80c316e42e385c12ab2032202ec26104ba45da02bc0bd0015003600686b4809f004c08e8120809b04b405b80a6808b086c0954041804a4fe201cc4fd024900de336829c8057179c2f193848053085c07d40218cde002a007c7c91719002601c8037287500165c28b7f16de4f0c59140038006354c21480450bde23dc00780ad10be0184a6982c90051000e00580210c62)) (q (ReplayFast.packedGroup 2 0x9f2000c4db06a60014005839f19aa0cf41a480830786001c1b782c10076218403284372b5e004c44f88a9076e1c5c467888d070e06740d2800116fa167415b8535065d00063f38765000200fc18183a8802b008400889530009004e00381971936489c12a916a801f0084005801300090036008800b000a) (q (ReplayFast.packedGroup 1 0xd2404182c90c2e002419e834b19aa0e7c001946d1b9e551440d806705ee515c0e781d103a6005433b868903560c5418580bb005a01a4136800105be) (ReplayFast.packedGroup 0 0x250022002ca86800f00420034008800b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33455 : (runProg 6 (evenMask 217) (s33455,get4 s33455 0) p33455).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h70 h82 h84 h88 h90 h92 h100 h102 h104 h110
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33455 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3294 127),Z6292,(R u1 Z3 1)⟩,⟨(R u15 Z768 15),(R Z4212 u84 84),Z7140,(R u15 Z768 15)⟩,⟨Z1808,(R (R Z5020 u36 36) u100 100),Z1808,Z1808⟩,⟨(R u49 Z2598 49),Z5604,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3589,(R Z6544 u104 104),(R (R Z191 u84 84) u100 100)⟩,⟨Z1072,Z4468,(R (R Z7275 u82 82) u104 104),Z1072⟩,⟨Z2121,Z5169,Z2121,Z2121⟩,⟨(R u63 Z2823 63),(R (R Z5778 u36 36) u100 100),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u65 Z441 65),Z3759,(R Z6644 u104 104),(R u65 Z441 65)⟩,⟨(R Z1257 u26 26),Z4712,Z7622,(R Z1257 u26 26)⟩,⟨Z2245,(R (R (R Z5276 u36 36) u84 84) u100 100),Z2245,Z2245⟩,⟨Z3003,Z5970,Z3003,Z3003⟩⟩,⟨⟨(R u15 Z620 15),Z4001,Z6774,(R u15 Z620 15)⟩,⟨Z1515,(R (R Z4865 u36 36) u100 100),(R (R Z7828 u104 104) u110 110),Z1515⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5392,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3166 127),(R Z6172 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3351,Z6342,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4264,Z7171,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1900 102),(R Z5061 u84 84),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2670 u36 36),Z5692,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u65 Z239 65),Z3633,Z6567,(R u65 Z239 65)⟩,⟨Z1111,Z4528,Z7331,Z1111⟩,⟨Z2144,(R Z5197 u84 84),Z2144,Z2144⟩,⟨Z2871,Z5826,Z2871,Z2871⟩⟩,⟨⟨Z486,Z3800,Z6670,Z486⟩,⟨(R u92 (R u90 Z1327 90) 92),Z4753,(R Z7708 u110 110),(R u92 (R u90 Z1327 90) 92)⟩,⟨Z2275,(R Z5308 u84 84),Z2275,Z2275⟩,⟨(R u127 Z3050 127),Z6011,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z683,Z4052,Z6845,Z683⟩,⟨(R u90 Z1538 90),Z4906,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R Z2505 u104 104),Z5413,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3212,(R (R Z6206 u82 82) u104 104),Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3456,Z6442,(R u65 Z65 65)⟩,⟨Z961,Z4310,(R Z7197 u82 82),Z961⟩,⟨Z2002,Z5085,Z2002,Z2002⟩,⟨(R u113 Z2732 113),Z5733,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z300,Z3686,Z6594,Z300⟩,⟨(R Z1176 u88 88),(R (R Z4578 u36 36) u100 100),(R Z7382 u104 104),(R Z1176 u88 88)⟩,⟨Z2170,(R Z5216 u84 84),Z2170,Z2170⟩,⟨(R u49 Z2921 49),Z5854,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z518 15),Z3854,(R Z6695 u110 110),(R u15 Z518 15)⟩,⟨(R u92 (R u90 Z1424 90) 92),Z4786,(R Z7737 u110 110),(R u92 (R u90 Z1424 90) 92)⟩,⟨Z2312,(R (R Z5342 u36 36) u100 100),Z2312,Z2312⟩,⟨(R Z3096 u28 28),Z6106,(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R u15 Z730 15),Z4108,(R Z7037 u82 82),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z4937,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2531 113),Z5453,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3242 63),(R Z6227 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3517,(R Z6520 u110 110),(R u65 Z127 65)⟩,⟨(R u24 Z989 24),Z4356,(R Z7247 u82 82),(R u24 Z989 24)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5136,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2783,(R (R Z5762 u36 36) u100 100),Z2783,Z2783⟩⟩,⟨⟨(R u79 Z344 79),Z3724,Z6619,(R u79 Z344 79)⟩,⟨(R u24 Z1194 24),Z4664,Z7442,(R u24 Z1194 24)⟩,⟨Z2198,(R Z5256 u84 84),Z2198,Z2198⟩,⟨Z2965,Z5915,Z2965,Z2965⟩⟩,⟨⟨Z580,Z3883,Z6737,Z580⟩,⟨Z1481,Z4809,Z7786,Z1481⟩,⟨Z2354,Z5365,Z2354,Z2354⟩,⟨(R u63 Z3125 63),Z6148,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4164,Z7080,(R u79 Z751 79)⟩,⟨(R (R Z1733 u36 36) u38 38),Z4960,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2547 49),Z5492,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3262 127),(R Z6267 u104 104),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u127 Z3298 127),Z6312,(R u1 Z7 1)⟩,⟨(R u79 Z788 79),(R Z4234 u84 84),(R Z7152 u104 104),(R u79 Z788 79)⟩,⟨(R Z1814 u100 100),Z5041,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2623 113),(R (R Z5614 u36 36) u100 100),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3601,Z6551,(R u1 Z206 1)⟩,⟨(R u24 Z1077 24),Z4484,(R (R Z7283 u82 82) u110 110),(R u24 Z1077 24)⟩,⟨Z2131,Z5178,Z2131,Z2131⟩,⟨(R u127 Z2840 127),(R (R Z5782 u36 36) u100 100),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z452 65),Z3763,(R Z6650 u104 104),(R u65 Z452 65)⟩,⟨(R u90 Z1264 90),Z4724,Z7632,(R u90 Z1264 90)⟩,⟨Z2252,(R Z5291 u84 84),Z2252,Z2252⟩,⟨Z3008,Z5990,Z3008,Z3008⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4012 u36 36) u100 100),Z6782,(R u79 Z645 79)⟩,⟨(R Z1522 u26 26),Z4883,Z7836,(R Z1522 u26 26)⟩,⟨Z2465,Z5396,Z2465,Z2465⟩,⟨Z3190,(R Z6184 u82 82),Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3359,Z6410,(R u65 Z30 65)⟩,⟨(R Z886 u26 26),(R (R Z4274 u36 36) u100 100),(R Z7178 u82 82),(R Z886 u26 26)⟩,⟨(R u102 (R u70 Z1957 70) 102),(R Z5067 u84 84),(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,⟨(R Z2694 u100 100),Z5704,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u102 (R u70 Z282 70) 102),Z3641,Z6572,(R u102 (R u70 Z282 70) 102)⟩,⟨Z1129,Z4540,Z7347,Z1129⟩,⟨Z2148,(R Z5202 u84 84),Z2148,Z2148⟩,⟨(R u24 Z2878 24),Z5838,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u90 Z495 90),Z3814,(R Z6675 u110 110),(R u90 Z495 90)⟩,⟨Z1341,(R Z4771 u84 84),(R Z7713 u104 104),Z1341⟩,⟨Z2284,(R Z5312 u84 84),Z2284,Z2284⟩,⟨(R u127 Z3061 127),Z6018,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z694,Z4062,(R (R Z6865 u104 104) u110 110),Z694⟩,⟨(R u90 Z1543 90),Z4917,(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u49 Z2514 49),Z5417,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3221,(R Z6211 u82 82),Z3221,Z3221⟩⟩⟩,⟨⟨⟨Z88,Z3463,Z6448,Z88⟩,⟨(R Z966 u84 84),Z4326,(R Z7216 u82 82),(R Z966 u84 84)⟩,⟨Z2022,Z5090,Z2022,Z2022⟩,⟨(R u113 Z2745 113),Z5738,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3692,Z6600,(R u15 Z314 15)⟩,⟨Z1181,(R (R Z4588 u36 36) u100 100),(R Z7394 u110 110),Z1181⟩,⟨Z2177,(R Z5221 u84 84),Z2177,Z2177⟩,⟨(R u49 Z2930 49),Z5858,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z543 79),Z3863,(R Z6699 u110 110),(R u79 Z543 79)⟩,⟨(R u92 (R u90 Z1432 90) 92),Z4791,(R (R Z7750 u104 104) u110 110),(R u92 (R u90 Z1432 90) 92)⟩,⟨Z2318,Z5348,Z2318,Z2318⟩,⟨(R u92 Z3106 92),Z6112,(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R u15 Z735 15),Z4120,(R Z7048 u82 82),(R u15 Z735 15)⟩,⟨(R u92 Z1645 92),(R (R Z4942 u36 36) u100 100),(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u113 Z2535 113),Z5460,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3250 127),(R Z6232 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨Z139,Z3542,Z6527,Z139⟩,⟨Z1032,Z4366,(R Z7255 u82 82),Z1032⟩,⟨Z2095,Z5145,Z2095,Z2095⟩,⟨Z2792,(R (R Z5766 u36 36) u100 100),Z2792,Z2792⟩⟩,⟨⟨(R u24 Z359 24),Z3729,Z6627,(R u24 Z359 24)⟩,⟨(R u24 Z1198 24),Z4678,(R Z7472 u104 104),(R u24 Z1198 24)⟩,⟨Z2212,(R Z5263 u84 84),Z2212,Z2212⟩,⟨Z2986,Z5935,Z2986,Z2986⟩⟩,⟨⟨(R Z591 u28 28),(R (R Z3934 u36 36) u100 100),(R Z6749 u82 82),(R Z591 u28 28)⟩,⟨Z1495,Z4826,(R Z7798 u104 104),Z1495⟩,⟨Z2361,Z5369,Z2361,Z2361⟩,⟨(R u63 Z3137 63),(R Z6155 u110 110),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4184,Z7118,(R u79 Z755 79)⟩,⟨(R Z1737 u38 38),Z4965,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2551 49),Z5497,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3266 63),Z6274,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3317,(R Z6322 u104 104),(R u1 Z18 1)⟩,⟨(R u79 Z792 79),(R Z4242 u84 84),(R Z7157 u104 104),(R u79 Z792 79)⟩,⟨Z1886,Z5047,Z1886,Z1886⟩,⟨(R u113 Z2635 113),Z5661,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3614,(R Z6556 u110 110),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1083,Z4504,(R (R Z7287 u82 82) u110 110),Z1083⟩,⟨Z2136,Z5184,Z2136,Z2136⟩,⟨(R u127 Z2849 127),(R (R Z5786 u36 36) u100 100),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z470,Z3769,Z6656,Z470⟩,⟨Z1287,Z4735,Z7694,Z1287⟩,⟨Z2261,(R Z5296 u84 84),Z2261,Z2261⟩,⟨Z3012,Z5995,Z3012,Z3012⟩⟩,⟨⟨(R u79 Z656 79),Z4028,Z6830,(R u79 Z656 79)⟩,⟨Z1528,Z4888,(R Z7845 u110 110),Z1528⟩,⟨Z2475,Z5401,Z2475,Z2475⟩,⟨Z3197,(R Z6195 u82 82),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3417,(R Z6423 u104 104),(R u1 Z37 1)⟩,⟨Z917,Z4292,(R Z7185 u82 82),Z917⟩,⟨Z1977,(R Z5072 u84 84),Z1977,Z1977⟩,⟨(R (R Z2698 u84 84) u100 100),(R (R Z5712 u36 36) u100 100),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨(R u70 Z287 70),Z3647,Z6579,(R u70 Z287 70)⟩,⟨(R u24 Z1136 24),Z4552,Z7351,(R u24 Z1136 24)⟩,⟨Z2152,(R Z5206 u84 84),Z2152,Z2152⟩,⟨(R Z2906 u104 104),Z5843,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u90 Z499 90),Z3829,Z6682,(R u90 Z499 90)⟩,⟨(R Z1366 u28 28),(R Z4776 u84 84),(R Z7717 u104 104),(R Z1366 u28 28)⟩,⟨Z2291,(R (R Z5317 u36 36) u100 100),Z2291,Z2291⟩,⟨Z3071,Z6023,Z3071,Z3071⟩⟩,⟨⟨(R u70 Z702 70),(R (R Z4081 u36 36) u100 100),(R Z6870 u110 110),(R u70 Z702 70)⟩,⟨Z1553,(R Z4922 u84 84),Z1553,Z1553⟩,⟨(R u49 Z2518 49),Z5440,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R Z3227 u110 110),(R Z6216 u82 82),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3489,Z6500,(R u1 Z92 1)⟩,⟨Z973,(R (R Z4332 u36 36) u100 100),(R Z7239 u82 82),Z973⟩,⟨(R Z2028 u104 104),Z5098,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2774 u38 38),Z5744,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u15 Z320 15),Z3699,Z6607,(R u15 Z320 15)⟩,⟨(R u24 Z1186 24),Z4634,Z7422,(R u24 Z1186 24)⟩,⟨(R Z2184 u110 110),(R Z5245 u84 84),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u113 Z2946 113),Z5865,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z551 79),Z3873,Z6704,(R u79 Z551 79)⟩,⟨(R u92 (R Z1445 u84 84) 92),Z4795,Z7758,(R u92 (R Z1445 u84 84) 92)⟩,⟨(R Z2342 u110 110),Z5352,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u92 Z3112 92),Z6130,(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨(R u79 Z743 79),Z4132,(R Z7052 u82 82),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4949,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2539 113),(R (R Z5465 u36 36) u100 100),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3254 127),Z6244,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3555,Z6534,(R Z164 u36 36)⟩,⟨Z1048,(R (R Z4432 u36 36) u100 100),(R Z7263 u82 82),Z1048⟩,⟨Z2108,(R (R Z5151 u36 36) u100 100),Z2108,Z2108⟩,⟨(R u102 Z2796 102),(R (R Z5770 u36 36) u100 100),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3739,(R Z6632 u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u24 Z1202 24),Z4688,(R Z7485 u110 110),(R u24 Z1202 24)⟩,⟨Z2229,(R Z5267 u84 84),Z2229,Z2229⟩,⟨(R Z2990 u26 26),Z5958,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u92 Z605 92),(R Z3981 u84 84),(R Z6759 u82 82),(R u92 Z605 92)⟩,⟨Z1500,Z4856,Z7811,Z1500⟩,⟨(R Z2370 u38 38),(R (R Z5374 u36 36) u100 100),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3151 127),Z6160,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4192 u84 84),Z7122,(R u15 Z760 15)⟩,⟨Z1765,Z5011,Z1765,Z1765⟩,⟨(R u113 Z2572 113),Z5503,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3270 63),(R Z6280 u110 110),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3324,Z6332,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4252 u84 84),(R Z7163 u110 110),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1894 u38 38),Z5053,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2656,(R (R Z5671 u36 36) u100 100),Z2656,Z2656⟩⟩,⟨⟨(R u65 Z232 65),Z3618,Z6562,(R u65 Z232 65)⟩,⟨(R u24 Z1091 24),(R (R Z4514 u36 36) u100 100),(R Z7291 u82 82),(R u24 Z1091 24)⟩,⟨Z2140,Z5191,Z2140,Z2140⟩,⟨Z2859,Z5822,Z2859,Z2859⟩⟩,⟨⟨(R Z482 u26 26),Z3793,Z6663,(R Z482 u26 26)⟩,⟨(R u90 Z1320 90),Z4748,(R Z7701 u110 110),(R u90 Z1320 90)⟩,⟨Z2269,(R Z5301 u84 84),Z2269,Z2269⟩,⟨(R u63 Z3036 63),(R Z6002 u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z669,Z4038,Z6836,Z669⟩,⟨(R u90 Z1532 90),Z4901,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2479,Z5408,Z2479,Z2479⟩,⟨Z3201,(R Z6200 u82 82),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3434,Z6432,(R u1 Z44 1)⟩,⟨Z935,Z4302,(R Z7192 u82 82),Z935⟩,⟨Z1989,Z5077,Z1989,Z1989⟩,⟨(R u49 Z2707 49),(R (R Z5716 u36 36) u100 100),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u102 (R u70 Z291 70) 102),Z3665,(R Z6588 u110 110),(R u102 (R u70 Z291 70) 102)⟩,⟨Z1167,(R (R Z4570 u36 36) u100 100),(R Z7378 u104 104),Z1167⟩,⟨Z2156,(R Z5211 u84 84),Z2156,Z2156⟩,⟨(R (R Z2910 u88 88) u104 104),Z5848,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u90 Z504 90),Z3845,Z6687,(R u90 Z504 90)⟩,⟨(R u92 Z1376 92),(R Z4781 u84 84),Z7726,(R u92 Z1376 92)⟩,⟨Z2301,Z5324,Z2301,Z2301⟩,⟨Z3092,Z6028,Z3092,Z3092⟩⟩,⟨⟨(R u70 Z714 70),Z4098,(R Z6878 u110 110),(R u70 Z714 70)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z4933 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2527 113),(R (R Z5444 u36 36) u100 100),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3235 63),(R Z6222 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3496,Z6512,(R u65 Z116 65)⟩,⟨Z980,Z4348,(R Z7243 u82 82),Z980⟩,⟨Z2040,Z5127,Z2040,Z2040⟩,⟨(R Z2778 u38 38),Z5750,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u79 Z335 79),Z3716,Z6612,(R u79 Z335 79)⟩,⟨(R u24 Z1190 24),Z4648,(R Z7437 u104 104),(R u24 Z1190 24)⟩,⟨(R Z2188 u110 110),(R Z5251 u84 84),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u113 Z2955 113),Z5874,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z562,Z3879,Z6711,Z562⟩,⟨Z1465,Z4800,(R Z7765 u110 110),Z1465⟩,⟨Z2347,Z5360,Z2347,Z2347⟩,⟨(R u92 Z3116 92),Z6140,(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨(R u79 Z747 79),Z4146,Z7067,(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4954,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2543 49),(R (R Z5471 u36 36) u100 100),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3258 127),Z6256,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨Z178,Z3572,Z6539,Z178⟩,⟨Z1063,Z4456,(R Z7271 u82 82),Z1063⟩,⟨Z2113,(R (R Z5155 u36 36) u100 100),Z2113,Z2113⟩,⟨(R u63 Z2811 63),(R (R Z5774 u36 36) u100 100),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z426 1),Z3746,(R (R Z6639 u104 104) u110 110),(R u1 Z426 1)⟩,⟨Z1235,Z4700,Z7596,Z1235⟩,⟨Z2240,(R (R (R Z5272 u36 36) u84 84) u100 100),Z2240,Z2240⟩,⟨Z2997,(R Z5963 u82 82),Z2997,Z2997⟩⟩,⟨⟨(R u92 Z611 92),Z3986,(R Z6763 u82 82),(R u92 Z611 92)⟩,⟨Z1508,(R (R Z4861 u36 36) u100 100),(R Z7822 u104 104),Z1508⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5378 u36 36) u100 100),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3162 127),Z6166,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4204 u84 84),Z7132,(R u15 Z764 15)⟩,⟨(R Z1787 u36 36),(R (R Z5016 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2594,Z5507,Z2594,Z2594⟩,⟨(R u63 Z3274 63),Z6286,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3295 127),Z6298,(R u1 Z4 1)⟩,⟨(R u79 Z785 79),(R (R (R Z4214 u36 36) u84 84) u100 100),Z7144,(R u79 Z785 79)⟩,⟨Z1809,Z5037,Z1809,Z1809⟩,⟨(R u49 Z2610 49),Z5607,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3591,Z6546,(R (R Z192 u84 84) u100 100)⟩,⟨Z1074,Z4470,(R (R Z7276 u82 82) u104 104),Z1074⟩,⟨Z2122,Z5173,Z2122,Z2122⟩,⟨(R u63 Z2826 63),(R (R Z5779 u36 36) u100 100),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z446 65),Z3760,(R Z6646 u104 104),(R u65 Z446 65)⟩,⟨(R Z1259 u26 26),Z4714,Z7626,(R Z1259 u26 26)⟩,⟨Z2246,(R Z5288 u84 84),Z2246,Z2246⟩,⟨(R u90 Z3004 90),Z5980,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u15 Z621 15),Z4003,(R Z6775 u110 110),(R u15 Z621 15)⟩,⟨Z1516,(R (R Z4866 u36 36) u100 100),(R (R Z7829 u104 104) u110 110),Z1516⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5393,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3175,(R Z6174 u82 82),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3352,Z6344,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4266,Z7172,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1911,(R Z5062 u84 84),Z1911,Z1911⟩,⟨(R Z2671 u36 36),Z5693,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u70 Z275 70),Z3635,Z6568,(R u70 Z275 70)⟩,⟨(R u70 Z1112 70),Z4534,Z7343,(R u70 Z1112 70)⟩,⟨Z2145,(R (R (R Z5198 u36 36) u84 84) u100 100),Z2145,Z2145⟩,⟨(R u24 Z2872 24),Z5827,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u90 Z488 90),Z3810,Z6671,(R u90 Z488 90)⟩,⟨(R u92 (R u90 Z1330 90) 92),(R (R Z4758 u36 36) u100 100),Z7709,(R u92 (R u90 Z1330 90) 92)⟩,⟨Z2278,(R Z5309 u84 84),Z2278,Z2278⟩,⟨(R u127 Z3051 127),Z6012,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z684,(R Z4056 u84 84),Z6855,Z684⟩,⟨(R u90 Z1539 90),Z4910,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2509 49),Z5414,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3214,(R (R Z6207 u82 82) u104 104),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3458,Z6444,(R u70 (R u65 Z66 65) 70)⟩,⟨Z962,Z4318,(R (R Z7198 u82 82) u110 110),Z962⟩,⟨Z2015,Z5086,Z2015,Z2015⟩,⟨(R u113 Z2733 113),Z5734,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3689,Z6595,(R u15 Z305 15)⟩,⟨(R Z1177 u88 88),(R (R Z4580 u36 36) u100 100),(R Z7388 u110 110),(R Z1177 u88 88)⟩,⟨Z2171,(R Z5218 u84 84),Z2171,Z2171⟩,⟨(R u49 Z2926 49),Z5855,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z519 15),Z3858,(R Z6696 u110 110),(R u15 Z519 15)⟩,⟨(R u92 Z1426 92),Z4787,Z7740,(R u92 Z1426 92)⟩,⟨Z2313,Z5344,Z2313,Z2313⟩,⟨(R Z3097 u28 28),Z6107,(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨(R u15 Z731 15),Z4112,(R Z7038 u82 82),(R u15 Z731 15)⟩,⟨Z1606,Z4939,Z1606,Z1606⟩,⟨(R u113 Z2532 113),(R (R Z5454 u36 36) u100 100),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3247 63),(R Z6228 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3521,Z6524,(R u65 Z128 65)⟩,⟨Z1023,Z4360,(R (R Z7250 u82 82) u104 104),Z1023⟩,⟨(R (R Z2056 u36 36) u38 38),Z5137,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u102 Z2787 102),(R (R Z5763 u36 36) u100 100),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u79 Z346 79),Z3725,Z6620,(R u79 Z346 79)⟩,⟨(R u24 Z1195 24),Z4668,Z7451,(R u24 Z1195 24)⟩,⟨Z2203,(R Z5257 u84 84),Z2203,Z2203⟩,⟨Z2966,Z5918,Z2966,Z2966⟩⟩,⟨⟨(R Z586 u28 28),Z3885,Z6745,(R Z586 u28 28)⟩,⟨Z1482,Z4810,Z7790,Z1482⟩,⟨Z2355,Z5366,Z2355,Z2355⟩,⟨(R u63 Z3126 63),Z6150,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4168,Z7081,(R u79 Z752 79)⟩,⟨(R (R Z1734 u36 36) u38 38),Z4962,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2548 49),Z5493,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3263 127),(R Z6268 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3299 127),Z6314,(R u1 Z8 1)⟩,⟨(R u79 Z789 79),(R Z4236 u84 84),(R Z7153 u104 104),(R u79 Z789 79)⟩,⟨(R Z1815 u100 100),Z5043,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2624 113),(R (R Z5653 u36 36) u100 100),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3602,Z6552,(R u1 Z207 1)⟩,⟨(R u24 Z1078 24),Z4492,(R Z7284 u82 82),(R u24 Z1078 24)⟩,⟨Z2133,Z5179,Z2133,Z2133⟩,⟨(R u127 Z2841 127),(R (R Z5783 u36 36) u100 100),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z455,Z3764,(R Z6651 u104 104),Z455⟩,⟨(R u90 Z1267 90),Z4728,Z7688,(R u90 Z1267 90)⟩,⟨Z2254,(R Z5292 u84 84),Z2254,Z2254⟩,⟨(R u90 Z3009 90),Z5991,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 Z646 79),Z4018,Z6791,(R u79 Z646 79)⟩,⟨(R Z1525 u26 26),Z4884,(R Z7839 u110 110),(R Z1525 u26 26)⟩,⟨Z2466,Z5398,Z2466,Z2466⟩,⟨Z3194,(R Z6190 u82 82),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3412,Z6412,(R u65 Z32 65)⟩,⟨Z887,(R (R Z4276 u36 36) u100 100),(R (R Z7181 u82 82) u104 104),Z887⟩,⟨(R u102 (R u70 Z1960 70) 102),(R Z5069 u84 84),(R u102 (R u70 Z1960 70) 102),(R u102 (R u70 Z1960 70) 102)⟩,⟨(R Z2695 u84 84),(R (R Z5709 u36 36) u100 100),(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u102 (R u70 Z283 70) 102),Z3642,(R Z6574 u104 104),(R u102 (R u70 Z283 70) 102)⟩,⟨(R u24 Z1130 24),Z4544,Z7348,(R u24 Z1130 24)⟩,⟨Z2149,(R Z5203 u84 84),Z2149,Z2149⟩,⟨Z2880,Z5839,Z2880,Z2880⟩⟩,⟨⟨Z496,Z3816,(R Z6676 u110 110),Z496⟩,⟨Z1355,(R Z4772 u84 84),(R (R Z7714 u104 104) u110 110),Z1355⟩,⟨Z2287,Z5314,Z2287,Z2287⟩,⟨(R u127 Z3062 127),Z6019,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z695 u6 6),Z4064,(R Z6866 u104 104),(R Z695 u6 6)⟩,⟨(R u90 Z1544 90),Z4919,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u49 Z2515 49),(R (R Z5433 u36 36) u100 100),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R Z3224 u110 110),(R Z6212 u82 82),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3465,Z6494,(R u1 Z89 1)⟩,⟨(R Z967 u84 84),Z4327,(R Z7225 u82 82),(R Z967 u84 84)⟩,⟨(R Z2024 u104 104),(R (R Z5092 u36 36) u100 100),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2753,Z5739,Z2753,Z2753⟩⟩,⟨⟨(R u15 Z315 15),Z3694,(R Z6602 u104 104),(R u15 Z315 15)⟩,⟨(R u24 Z1183 24),Z4624,Z7395,(R u24 Z1183 24)⟩,⟨Z2178,(R (R (R Z5237 u36 36) u84 84) u100 100),Z2178,Z2178⟩,⟨(R u49 Z2932 49),Z5859,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z544 79),Z3864,(R Z6700 u110 110),(R u79 Z544 79)⟩,⟨(R u92 (R u90 Z1433 90) 92),Z4792,(R Z7753 u104 104),(R u92 (R u90 Z1433 90) 92)⟩,⟨Z2319,Z5349,Z2319,Z2319⟩,⟨(R u92 Z3107 92),Z6120,(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4122 u84 84),(R (R Z7049 u82 82) u110 110),(R u15 Z737 15)⟩,⟨(R Z1656 u88 88),Z4945,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2536 113),Z5461,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3251 127),Z6234,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨Z141,Z3547,Z6528,Z141⟩,⟨Z1044,Z4368,(R Z7256 u82 82),Z1044⟩,⟨Z2104,Z5146,Z2104,Z2104⟩,⟨(R u102 Z2793 102),(R (R Z5767 u36 36) u100 100),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u24 Z372 24),Z3733,Z6628,(R u24 Z372 24)⟩,⟨(R u24 Z1199 24),Z4680,Z7478,(R u24 Z1199 24)⟩,⟨Z2214,(R Z5264 u84 84),Z2214,Z2214⟩,⟨(R Z2987 u26 26),(R Z5939 u110 110),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z593,Z3946,(R Z6753 u82 82),Z593⟩,⟨Z1496,(R (R Z4828 u36 36) u100 100),(R Z7802 u104 104),Z1496⟩,⟨Z2364,Z5370,Z2364,Z2364⟩,⟨(R u63 Z3138 63),(R Z6156 u110 110),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4186,Z7119,(R u79 Z757 79)⟩,⟨(R u102 Z1755 102),(R (R Z5002 u36 36) u100 100),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2568 113),Z5499,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3267 63),Z6275,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3318,(R Z6323 u104 104),(R u65 Z19 65)⟩,⟨(R u79 Z793 79),(R Z4244 u84 84),Z7158,(R u79 Z793 79)⟩,⟨Z1887,Z5049,Z1887,Z1887⟩,⟨(R u113 Z2636 113),Z5662,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3615,Z6558,(R u70 (R u65 Z225 65) 70)⟩,⟨Z1085,Z4508,(R (R Z7288 u82 82) u110 110),Z1085⟩,⟨Z2137,Z5186,Z2137,Z2137⟩,⟨(R u127 Z2850 127),(R (R Z5787 u36 36) u100 100),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z472,Z3771,(R Z6659 u110 110),Z472⟩,⟨(R u92 (R u90 Z1315 90) 92),Z4736,Z7695,(R u92 (R u90 Z1315 90) 92)⟩,⟨(R Z2263 u36 36),(R Z5297 u84 84),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3018,Z5996,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z657 79),Z4032,(R Z6832 u104 104),(R u79 Z657 79)⟩,⟨Z1529,Z4891,Z7848,Z1529⟩,⟨Z2476,Z5402,Z2476,Z2476⟩,⟨Z3198,(R Z6196 u82 82),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3418,(R Z6424 u104 104),(R u1 Z38 1)⟩,⟨Z922,Z4296,(R Z7186 u82 82),Z922⟩,⟨Z1978,Z5073,Z1978,Z1978⟩,⟨(R (R Z2699 u84 84) u100 100),(R (R Z5713 u36 36) u100 100),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨(R u102 (R u70 Z288 70) 102),Z3651,Z6580,(R u102 (R u70 Z288 70) 102)⟩,⟨Z1141,(R (R Z4560 u36 36) u100 100),Z7352,Z1141⟩,⟨Z2153,(R Z5207 u84 84),Z2153,Z2153⟩,⟨(R Z2907 u88 88),Z5845,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z500,Z3830,Z6683,Z500⟩,⟨(R u92 Z1369 92),(R Z4778 u84 84),(R Z7719 u110 110),(R u92 Z1369 92)⟩,⟨(R Z2293 u100 100),Z5320,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3073,Z6024,Z3073,Z3073⟩⟩,⟨⟨(R u70 Z705 70),(R (R Z4084 u36 36) u100 100),Z6873,(R u70 Z705 70)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z4925 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2524 49),Z5441,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3228 u110 110),(R (R Z6218 u82 82) u110 110),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3491,Z6502,(R u1 Z100 1)⟩,⟨Z974,Z4340,(R Z7240 u82 82),Z974⟩,⟨Z2029,Z5099,Z2029,Z2029⟩,⟨Z2775,Z5746,Z2775,Z2775⟩⟩,⟨⟨(R u79 Z328 79),Z3701,Z6608,(R u79 Z328 79)⟩,⟨(R u24 Z1187 24),Z4636,Z7434,(R u24 Z1187 24)⟩,⟨(R Z2185 u110 110),(R Z5246 u84 84),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u113 Z2947 113),Z5867,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z555 79),Z3874,Z6706,(R u79 Z555 79)⟩,⟨Z1447,Z4796,(R Z7759 u110 110),Z1447⟩,⟨(R Z2343 u110 110),(R (R Z5353 u36 36) u100 100),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u92 Z3113 92),Z6131,(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨(R u79 Z744 79),Z4140,Z7057,(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4950,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2540 113),(R (R Z5467 u36 36) u100 100),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3255 127),Z6250,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3557,Z6535,(R Z165 u36 36)⟩,⟨Z1051,Z4440,(R Z7264 u82 82),Z1051⟩,⟨Z2109,(R (R Z5152 u36 36) u100 100),Z2109,Z2109⟩,⟨(R u102 Z2799 102),(R (R Z5771 u36 36) u100 100),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨Z406,Z3741,(R Z6635 u104 104),Z406⟩,⟨(R u24 Z1204 24),Z4692,(R Z7584 u110 110),(R u24 Z1204 24)⟩,⟨Z2236,(R (R (R Z5269 u36 36) u84 84) u100 100),Z2236,Z2236⟩,⟨(R Z2991 u26 26),Z5959,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z606,(R Z3982 u84 84),(R (R Z6760 u82 82) u110 110),Z606⟩,⟨Z1502,Z4857,(R Z7814 u110 110),Z1502⟩,⟨(R Z2372 u38 38),(R (R Z5375 u36 36) u100 100),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3152 127),Z6162,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4194 u84 84),(R Z7124 u110 110),(R u15 Z761 15)⟩,⟨Z1782,(R (R Z5013 u36 36) u100 100),Z1782,Z1782⟩,⟨(R u113 Z2573 113),Z5504,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3271 63),Z6282,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3325,(R Z6336 u110 110),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4254,Z7164,(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1896 u38 38),(R Z5057 u84 84),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2665,Z5684,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z233 65),Z3619,Z6563,(R u65 Z233 65)⟩,⟨Z1094,(R (R Z4516 u36 36) u100 100),(R Z7292 u82 82),Z1094⟩,⟨Z2141,(R Z5193 u84 84),Z2141,Z2141⟩,⟨Z2865,Z5823,Z2865,Z2865⟩⟩,⟨⟨(R Z483 u26 26),Z3794,Z6664,(R Z483 u26 26)⟩,⟨(R u90 Z1321 90),Z4750,Z7702,(R u90 Z1321 90)⟩,⟨Z2271,(R Z5304 u84 84),Z2271,Z2271⟩,⟨(R u63 Z3037 63),(R Z6003 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z671,Z4040,Z6837,Z671⟩,⟨(R u90 Z1533 90),Z4902,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R (R Z2501 u104 104) u110 110),Z5409,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3203,(R Z6202 u82 82),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3437,(R Z6435 u110 110),(R u1 Z45 1)⟩,⟨Z939,Z4304,(R Z7193 u82 82),Z939⟩,⟨Z1990,(R (R Z5078 u36 36) u100 100),Z1990,Z1990⟩,⟨(R u49 Z2719 49),Z5726,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u102 (R u70 Z292 70) 102),Z3666,Z6590,(R u102 (R u70 Z292 70) 102)⟩,⟨Z1168,(R (R Z4572 u36 36) u100 100),(R (R Z7379 u104 104) u110 110),Z1168⟩,⟨Z2164,(R (R (R Z5212 u36 36) u84 84) u100 100),Z2164,Z2164⟩,⟨(R (R Z2911 u88 88) u104 104),Z5849,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u90 Z505 90),Z3847,Z6688,(R u90 Z505 90)⟩,⟨Z1393,(R Z4782 u84 84),(R Z7728 u110 110),Z1393⟩,⟨Z2302,Z5325,Z2302,Z2302⟩,⟨(R Z3093 u28 28),(R Z6102 u82 82),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R Z720 u110 110),Z4100,(R Z6880 u110 110),(R Z720 u110 110)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z4934 u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2528 113),Z5447,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3236 63),(R Z6223 u82 82),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3498,Z6514,(R u65 Z117 65)⟩,⟨(R u24 Z982 24),Z4352,(R (R Z7244 u82 82) u110 110),(R u24 Z982 24)⟩,⟨Z2050,(R (R Z5128 u36 36) u100 100),Z2050,Z2050⟩,⟨(R Z2779 u38 38),Z5751,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u79 Z340 79),Z3718,(R Z6615 u110 110),(R u79 Z340 79)⟩,⟨(R u24 Z1191 24),Z4652,Z7439,(R u24 Z1191 24)⟩,⟨Z2189,(R Z5253 u84 84),Z2189,Z2189⟩,⟨(R u113 Z2956 113),(R Z5887 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z565,Z3880,Z6712,Z565⟩,⟨Z1470,Z4802,Z7768,Z1470⟩,⟨Z2349,Z5361,Z2349,Z2349⟩,⟨(R u92 Z3117 92),(R Z6143 u104 104),(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4150 u36 36) u100 100),Z7071,(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4955,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2544 49),(R (R Z5472 u36 36) u100 100),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3259 127),Z6260,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3575,Z6540,(R Z188 u84 84)⟩,⟨Z1064,Z4458,(R (R Z7272 u82 82) u104 104),Z1064⟩,⟨Z2115,(R (R Z5156 u36 36) u100 100),Z2115,Z2115⟩,⟨(R u63 Z2814 63),(R (R Z5775 u36 36) u100 100),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z434 65),Z3747,(R (R Z6640 u104 104) u110 110),(R u65 Z434 65)⟩,⟨Z1247,Z4704,Z7604,Z1247⟩,⟨Z2241,(R (R (R Z5273 u36 36) u84 84) u100 100),Z2241,Z2241⟩,⟨(R u90 Z2998 90),(R Z5964 u82 82),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z613,Z3988,Z6768,Z613⟩,⟨Z1509,(R (R Z4862 u36 36) u100 100),(R (R Z7823 u104 104) u110 110),Z1509⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5379 u36 36) u100 100),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3163 127),Z6167,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4206 u84 84),(R Z7133 u110 110),(R u15 Z765 15)⟩,⟨(R Z1788 u36 36),(R (R Z5017 u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2595 49),Z5508,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3291 127),Z6288,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3296 127),Z6306,(R u1 Z5 1)⟩,⟨(R u79 Z786 79),(R (R (R Z4216 u36 36) u84 84) u100 100),Z7147,(R u79 Z786 79)⟩,⟨(R Z1812 u100 100),Z5038,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2621 113),(R (R Z5609 u36 36) u100 100),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3595,Z6547,(R (R Z193 u84 84) u100 100)⟩,⟨Z1075,(R (R Z4474 u36 36) u100 100),(R (R Z7277 u82 82) u104 104),Z1075⟩,⟨Z2125,Z5174,Z2125,Z2125⟩,⟨(R u127 Z2834 127),(R (R Z5780 u36 36) u100 100),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3761,(R Z6647 u104 104),(R u65 Z447 65)⟩,⟨(R Z1260 u26 26),Z4716,(R Z7629 u110 110),(R Z1260 u26 26)⟩,⟨Z2248,(R Z5289 u84 84),Z2248,Z2248⟩,⟨(R u90 Z3006 90),Z5987,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u15 Z622 15),Z4006,Z6776,(R u15 Z622 15)⟩,⟨Z1520,(R (R Z4867 u36 36) u100 100),(R Z7832 u104 104),Z1520⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5394,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3177,(R Z6176 u82 82),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3355,Z6346,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4268,(R Z7173 u82 82),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1923,(R (R (R Z5063 u36 36) u84 84) u100 100),Z1923,Z1923⟩,⟨Z2678,Z5694,Z2678,Z2678⟩⟩,⟨⟨(R u102 (R u70 Z277 70) 102),Z3637,Z6570,(R u102 (R u70 Z277 70) 102)⟩,⟨(R u70 Z1122 70),Z4536,Z7345,(R u70 Z1122 70)⟩,⟨Z2146,(R Z5200 u84 84),Z2146,Z2146⟩,⟨(R u24 Z2874 24),Z5828,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨Z489,Z3811,Z6672,Z489⟩,⟨(R u90 Z1333 90),(R Z4768 u84 84),Z7710,(R u90 Z1333 90)⟩,⟨Z2280,(R Z5310 u84 84),Z2280,Z2280⟩,⟨(R u127 Z3056 127),(R Z6015 u110 110),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z690,Z4058,Z6862,Z690⟩,⟨Z1541,Z4914,Z1541,Z1541⟩,⟨(R u49 Z2510 49),Z5415,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3216,(R (R Z6208 u82 82) u104 104),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3460,Z6446,(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z964 u84 84),Z4320,(R Z7199 u82 82),(R Z964 u84 84)⟩,⟨Z2016,Z5087,Z2016,Z2016⟩,⟨(R u113 Z2739 113),Z5736,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3690,Z6596,(R u15 Z308 15)⟩,⟨(R Z1179 u88 88),(R (R Z4584 u36 36) u100 100),Z7389,(R Z1179 u88 88)⟩,⟨Z2172,(R Z5219 u84 84),Z2172,Z2172⟩,⟨(R u49 Z2927 49),Z5856,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z531 15),Z3860,(R Z6697 u110 110),(R u15 Z531 15)⟩,⟨(R u92 Z1427 92),Z4788,(R Z7744 u110 110),(R u92 Z1427 92)⟩,⟨Z2315,Z5345,Z2315,Z2315⟩,⟨Z3099,Z6108,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z732 15),Z4114,(R Z7042 u82 82),(R u15 Z732 15)⟩,⟨(R Z1629 u28 28),Z4940,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u113 Z2533 113),Z5457,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3248 127),(R Z6230 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3525,Z6525,(R u65 Z129 65)⟩,⟨Z1025,Z4362,(R Z7252 u82 82),Z1025⟩,⟨Z2083,(R (R Z5138 u36 36) u100 100),Z2083,Z2083⟩,⟨Z2790,(R (R Z5764 u36 36) u100 100),Z2790,Z2790⟩⟩,⟨⟨Z349,Z3726,Z6623,Z349⟩,⟨(R u24 Z1196 24),Z4672,Z7452,(R u24 Z1196 24)⟩,⟨Z2204,(R (R (R Z5258 u36 36) u84 84) u100 100),Z2204,Z2204⟩,⟨Z2976,Z5930,Z2976,Z2976⟩⟩,⟨⟨(R Z588 u28 28),Z3886,Z6747,(R Z588 u28 28)⟩,⟨Z1490,Z4811,(R Z7793 u110 110),Z1490⟩,⟨Z2358,Z5367,Z2358,Z2358⟩,⟨(R u63 Z3127 63),Z6152,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4172,Z7101,(R u79 Z753 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z4963,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2549 49),Z5494,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3264,Z6270,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3300 127),Z6316,(R u1 Z9 1)⟩,⟨(R u79 Z790 79),(R Z4238 u84 84),(R (R Z7154 u104 104) u110 110),(R u79 Z790 79)⟩,⟨Z1817,Z5045,Z1817,Z1817⟩,⟨(R u113 Z2632 113),Z5656,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3604,(R Z6554 u110 110),(R u1 Z211 1)⟩,⟨(R u24 Z1080 24),Z4496,(R Z7285 u82 82),(R u24 Z1080 24)⟩,⟨Z2134,Z5182,Z2134,Z2134⟩,⟨(R u127 Z2846 127),(R (R Z5784 u36 36) u100 100),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z459,Z3765,(R Z6652 u104 104),Z459⟩,⟨(R u90 Z1268 90),Z4732,(R Z7690 u104 104),(R u90 Z1268 90)⟩,⟨Z2255,(R Z5293 u84 84),Z2255,Z2255⟩,⟨(R u90 Z3010 90),Z5992,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u79 Z647 79),Z4020,Z6817,(R u79 Z647 79)⟩,⟨(R Z1526 u26 26),Z4885,Z7842,(R Z1526 u26 26)⟩,⟨Z2467,Z5399,Z2467,Z2467⟩,⟨Z3195,(R Z6192 u82 82),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3413,Z6416,(R u65 Z34 65)⟩,⟨(R Z888 u26 26),Z4288,(R Z7183 u82 82),(R Z888 u26 26)⟩,⟨(R u102 (R u70 Z1969 70) 102),(R Z5070 u84 84),(R u102 (R u70 Z1969 70) 102),(R u102 (R u70 Z1969 70) 102)⟩,⟨(R (R Z2696 u84 84) u100 100),(R (R Z5710 u36 36) u100 100),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨(R u70 Z284 70),Z3644,(R Z6575 u104 104),(R u70 Z284 70)⟩,⟨(R u24 Z1132 24),Z4550,(R Z7349 u110 110),(R u24 Z1132 24)⟩,⟨Z2150,(R Z5204 u84 84),Z2150,Z2150⟩,⟨Z2886,Z5841,Z2886,Z2886⟩⟩,⟨⟨(R u90 Z497 90),Z3817,Z6679,(R u90 Z497 90)⟩,⟨Z1356,(R Z4773 u84 84),(R Z7715 u104 104),Z1356⟩,⟨(R Z2289 u100 100),Z5315,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u127 Z3063 127),Z6020,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z696 u6 6),Z4072,(R Z6867 u104 104),(R Z696 u6 6)⟩,⟨(R u90 Z1545 90),Z4920,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2516 49),Z5436,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3225,(R Z6214 u82 82),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3467,Z6495,(R u1 Z90 1)⟩,⟨Z969,Z4328,(R Z7226 u82 82),Z969⟩,⟨(R Z2025 u104 104),Z5095,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2755,Z5740,Z2755,Z2755⟩⟩,⟨⟨(R u15 Z317 15),Z3696,(R Z6603 u104 104),(R u15 Z317 15)⟩,⟨(R u24 Z1184 24),Z4628,Z7397,(R u24 Z1184 24)⟩,⟨Z2182,(R Z5243 u84 84),Z2182,Z2182⟩,⟨(R u113 Z2940 113),Z5863,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z545 79),Z3866,Z6702,(R u79 Z545 79)⟩,⟨(R u92 (R u90 Z1436 90) 92),Z4793,Z7754,(R u92 (R u90 Z1436 90) 92)⟩,⟨Z2339,Z5350,Z2339,Z2339⟩,⟨Z3108,Z6125,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z741 15),(R Z4124 u84 84),(R Z7050 u82 82),(R u15 Z741 15)⟩,⟨Z1659,Z4946,Z1659,Z1659⟩,⟨(R u113 Z2537 113),Z5462,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3252 127),Z6236,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨Z158,Z3551,Z6531,Z158⟩,⟨Z1045,Z4424,(R (R Z7258 u82 82) u104 104),Z1045⟩,⟨Z2105,(R (R Z5149 u36 36) u100 100),Z2105,Z2105⟩,⟨Z2794,(R (R Z5768 u36 36) u100 100),Z2794,Z2794⟩⟩,⟨⟨(R u70 Z380 70),Z3735,(R Z6630 u104 104),(R u70 Z380 70)⟩,⟨(R u24 Z1200 24),Z4684,Z7481,(R u24 Z1200 24)⟩,⟨Z2217,(R Z5265 u84 84),Z2217,Z2217⟩,⟨(R Z2988 u26 26),Z5942,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u92 Z599 92),Z3976,(R Z6754 u82 82),(R u92 Z599 92)⟩,⟨Z1497,Z4841,(R Z7804 u110 110),Z1497⟩,⟨Z2367,Z5371,Z2367,Z2367⟩,⟨(R u63 Z3139 63),Z6158,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z758,Z4188,Z7120,Z758⟩,⟨(R u102 Z1756 102),Z5008,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2569 113),Z5501,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3268 63),Z6276,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3320,(R Z6324 u104 104),(R u65 Z20 65)⟩,⟨(R u79 Z794 79),(R Z4248 u84 84),(R Z7159 u110 110),(R u79 Z794 79)⟩,⟨(R Z1892 u38 38),Z5050,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2645,(R (R Z5667 u36 36) u100 100),Z2645,Z2645⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3616,Z6559,(R u70 (R u65 Z226 65) 70)⟩,⟨(R u24 Z1087 24),Z4510,(R (R Z7289 u82 82) u110 110),(R u24 Z1087 24)⟩,⟨Z2138,Z5187,Z2138,Z2138⟩,⟨(R u127 Z2852 127),(R (R Z5788 u36 36) u100 100),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z480 u26 26),Z3773,(R Z6660 u110 110),(R Z480 u26 26)⟩,⟨(R u92 (R u90 Z1317 90) 92),(R (R Z4741 u36 36) u100 100),Z7697,(R u92 (R u90 Z1317 90) 92)⟩,⟨(R Z2264 u36 36),(R Z5299 u84 84),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u63 Z3024 63),Z5998,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4034,Z6834,(R u79 Z658 79)⟩,⟨Z1530,Z4894,(R Z7851 u110 110),Z1530⟩,⟨Z2477,Z5404,Z2477,Z2477⟩,⟨Z3199,(R Z6198 u82 82),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3420,Z6428,(R u1 Z39 1)⟩,⟨Z925,Z4298,(R Z7187 u82 82),Z925⟩,⟨Z1980,Z5075,Z1980,Z1980⟩,⟨Z2700,(R (R Z5714 u36 36) u100 100),Z2700,Z2700⟩⟩,⟨⟨(R u102 (R u70 Z289 70) 102),Z3661,Z6584,(R u102 (R u70 Z289 70) 102)⟩,⟨Z1142,(R (R Z4564 u36 36) u100 100),Z7357,Z1142⟩,⟨Z2154,(R Z5209 u84 84),Z2154,Z2154⟩,⟨(R (R Z2908 u88 88) u104 104),Z5846,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u90 Z501 90),Z3842,Z6684,(R u90 Z501 90)⟩,⟨(R u92 Z1370 92),(R Z4779 u84 84),Z7721,(R u92 Z1370 92)⟩,⟨(R Z2294 u100 100),Z5321,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3082,Z6026,Z3082,Z3082⟩⟩,⟨⟨(R u70 Z708 70),Z4092,Z6875,(R u70 Z708 70)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z4926 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2525 113),Z5442,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R Z3229 u110 110),(R (R Z6219 u82 82) u110 110),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3493,Z6504,(R u1 Z104 1)⟩,⟨(R u24 Z976 24),Z4343,(R (R Z7241 u82 82) u104 104),(R u24 Z976 24)⟩,⟨Z2038,Z5100,Z2038,Z2038⟩,⟨(R Z2776 u38 38),Z5747,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u79 Z331 79),Z3703,Z6610,(R u79 Z331 79)⟩,⟨(R u24 Z1188 24),Z4638,Z7435,(R u24 Z1188 24)⟩,⟨Z2186,(R Z5247 u84 84),Z2186,Z2186⟩,⟨(R u113 Z2952 113),Z5868,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z556 79),Z3875,Z6707,(R u79 Z556 79)⟩,⟨Z1452,Z4797,Z7760,Z1452⟩,⟨(R Z2344 u110 110),Z5356,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3114,Z6132,Z3114,Z3114⟩⟩,⟨⟨(R u79 Z745 79),Z4142,(R Z7061 u104 104),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4951,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2541,(R (R Z5469 u36 36) u100 100),Z2541,Z2541⟩,⟨(R u127 Z3256 127),Z6252,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3560,Z6536,(R Z167 u36 36)⟩,⟨Z1052,Z4444,(R Z7267 u82 82),Z1052⟩,⟨Z2110,(R (R Z5153 u36 36) u100 100),Z2110,Z2110⟩,⟨Z2801,(R (R Z5772 u36 36) u100 100),Z2801,Z2801⟩⟩,⟨⟨(R u1 Z414 1),Z3742,(R Z6636 u104 104),(R u1 Z414 1)⟩,⟨(R u24 Z1205 24),Z4694,Z7586,(R u24 Z1205 24)⟩,⟨Z2237,(R (R (R Z5270 u36 36) u84 84) u100 100),Z2237,Z2237⟩,⟨Z2992,Z5960,Z2992,Z2992⟩⟩,⟨⟨(R u92 Z607 92),(R Z3983 u84 84),(R Z6761 u82 82),(R u92 Z607 92)⟩,⟨Z1503,Z4858,Z7817,Z1503⟩,⟨Z2401,(R (R Z5376 u36 36) u100 100),Z2401,Z2401⟩,⟨(R u127 Z3153 127),Z6163,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4196 u84 84),Z7126,(R u15 Z762 15)⟩,⟨Z1783,(R (R Z5014 u36 36) u100 100),Z1783,Z1783⟩,⟨(R u113 Z2575 113),Z5505,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3272 63),Z6283,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3327,Z6338,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4256,Z7166,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1897,(R Z5058 u84 84),Z1897,Z1897⟩,⟨(R Z2668 u36 36),Z5688,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u65 Z237 65),Z3620,Z6564,(R u65 Z237 65)⟩,⟨(R Z1101 u6 6),Z4526,Z7296,(R Z1101 u6 6)⟩,⟨Z2142,(R Z5195 u84 84),Z2142,Z2142⟩,⟨(R u24 Z2866 24),Z5824,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R Z484 u26 26),Z3795,Z6667,(R Z484 u26 26)⟩,⟨(R u90 Z1324 90),(R Z4751 u84 84),Z7703,(R u90 Z1324 90)⟩,⟨Z2272,(R Z5306 u84 84),Z2272,Z2272⟩,⟨(R u127 Z3045 127),(R Z6004 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z677,Z4044,Z6838,Z677⟩,⟨Z1536,(R Z4904 u84 84),Z1536,Z1536⟩,⟨(R (R Z2502 u104 104) u110 110),Z5411,(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨Z3208,(R Z6203 u82 82),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3451,(R Z6436 u110 110),(R u70 (R u65 Z62 65) 70)⟩,⟨Z940,Z4306,(R Z7194 u82 82),Z940⟩,⟨Z1996,Z5083,Z1996,Z1996⟩,⟨(R u113 Z2727 113),Z5727,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u102 (R u70 Z293 70) 102),Z3670,Z6591,(R u102 (R u70 Z293 70) 102)⟩,⟨Z1171,(R (R Z4574 u36 36) u100 100),(R Z7380 u104 104),Z1171⟩,⟨Z2165,(R Z5214 u84 84),Z2165,Z2165⟩,⟨Z2912,Z5852,Z2912,Z2912⟩⟩,⟨⟨Z507,Z3848,(R Z6691 u110 110),Z507⟩,⟨(R u92 (R u90 Z1421 90) 92),(R Z4783 u84 84),(R Z7729 u110 110),(R u92 (R u90 Z1421 90) 92)⟩,⟨Z2303,Z5326,Z2303,Z2303⟩,⟨(R Z3094 u28 28),(R Z6103 u82 82),(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R u15 Z726 15),Z4104,Z6881,(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z4935 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2529 113),Z5450,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3237 63),(R Z6224 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3500,Z6516,(R u65 Z118 65)⟩,⟨(R u24 Z983 24),Z4354,(R Z7245 u82 82),(R u24 Z983 24)⟩,⟨(R (R Z2051 u36 36) u38 38),Z5131,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2781,Z5752,Z2781,Z2781⟩⟩,⟨⟨(R u79 Z341 79),Z3719,(R Z6616 u110 110),(R u79 Z341 79)⟩,⟨(R u24 Z1192 24),Z4656,(R Z7440 u110 110),(R u24 Z1192 24)⟩,⟨Z2191,(R Z5254 u84 84),Z2191,Z2191⟩,⟨(R u113 Z2958 113),Z5890,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z567,Z3881,(R Z6731 u82 82),Z567⟩,⟨Z1471,(R (R Z4803 u36 36) u100 100),(R Z7777 u104 104),Z1471⟩,⟨Z2351,Z5362,Z2351,Z2351⟩,⟨Z3118,(R Z6144 u104 104),Z3118,Z3118⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4152 u36 36) u100 100),(R Z7075 u104 104),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z4956 u36 36) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2545 49),Z5484,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3260 127),Z6262,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3578,(R Z6542 u104 104),(R Z189 u100 100)⟩,⟨Z1070,Z4460,(R (R Z7273 u82 82) u104 104),Z1070⟩,⟨Z2116,Z5167,Z2116,Z2116⟩,⟨(R u63 Z2815 63),(R (R Z5776 u36 36) u100 100),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z437 65),Z3756,(R Z6642 u104 104),(R u65 Z437 65)⟩,⟨Z1248,Z4708,Z7611,Z1248⟩,⟨Z2242,(R (R (R Z5274 u36 36) u84 84) u100 100),Z2242,Z2242⟩,⟨(R u90 Z3001 90),Z5966,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z618,Z3992,Z6769,Z618⟩,⟨Z1510,(R (R Z4863 u36 36) u100 100),(R Z7825 u104 104),Z1510⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5380 u36 36) u100 100),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3164 127),Z6168,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4208 u84 84),Z7136,(R u15 Z766 15)⟩,⟨(R Z1789 u36 36),(R (R Z5018 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2596 49),Z5587,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3292 127),Z6290,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3297 127),Z6310,(R u1 Z6 1)⟩,⟨(R u79 Z787 79),(R Z4232 u84 84),Z7151,(R u79 Z787 79)⟩,⟨(R Z1813 u100 100),Z5040,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2622 113),(R (R Z5613 u36 36) u100 100),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z194,Z3596,Z6548,Z194⟩,⟨Z1076,(R (R Z4476 u36 36) u100 100),(R Z7282 u82 82),Z1076⟩,⟨Z2130,Z5177,Z2130,Z2130⟩,⟨(R u127 Z2837 127),(R (R Z5781 u36 36) u100 100),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z450 65),Z3762,(R Z6648 u104 104),(R u65 Z450 65)⟩,⟨(R u90 Z1262 90),Z4720,Z7631,(R u90 Z1262 90)⟩,⟨Z2249,(R Z5290 u84 84),Z2249,Z2249⟩,⟨(R u90 Z3007 90),Z5988,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u15 Z634 15),Z4008,Z6777,(R u15 Z634 15)⟩,⟨(R Z1521 u26 26),Z4880,(R Z7833 u110 110),(R Z1521 u26 26)⟩,⟨Z2454,Z5395,Z2454,Z2454⟩,⟨Z3188,(R Z6182 u82 82),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3357,Z6348,(R u65 Z29 65)⟩,⟨(R Z885 u26 26),Z4270,(R Z7177 u82 82),(R Z885 u26 26)⟩,⟨(R u102 Z1956 102),(R Z5066 u84 84),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2684,Z5698,Z2684,Z2684⟩⟩,⟨⟨(R u70 Z281 70),Z3639,Z6571,(R u70 Z281 70)⟩,⟨(R (R Z1124 u82 82) u88 88),Z4538,(R Z7346 u104 104),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2147,(R Z5201 u84 84),Z2147,Z2147⟩,⟨(R u24 Z2875 24),Z5831,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u90 Z491 90),Z3813,(R Z6674 u110 110),(R u90 Z491 90)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z4769 u84 84),(R Z7712 u104 104),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2281,(R Z5311 u84 84),Z2281,Z2281⟩,⟨(R u127 Z3057 127),(R Z6016 u110 110),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z693 u6 6),Z4060,(R Z6864 u104 104),(R Z693 u6 6)⟩,⟨Z1542,Z4916,Z1542,Z1542⟩,⟨(R u49 Z2511 49),Z5416,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3218,(R Z6210 u82 82),Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3462,Z6447,(R u65 Z70 65)⟩,⟨(R Z965 u84 84),Z4324,(R Z7200 u82 82),(R Z965 u84 84)⟩,⟨Z2019,Z5089,Z2019,Z2019⟩,⟨(R u113 Z2744 113),Z5737,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3691,Z6599,(R u15 Z309 15)⟩,⟨(R Z1180 u88 88),(R (R Z4586 u36 36) u100 100),(R Z7392 u110 110),(R Z1180 u88 88)⟩,⟨Z2176,(R Z5220 u84 84),Z2176,Z2176⟩,⟨(R u49 Z2929 49),Z5857,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z539 79),Z3861,(R Z6698 u110 110),(R u79 Z539 79)⟩,⟨(R u92 Z1430 92),(R (R Z4789 u36 36) u100 100),Z7747,(R u92 Z1430 92)⟩,⟨Z2317,Z5346,Z2317,Z2317⟩,⟨Z3105,Z6110,Z3105,Z3105⟩⟩,⟨⟨(R u15 Z734 15),Z4116,(R (R Z7046 u82 82) u104 104),(R u15 Z734 15)⟩,⟨(R u92 Z1644 92),Z4941,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R u113 Z2534 113),Z5459,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3249 127),(R Z6231 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3531,Z6526,(R u65 Z130 65)⟩,⟨Z1031,Z4364,(R Z7254 u82 82),Z1031⟩,⟨Z2084,Z5144,Z2084,Z2084⟩,⟨(R u102 Z2791 102),(R (R Z5765 u36 36) u100 100),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z353,Z3727,Z6624,Z353⟩,⟨(R u24 Z1197 24),Z4676,(R (R Z7470 u104 104) u110 110),(R u24 Z1197 24)⟩,⟨Z2211,(R Z5262 u84 84),Z2211,Z2211⟩,⟨Z2977,Z5934,Z2977,Z2977⟩⟩,⟨⟨(R Z590 u28 28),Z3914,(R Z6748 u82 82),(R Z590 u28 28)⟩,⟨Z1494,Z4812,Z7796,Z1494⟩,⟨Z2360,Z5368,Z2360,Z2360⟩,⟨(R u63 Z3128 63),(R Z6154 u110 110),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4176,Z7106,(R u79 Z754 79)⟩,⟨(R Z1736 u36 36),Z4964,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2550 49),Z5495,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3265 63),Z6272,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3316,Z6320,(R u1 Z12 1)⟩,⟨(R u79 Z791 79),(R Z4240 u84 84),(R Z7156 u104 104),(R u79 Z791 79)⟩,⟨Z1871,Z5046,Z1871,Z1871⟩,⟨(R u113 Z2633 113),Z5659,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3613,(R Z6555 u110 110),(R u1 Z213 1)⟩,⟨Z1081,Z4500,(R Z7286 u82 82),Z1081⟩,⟨Z2135,Z5183,Z2135,Z2135⟩,⟨(R u127 Z2847 127),(R (R Z5785 u36 36) u100 100),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z460,Z3767,Z6654,Z460⟩,⟨Z1273,(R Z4734 u84 84),(R Z7693 u110 110),Z1273⟩,⟨Z2258,(R Z5294 u84 84),Z2258,Z2258⟩,⟨(R u90 Z3011 90),Z5994,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u79 Z648 79),Z4024,Z6829,(R u79 Z648 79)⟩,⟨(R u90 Z1527 90),Z4887,(R Z7843 u110 110),(R u90 Z1527 90)⟩,⟨Z2468,Z5400,Z2468,Z2468⟩,⟨Z3196,(R Z6194 u82 82),Z3196,Z3196⟩⟩⟩,⟨⟨⟨Z35,Z3415,Z6420,Z35⟩,⟨(R Z889 u26 26),Z4290,(R (R Z7184 u82 82) u110 110),(R Z889 u26 26)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),(R Z5071 u84 84),(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R (R Z2697 u84 84) u100 100),(R (R Z5711 u36 36) u100 100),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨(R u102 (R u70 Z286 70) 102),Z3645,(R Z6576 u104 104),(R u102 (R u70 Z286 70) 102)⟩,⟨(R u24 Z1135 24),Z4551,Z7350,(R u24 Z1135 24)⟩,⟨Z2151,(R Z5205 u84 84),Z2151,Z2151⟩,⟨Z2896,Z5842,Z2896,Z2896⟩⟩,⟨⟨Z498,Z3823,Z6680,Z498⟩,⟨(R Z1364 u28 28),(R (R (R Z4774 u36 36) u84 84) u100 100),(R Z7716 u104 104),(R Z1364 u28 28)⟩,⟨(R Z2290 u100 100),Z5316,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3068,Z6022,Z3068,Z3068⟩⟩,⟨⟨(R Z697 u6 6),Z4076,(R Z6868 u104 104),(R Z697 u6 6)⟩,⟨Z1550,(R Z4921 u84 84),Z1550,Z1550⟩,⟨(R u49 Z2517 49),Z5439,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R Z3226 u110 110),(R Z6215 u82 82),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3488,Z6497,(R u1 Z91 1)⟩,⟨(R u24 Z971 24),(R (R Z4330 u36 36) u100 100),(R Z7238 u82 82),(R u24 Z971 24)⟩,⟨(R Z2027 u104 104),Z5097,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2768,Z5743,Z2768,Z2768⟩⟩,⟨⟨(R u15 Z318 15),Z3697,(R Z6604 u104 104),(R u15 Z318 15)⟩,⟨(R u24 Z1185 24),Z4632,Z7412,(R u24 Z1185 24)⟩,⟨(R Z2183 u110 110),(R Z5244 u84 84),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u113 Z2943 113),Z5864,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z550 79),Z3868,Z6703,(R u79 Z550 79)⟩,⟨(R u92 Z1439 92),Z4794,(R Z7755 u110 110),(R u92 Z1439 92)⟩,⟨Z2340,Z5351,Z2340,Z2340⟩,⟨Z3111,Z6126,Z3111,Z3111⟩⟩,⟨⟨(R u79 Z742 79),Z4128,(R Z7051 u82 82),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4948,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2538 113),Z5463,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3253 127),Z6242,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3553,Z6532,(R Z163 u36 36)⟩,⟨Z1046,Z4426,(R Z7260 u82 82),Z1046⟩,⟨Z2107,(R (R Z5150 u36 36) u100 100),Z2107,Z2107⟩,⟨(R u102 Z2795 102),(R (R Z5769 u36 36) u100 100),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u70 Z390 70),Z3737,(R Z6631 u104 104),(R u70 Z390 70)⟩,⟨(R u24 Z1201 24),Z4686,(R Z7484 u110 110),(R u24 Z1201 24)⟩,⟨Z2218,(R Z5266 u84 84),Z2218,Z2218⟩,⟨(R Z2989 u26 26),Z5943,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z602,Z3980,(R (R Z6757 u82 82) u104 104),Z602⟩,⟨Z1499,(R (R Z4849 u36 36) u100 100),Z7807,Z1499⟩,⟨(R Z2369 u38 38),Z5372,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3140 63),Z6159,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4190 u84 84),(R Z7121 u104 104),(R u15 Z759 15)⟩,⟨(R Z1762 u100 100),Z5009,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2570 113),Z5502,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3269 63),(R Z6278 u110 110),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3322,Z6330,(R u65 Z21 65)⟩,⟨Z810,(R Z4250 u84 84),Z7162,Z810⟩,⟨(R Z1893 u38 38),Z5052,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2647,(R (R Z5669 u36 36) u100 100),Z2647,Z2647⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3617,Z6560,(R u70 (R u65 Z227 65) 70)⟩,⟨(R u24 Z1089 24),Z4512,(R Z7290 u82 82),(R u24 Z1089 24)⟩,⟨Z2139,Z5189,Z2139,Z2139⟩,⟨Z2855,Z5818,Z2855,Z2855⟩⟩,⟨⟨Z481,Z3774,Z6662,Z481⟩,⟨(R u92 (R u90 Z1318 90) 92),Z4747,(R Z7698 u104 104),(R u92 (R u90 Z1318 90) 92)⟩,⟨(R Z2267 u36 36),(R Z5300 u84 84),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u63 Z3025 63),Z5999,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4036,(R Z6835 u110 110),(R u79 Z660 79)⟩,⟨(R u90 Z1531 90),Z4897,Z7852,(R u90 Z1531 90)⟩,⟨Z2478,Z5406,Z2478,Z2478⟩,⟨Z3200,(R Z6199 u82 82),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3432,Z6430,(R u1 Z43 1)⟩,⟨Z926,Z4300,(R Z7191 u82 82),Z926⟩,⟨Z1983,Z5076,Z1983,Z1983⟩,⟨(R u49 Z2706 49),(R (R Z5715 u36 36) u100 100),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u70 Z290 70),Z3663,(R Z6587 u110 110),(R u70 Z290 70)⟩,⟨Z1155,(R (R Z4568 u36 36) u100 100),Z7365,Z1155⟩,⟨Z2155,(R Z5210 u84 84),Z2155,Z2155⟩,⟨(R (R Z2909 u88 88) u104 104),Z5847,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u90 Z502 90),Z3843,Z6686,(R u90 Z502 90)⟩,⟨(R u92 Z1375 92),(R Z4780 u84 84),Z7725,(R u92 Z1375 92)⟩,⟨Z2300,Z5323,Z2300,Z2300⟩,⟨Z3085,Z6027,Z3085,Z3085⟩⟩,⟨⟨(R u70 Z711 70),Z4096,Z6877,(R u70 Z711 70)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z4927 u36 36) u84 84) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2526 113),Z5443,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3233 63),(R (R Z6220 u82 82) u110 110),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3495,(R Z6508 u104 104),(R u65 Z115 65)⟩,⟨(R u24 Z977 24),Z4344,(R Z7242 u82 82),(R u24 Z977 24)⟩,⟨Z2039,Z5101,Z2039,Z2039⟩,⟨(R Z2777 u38 38),Z5749,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u79 Z334 79),Z3706,Z6611,(R u79 Z334 79)⟩,⟨(R u24 Z1189 24),Z4640,Z7436,(R u24 Z1189 24)⟩,⟨(R Z2187 u110 110),(R (R (R Z5248 u36 36) u84 84) u100 100),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u113 Z2953 113),Z5870,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z557 79),Z3878,Z6708,(R u79 Z557 79)⟩,⟨Z1464,Z4798,Z7762,Z1464⟩,⟨(R Z2345 u110 110),Z5359,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u92 Z3115 92),Z6136,(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R u79 Z746 79),Z4144,Z7063,(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4953,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2542 49),(R (R Z5470 u36 36) u100 100),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3257 127),Z6254,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z172,Z3561,Z6538,Z172⟩,⟨Z1058,Z4452,(R Z7270 u82 82),Z1058⟩,⟨Z2112,(R (R Z5154 u36 36) u100 100),Z2112,Z2112⟩,⟨Z2806,(R (R Z5773 u36 36) u100 100),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z415 1),Z3745,(R (R Z6638 u104 104) u110 110),(R u1 Z415 1)⟩,⟨(R u24 Z1207 24),Z4696,Z7587,(R u24 Z1207 24)⟩,⟨Z2238,(R (R (R Z5271 u36 36) u84 84) u100 100),Z2238,Z2238⟩,⟨(R u90 Z2995 90),(R Z5962 u82 82),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u92 Z608 92),(R Z3984 u84 84),(R Z6762 u82 82),(R u92 Z608 92)⟩,⟨Z1504,(R (R Z4860 u36 36) u100 100),(R Z7818 u104 104),Z1504⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5377 u36 36) u100 100),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3154 127),Z6164,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4202 u84 84),Z7131,(R u15 Z763 15)⟩,⟨(R Z1786 u36 36),(R (R Z5015 u36 36) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2593 u82 82),Z5506,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u63 Z3273 63),Z6284,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3328,Z6339,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4262,(R Z7169 u110 110),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1899 102),(R Z5060 u84 84),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2669,Z5689,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z238 65),Z3632,Z6566,(R u65 Z238 65)⟩,⟨(R u70 Z1110 70),Z4527,Z7305,(R u70 Z1110 70)⟩,⟨Z2143,(R Z5196 u84 84),Z2143,Z2143⟩,⟨(R u24 Z2869 24),Z5825,(R u24 Z2869 24),(R u24 Z2869 24)⟩⟩,⟨⟨(R Z485 u26 26),Z3799,Z6668,(R Z485 u26 26)⟩,⟨(R u92 (R u90 Z1326 90) 92),Z4752,(R Z7705 u104 104),(R u92 (R u90 Z1326 90) 92)⟩,⟨Z2274,(R Z5307 u84 84),Z2274,Z2274⟩,⟨(R u127 Z3049 127),Z6008,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z678,Z4048,(R Z6844 u110 110),Z678⟩,⟨(R u90 Z1537 90),Z4905,(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R (R Z2504 u104 104) u110 110),Z5412,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3210,(R Z6204 u82 82),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3452,Z6440,(R u65 Z63 65)⟩,⟨Z960,Z4308,(R (R Z7195 u82 82) u104 104),Z960⟩,⟨Z2001,Z5084,Z2001,Z2001⟩,⟨(R u113 Z2731 113),Z5729,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u70 Z294 70),Z3680,Z6592,(R u70 Z294 70)⟩,⟨Z1174,(R (R Z4576 u36 36) u100 100),(R Z7381 u104 104),Z1174⟩,⟨Z2166,(R Z5215 u84 84),Z2166,Z2166⟩,⟨(R u49 Z2920 49),Z5853,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z512,Z3849,(R Z6692 u110 110),Z512⟩,⟨(R u92 (R u90 Z1423 90) 92),Z4784,Z7730,(R u92 (R u90 Z1423 90) 92)⟩,⟨Z2304,Z5340,Z2304,Z2304⟩,⟨(R Z3095 u28 28),(R Z6104 u82 82),(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨(R u15 Z727 15),Z4106,Z6883,(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z4936 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2530 113),Z5452,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3239 63),(R Z6226 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3506,(R Z6518 u110 110),(R u65 Z126 65)⟩,⟨Z986,Z4355,(R Z7246 u82 82),Z986⟩,⟨(R (R Z2052 u36 36) u38 38),Z5134,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u102 Z2782 102),(R (R Z5761 u36 36) u100 100),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u79 Z343 79),Z3722,Z6618,(R u79 Z343 79)⟩,⟨(R u24 Z1193 24),Z4660,Z7441,(R u24 Z1193 24)⟩,⟨Z2197,(R Z5255 u84 84),Z2197,Z2197⟩,⟨Z2961,Z5891,Z2961,Z2961⟩⟩,⟨⟨Z576,Z3882,Z6732,Z576⟩,⟨Z1478,Z4806,(R Z7783 u110 110),Z1478⟩,⟨Z2352,(R (R Z5363 u36 36) u100 100),Z2352,Z2352⟩,⟨Z3124,Z6146,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z750 79),Z4160,(R Z7078 u110 110),(R u79 Z750 79)⟩,⟨Z1712,Z4959,Z1712,Z1712⟩,⟨(R u49 Z2546 49),Z5490,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3261 127),Z6264,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3579,(R Z6543 u104 104),(R (R Z190 u84 84) u100 100)⟩,⟨Z1071,Z4464,(R (R (R Z7274 u82 82) u104 104) u110 110),Z1071⟩,⟨Z2119,Z5168,Z2119,Z2119⟩,⟨(R u63 Z2820 63),(R (R Z5777 u36 36) u100 100),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z440 65),Z3758,(R Z6643 u104 104),(R u65 Z440 65)⟩,⟨(R Z1256 u26 26),Z4710,(R Z7617 u104 104),(R Z1256 u26 26)⟩,⟨Z2243,(R (R (R Z5275 u36 36) u84 84) u100 100),Z2243,Z2243⟩,⟨Z3002,Z5968,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z619 15),Z4000,(R Z6772 u104 104),(R u15 Z619 15)⟩,⟨Z1514,(R (R Z4864 u36 36) u100 100),(R Z7826 u104 104),Z1514⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5381 u36 36) u100 100),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3165 127),(R Z6170 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4210 u84 84),(R Z7138 u104 104),(R u15 Z767 15)⟩,⟨Z1791,(R (R Z5019 u36 36) u100 100),Z1791,Z1791⟩,⟨(R u49 Z2597 49),Z5601,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3293 127),Z6291,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33455 ok33455)
