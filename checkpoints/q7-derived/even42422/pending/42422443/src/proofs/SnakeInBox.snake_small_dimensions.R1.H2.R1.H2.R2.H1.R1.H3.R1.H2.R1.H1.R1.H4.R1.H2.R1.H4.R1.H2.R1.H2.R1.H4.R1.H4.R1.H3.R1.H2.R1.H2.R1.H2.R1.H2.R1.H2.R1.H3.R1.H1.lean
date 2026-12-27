import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s34490 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490073) (lf 1062957277017636932) (lf 57349)) (node (lf 8191210140627507527822) (lf 13087653934) (lf 7674737338654227218470) (lf 8191210140627507527822)) (node (lf 58829174300683) (lf 756690504942682140) (lf 58829174300683) (lf 58829174300683)) (node (lf 7449976939) (lf 131955220676686) (lf 7449976939) (lf 7449976939))) (node (node (lf 92918464454791) (lf 3342663) (lf 1062968272133914712) (lf 92918464454791)) (node (lf 7046766629) (lf 1080977173353726030) (lf 7969930297422576746566) (lf 7046766629)) (node (lf 47834460741651) (lf 6862972514117985091624) (lf 47834460741651) (lf 47834460741651)) (node (lf 7584194641) (lf 74773166129160) (lf 7584194641) (lf 7584194641))) (node (node (lf 114359947894920) (lf 3408249) (lf 114354578292748) (lf 114359947894920)) (node (lf 12550824083) (lf 1080958478233501712) (lf 12550824083) (lf 12550824083)) (node (lf 136354476007638) (lf 1008911881190768704) (lf 136354476007638) (lf 136354476007638)) (node (lf 70926621122665) (lf 134148203995148) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 119307280507017) (lf 1135014318682636312) (lf 9003074038853966594068) (lf 119307280507017)) (node (lf 12953559227) (lf 92369177608216) (lf 12953559227) (lf 12953559227)) (node (lf 1990891) (lf 105565330604086) (lf 1990891) (lf 1990891)) (node (lf 115457138689183988937637950) (lf 882796792805621798) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1335431) (lf 3260709) (lf 1044957722384859206) (lf 1335431)) (node (lf 10805780625) (lf 1080963977066709046) (lf 7674728338052042227762) (lf 10805780625)) (node (lf 1941707) (lf 6715398554930970476572) (lf 1941707) (lf 1941707)) (node (lf 68727060930661) (lf 131956428636256) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5033517067) (lf 3277139) (lf 882780298318807048) (lf 5033517067)) (node (lf 129205167038635) (lf 1135024766928781398) (lf 9003074068540780544074) (lf 129205167038635)) (node (lf 8929206034056095482002) (lf 9298023796645367906344) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153054011597586640) (lf 909832137216704520) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 7748434236364146507923) (lf 3441023) (lf 972891874627551244) (lf 7748434236364146507923)) (node (lf 11437260579116744491030) (lf 819734302656217104) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14698504347) (lf 1135020367338766414) (lf 14698504347) (lf 14698504347)) (node (lf 17249018073) (lf 1004417076045676564) (lf 17249018073) (lf 17249018073))) (node (node (lf 3959660571) (lf 94569275613224) (lf 972875381952888868) (lf 3959660571)) (node (lf 139100905906333) (lf 7084333434206809341976) (lf 139100905906333) (lf 139100905906333)) (node (lf 7852564517) (lf 105565599039546) (lf 7852564517) (lf 7852564517)) (node (lf 9445859000902036996286) (lf 882810541734133802) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4630683653) (lf 3162419) (lf 1044946177043005514) (lf 4630683653)) (node (lf 10773348921001831055364) (lf 12885426211) (lf 7969885255928744820796) (lf 10773348921001831055364)) (node (lf 131405532717255) (lf 7600923335263932383260) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104396091565) (lf 9298167932724164952142) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 3154255887) (lf 3408225) (lf 7674593206973476683784) (lf 3154255887)) (node (lf 7449468967) (lf 6715299469142098378768) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215151126) (lf 9298167911833444024360) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16309182643) (lf 1099000913752653832) (lf 16309182643) (lf 16309182643))) (node (node (lf 10268876933) (lf 864780748316999696) (lf 1098959680723779604) (lf 10268876933)) (node (lf 1581225) (lf 9150449830861283524624) (lf 1581225) (lf 1581225)) (node (lf 1843423) (lf 100067235512366) (lf 1843423) (lf 1843423)) (node (lf 9298289549712696230074) (lf 103358321360932) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 33537050976269) (lf 1008898686447255592) (lf 1062957271447273508) (lf 33537050976269)) (node (lf 1597507) (lf 113259898847256) (lf 1597507) (lf 1597507)) (node (lf 16040927463) (lf 9298167921729048674362) (lf 16040927463) (lf 16040927463)) (node (lf 17249018097) (lf 936853737799548978) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 11208302727) (lf 3375425) (lf 1062963874087403600) (lf 11208302727)) (node (lf 100617059360903) (lf 15033983072) (lf 9002920942854914785348) (lf 100617059360903)) (node (lf 1513271052884099088) (lf 8855446047466539712540) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16175194343) (lf 9150593986731289870426) (lf 16175194343) (lf 16175194343))) (node (node (lf 9346855575561) (lf 3195245) (lf 9002947931467330224136) (lf 9346855575561)) (node (lf 7583686673) (lf 8855139796094808195088) (lf 7583686673) (lf 7583686673)) (node (lf 48934106603545) (lf 963870387358842934) (lf 48934106603545) (lf 48934106603545)) (node (lf 2023543) (lf 108864469516300) (lf 2023543) (lf 2023543))) (node (node (lf 12282159239) (lf 1116999919636250640) (lf 7969876226739257507860) (lf 12282159239)) (node (lf 103916399583387) (lf 8855419019271705673744) (lf 103916399583387) (lf 103916399583387)) (node (lf 843877) (lf 131953073193006) (lf 843877) (lf 843877)) (node (lf 16980598973) (lf 118760074313764) (lf 16980598973) (lf 16980598973))) (node (node (lf 778263) (lf 13087637588) (lf 1044953867785797668) (lf 778263)) (node (lf 125357547602052) (lf 1134990677303263256) (lf 125357547602052) (lf 125357547602052)) (node (lf 108807751488355205487820840) (lf 963875879145603136) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3227913) (lf 891820484734795844) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 548869) (lf 3391773) (lf 1098986069003329604) (lf 548869)) (node (lf 4362346525) (lf 1008913530592428078) (lf 9002947947960004640806) (lf 4362346525)) (node (lf 12175328519691862294538) (lf 783720903631814684) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8255266891) (lf 15033172052) (lf 8255266891) (lf 8255266891))) (node (node (lf 6198790635083801870468) (lf 3342667) (lf 1098997064119607384) (lf 6198790635083801870468)) (node (lf 11342766217) (lf 123158389325908) (lf 8560262136579375169606) (lf 11342766217)) (node (lf 102158438020456222141603906) (lf 8855220874082240544808) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 132507192107241) (lf 105012487553032) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5570207763) (lf 3539321) (lf 134148203511820) (lf 5570207763)) (node (lf 1548467) (lf 6862972500923845558288) (lf 1548467) (lf 1548467)) (node (lf 1117015867454570648) (lf 13825835086) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 13872496543863466164312) (lf 122605478903828) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 119307817394325) (lf 819744752848519196) (lf 891803990382395428) (lf 119307817394325)) (node (lf 12685107373) (lf 9297915701458217795608) (lf 12685107373) (lf 12685107373)) (node (lf 1990819) (lf 8855301946572114755638) (lf 1990819) (lf 1990819)) (node (lf 2105567) (lf 1004413778718703654) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1335443) (lf 3211559) (lf 1098987168514752575) (lf 1335443)) (node (lf 15100813457) (lf 927843788759089210) (lf 9002920932959310135346) (lf 15100813457)) (node (lf 1941701) (lf 8043564128240474112028) (lf 1941701) (lf 1941701)) (node (lf 1639378441600868458) (lf 138554572243056) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 13624369291) (lf 3424599) (lf 7231790284410349322248) (lf 13624369291)) (node (lf 8633913991695816810658) (lf 1135026965952036954) (lf 9002983999846767853648) (lf 8633913991695816810658)) (node (lf 64327135158341) (lf 119858042454056) (lf 64327135158341) (lf 64327135158341)) (node (lf 7852679219) (lf 936823495659749384) (lf 7852679219) (lf 7852679219))) (node (node (lf 46731190542357) (lf 13086916643) (lf 1098993765584617484) (lf 46731190542357)) (node (lf 12282290327) (lf 7084387473004291375120) (lf 12282290327) (lf 12282290327)) (node (lf 1843419) (lf 138550008840276) (lf 1843419) (lf 1843419)) (node (lf 8389615723) (lf 1044916484390510612) (lf 8389615723) (lf 8389615723))) (node (node (lf 10537361555) (lf 878301994170105896) (lf 882808885621522468) (lf 10537361555)) (node (lf 516155) (lf 9150368770466037219352) (lf 516155) (lf 516155)) (node (lf 15638241477) (lf 8855301948771138011194) (lf 15638241477) (lf 15638241477)) (node (lf 8658067553) (lf 1004418177033715754) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13221666949) (lf 3326259) (lf 1062972121162809418) (lf 13221666949)) (node (lf 30239724216359) (lf 105558753960000) (lf 8560226102284798001212) (lf 30239724216359)) (node (lf 8781650092566125297862) (lf 9150449837458353291292) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906676909) (lf 1117010363385823316) (lf 15906676909) (lf 15906676909))) (node (node (lf 5301985295) (lf 3514795) (lf 9002812823478508863496) (lf 5301985295)) (node (lf 131403384971407) (lf 7600743184681767469072) (lf 131403384971407) (lf 131403384971407)) (node (lf 119311441748119) (lf 11678351406) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528306159701) (lf 12818087948) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1677910035) (lf 927831143100301328) (lf 8560036929110215540756) (lf 1677910035)) (node (lf 2039977) (lf 117657408552976) (lf 2039977) (lf 2039977)) (node (lf 1843297) (lf 837765193840148526) (lf 1843297) (lf 1843297)) (node (lf 70926889558125) (lf 122608700391460) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10478020867438799962124) (lf 1116999921246863400) (lf 1044943972181000228) (lf 10478020867438799962124)) (node (lf 680003) (lf 123155503644696) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 113262583201856) (lf 16040911047) (lf 16040911047)) (node (lf 17248952513) (lf 1062954527366152242) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 11208417415) (lf 3522881) (lf 1098992666073096272) (lf 11208417415)) (node (lf 8486322024707362447522) (lf 16107724912) (lf 8707800059272789360708) (lf 8486322024707362447522)) (node (lf 16174948559) (lf 9298275991627431346204) (lf 16174948559) (lf 16174948559)) (node (lf 16040943791) (lf 9298276037806919712880) (lf 16040943791) (lf 16040943791))) (node (node (lf 1140957193) (lf 3285391) (lf 8707836055084459556872) (lf 1140957193)) (node (lf 7583834129) (lf 7084306408210998558736) (lf 7583834129) (lf 7583834129)) (node (lf 66526963769429) (lf 1135007173199233078) (lf 66526963769429) (lf 66526963769429)) (node (lf 7986667575) (lf 111057050353676) (lf 7986667575) (lf 7986667575))) (node (node (lf 1253401) (lf 878301993096364056) (lf 9002902902068126203924) (lf 1253401)) (node (lf 138001260044443) (lf 9298239956233342550032) (lf 138001260044443) (lf 138001260044443)) (node (lf 942183) (lf 9150512897748741242926) (lf 942183) (lf 942183)) (node (lf 141304224653501) (lf 127550328922148) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1319055) (lf 123156845821987) (lf 1099005860212703268) (lf 1319055)) (node (lf 12027736550504854511682) (lf 8265123213309972791320) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 132506789404841) (lf 1135012667535818816) (lf 132506789404841) (lf 132506789404841)) (node (lf 3178765) (lf 1004413780731969604) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359007) (lf 1004413780866187334) (lf 77978150488493595035746308)) (node (lf 6509830169) (lf 878304194132918326) (lf 8707908129171172032550) (lf 6509830169)) (node (lf 15772377291) (lf 11544002588) (lf 15772377291) (lf 15772377291)) (node (lf 15906726091) (lf 119861129461846) (lf 15906726091) (lf 15906726091))) (node (node (lf 756688309946753158) (lf 3178833) (lf 1062977070374420584) (lf 756688309946753158)) (node (lf 127554691580040) (lf 136352529055828) (lf 7969930299621600002122) (lf 127554691580040)) (node (lf 133605361377491) (lf 7084387486198430908456) (lf 133605361377491) (lf 133605361377491)) (node (lf 132507057856721) (lf 1004393985495842824) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10403094675) (lf 3391869) (lf 936852081955274764) (lf 10403094675)) (node (lf 16443138197) (lf 783705505637187600) (lf 16443138197) (lf 16443138197)) (node (lf 50033349713947) (lf 15033794656) (lf 50033349713947) (lf 50033349713947)) (node (lf 16712130793) (lf 1004400583371014164) (lf 16712130793) (lf 16712130793))) (node (node (lf 10805780617) (lf 927848736091652124) (lf 972868784883023908) (lf 10805780617)) (node (lf 12953559213) (lf 864785696656195608) (lf 12953559213) (lf 12953559213)) (node (lf 7315726437) (lf 123157516910646) (lf 7315726437) (lf 7315726437)) (node (lf 2056415) (lf 972882534013272102) (lf 2056415) (lf 2056415)))) (node (node (node (lf 872488965) (lf 3424553) (lf 936859785985917002) (lf 872488965)) (node (lf 319523) (lf 981886984287633466) (lf 9002983983354093436978) (lf 319523)) (node (lf 61028331806795) (lf 7084369465202851627036) (lf 61028331806795) (lf 61028331806795)) (node (lf 16175177963) (lf 1008919572671791182) (lf 16175177963) (lf 16175177963))) (node (node (lf 9887580933094851559428) (lf 3277145) (lf 747672307484622856) (lf 9887580933094851559428)) (node (lf 130304812884139) (lf 1117015865977405536) (lf 8560262143176444936274) (lf 130304812884139)) (node (lf 48933972254741) (lf 138549740404776) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577896691) (lf 1004421473286946824) (lf 16577896691) (lf 16577896691))) (node (node (lf 10182981044251920580612) (lf 94568939913232) (lf 747678904554389524) (lf 10182981044251920580612)) (node (lf 1499305) (lf 9150422809263519252496) (lf 1499305) (lf 1499305)) (node (lf 1843357) (lf 1080983768879988826) (lf 1843357) (lf 1843357)) (node (lf 16980599027) (lf 1062972117538930708) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550627475) (lf 864783491928686632) (lf 972880879511109668) (lf 12550627475)) (node (lf 1564859) (lf 102264782405656) (lf 1564859) (lf 1564859)) (node (lf 1099008067021611204) (lf 123157785346106) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 8658034753) (lf 1062942977796333610) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 2617319431) (lf 3522871) (lf 1004418179583852624) (lf 2617319431)) (node (lf 56628540137479) (lf 1116999922857476160) (lf 8560262131081817030716) (lf 56628540137479)) (node (lf 8781650092016033906830) (lf 131951865233436) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211023) (lf 1117015860944044116) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892722831) (lf 3309923) (lf 7969840191345168711688) (lf 13892722831)) (node (lf 1071961176664260750) (lf 9150269686876188377104) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9076798002144061571270) (lf 1080959579624177710) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13724918087124272316500) (lf 122606686879756) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 3691175955) (lf 963859940119330832) (lf 9002812830075578630164) (lf 3691175955)) (node (lf 1116998272919339160) (lf 138548129792016) (lf 1116998272919339160) (lf 1116998272919339160)) (node (lf 12987084341976450596896) (lf 8265006131814288850990) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 114852675792889672658419772) (lf 111063492804644) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12684861589) (lf 100067102187574) (lf 1044946171204288548) (lf 12684861589)) (node (lf 1728707) (lf 927825091759816728) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 123158187999296) (lf 15503777959) (lf 15503777959)) (node (lf 3187075) (lf 882810542942093372) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13745036271623) (lf 3227973) (lf 1044950569250971730) (lf 13745036271623)) (node (lf 1384489) (lf 113262784577614) (lf 9002956971651933814852) (lf 1384489)) (node (lf 132505178595473) (lf 864785697729937448) (lf 132505178595473) (lf 132505178595473)) (node (lf 8855513644349823500462) (lf 105014501302310) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5436088337) (lf 3539313) (lf 81366276538380) (lf 5436088337)) (node (lf 1369155863667130384) (lf 819749699845537808) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 12691900407449987498068) (lf 1008908582655885370) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 16712130775) (lf 122609640030220) (lf 16712130775) (lf 16712130775))) (node (node (lf 10330320810210796666888) (lf 107212584943640) (lf 9002947938064399990804) (lf 10330320810210796666888)) (node (lf 9224227824150619963546) (lf 6420169582758764707864) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925349) (lf 8265105211006091182126) (lf 1925349) (lf 1925349)) (node (lf 16980484285) (lf 129757338239012) (lf 16980484285) (lf 16980484285))) (node (node (lf 1269903) (lf 131952939393136) (lf 7674692302657953431590) (lf 1269903)) (node (lf 98531217821735768159698950) (lf 9298167903037351002136) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136905372803241) (lf 9298167925027583557696) (lf 136905372803241) (lf 136905372803241)) (node (lf 3178773) (lf 945863686705791044) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1335429) (lf 3522847) (lf 1004418178912763974) (lf 1335429)) (node (lf 10805813401) (lf 107214598209590) (lf 9002893906963499352106) (lf 10805813401)) (node (lf 1712331) (lf 1008900885000749084) (lf 1712331) (lf 1712331)) (node (lf 16846250187) (lf 123159932829786) (lf 16846250187) (lf 16846250187))) (node (node (lf 2885787659) (lf 3293521) (lf 1099008066416705644) (lf 2885787659)) (node (lf 102816082665643) (lf 1080981565829988387) (lf 9002956974950468698186) (lf 102816082665643)) (node (lf 1089990970954113218) (lf 105564391079976) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1153054011731837160) (lf 882780300131205128) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14161207443) (lf 3539325) (lf 945863679390810124) (lf 14161207443)) (node (lf 16443220117) (lf 9297942718657935556624) (lf 16443220117) (lf 16443220117)) (node (lf 14698569931) (lf 113261241073742) (lf 14698569931) (lf 14698569931)) (node (lf 16712114409) (lf 891794096455729172) (lf 16712114409) (lf 16712114409))) (node (node (lf 7969714099905612644488) (lf 1008895937198424092) (lf 846770192460890148) (lf 7969714099905612644488)) (node (lf 139101174472877) (lf 1008900884732313624) (lf 139101174472877) (lf 139101174472877)) (node (lf 7852630117) (lf 8265105215404137693238) (lf 7852630117) (lf 7852630117)) (node (lf 2023615) (lf 1098983323579875366) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1409392645) (lf 3309867) (lf 1004418179181199434) (lf 1409392645)) (node (lf 1400995) (lf 1080966176089964602) (lf 7969876248729490063420) (lf 1400995)) (node (lf 100949364644900102929465358) (lf 8264979100320919928860) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104396091621) (lf 8265123242996786741326) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1206980094371930116) (lf 3440987) (lf 972852292208590856) (lf 1206980094371930116)) (node (lf 129754989961386) (lf 1135043458626453624) (lf 9003056061838852423768) (lf 129754989961386)) (node (lf 1761367) (lf 1134999473396285480) (lf 1761367) (lf 1761367)) (node (lf 16577880275) (lf 1062954524547579912) (lf 16577880275) (lf 16577880275))) (node (node (lf 10268876947) (lf 819744752043212816) (lf 945837291111481364) (lf 10268876947)) (node (lf 12953510041) (lf 864770298930003984) (lf 12953510041) (lf 12953510041)) (node (lf 794719) (lf 1117024660526923888) (lf 794719) (lf 794719)) (node (lf 16846315707) (lf 122606686879780) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698373275) (lf 13087604776) (lf 936856480001851428) (lf 14698373275)) (node (lf 8657575997) (lf 8265006119719660945432) (lf 8657575997) (lf 8657575997)) (node (lf 7047274567) (lf 1135009369000935482) (lf 7047274567) (lf 7047274567)) (node (lf 17249050873) (lf 891817741525762098) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4764917767) (lf 3506491) (lf 1004421478118785104) (lf 4764917767)) (node (lf 88859811120682653817520134) (lf 14362894422) (lf 7674737355146901635140) (lf 88859811120682653817520134)) (node (lf 62127843434513) (lf 1080949679992766492) (lf 62127843434513) (lf 62127843434513)) (node (lf 7449927759) (lf 9150566962934502342742) (lf 7449927759) (lf 7449927759))) (node (node (lf 13892706439) (lf 3260777) (lf 7969903241739952013320) (lf 13892706439)) (node (lf 3154452497) (lf 6862891436130552741904) (lf 3154452497) (lf 3154452497)) (node (lf 9076798001593970114710) (lf 864791195556511798) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980582645) (lf 103360468844556) (lf 16980582645) (lf 16980582645))) (node (node (lf 12282175639) (lf 1008895936393117712) (lf 7305793440084505690132) (lf 12282175639)) (node (lf 67623924949019) (lf 1008885487811330064) (lf 67623924949019) (lf 67623924949019)) (node (lf 15101272225) (lf 113261375242286) (lf 15101272225) (lf 15101272225)) (node (lf 139105067245805) (lf 114355585286180) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 221207) (lf 107215270019136) (lf 1062963868517138468) (lf 221207)) (node (lf 1459221259480481796) (lf 981868287690965016) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 66527500754985) (lf 8265069192104676802624) (lf 66527500754985) (lf 66527500754985)) (node (lf 3293443) (lf 936852081955299388) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9739988966106397196292) (lf 3162439) (lf 1098993765584617535) (lf 9739988966106397196292)) (node (lf 2751782921) (lf 981897981551394894) (lf 8707908145663846449220) (lf 2751782921)) (node (lf 132506252353681) (lf 1008900885806055464) (lf 132506252353681) (lf 132506252353681)) (node (lf 70926084186217) (lf 122610042732607) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 936836693155233928) (lf 3309941) (lf 1098959680723648524) (lf 936836693155233928)) (node (lf 11289920813158002606098) (lf 927836090902626320) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 136904298930391) (lf 12886310976) (lf 136904298930391) (lf 136904298930391)) (node (lf 16577781943) (lf 127556167467020) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330573015638421438472) (lf 1008895936929988632) (lf 8560262109091584475156) (lf 10330573015638421438472)) (node (lf 68723839311931) (lf 8264843990133075312664) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925351) (lf 9298239972726016966702) (lf 1925351) (lf 1925351)) (node (lf 1007735) (lf 860285396503117862) (lf 1007735) (lf 1007735))) (node (node (lf 1564823) (lf 138551552737404) (lf 7748515307749944885286) (lf 1564823)) (node (lf 1035941177349128326) (lf 6420223628153316507676) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1117020816129425576) (lf 13825114190) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3326229) (lf 1004421477313478724) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 90117) (lf 3522841) (lf 1062957271447494724) (lf 90117)) (node (lf 1318945) (lf 927848737299611694) (lf 8560199068592405823526) (lf 1318945)) (node (lf 12175328519692063694914) (lf 8264898035527627112476) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8255283307) (lf 136353267253326) (lf 8255283307) (lf 8255283307))) (node (node (lf 84122371432581) (lf 3162443) (lf 1062968266563772504) (lf 84122371432581)) (node (lf 57727112224777) (lf 1135020368882270286) (lf 9002947965552190685254) (lf 57727112224777)) (node (lf 63228026200147) (lf 7084333443002902364200) (lf 63228026200147) (lf 63228026200147)) (node (lf 8657969257) (lf 122604673400840) (lf 8657969257) (lf 8657969257))) (node (node (lf 1204243) (lf 3424633) (lf 118753161674764) (lf 1204243)) (node (lf 16308986035) (lf 1116987275252531216) (lf 16308986035) (lf 16308986035)) (node (lf 123159866687640) (lf 1080969475228827712) (lf 123159866687640) (lf 123159866687640)) (node (lf 66528306077785) (lf 134155384815628) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14563877015) (lf 878294296783290396) (lf 801731996492808228) (lf 14563877015)) (node (lf 106115557187757) (lf 756688305919426584) (lf 106115557187757) (lf 106115557187757)) (node (lf 1925315) (lf 864791189650931766) (lf 1925315) (lf 1925315)) (node (lf 2105595) (lf 1004410480183771174) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1597575) (lf 3309861) (lf 1062958376529264710) (lf 1597575)) (node (lf 12953329817) (lf 1080971125167358006) (lf 9002893911361545863218) (lf 12953329817)) (node (lf 1712325) (lf 6862972507520915324956) (lf 1712325) (lf 1712325)) (node (lf 13429788193594314408036) (lf 136354475212896) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11476787339) (lf 3424597) (lf 972852292208394248) (lf 11476787339)) (node (lf 102816082649227) (lf 1008926176385433690) (lf 9002956978249003581520) (lf 102816082649227)) (node (lf 48933972369477) (lf 113260972589096) (lf 48933972369477) (lf 48933972369477)) (node (lf 1990771) (lf 909801897895477256) (lf 1990771) (lf 1990771))) (node (node (lf 1220629) (lf 3506559) (lf 1044949469739221004) (lf 1220629)) (node (lf 11437512784544503578646) (lf 8855256889685120040976) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16846119067) (lf 123156845822036) (lf 16846119067) (lf 16846119067)) (node (lf 16712016089) (lf 945837291984273428) (lf 16712016089) (lf 16712016089))) (node (node (lf 6107144219) (lf 94569274826792) (lf 1044932977064558628) (lf 6107144219)) (node (lf 9298023808194401632412) (lf 95667712540696) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 6778560549) (lf 7600923351756606799930) (lf 6778560549) (lf 6778560549)) (node (lf 2105473) (lf 1004410480452206634) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4630814725) (lf 3195187) (lf 1044946171204460618) (lf 4630814725)) (node (lf 10773348921001831055364) (lf 12886237248) (lf 7674755365147364638780) (lf 10773348921001831055364)) (node (lf 113813078204559) (lf 864776895999770652) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175177901) (lf 9150666037728258162766) (lf 16175177901) (lf 16175177901))) (node (node (lf 5301739535) (lf 3440993) (lf 7969741112153366380552) (lf 5301739535)) (node (lf 91277957943849737030778894) (lf 6862873421732043227152) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 103367511432038939215052822) (lf 819750801236213806) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9224480056519836713138) (lf 105013292728332) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537312389) (lf 878307490117713936) (lf 7231871355800711905300) (lf 10537312389)) (node (lf 1581209) (lf 9298023783451228373008) (lf 1581209) (lf 1581209)) (node (lf 1827035) (lf 8855256906177794457646) (lf 1827035) (lf 1827035)) (node (lf 2072701) (lf 103360468844580) (lf 2072701) (lf 2072701))) (node (node (lf 85835946946058649289785356) (lf 1008913530189774888) (lf 1098986069003108388) (lf 85835946946058649289785356)) (node (lf 565315) (lf 10201235480) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 9150666026733141884986) (lf 16577798375) (lf 16577798375)) (node (lf 17249018081) (lf 1004417078058942514) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13355786375) (lf 3408193) (lf 1062963868517261392) (lf 13355786375)) (node (lf 127005875364007) (lf 16107044899) (lf 7748569367438147846212) (lf 127005875364007)) (node (lf 12396716473473078771728) (lf 9298167905236374257692) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16175194319) (lf 9150666047623862812768) (lf 16175194319) (lf 16175194319))) (node (node (lf 1140973581) (lf 3244397) (lf 7969939270536971042824) (lf 1140973581)) (node (lf 4362412049) (lf 9150287701274697891856) (lf 4362412049) (lf 4362412049)) (node (lf 66526963769431) (lf 1008906383632629814) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147479) (lf 108858027065356) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429642887) (lf 878287699444989976) (lf 8560172037099036901396) (lf 14429642887)) (node (lf 138001394393259) (lf 9150566924451595370512) (lf 138001394393259) (lf 138001394393259)) (node (lf 876645) (lf 136351119769646) (lf 876645) (lf 876645)) (node (lf 141304224719085) (lf 118753631862820) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 86441664369572614215221262) (lf 117659288232022) (lf 1062968266563715108) (lf 86441664369572614215221262)) (node (lf 1630279) (lf 8265105198911463276568) (lf 1630279) (lf 1630279)) (node (lf 13282160193960349040680) (lf 1008911876090396736) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3260681) (lf 1004411581708681284) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 90119) (lf 3440925) (lf 1099000917779185732) (lf 90119)) (node (lf 6509830173) (lf 1080971124630487086) (lf 9002956955159259398182) (lf 6509830173)) (node (lf 14698537163) (lf 819749700650844188) (lf 14698537163) (lf 14698537163)) (node (lf 7181262891) (lf 16107044948) (lf 7181262891) (lf 7181262891))) (node (node (lf 684626317392527492) (lf 3359055) (lf 1099000919121363032) (lf 684626317392527492)) (node (lf 15637749927) (lf 131948912214051) (lf 8707836089169320017990) (lf 15637749927)) (node (lf 102158438002440724053245970) (lf 7084369471799921393704) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 132507192107217) (lf 74773166325768) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3422773267) (lf 3187075) (lf 1044926379994693644) (lf 3422773267)) (node (lf 1466517) (lf 7084333429808762830864) (lf 1466517) (lf 1466517)) (node (lf 136354476007576) (lf 1409108) (lf 136354476007576) (lf 136354476007576)) (node (lf 13872528070710259417176) (lf 860278798225293332) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 10268876937) (lf 878301993364799516) (lf 909818389160312868) (lf 10268876937)) (node (lf 12685107357) (lf 783720903363379224) (lf 12685107357) (lf 12685107357)) (node (lf 1597603) (lf 9150449851752004452406) (lf 1597603) (lf 1597603)) (node (lf 2105535) (lf 936853736994242598) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1597587) (lf 3227943) (lf 1098987168514957382) (lf 1597587)) (node (lf 15101075617) (lf 927848738104918074) (lf 7969930286427460468786) (lf 15101075617)) (node (lf 129756332376260) (lf 8855220867485170778140) (lf 129756332376260) (lf 129756332376260)) (node (lf 1639378441399517284) (lf 138555109113976) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 13624500363) (lf 3490135) (lf 7674512142180183867400) (lf 13624500363)) (node (lf 8633859947400709554314) (lf 1080987066810892384) (lf 8707908152260916215888) (lf 8633859947400709554314)) (node (lf 46734814781461) (lf 123156577386536) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986896947) (lf 1004417075240370184) (lf 7986896947) (lf 7986896947))) (node (node (lf 10182728842672787832836) (lf 734170311808974864) (lf 1044953867785797644) (lf 10182728842672787832836)) (node (lf 16577388711) (lf 102264245534736) (lf 16577388711) (lf 16577388711)) (node (lf 2072795) (lf 1008923975818674262) (lf 2072795) (lf 2072795)) (node (lf 8389615707) (lf 1044957719029415956) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537361547) (lf 878304193193394216) (lf 891816085010481188) (lf 10537361547)) (node (lf 516151) (lf 9297942723055982067736) (lf 516151) (lf 516151)) (node (lf 16443613413) (lf 9150449853951027707962) (lf 16443613413) (lf 16443613413)) (node (lf 8658067521) (lf 1004421475568648234) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 107762072748165) (lf 3359031) (lf 1098989367538040895) (lf 107762072748165)) (node (lf 56628540153895) (lf 963875884313002048) (lf 8707800054874742849596) (lf 56628540153895)) (node (lf 8191291231262545068174) (lf 10469670940) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980484269) (lf 1008926169741606996) (lf 16980484269) (lf 16980484269))) (node (node (lf 9731956875) (lf 3539297) (lf 7231970428395444469768) (lf 9731956875)) (node (lf 131403384938639) (lf 8043465042451602014224) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804250415303) (lf 927837192293302318) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727597867109) (lf 6375637004) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1677910023) (lf 927848735286345744) (lf 9002758786880050085908) (lf 1677910023)) (node (lf 2039961) (lf 123154966773776) (lf 2039961) (lf 2039961)) (node (lf 12987084341976450662480) (lf 9297996778346138517550) (lf 12987084341976450662480) (lf 12987084341976450662480)) (node (lf 70926889558077) (lf 108864469516324) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 10537361557) (lf 1135014319756378152) (lf 1062958370958917668) (lf 10537361557)) (node (lf 1614019) (lf 131951596797976) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 12885590080) (lf 16040911015) (lf 16040911015)) (node (lf 17248821441) (lf 1062972119552196658) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13355901063) (lf 3547567) (lf 1099000918584492112) (lf 13355901063)) (node (lf 8486285992611741450374) (lf 16644595832) (lf 9002947964452679057476) (lf 8486285992611741450374)) (node (lf 14027448465) (lf 783720904437121064) (lf 14027448465) (lf 14027448465)) (node (lf 16040911055) (lf 122605479125012) (lf 16040911055) (lf 16040911055))) (node (node (lf 44531361882121) (lf 3441009) (lf 9002983960264349253640) (lf 44531361882121)) (node (lf 1369129474180055056) (lf 92368640737296) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 53332287332377) (lf 864793394579767354) (lf 53332287332377) (lf 53332287332377)) (node (lf 113038991888536552793096246) (lf 114362027737100) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 13745439023113) (lf 878304192119652376) (lf 9002920916466635718676) (lf 13745439023113)) (node (lf 7010609527555859234970) (lf 9298275985030361579536) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942187) (lf 9298086850338686091310) (lf 942187) (lf 942187)) (node (lf 17249050813) (lf 127558314950692) (lf 17249050813) (lf 17249050813))) (node (node (lf 1564833) (lf 123156846370912) (lf 1099008059235991588) (lf 1564833)) (node (lf 12027664488512300269574) (lf 9298140881439586730008) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136905372803301) (lf 8265105220901695832128) (lf 136905372803301) (lf 136905372803301)) (node (lf 3244301) (lf 936856487451033668) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1106053) (lf 3408159) (lf 936857586962661446) (lf 1106053)) (node (lf 4362346513) (lf 13087719478) (lf 9003056034351061729318) (lf 4362346513)) (node (lf 129207314800843) (lf 927836091707932700) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726059) (lf 123159664394326) (lf 15906726059) (lf 15906726059))) (node (node (lf 756688309946753156) (lf 3211601) (lf 1099005860212703327) (lf 756688309946753156)) (node (lf 1400875) (lf 981902379597906006) (lf 8560226109981379395658) (lf 1400875)) (node (lf 120410953375891) (lf 102265856147496) (lf 120410953375891) (lf 120410953375891)) (node (lf 141303419347153) (lf 860280996443275272) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12013707411) (lf 3416479) (lf 945859281344233484) (lf 12013707411)) (node (lf 1548437) (lf 8264925050528321617936) (lf 1548437) (lf 1548437)) (node (lf 67626072629275) (lf 16107536496) (lf 67626072629275) (lf 67626072629275)) (node (lf 16712130777) (lf 882810540257738772) (lf 16712130777) (lf 16712130777))) (node (node (lf 119307817394313) (lf 89620667334684) (lf 1044926379994693668) (lf 119307817394313)) (node (lf 12953559197) (lf 11543969816) (lf 12953559197) (lf 12953559197)) (node (lf 7852597349) (lf 131953610063926) (lf 7852597349) (lf 7852597349)) (node (lf 2056383) (lf 1004421475300212774) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1409359877) (lf 3162411) (lf 936859779543466058) (lf 1409359877)) (node (lf 352291) (lf 981891933633462330) (lf 9003056040948131495986) (lf 352291)) (node (lf 61028331806791) (lf 8855256896282189807644) (lf 61028331806791) (lf 61028331806791)) (node (lf 132507057873069) (lf 1080977167783460942) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1206973497100812292) (lf 3293529) (lf 846751500763168776) (lf 1206973497100812292)) (node (lf 12617883818) (lf 1135030262339436640) (lf 9002984000946279481426) (lf 12617883818)) (node (lf 64327403610133) (lf 963862685006069800) (lf 64327403610133) (lf 64327403610133)) (node (lf 16846332147) (lf 1044940126038065160) (lf 16846332147) (lf 16846332147))) (node (node (lf 10182981046450943836164) (lf 94567664214032) (lf 801722100888141844) (lf 10182981046450943836164)) (node (lf 1499289) (lf 9297996761853464100880) (lf 1499289) (lf 1499289)) (node (lf 2072733) (lf 1080987067414872160) (lf 2072733) (lf 2072733)) (node (lf 16980599019) (lf 1098959680724262932) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698111123) (lf 878307491728326696) (lf 1044938474622779428) (lf 14698111123)) (node (lf 1564855) (lf 105563317338136) (lf 1564855) (lf 1564855)) (node (lf 1892455) (lf 131953878499386) (lf 1892455) (lf 1892455)) (node (lf 8657969249) (lf 1099000916034355242) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4764803079) (lf 3359035) (lf 972891874627551295) (lf 4764803079)) (node (lf 88858040197222780681601030) (lf 1135012670153392192) (lf 8707836083671761879100) (lf 88858040197222780681601030)) (node (lf 1712209) (lf 136349911810076) (lf 1712209) (lf 1712209)) (node (lf 7584210991) (lf 1117024657037197396) (lf 7584210991) (lf 7584210991))) (node (node (lf 11745222795) (lf 3342691) (lf 7674728314962298044424) (lf 11745222795)) (node (lf 1071961176664227982) (lf 9297843639466133225488) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8191327264458147414166) (lf 1116988376643207214) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13724936101522781798484) (lf 105014769303564) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5838921751) (lf 963877532305375248) (lf 7231970434992514236436) (lf 5838921751)) (node (lf 1531963) (lf 8855364976076177129488) (lf 1531963) (lf 1531963)) (node (lf 106390194929471083827036192) (lf 8855301942174068244526) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 14020102025499227619388) (lf 111057050353700) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 846764701413228692) (lf 107214598930486) (lf 1062960569982205988) (lf 846764701413228692)) (node (lf 1613893) (lf 8043708241229526974488) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 131954281152576) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3219847) (lf 882808887433527356) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13745036271621) (lf 3260741) (lf 1044957723190165586) (lf 13745036271621)) (node (lf 2751782949) (lf 963883580894396494) (lf 8560262135479863541828) (lf 2751782949)) (node (lf 16175079633) (lf 11544100904) (lf 16175079633) (lf 16175079633)) (node (lf 1974385) (lf 107764958093380) (lf 1974385) (lf 1974385))) (node (node (lf 114908697059465) (lf 3195253) (lf 882786895388639244) (lf 114908697059465)) (node (lf 1369155863667081232) (lf 837764098355052560) (lf 1369155863667081232) (lf 1369155863667081232)) (node (lf 12691792317210438565912) (lf 1080966176693944378) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 16577880279) (lf 118760074313740) (lf 16577880279) (lf 16577880279))) (node (node (lf 10330573015638421454868) (lf 963859940656201752) (lf 7969939277134040809492) (lf 10330573015638421454868)) (node (lf 9224227823600260169882) (lf 7084252369413516525592) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990885) (lf 8855446057362144362542) (lf 1990885) (lf 1990885)) (node (lf 9445872513900345131196) (lf 134148203995172) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1564827) (lf 136350985904248) (lf 7969840207837843128358) (lf 1564827)) (node (lf 127008023109831) (lf 9150666008041444212760) (lf 127008023109831) (lf 127008023109831)) (node (lf 1117024664621465828) (lf 9150666030031676768320) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3195157) (lf 945863680263340100) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1597573) (lf 3178789) (lf 1004421477447696454) (lf 1597573)) (node (lf 10805813393) (lf 963877534855512118) (lf 9002947950159027896362) (lf 10805813393)) (node (lf 15906513099) (lf 1080958479038808092) (lf 15906513099) (lf 15906513099)) (node (lf 16846250155) (lf 131956025983066) (lf 16846250155) (lf 16846250155))) (node (node (lf 5033271307) (lf 3342673) (lf 666607512983797768) (lf 5033271307)) (node (lf 96218878664843) (lf 1080981569252753494) (lf 8560262138778398425162) (lf 96218878664843)) (node (lf 981902380672499858) (lf 864783493069537320) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1085498367919587536) (lf 1004410478170505224) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12013756563) (lf 3359103) (lf 972885277557686284) (lf 12013756563)) (node (lf 134153036513428) (lf 7084369458605781860368) (lf 134153036513428) (lf 134153036513428)) (node (lf 16846119123) (lf 1008919577772163150) (lf 16846119123) (lf 16846119123)) (node (lf 16712114393) (lf 1004411578487455764) (lf 16712114393) (lf 16712114393))) (node (node (lf 1269787) (lf 1008913529384468508) (lf 972870983906312228) (lf 1269787)) (node (lf 139101174472861) (lf 1080958478770372632) (lf 139101174472861) (lf 139101174472861)) (node (lf 7315693637) (lf 8855446061760190873654) (lf 7315693637) (lf 7315693637)) (node (lf 1958111) (lf 1098969576328912934) (lf 1958111) (lf 1958111)))) (node (node (node (lf 2483134469) (lf 3359023) (lf 972888583004946506) (lf 2483134469)) (node (lf 1466531) (lf 1080971125435793466) (lf 8560172059089269456956) (lf 1466531)) (node (lf 100949364644900102929432590) (lf 8855274910680699322396) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175177957) (lf 9150566958536455831630) (lf 16175177957) (lf 16175177957))) (node (node (lf 1171471) (lf 3539291) (lf 1044909887320260616) (lf 1171471)) (node (lf 15839232173) (lf 5756068777307456864272) (lf 9003074076237361938520) (lf 15839232173)) (node (lf 48934106587207) (lf 8265105207707556298792) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880243) (lf 1062924286098661384) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537312403) (lf 878301992559493136) (lf 972858889278357524) (lf 10537312403)) (node (lf 16711688375) (lf 8043645186436697161744) (lf 16711688375) (lf 16711688375)) (node (lf 778331) (lf 1135039059036438640) (lf 778331) (lf 778331)) (node (lf 16846250203) (lf 105014769303588) (lf 16846250203) (lf 16846250203))) (node (node (lf 8043618171440365453450) (lf 927848736896958504) (lf 945863679390810148) (lf 8043618171440365453450)) (node (lf 11806492703664705601568) (lf 8855301930079440338968) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047274535) (lf 8265105217603160948794) (lf 7047274535) (lf 7047274535)) (node (lf 17249050865) (lf 1004411580500721714) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4765048839) (lf 3522875) (lf 1044949475577888848) (lf 4765048839)) (node (lf 100617059377319) (lf 14631067738) (lf 7969885260326791331908) (lf 100617059377319)) (node (lf 62128917192721) (lf 1134992876326518812) (lf 62128917192721) (lf 62128917192721)) (node (lf 7449927727) (lf 8855446079352376918102) (lf 7449927727) (lf 7449927727))) (node (node (lf 13892968591) (lf 3309929) (lf 7969930263337716285448) (lf 13892968591)) (node (lf 7583686697) (lf 7084252365015470014480) (lf 7583686697) (lf 7583686697)) (node (lf 1777753) (lf 12215222326) (lf 1777753) (lf 1777753)) (node (lf 16712114405) (lf 107764957872140) (lf 16712114405) (lf 16712114405))) (node (node (lf 14429659287) (lf 1080953530431176720) (lf 7453367392674450538516) (lf 14429659287)) (node (lf 94905178124558541550665754) (lf 1080943082922999824) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101206689) (lf 11677630510) (lf 15101206689) (lf 15101206689)) (node (lf 16980599029) (lf 122609505796132) (lf 16980599029) (lf 16980599029))) (node (node (lf 221199) (lf 1409187) (lf 1098992666072973348) (lf 221199)) (node (lf 11953940565910645915652) (lf 1008889885857841176) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 66528037642341) (lf 8855365002464456196160) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326211) (lf 945859282216828988) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9740061023700435124228) (lf 3211591) (lf 1099000918718709842) (lf 9740061023700435124228)) (node (lf 7046766631) (lf 1008919577168183374) (lf 9003056050843736145988) (lf 7046766631)) (node (lf 1080987069898670224) (lf 1080958479844114472) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 62129722695761) (lf 127558314950719) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 114358941237384) (lf 3252619) (lf 91262015537164) (lf 114358941237384)) (node (lf 11289920815357025861650) (lf 94567664353296) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 123709622509721) (lf 927847087897952320) (lf 123709622509721) (lf 123709622509721)) (node (lf 16577650871) (lf 127550328922124) (lf 16577650871) (lf 16577650871))) (node (node (lf 84122774184073) (lf 1008913529116033048) (lf 8707836061681529323540) (lf 84122774184073)) (node (lf 68723570860061) (lf 8855139800492854706200) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990887) (lf 9298276001523035996206) (lf 1990887) (lf 1990887)) (node (lf 1007711) (lf 1004400584578973734) (lf 1007711) (lf 1007711))) (node (node (lf 1826967) (lf 878301994572759086) (lf 7969876236634862157862) (lf 1826967)) (node (lf 1035945575395639430) (lf 6862945485923151052828) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1117024664621465768) (lf 117661569302606) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3375385) (lf 1044942878508122180) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 155653) (lf 3195163) (lf 1062972120760156228) (lf 155653)) (node (lf 2214830105) (lf 107214061338670) (lf 7969930279830390702118) (lf 2214830105)) (node (lf 12175256455500754599946) (lf 8855193845887406506012) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7315742795) (lf 14362001492) (lf 7315742795) (lf 7315742795))) (node (node (lf 92918464454789) (lf 3195211) (lf 1062972122102333528) (lf 92918464454789)) (node (lf 7046766601) (lf 117660831105108) (lf 7969939304621831503942) (lf 7046766601)) (node (lf 63228026216531) (lf 95668786282536) (lf 63228026216531) (lf 63228026216531)) (node (lf 7584161873) (lf 666607518017028104) (lf 7584161873) (lf 7584161873))) (node (node (lf 1543675923) (lf 3449251) (lf 127550328438796) (lf 1543675923)) (node (lf 16308920467) (lf 1135001673762045968) (lf 16308920467) (lf 16308920467)) (node (lf 1117015867454570648) (lf 1116998272247857216) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 113643749955258445950943320) (lf 105013292859412) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 88520954912905) (lf 94568940011548) (lf 846767993437601828) (lf 88520954912905)) (node (lf 106115557187741) (lf 7895963151853741735960) (lf 106115557187741) (lf 106115557187741)) (node (lf 1925283) (lf 7896071254737473241142) (lf 1925283) (lf 1925283)) (node (lf 2105591) (lf 1004411579695415334) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1204363) (lf 3326245) (lf 1062958370959122502) (lf 1204363)) (node (lf 15100813465) (lf 1135014320695902262) (lf 9002902918560800620594) (lf 15100813465)) (node (lf 15906513093) (lf 7084333436405832597532) (lf 15906513093) (lf 15906513093)) (node (lf 13429788193594314408036) (lf 138553498501216) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13624270987) (lf 3359063) (lf 666607514057605128) (lf 13624270987)) (node (lf 129205167055019) (lf 1080983768276009050) (lf 8560262142076933308496) (lf 129205167055019)) (node (lf 64327403610195) (lf 11274977320) (lf 64327403610195) (lf 64327403610195)) (node (lf 8255348851) (lf 1004413776705437704) (lf 8255348851) (lf 8255348851))) (node (node (lf 46730922074131) (lf 3539327) (lf 1062963868517138444) (lf 46730922074131)) (node (lf 11437512784544503480342) (lf 9150404794865009737744) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 138003407855771) (lf 131952938975316) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445854497302812360920) (lf 1004418175557320724) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 6107389979) (lf 783718705078321192) (lf 1062947375842476068) (lf 6107389979)) (node (lf 1564735) (lf 783709903683698712) (lf 1564735) (lf 1564735)) (node (lf 15906709733) (lf 864793388674187322) (lf 15906709733) (lf 15906709733)) (node (lf 8658067577) (lf 891817740988891178) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 10000343173) (lf 3277107) (lf 1044957722653294666) (lf 10000343173)) (node (lf 1315106069256880132) (lf 12885450816) (lf 7748569363040101335100) (lf 1315106069256880132)) (node (lf 131405532717199) (lf 8265006121918684200988) (lf 131405532717199) (lf 131405532717199)) (node (lf 16980484325) (lf 1008923970718318676) (lf 16980484325) (lf 16980484325))) (node (node (lf 3154239499) (lf 3473761) (lf 8560036922513145774088) (lf 3154239499)) (node (lf 96218744414351) (lf 7084234350616960499728) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311441748167) (lf 837765199745728558) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007157) (lf 81370235961356) (lf 2007157) (lf 2007157))) (node (node (lf 702645114753925252) (lf 10939924496) (lf 7748380189865518874644) (lf 702645114753925252)) (node (lf 2040001) (lf 113259361976336) (lf 2040001) (lf 2040001)) (node (lf 1827031) (lf 9150404811357684154414) (lf 1827031) (lf 1827031)) (node (lf 68727732084845) (lf 107764957872164) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10477894764999764770828) (lf 1080956280485314600) (lf 936857579513495588) (lf 10477894764999764770828)) (node (lf 581699) (lf 117657945423896) (lf 581699) (lf 581699)) (node (lf 15638257863) (lf 9298239979323086733370) (lf 15638257863) (lf 15638257863)) (node (lf 17249018049) (lf 1004418177570586674) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 11208351879) (lf 3440961) (lf 1062972121565462608) (lf 11208351879)) (node (lf 127005338427527) (lf 16107462768) (lf 7969930296323065118788) (lf 127005338427527)) (node (lf 12396716473473078771728) (lf 9150666010240467468316) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16175194287) (lf 9298240000213807661152) (lf 16175194287) (lf 16175194287))) (node (node (lf 1140973577) (lf 3309933) (lf 9002956938666584981512) (lf 1140973577)) (node (lf 7583834153) (lf 774711504548462608) (lf 7583834153) (lf 7583834153)) (node (lf 53332287348761) (lf 1080963977670688822) (lf 53332287348761) (lf 53332287348761)) (node (lf 8121147447) (lf 122608834625548) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429905047) (lf 878294296514854936) (lf 8707745989688981749780) (lf 14429905047)) (node (lf 102816351084699) (lf 8855446040869469945872) (lf 102816351084699) (lf 102816351084699)) (node (lf 942181) (lf 138550143057966) (lf 942181) (lf 942181)) (node (lf 17249050869) (lf 122610042732580) (lf 17249050869) (lf 17249050869))) (node (node (lf 1319067) (lf 119858311487578) (lf 1098997064119549988) (lf 1319067)) (node (lf 56630687948871) (lf 8855401009271242670104) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282196222757368004648) (lf 1080969471202066496) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3293449) (lf 909834889686761540) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 155655) (lf 3490077) (lf 909835989198389318) (lf 155655)) (node (lf 2214797329) (lf 1116999921649516590) (lf 8560262118987189125158) (lf 2214797329)) (node (lf 15772278987) (lf 837764099160358940) (lf 15772278987) (lf 15772278987)) (node (lf 16040960235) (lf 16643981396) (lf 16040960235) (lf 16040960235))) (node (node (lf 756683911430455428) (lf 3457359) (lf 1062977068226936936) (lf 756683911430455428)) (node (lf 128104447402121) (lf 131952334995540) (lf 9002983994349209714758) (lf 128104447402121)) (node (lf 102158438020455122562727954) (lf 100066832859176) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 132507192074449) (lf 122604673597448) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5570453523) (lf 3219847) (lf 1098976173398310924) (lf 5570453523)) (node (lf 2007219) (lf 95667175669776) (lf 2007219) (lf 2007219)) (node (lf 1794139) (lf 14362706006) (lf 1794139) (lf 1794139)) (node (lf 13872528070710125199448) (lf 1004393986301149204) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 119307280490633) (lf 837759151358033948) (lf 936839987327189028) (lf 119307280490633)) (node (lf 16980091067) (lf 819749700382408728) (lf 16980091067) (lf 16980091067)) (node (lf 8929278100447367282850) (lf 9298023804341949300790) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2056439) (lf 945860936248999974) (lf 2056439) (lf 2056439)))) (node (node (node (lf 7158066364012550996100) (lf 3260711) (lf 1099000917913403462) (lf 7158066364012550996100)) (node (lf 8265006124671490523280) (lf 102265520816186) (lf 9002947954557074407474) (lf 8265006124671490523280)) (node (lf 1695823) (lf 9150368772665060474908) (lf 1695823) (lf 1695823)) (node (lf 1639378441600868452) (lf 963883575726997582) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 909820593553129611) (lf 3539287) (lf 8559955857719852957704) (lf 909820593553129611)) (node (lf 8633913990596238000266) (lf 1080987068958376032) (lf 9003056057440805912656) (lf 8633913990596238000266)) (node (lf 64327135158293) (lf 131952670539816) (lf 64327135158293) (lf 64327135158293)) (node (lf 8255332403) (lf 945830694914506760) (lf 8255332403) (lf 8255332403))) (node (node (lf 83418980732527781374738436) (lf 878285499884830736) (lf 1062968266563715084) (lf 83418980732527781374738436)) (node (lf 9076653868811560468630) (lf 7600896307069098344464) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794205) (lf 1080981569856733270) (lf 1794205) (lf 1794205)) (node (lf 8389615675) (lf 1062954525352886292) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550643867) (lf 864783491727163427) (lf 909830483788398628) (lf 12550643867)) (node (lf 516143) (lf 7084369463003828371480) (lf 516143) (lf 516143)) (node (lf 15906676933) (lf 9298023806540972556346) (lf 15906676933) (lf 15906676933)) (node (lf 8658034801) (lf 1044940128319766570) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1105927) (lf 3424567) (lf 1098989367538212938) (lf 1105927)) (node (lf 30239724199943) (lf 1008911880586788928) (lf 9002947960054632546364) (lf 30239724199943)) (node (lf 8781650092566125297806) (lf 119857237147676) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9298240007368016167084) (lf 1080983764853276756) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9731956871) (lf 3162467) (lf 7674692286165279014920) (lf 9731956871)) (node (lf 855780147877691534) (lf 8264825971336519286800) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311441649815) (lf 95669055029294) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727597867093) (lf 14965571596) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3691192343) (lf 89619862028304) (lf 9002776801278559600660) (lf 3691192343)) (node (lf 12953395353) (lf 131951059927056) (lf 12953395353) (lf 12953395353)) (node (lf 12986944728738332016672) (lf 105564793733166) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 68727329366077) (lf 108858027065380) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12684861595) (lf 95669055676462) (lf 936859778536783908) (lf 12684861595)) (node (lf 1630403) (lf 136349643374616) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 117660629778496) (lf 16577781959) (lf 16577781959)) (node (lf 9482761497348356702400) (lf 1098983324385181746) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 13356032135) (lf 3178821) (lf 972892974609006674) (lf 13356032135)) (node (lf 8486322021408760414342) (lf 16913031292) (lf 7969939303522319876164) (lf 8486322021408760414342)) (node (lf 132506252353743) (lf 819749701456150568) (lf 132506252353743) (lf 132506252353743)) (node (lf 16040911023) (lf 14965792804) (lf 16040911023) (lf 16040911023))) (node (node (lf 5435957261) (lf 3457393) (lf 8707908112678497615880) (lf 5435957261)) (node (lf 1369155863667130408) (lf 8855193839290336739344) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 66526426865689) (lf 12483657786) (lf 66526426865689) (lf 66526426865689)) (node (lf 16712130803) (lf 114355585286156) (lf 16712130803) (lf 16712130803))) (node (node (lf 18143619751945) (lf 13087473688) (lf 7748569341049868779540) (lf 18143619751945)) (node (lf 9224227824150620029098) (lf 6198808653873847435288) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106994141370981130044981282) (lf 1080959575597416494) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 16980549869) (lf 129755190755364) (lf 16980549869) (lf 16980549869))) (node (node (lf 1826977) (lf 123156845822019) (lf 9002812839971183280166) (lf 1826977)) (node (lf 12027736546106338197510) (lf 8855446045267516456984) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 132506789388457) (lf 8855446067257749012544) (lf 132506789388457) (lf 132506789388457)) (node (lf 3293453) (lf 936856481008582724) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1138821) (lf 3440927) (lf 1004417079401119814) (lf 1138821)) (node (lf 6509830161) (lf 927841589735833654) (lf 7969840210036866383914) (lf 6509830161)) (node (lf 8634058124478159274122) (lf 94568469659676) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943819) (lf 131955757547606) (lf 16040943819) (lf 16040943819))) (node (node (lf 1138699) (lf 3244369) (lf 1099005867393450088) (lf 1138699)) (node (lf 10994736874783047434250) (lf 1008923975214694486) (lf 8707800062571324244042) (lf 10994736874783047434250)) (node (lf 133605092909203) (lf 8264979106917989695528) (lf 133605092909203) (lf 133605092909203)) (node (lf 141303419314385) (lf 860285394489851912) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14161191059) (lf 3441021) (lf 972880879511109644) (lf 14161191059)) (node (lf 2007229) (lf 8855220860888101011472) (lf 2007229) (lf 2007229)) (node (lf 12765696389844703002650) (lf 16644407416) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 17249018101) (lf 882786897200971796) (lf 17249018101) (lf 17249018101))) (node (node (lf 14563942553) (lf 107212853379100) (lf 1062940778772611108) (lf 14563942553)) (node (lf 16980123837) (lf 94568201224216) (lf 16980123837) (lf 16980123837)) (node (lf 7047258181) (lf 138550679928886) (lf 7047258181) (lf 7047258181)) (node (lf 2023663) (lf 1044940128051331110) (lf 2023663) (lf 2023663)))) (node (node (node (lf 2483101701) (lf 3195179) (lf 1004417079669555274) (lf 2483101701)) (node (lf 417827) (lf 1008908582051905594) (lf 9003074055346641010738) (lf 417827)) (node (lf 61028197556295) (lf 102265050841116) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980484331) (lf 1117005965339295822) (lf 16980484331) (lf 16980484331))) (node (node (lf 1206980094371930122) (lf 3359067) (lf 882780298319003656) (lf 1206980094371930122)) (node (lf 129754989961386) (lf 1135030264486920288) (lf 9003056058540317540434) (lf 129754989961386)) (node (lf 64327135043605) (lf 1008898681950863400) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662547) (lf 1044909887320743944) (lf 16443662547) (lf 16443662547))) (node (node (lf 10182981046451145187332) (lf 107213927612432) (lf 882786895388770324) (lf 10182981046451145187332)) (node (lf 2039991) (lf 105562780467216) (lf 2039991) (lf 2039991)) (node (lf 138553499271324) (lf 1117015864433901664) (lf 138553499271324) (lf 138553499271324)) (node (lf 16980598971) (lf 1099000914557960212) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550627467) (lf 11274616867) (lf 1062952873400696868) (lf 12550627467)) (node (lf 1564847) (lf 7600923333064909127704) (lf 1564847) (lf 1564847)) (node (lf 7449944167) (lf 136351925076026) (lf 7449944167) (lf 7449944167)) (node (lf 8657969217) (lf 882810542271004722) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2617368583) (lf 3391803) (lf 972891881539829840) (lf 2617368583)) (node (lf 88859811120685952419553314) (lf 13826023502) (lf 9002983988851651575868) (lf 88859811120685952419553314)) (node (lf 62128917192783) (lf 138548935098396) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449960527) (lf 1135039055815114836) (lf 7449960527) (lf 7449960527))) (node (node (lf 13892706443) (lf 3178857) (lf 7969876220142187741192) (lf 13892706443)) (node (lf 8781505959233624260750) (lf 774704907478597648) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798002144061571222) (lf 1135002775152721966) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712114419) (lf 105015306240012) (lf 16712114419) (lf 16712114419))) (node (node (lf 10268893331) (lf 981874338628845584) (lf 7969840197942238478356) (lf 10268893331)) (node (lf 33539064487979) (lf 9150512881256066826256) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101272273) (lf 9150449847353957941294) (lf 15101272273) (lf 15101272273)) (node (lf 14020102025499227553852) (lf 122609103093796) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 270359) (lf 107214867365946) (lf 972891874627551268) (lf 270359)) (node (lf 1459221260487139394) (lf 8855364980474223640600) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1908841) (lf 136352327729216) (lf 1908841) (lf 1908841)) (node (lf 3252619) (lf 1004411581171810364) (lf 3252619) (lf 3252619)))) (node (node (node (lf 22541666230281) (lf 3293509) (lf 1062964968028889170) (lf 22541666230281)) (node (lf 22542605918217) (lf 963883583041880142) (lf 8707836088069808390212) (lf 22542605918217)) (node (lf 15101206673) (lf 927836092513239080) (lf 15101206673) (lf 15101206673)) (node (lf 62129856946281) (lf 122608834625599) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 114909770817673) (lf 3228021) (lf 936830091722391564) (lf 114909770817673)) (node (lf 1466419) (lf 864785696119324688) (lf 1466419) (lf 1466419)) (node (lf 12691900403601495457816) (lf 1116994973712973882) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 16577880247) (lf 118753631862796) (lf 16577880247) (lf 16577880247))) (node (node (lf 10330573011789929414664) (lf 963877532842246168) (lf 8560235087493820203028) (lf 10330573011789929414664)) (node (lf 1548349) (lf 85772107743256) (lf 1548349) (lf 1548349)) (node (lf 1876163) (lf 9150593962542034059310) (lf 1876163) (lf 1876163)) (node (lf 1056887) (lf 134155384815652) (lf 1056887) (lf 1056887))) (node (node (lf 1826971) (lf 136352529481848) (lf 8560136018197622521894) (lf 1826971)) (node (lf 1035945575865442498) (lf 9298239960631389061144) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 9150666052579048063144) (lf 9298239982621621616704) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3277077) (lf 1004418178778546244) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138823) (lf 3195173) (lf 1044943978019749958) (lf 1138823)) (node (lf 12953329821) (lf 981891933365026870) (lf 9002956957358282653738) (lf 12953329821)) (node (lf 1663173) (lf 1116987276057837596) (lf 1663173) (lf 1663173)) (node (lf 15772246187) (lf 136354072559706) (lf 15772246187) (lf 15772246187))) (node (node (lf 2885804043) (lf 3162451) (lf 74769206706184) (lf 2885804043)) (node (lf 129204361732267) (lf 1080981571400237142) (lf 8707836091368343273546) (lf 129204361732267)) (node (lf 1089988771729391762) (lf 8265006128515753967656) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1153054011731837136) (lf 891817738707189768) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 14161240211) (lf 3383707) (lf 1098986069003108364) (lf 14161240211)) (node (lf 1499191) (lf 100065222246416) (lf 1499191) (lf 1499191)) (node (lf 14698569883) (lf 1080977171810222158) (lf 14698569883) (lf 14698569883)) (node (lf 141303956185305) (lf 909808494965243924) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1946378259) (lf 1080971123422527516) (lf 1062942977795899428) (lf 1946378259)) (node (lf 12684992669) (lf 1116987275789402136) (lf 12684992669) (lf 12684992669)) (node (lf 7315693605) (lf 9150666024534118629430) (lf 7315693605) (lf 7315693605)) (node (lf 1958079) (lf 1099000915765919782) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4630618117) (lf 3178801) (lf 972888576562495562) (lf 4630618117)) (node (lf 1315073083908046852) (lf 1135009371618508858) (lf 9002893916859104002108) (lf 1315073083908046852)) (node (lf 114912858300615) (lf 9150422815860589019164) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507057823917) (lf 9298140911126400680014) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1140973579) (lf 3318163) (lf 1062924286098178056) (lf 1140973579)) (node (lf 1433647) (lf 774702708455309328) (lf 9003074085033454960744) (lf 1433647)) (node (lf 65426915254355) (lf 8855446054063609479208) (lf 65426915254355) (lf 65426915254355)) (node (lf 16846315731) (lf 1062972116733624328) (lf 16846315731) (lf 16846315731))) (node (node (lf 86321931657349) (lf 837759150552727568) (lf 1044916484390027284) (lf 86321931657349)) (node (lf 16711606441) (lf 8265006115321614434320) (lf 16711606441) (lf 16711606441)) (node (lf 778327) (lf 1135043457082949752) (lf 778327) (lf 778327)) (node (lf 16846250171) (lf 122606955348004) (lf 16846250171) (lf 16846250171))) (node (node (lf 1286173) (lf 963877533915988008) (lf 972885277557686308) (lf 1286173)) (node (lf 17248559293) (lf 9150449835259330035736) (lf 17248559293) (lf 17248559293)) (node (lf 7986798663) (lf 8855419042361449857082) (lf 7986798663) (lf 7986798663)) (node (lf 17249050849) (lf 909832140035276850) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 9597689991) (lf 3277117) (lf 1044949469739343952) (lf 9597689991)) (node (lf 96218610196615) (lf 14631329882) (lf 9002902928456405270596) (lf 96218610196615)) (node (lf 1513271053890756686) (lf 8265105201110486532124) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7449731119) (lf 9150593984532266614870) (lf 7449731119) (lf 7449731119))) (node (node (lf 7600842263877932630150) (lf 3342697) (lf 8560226073697495678984) (lf 7600842263877932630150)) (node (lf 4362461201) (lf 85771570872336) (lf 4362461201) (lf 4362461201)) (node (lf 53332287348821) (lf 927841590339813430) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980549861) (lf 107758515421196) (lf 16980549861) (lf 16980549861))) (node (node (lf 12282159251) (lf 1080971122617221136) (lf 7674728321559367811092) (lf 12282159251)) (node (lf 94905178124558541550600218) (lf 1134986279256752144) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709622460577) (lf 119858445107246) (lf 123709622460577) (lf 123709622460577)) (node (lf 16980599021) (lf 115455096930340) (lf 16980599021) (lf 16980599021))) (node (node (lf 778267) (lf 1597612) (lf 972892974139195428) (lf 778267)) (node (lf 11953940565910645915652) (lf 1080947480969510936) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 66528037642281) (lf 9150512907644345892928) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178761) (lf 1044957721713770556) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9740061028098481635332) (lf 3227975) (lf 1044953867785855064) (lf 9740061028098481635332)) (node (lf 57727112241161) (lf 1008919579315667022) (lf 9003074065242245660740) (lf 57727112241161)) (node (lf 1728595) (lf 1116987276863143976) (lf 1728595) (lf 1728595)) (node (lf 7584194665) (lf 129755190755423) (lf 7584194665) (lf 7584194665))) (node (node (lf 114359947894926) (lf 3342711) (lf 103358119837708) (lf 114359947894926)) (node (lf 12550856883) (lf 963864887921655824) (lf 12550856883) (lf 12550856883)) (node (lf 136903762043033) (lf 105564659679296) (lf 136903762043033) (lf 136903762043033)) (node (lf 2039929) (lf 127558314950668) (lf 2039929) (lf 2039929))) (node (node (lf 119307280507029) (lf 1080971123154092056) (lf 9002983966861419020308) (lf 119307280507029)) (node (lf 68723839311901) (lf 774711505085333528) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892547) (lf 7084387493895012302902) (lf 1892547) (lf 1892547)) (node (lf 974959) (lf 860290894061338662) (lf 974959) (lf 974959))) (node (node (lf 1564815) (lf 878307492130979886) (lf 8560172046994641551398) (lf 1564815)) (node (lf 8486466157489704943750) (lf 7084306414808068325404) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117024664621449384) (lf 119860592590926) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3408153) (lf 1044942872669577284) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 286725) (lf 3375389) (lf 1098986074036666436) (lf 286725)) (node (lf 2214830097) (lf 963877534318641198) (lf 8560226090190170095654) (lf 2214830097)) (node (lf 12175328513094792527882) (lf 9297915703657241051164) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7315742763) (lf 14630469716) (lf 7315742763) (lf 7315742763))) (node (node (lf 92919001391241) (lf 3244363) (lf 1098997064119550015) (lf 92919001391241)) (node (lf 10920940888539839889416) (lf 119857706909780) (lf 9002956972751445442630) (lf 10920940888539839889416)) (node (lf 63228026183699) (lf 8264925063722461151272) (lf 63228026183699) (lf 63228026183699)) (node (lf 111225898279995991999184976) (lf 1004384089891045384) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 3422724115) (lf 3506553) (lf 129749620129804) (lf 3422724115)) (node (lf 8929061901273685835922) (lf 6715398548333900709904) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 136354006220952) (lf 1135012670757371968) (lf 136354006220952) (lf 136354006220952)) (node (lf 13872528070710259515480) (lf 81370236092436) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 10805780629) (lf 107213927710748) (lf 882796790993436708) (lf 10805780629)) (node (lf 139101174472891) (lf 8264898033328603856920) (lf 139101174472891) (lf 139101174472891)) (node (lf 1990851) (lf 8265006136212335362102) (lf 1990851) (lf 1990851)) (node (lf 2105583) (lf 909832139229970470) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1597579) (lf 3162407) (lf 1062972120894373958) (lf 1597579)) (node (lf 12953329809) (lf 13087752250) (lf 7674755359649806499890) (lf 12953329809)) (node (lf 1941713) (lf 95667980976156) (lf 1941713) (lf 1941713)) (node (lf 1639371844329750628) (lf 136355548954736) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 11476885643) (lf 3408215) (lf 6124985639985762959368) (lf 11476885643)) (node (lf 6862972516324592599178) (lf 1080983770423492698) (lf 8707836094666878156880) (lf 6862972516324592599178)) (node (lf 48933972369429) (lf 117659019165736) (lf 48933972369429) (lf 48933972369429)) (node (lf 7852679251) (lf 936853734980976648) (lf 7852679251) (lf 7852679251))) (node (node (lf 15944596496389) (lf 1597475) (lf 1098992666072973324) (lf 15944596496389)) (node (lf 12282388647) (lf 9297978747454954586128) (lf 12282388647) (lf 12282388647)) (node (lf 9224371956382669815962) (lf 136350985551956) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056315) (lf 1004421474092253204) (lf 2056315) (lf 2056315))) (node (node (lf 85232590957988797898440714) (lf 878297596123529256) (lf 1098976173398310948) (lf 85232590957988797898440714)) (node (lf 532543) (lf 8855220865286147522584) (lf 532543) (lf 532543)) (node (lf 16443580645) (lf 8265006138411358617658) (lf 16443580645) (lf 16443580645)) (node (lf 8658067569) (lf 936853737262678058) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13221568645) (lf 3309875) (lf 1062960569982378058) (lf 13221568645)) (node (lf 1368103) (lf 13087801408) (lf 7969930291925018607676) (lf 1368103)) (node (lf 131405532684431) (lf 8855301932278463594524) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104127590573) (lf 1080981565829988436) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3154239495) (lf 3490145) (lf 7674647250169005228040) (lf 3154239495)) (node (lf 131403384971431) (lf 83572547584016) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804250415315) (lf 864786797510000686) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727597867123) (lf 122605478772748) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1237015) (lf 13087408144) (lf 7969741118750436147220) (lf 1237015)) (node (lf 1384601) (lf 9664364560) (lf 1384601) (lf 1384601)) (node (lf 1827023) (lf 9297978763947629002798) (lf 1827023) (lf 1827023)) (node (lf 68727732084797) (lf 107758515421220) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10478020867438799962132) (lf 1080971124227833896) (lf 972886377069330468) (lf 10478020867438799962132)) (node (lf 614467) (lf 119856968712216) (lf 614467) (lf 614467)) (node (lf 15638257831) (lf 9298276008120105762874) (lf 15638257831) (lf 15638257831)) (node (lf 17248952545) (lf 1004421476105519154) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13355835527) (lf 3506497) (lf 1098992666072973375) (lf 13355835527)) (node (lf 6715398561535624495238) (lf 16107044931) (lf 8560226106682844512324) (lf 6715398561535624495238)) (node (lf 15101206735) (lf 9298239962830412316700) (lf 15101206735) (lf 15101206735)) (node (lf 16040943823) (lf 9298276029010826690656) (lf 16040943823) (lf 16040943823))) (node (node (lf 5435957263) (lf 3342701) (lf 8560262102494514708488) (lf 5435957263)) (node (lf 7583637521) (lf 6420223621556246741008) (lf 7583637521) (lf 7583637521)) (node (lf 66526426882073) (lf 1116992774689718326) (lf 66526426882073) (lf 66526426882073)) (node (lf 7986798647) (lf 111063492804620) (lf 7986798647) (lf 7986798647))) (node (node (lf 7896026202252887867526) (lf 878297595049787416) (lf 9002893894868871446548) (lf 7896026202252887867526)) (node (lf 138001260109995) (lf 9150666003643397701648) (lf 138001260109995) (lf 138001260109995)) (node (lf 876647) (lf 8855364992568851546158) (lf 876647) (lf 876647)) (node (lf 17249050861) (lf 127556167467044) (lf 17249050861) (lf 17249050861))) (node (node (lf 1319063) (lf 119859855065178) (lf 1062977062656868388) (lf 1319063)) (node (lf 47834057990151) (lf 9150548914451132366872) (lf 47834057990151) (lf 47834057990151)) (node (lf 136905372803303) (lf 1116998268757901376) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326217) (lf 909834883244310596) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 155659) (lf 3522845) (lf 909835982755938374) (lf 155659)) (node (lf 4362346521) (lf 837769597188259894) (lf 9002983976757023670310) (lf 4362346521)) (node (lf 13893197963) (lf 864785696924631068) (lf 13893197963) (lf 13893197963)) (node (lf 16846266603) (lf 16912449620) (lf 16846266603) (lf 16846266603))) (node (node (lf 756688309476966532) (lf 3490127) (lf 1062977062656868447) (lf 756688309476966532)) (node (lf 15637749897) (lf 131954482479188) (lf 9003074066341757288518) (lf 15637749897)) (node (lf 102158438020456222074355730) (lf 9297978760649094119464) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 141303419347177) (lf 860278797419986952) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10134659219) (lf 3375485) (lf 882808885621522444) (lf 10134659219)) (node (lf 12685041813) (lf 7600842263873569800208) (lf 12685041813) (lf 12685041813)) (node (lf 67626072694859) (lf 14631141466) (lf 67626072694859) (lf 67626072694859)) (node (lf 16712130805) (lf 1004396185324437524) (lf 16712130805) (lf 16712130805))) (node (node (lf 14563877013) (lf 13087506460) (lf 945847186716147748) (lf 14563877013)) (node (lf 139100906021037) (lf 837764098891923480) (lf 139100906021037) (lf 139100906021037)) (node (lf 1876069) (lf 12214501430) (lf 1876069) (lf 1876069)) (node (lf 2056431) (lf 1004418176765280294) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1089541) (lf 3309863) (lf 936859778536783935) (lf 1089541)) (node (lf 303139) (lf 107214866645050) (lf 9002956961756329164850) (lf 303139)) (node (lf 44535523139655) (lf 9297942725255005323292) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104396091627) (lf 981897974504915022) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9887580933094851559428) (lf 3211609) (lf 9002677715489687502856) (lf 9887580933094851559428)) (node (lf 8633913991695749628042) (lf 1117015863829921888) (lf 9003074071839315427408) (lf 8633913991695749628042)) (node (lf 64327403610181) (lf 136350717116456) (lf 64327403610181) (lf 64327403610181)) (node (lf 7718199347) (lf 1004418174752014344) (lf 7718199347) (lf 7718199347))) (node (node (lf 10182981046451145187346) (lf 756694357259911184) (lf 1098997064119549964) (lf 10182981046451145187346)) (node (lf 1581239) (lf 837748701165731856) (lf 1581239) (lf 1581239)) (node (lf 2072801) (lf 1117010366875762774) (lf 2072801) (lf 2072801)) (node (lf 8255135803) (lf 1062930883168428052) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698127515) (lf 864783498371137576) (lf 936852081955274788) (lf 14698127515)) (node (lf 1581247) (lf 7084387477402337886232) (lf 1581247) (lf 1581247)) (node (lf 16443547845) (lf 119859250413626) (lf 16443547845) (lf 16443547845)) (node (lf 8658034785) (lf 1044957720505810986) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1006706695) (lf 3506487) (lf 1099000918181838922) (lf 1006706695)) (node (lf 56628540203047) (lf 1080971125838446656) (lf 9002956967253887303740) (lf 56628540203047)) (node (lf 8781650092566125265038) (lf 123155772080156) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1957999) (lf 1080987063388209236) (lf 1957999) (lf 1957999))) (node (node (lf 11745239183) (lf 3228003) (lf 7748479262460251439112) (lf 11745239183)) (node (lf 1071961176664260774) (lf 8855121781696298680336) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804116164807) (lf 1008901985586118702) (lf 135804116164807) (lf 135804116164807)) (node (lf 13724936103172250681444) (lf 105014500835340) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5838675991) (lf 107212048072720) (lf 7748434233061047418900) (lf 5838675991)) (node (lf 16711688361) (lf 136349106503696) (lf 16711688361) (lf 16711688361)) (node (lf 12987084341976450662432) (lf 864786791604420654) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 14020102025499227619436) (lf 122608834625572) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10805813397) (lf 107214062059566) (lf 972888576092618788) (lf 10805813397)) (node (lf 1663171) (lf 138548666662936) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 119859653066816) (lf 16577781927) (lf 16577781927)) (node (lf 3162371) (lf 1099000916571226162) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1122313) (lf 3195205) (lf 1004421478253002834) (lf 1122313)) (node (lf 8486322024707295297670) (lf 113260637093966) (lf 8560235113882099269700) (lf 8486322024707295297670)) (node (lf 123709085573265) (lf 837764099965665320) (lf 123709085573265) (lf 123709085573265)) (node (lf 16040714415) (lf 122606687084582) (lf 16040714415) (lf 16040714415))) (node (node (lf 5435957257) (lf 3482023) (lf 9003056017858387312648) (lf 5435957257)) (node (lf 1369155862459121680) (lf 783720902826508304) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 66526963769369) (lf 102266124795962) (lf 66526963769369) (lf 66526963769369)) (node (lf 16712130791) (lf 115455096930316) (lf 16712130791) (lf 16712130791))) (node (node (lf 48929945329673) (lf 927848735823216664) (lf 7969930269934786052116) (lf 48929945329673)) (node (lf 9224227824150620029082) (lf 774704908015468568) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892581) (lf 1116988373153251374) (lf 1892581) (lf 1892581)) (node (lf 16980549821) (lf 129749620613156) (lf 16980549821) (lf 16980549821))) (node (node (lf 1269911) (lf 123158389948512) (lf 7231970444888118886438) (lf 1269911)) (node (lf 12027736550504384708614) (lf 9150593950447406153752) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136904835899561) (lf 9150593972437638709312) (lf 136904835899561) (lf 136904835899561)) (node (lf 3326221) (lf 1004417079266902084) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1204357) (lf 3490079) (lf 945864779774967878) (lf 1204357)) (node (lf 6510092321) (lf 927848737836482614) (lf 7969876238833885413418) (lf 6510092321)) (node (lf 14027415749) (lf 981879287236476956) (lf 14027415749) (lf 14027415749)) (node (lf 16040943787) (lf 136353804124246) (lf 16040943787) (lf 16040943787))) (node (node (lf 1006739467) (lf 3260753) (lf 1099008059235991647) (lf 1006739467)) (node (lf 10994736881380117200906) (lf 1008923977362178134) (lf 9002947967751213940810) (lf 10994736881380117200906)) (node (lf 133605361344659) (lf 9297996775047603634216) (lf 133605361344659) (lf 133605361344659)) (node (lf 9445818464107210014928) (lf 882810539452432392) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12013723795) (lf 3506557) (lf 936856480001851404) (lf 12013723795)) (node (lf 2007189) (lf 9150368766067990708240) (lf 2007189) (lf 2007189)) (node (lf 12765696389844702937114) (lf 16912842876) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 136905641238745) (lf 1004410478975811604) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14563877001) (lf 981874339434151964) (lf 1098969576328445988) (lf 14563877001)) (node (lf 106115557073053) (lf 963864888458526744) (lf 106115557073053) (lf 106115557073053)) (node (lf 7047258149) (lf 1080963973643927606) (lf 7047258149) (lf 7047258149)) (node (lf 2023647) (lf 1062954526560845862) (lf 2023647) (lf 2023647)))) (node (node (node (lf 4630585349) (lf 3244331) (lf 945866978798223434) (lf 4630585349)) (node (lf 1368227) (lf 1008913531397734458) (lf 7674728343549600366652) (lf 1368227)) (node (lf 100949364644900102929465414) (lf 837755298235498524) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906726061) (lf 8265105228598277226574) (lf 15906726061) (lf 15906726061))) (node (node (lf 1206980094170578948) (lf 3391835) (lf 936823494652755976) (lf 1206980094170578948)) (node (lf 15839109290) (lf 1117024662070427760) (lf 8707908156658962727000) (lf 15839109290)) (node (lf 12544182333624451366932) (lf 1116985074618368040) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16443662515) (lf 1044957718224109576) (lf 16443662515) (lf 16443662515))) (node (node (lf 86321931657363) (lf 878297594512916496) (lf 936830091722522644) (lf 86321931657363)) (node (lf 12953510057) (lf 7600923328666862616592) (lf 12953510057) (lf 12953510057)) (node (lf 1826911) (lf 1135030262943416416) (lf 1826911) (lf 1826911)) (node (lf 16846315739) (lf 105014500835364) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698111115) (lf 11275624488) (lf 1098981670956531748) (lf 14698111115)) (node (lf 1581121) (lf 7896071238244798824472) (lf 1581121) (lf 1581121)) (node (lf 7986815079) (lf 138550948364346) (lf 7986815079) (lf 7986815079)) (node (lf 8657838145) (lf 1004410480989077554) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4764852231) (lf 3440955) (lf 972891875097378896) (lf 4764852231)) (node (lf 88859811084653856798556166) (lf 1597524) (lf 8707908141265799938108) (lf 88859811084653856798556166)) (node (lf 53331750412305) (lf 8043708243428550230044) (lf 53331750412305) (lf 53331750412305)) (node (lf 7449960495) (lf 8265123247394833252438) (lf 7449960495) (lf 7449960495))) (node (node (lf 11745222791) (lf 3211625) (lf 9002893888271801679880) (lf 11745222791)) (node (lf 4362461225) (lf 6715317483540607893520) (lf 4362461225) (lf 4362461225)) (node (lf 9076798002144061472918) (lf 837769597792239670) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980549875) (lf 122607492284428) (lf 16980549875) (lf 16980549875))) (node (node (lf 10268893319) (lf 981891930814890000) (lf 9002857866071852417044) (lf 10268893319)) (node (lf 67624059232307) (lf 9298086833846011674640) (lf 67624059232307) (lf 67624059232307)) (node (lf 17248821465) (lf 9298023799943902789678) (lf 17248821465) (lf 17248821465)) (node (lf 14020102025498824900668) (lf 114362027737124) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 778273) (lf 105564660326464) (lf 1044949469739221028) (lf 778273)) (node (lf 1459212463387459588) (lf 9298086838244058185752) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 66528037642343) (lf 138551351017536) (lf 66528037642343) (lf 66528037642343)) (node (lf 3285391) (lf 909830485197799484) (lf 3285391) (lf 3285391)))) (node (node (node (lf 79790579942186610048679940) (lf 3342661) (lf 1062972121699680338) (lf 79790579942186610048679940)) (node (lf 57727112241189) (lf 981897979403911246) (lf 9002983993249698086980) (lf 57727112241189)) (node (lf 16174948497) (lf 94569274966056) (lf 16174948497) (lf 16174948497)) (node (lf 7584211049) (lf 115461539487826) (lf 7584211049) (lf 7584211049))) (node (node (lf 87970662170760) (lf 3277173) (lf 945837291111350284) (lf 87970662170760)) (node (lf 32439284424723) (lf 11543904272) (lf 32439284424723) (lf 32439284424723)) (node (lf 12691900407449987498008) (lf 1135009372222488634) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 16577781975) (lf 122610042732556) (lf 16577781975) (lf 16577781975))) (node (node (lf 10330573015638421454856) (lf 981891931351760920) (lf 9002956945263654748180) (lf 10330573015638421454856)) (node (lf 35738222026781) (lf 702645110390882328) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876131) (lf 9150666020136072118318) (lf 1876131) (lf 1876131)) (node (lf 1056863) (lf 860280998456541222) (lf 1056863) (lf 1056863))) (node (node (lf 1237135) (lf 138550009159804) (lf 7674728331454972461094) (lf 1237135)) (node (lf 963883583311200390) (lf 774711505353768988) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1080992019110461608) (lf 9298276011418640646208) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3293461) (lf 972885278027612228) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1204359) (lf 3227941) (lf 1044943972181205062) (lf 1204359)) (node (lf 15100813469) (lf 1008913531129298998) (lf 9002857882564526833714) (lf 15100813469)) (node (lf 15906463941) (lf 1135001674567352348) (lf 15906463941) (lf 15906463941)) (node (lf 1941613) (lf 138553095848026) (lf 1941613) (lf 1941613))) (node (node (lf 5033385995) (lf 3227987) (lf 846751500762972168) (lf 5033385995)) (node (lf 102815948431499) (lf 1117010366271782998) (lf 9002983996548232970314) (lf 102815948431499)) (node (lf 1089990970752647314) (lf 8855301938875533361192) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1153054011731804368) (lf 1004411577682149384) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 14161436819) (lf 3408255) (lf 936859778536783884) (lf 14161436819)) (node (lf 65424633258007) (lf 7600878292670588829712) (lf 65424633258007) (lf 65424633258007)) (node (lf 16846119115) (lf 1117005968829251662) (lf 16846119115) (lf 16846119115)) (node (lf 17249018089) (lf 1004413777510744084) (lf 17249018089) (lf 17249018089))) (node (node (lf 1946378251) (lf 1135014318951071772) (lf 936846584397053988) (lf 1946378251)) (node (lf 16980091053) (lf 1135001674298916888) (lf 16980091053) (lf 16980091053)) (node (lf 7852564549) (lf 9298239977124063477814) (lf 7852564549) (lf 7852564549)) (node (lf 1827007) (lf 1004400584847409194) (lf 1827007) (lf 1827007)))) (node (node (node (lf 2483200005) (lf 3244337) (lf 1004421477716131914) (lf 2483200005)) (node (lf 1315106069458231330) (lf 1135014320964337722) (lf 7674737350748855124028) (lf 1315106069458231330)) (node (lf 131405666967751) (lf 105563585773596) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980517101) (lf 9150593980134220103758) (lf 16980517101) (lf 16980517101))) (node (node (lf 1140973575) (lf 3375457) (lf 1098953083654012936) (lf 1140973575)) (node (lf 3154468903) (lf 6420151563962208682000) (lf 3154468903) (lf 3154468903)) (node (lf 65426780905495) (lf 9150593959243499175976) (lf 65426780905495) (lf 65426780905495)) (node (lf 16846315699) (lf 1098953083654496264) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537345173) (lf 878304191582781456) (lf 1062930883167944724) (lf 10537345173)) (node (lf 16711606425) (lf 8855301925681393827856) (lf 16711606425) (lf 16711606425)) (node (lf 778319) (lf 7084369475098456277038) (lf 778319) (lf 778319)) (node (lf 16846119099) (lf 122607492284452) (lf 16846119099) (lf 16846119099))) (node (node (lf 15944730714125) (lf 981891932425502760) (lf 1044942872669356068) (lf 15944730714125)) (node (lf 1153027620231151776) (lf 9298023787849274884120) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 6912794663) (lf 9150566947541339553850) (lf 6912794663) (lf 6912794663)) (node (lf 17249050817) (lf 1004413779524010034) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 10134560903) (lf 3350935) (lf 1044957723055947856) (lf 10134560903)) (node (lf 127005338443943) (lf 15033720928) (lf 7969903274725300846660) (lf 127005338443943)) (node (lf 1513262256791076880) (lf 8855419025868775440412) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16175194347) (lf 9298167937122211463254) (lf 16175194347) (lf 16175194347))) (node (node (lf 1187857) (lf 3178861) (lf 8707800026287440527368) (lf 1187857)) (node (lf 7583834159) (lf 702640712344371216) (lf 7583834159) (lf 7583834159)) (node (lf 66526426882133) (lf 100067101540406) (lf 66526426882133) (lf 66526426882133)) (node (lf 1135043461982863588) (lf 122608700391436) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14429642899) (lf 1116982327450206224) (lf 7748515297854340235284) (lf 14429642899)) (node (lf 103916399648939) (lf 8855401004873196158992) (lf 103916399648939) (lf 103916399648939)) (node (lf 9445746397715736690848) (lf 123156980039726) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 139105067180221) (lf 122609640030244) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 188431) (lf 11544059988) (lf 1098993765584617508) (lf 188431)) (node (lf 15369543813) (lf 1116976278525345816) (lf 15369543813) (lf 15369543813)) (node (lf 13282196226605860044900) (lf 9298086860234290741312) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3211529) (lf 891820491177246788) (lf 3211529) (lf 3211529)))) (node (node (node (lf 84122371432583) (lf 3293511) (lf 1044957723592818776) (lf 84122371432583)) (node (lf 2751766537) (lf 1080977171206242382) (lf 9002920943954426413126) (lf 2751766537)) (node (lf 50033618231379) (lf 1135001675372658728) (lf 50033618231379) (lf 50033618231379)) (node (lf 8657969261) (lf 105012487356424) (lf 8657969261) (lf 8657969261))) (node (node (lf 936836693155233928) (lf 3375481) (lf 107756703219724) (lf 936836693155233928)) (node (lf 16308953267) (lf 1008900884195442704) (lf 16308953267) (lf 16308953267)) (node (lf 136904298930329) (lf 963875884916981824) (lf 136904298930329) (lf 136904298930329)) (node (lf 66528440393833) (lf 129749620613132) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10268893321) (lf 1116982327987077144) (lf 9003056024455457079316) (lf 10268893321)) (node (lf 1423172670715281436) (lf 7084306412609045069848) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 1892515) (lf 8855274924974350483510) (lf 1892515) (lf 1892515)) (node (lf 974943) (lf 882810541465698342) (lf 974943) (lf 974943))) (node (node (lf 1826959) (lf 11678277678) (lf 9002893904764476096550) (lf 1826959)) (node (lf 1663051) (lf 92369446043676) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 123159127523406) (lf 1925227) (lf 1925227)) (node (lf 3424537) (lf 1044957722250641476) (lf 3424537) (lf 3424537)))))))
set_option maxRecDepth 524288 in
private def p34490 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x241441848ab909e2324455484d920a2132a04c6650d31501e14c836aa80b088407f54038da250061ed93ff90ea23e2905c10727b545168a2920aa7fb08741df53fb84460efa317c62f0c7216321fec06d0ba20ff29fcc0d701a600b21edc3c307b54fde2be802304d549b629c87b70a9d45ce3db84eb02524f7c9b193f2a2bf45cc25284b3095e457a8b9d173095a12a48b05173a2e612d4936449d87a212728fcd1f923f612d48a351f9896612bc8a15145a7ee451425a91f8a7ef12b42549142a7eb0ed406792f2a7e708241bb93f18342071a937c4b5095a49ba9f7c0cb040122d63d7853d27d211fc45a88b7123a244c45f88a7271e075426053ed8b4a17e2407c86b101d4fae57282e918f54fa60d2872f08fe14522a9c5390aa50f8602383e0a7cf15142a08500a7cb171c2fc4be389da13a426f8be2a7c7198432f858ca7c3230c481c90512054f7e29c820b0a9d4f768b39277094e49c29edc3c3008204c49c983da893b1b0424e53d98356074a9ebc7bb0c821dca905d14b241612ac8ff53d59e6a41ec255900aa49f455c92784ab2479127608f849ca7a70f3c30e858ca7a315f4011826c86df0ec41b74e5997ce396423f8e5ca79f045424f53cda7864f1a9e5c5450a8214129e4c307005a0a8c0da8370a78f018413653c58a86151424c53c38b9e172c3d053c185320db217cc23505f135561708d54a77f0f4408a849ca77b1cd41b753558f764d529ddc3d109394ee646d87e5917a1f929dbc045031a023a9dac3cd0b8a0fe292ed25d24c210bc93553b3846e171c134437187620dc29d8c61d01560ab29d7c21b01f90b4e1da82d2a75b16542f253ab95ce2ba416f8aeca7530b3c9d3c66d0cd216329d2c4bb09e90f5e1e183d6852f08cc04c8296a747139c2728e22a743358c6ea82dd169d4e7e3d38752a73b056c26a539b807a0f729ccc3b10d661adc1b643dd8b360f7243ac8bd10e94e5e084803f095a4c349cad30502611fde45e87f6a72721dc3fcc85f0ff14e462bc857b0e814b362e892cca71f13a42a7538d8f9608ac1df538b819e03f21cdc39b27131efc1df53878f560eea9c2c5390f66116c2a85383844e0efa9c0c3c30b360f62970c59925c14dfe2ce860704660264122829525ca206a9bec6a90966041c09882f926f704043f85379879a151c2a283fca6bf08a49af455f8f96157a9bbc7110e3e1e82420c0a105290406485884081f704040f480faa6eb0b6c1728b0a8abf1504115855ea6e74dcc2d0859d24f94dce8e0859923854dc69b792690b3e4aba9b7c5990b3649aa9b6c11f09410c8e1d58322a6d700dc1ec807926d31f7c4375367806e0f629b2c327259920ee48e883aa6c72304404c91310114d8627792f08e631ccc398858ca6bf033c07f426b846e09aa966c23725994d761138100a6b7068c28b444d8a8e036c226535990ce231e46488c6a6af0e643b953558cbe1e829a9c54307621cfc3d05351819e4d3e11380f6a69b12d408381328487165c121534b8b7e016c1f75349814e15fc2be8579055e06c4016534784ea4d16961934380f64d0640e87df921a1f7a99fc6650d394cf6029816900f94cee17085e2a67319f43115337a63e207a99ac8a5123a1fea999c2832585238e01880eb01651f563ea88e30c4d4cc63e8886ca65f15d42b783f8a62b4c5440f532d81be022a122c22f00760912995c67b265318143135327845e09123fac6070c4d1f5e43987d70fea04ca992c3d9264718ac990c871263f23ec471531d84f631ca98dc67d0bc54c6614092c2a62f1f5c47b86d29107220c485886ca62b1f5447182418cfa189a0c2c03d0466168c120417b830a05ec10053138b3e010425a83dca6231a3c34487a0a61f12b40848132a61b1684122530b8df6059426a53098416078c2a78811123a22fa983c133260b2084981c8e90fe94c0605b92ff9106242c3f452fd829e1b8c0bb92fb8e164be640088c9120d4bde23492f58cc61a72979c66505a54bc61d5814d0dca0c94049c70b1096247447f40918126004c04846a18a82157a316c5c705160ca4034826c8c5318b42b186288d371a6c3c386a0a5df181431552ed8ace178a087c111021e0802975c5a90b5a479a226c66f08994ba61da82d0a5cf151c3378450913f0024001889ea5af151c226487f917a21fa419d2d7106521e648588828fa31f4443c52e5921620ca971c87b11094b863a6862aa5bf056c10048a18fae228296ec0090002235e2dc83ec8fa71f4c46b48458fae211243dc7d310f5227e30284069087221c47d889e905320a44868842a5b718ac96cc88325af242c46f52d5921a20a2969c5a70b52470a166c3b5059920d6414890d10694b4689a83132351209e4858826906f0f2c1f0416191f620da0aec15f02c600b20abc16102ba00b20aac15702aa00b21dfc3af077d4b3e34e85a50d3d4b36036826ca597150c234840b08990e161c2821d077d4b26429891d121d4b1e040808500592f9e27584e909ba2f9a962c237004615f413752c3845e09024aec95d149e250c17089fc92bb4b0c50582dd12b9495e340868524ad4b0e16f82e9126d4b0603280690401398616f82e9162d396672c84e909be395a72cce6109ba396284ec3c309620f5a84dd09d213600c401a90f0a1374274852803b213542760198039007e427295fc2170775) (ReplayFast.packedGroup 6 0x1a72a54c20b09d604a4a5493dea96b06e41b754b3916e2302a58c80d10cd52bea3583daa6eb1f1c9ba548f8f76190499f548da91e0a641df81e503d25232452c8a5117e154a0d5c7c9270506a60d481ab258d521e0d09486a95b06a40d5802ca90f0deca4354ab829a05da9c4c227271152a6a088178a94f1fbc47354a58de61e82a51c73906de1aee35d87a0a9430874a4fc7c9077d52762f2949b8fa62072a4cc78705a5525e4339495918e154aa49c73d06e1196e1bd865aa9231ea42a853fb8f7e4feaa47c2990f061e1c1b881f128b55236a2d948b8f1e0dc2a44c1a1290f1cb41ae54858c260aa2a41c5af106d4b7e2a292dea9031f2434f547f8eaa51f647b8862a8f7217c4685435919e22a426141db8176076ca1a54798aa650440bb54778fa62382a3ac06f048e0a42a39c2cd05a619a415654718b4651be02183d528db4b0ca35c82510ed50a61dd942902ed51a639f8526a8cf04a40b954658c7a1632a31c6430d35196e39681a107521ea41058539117e2304429880911ee0d741ad81c703921d543a9934d0132181c35481070c4e237c972810110320a5417c86e70cb62332a30c08728bf088407b545d819e516e14c92e8a8b3105421554578eaa51564078918a8a70694397835c8a2f069428b5451855e0adaa27c293056d513606793aea89707a40fb8198a893018413553cda79a1542a23c5c704d551160a78176a887194421c5441895a498aa1fc59d283250f699b862aa877102c22654398252071aa1bc79509ad200e40188baa86b0d7414992e8a867033c9745363a6c60722a18c0cf284150be9ac8550a85b169c2fc48f190d223c2a15c179038e1ff640487fca85320044335427a7520232a12c1a30e5611fc28a5423819e0a64a10c66525d1507e33792e8a83b171c9e3540788ea1a82450c8a110e54fa63958514a7bb23dc46953cd8eaa4f2647b88c0a783233445f53a980ba017c100539783c623429c7c663089d4e1e2cf940291f71cac47d537d8f52153a9bac643267d4dae0209402a6cf1994167535b90b6232a9aac7ff02ed4d363a985990ea94d1e11d93c8a61314e4984532587864c92168c23705a122d637188b49cb32f8c72c530d876a4ea297ec23727994afe11a937ca13b0f0c9b54925806a4d1a491c4e725f924868af93dc923f1ebc9c7491d8762501a48dc53b27d11cce399935492270ed49e0491185ce4dd2486c3a7270d242e117939687bb0f0c1ee490587864d9a420c60b108123f63e4869c91f714ec9ad48d7878a235a477c03f261923262d09326848708bc12148bd80824d3211ec22f04790a5611982948aa314e42a843e9878a0fa21f7c3c507dd0c961d5832484b308c412c42558462095212bc23104ad094e1188252880f0f1c203432187560c82161c3ad058508fe117823e85f708d417d488f874e4afa1ddc3a707750f661e183d890d7010484e43d587860f52245c3c909150fae1e283ea87db0f141f643f1878a0fc2244c3c90911123e1e4848e8a2f14ec28b44398a7e10e2408c86b102121a6435886890b721ac42d485190d62142401c86b1005078e46481e2901b2324406485f9192223a400c8c91001004642f8010904b217c41247ef90be1fba3f3c85f0fcd212642f88488fb322f43ec48b3917a22ca44cc8bd11311fb645e87ec91db23bc476488d91de2232451c905114522a648288a891ef244c48848b7922622da42ac91310a9233648e88cc8fb724743ed48a5923a2292445c91d1115214e48e88529097247442548e991d223da458c8e911612176474885c912b23ec44a488791f6221a41fc8fb107d1fae47d87ea915f24344574893921a224a40cc90b10311f3e48587ce913b242c44e4781924a1e02469c91f0f0123464918780919f24843c048cd92361e02375c8fd0dd515b6467856c903323342b6481791a615b240ac8d10ad9078e40b81e2902320640f14805902a078a3edc81103c5069e40281a680231f6c00847d98fb200423e7c7cf00210d6e1d4835a86bb0ea41ae45158a761452260c53d0981130e29e84c2886f14fc21b443b8a7e10ea202c3c7080910261e3840888070f1c201448d879212322a7c5390a9d152e29c854a8a9b14e42a6526d842e49b21f0c3cb07c14f1e11b93c6a73b15149ce53d384724f4a9dec3b127794f3e1e893cea6cb17449b25385842a4e12a0dc22727154db6360936ca6270f0c98954198b3a0912997c063265d4d2e1e2934aa5e70ed497953d18b5220da167c3b5059d0b561da82d488a3151c22842a784720a9a155c23905550aa611c82a8882b0f3c20a444b8a8e112a224c5470891113e2a3844e865b0ecc196449987a212621b9c3b106e50db61d8836c86d70ec41b5426d846e09b2134c23704d109be11b826e855b08e415644a187a2128224dc3d10935099e11b826687f70f341fd44d98a8a136226bc54509ad13562a284d4870b0ec41c2430784760c1a157c239055d0fe61e683f887eb0f341fa43f7879a0fda24fc3d1093d13462a284d089a7151426952cb8cc64b2a293c5430a4d0ff61e683fca78b0f449e253b184724ec22c5c58b27a10e6e10e839aa6171514985462d846e18b2a0bc6650d3d505607f806504d5504e0b9941191861ffe48287fe85a3099c13685cb05a1204e40981e2a81f01041ed540d8266502e9c983da9063)) (q (ReplayFast.packedGroup 6 0x3e640628f951e6e165c0958271047e207c98f83131efa23d47cb86250e9a4ce247ac0c51e1604ac1a383b1076a184c14882af1d9e011404a802511ea06f40a248f59e6e00ec0628f950b2e04ac138823f0d9f208c3f680b685e73cdc0628f950b2e04ac138823f104223a441187ed1e160d2418b8f9911ea0c2c7bc83131efa0ec41da83af1b561b3c1aa837b0e9a3ddc7cb8613149104ae78583171f3223d41858f7906263df479b80c51f2a165c1d883b5075e04ac179823f2aee3244411882106aa1fb44748f770d9e184c1bd8a49855e3b3c04a803b016d0bce0628f9505023cda099c82111d21b3a095c3171f320ecc1d786fd0e060d440c78f90818b3cdc062859d1f2e168c063c4291efd031679b82f3007e4c9c411957b1f323a3c062812b1e6e00fc993881f263e1db47cb86250c5503163fb95711e6e00fc1178e7107620e941d983b5075e04c409982051bd236946a78d8314921b640d0814d1bce51cc42781e3018e03143ec4e8faaf63e6479b82f3007e4c9c41187f72ae20ec41d78743025604cc18a8f7d06f63682095d57b1f323cdc179803f264e208c3fb95711f1a3e44747957d02553e36179957b1f323e347bf85a71e6e00fc99388230fda0ec41da87170dbe20dc2c08015055e3b3cabe95731eed3e362d384b109563e447c687172aff1ad436f4e8f82de12c474795591efd55f676782f303820c547be557b9e6e0bcc01f9327104621d43f693132af63dfa47ac6a911ea3de2abdc423083a3b3c7c58f872ab2026c4718e8eaae304240838f8d1ef20ec41d994d7823e1b0418348f587620ecc35186a7060e047c7c642f39e160c4c179830b1ef11e4e02493d08c4b181cab88f7685e73cdca6b8f970b3a3df417987930f160ecc1da83af062e0a3c0c58f990ee655dc1a886a90e9a1bf46838d570d9e0ad416d88f52ae24c7c31254d79e6e0ec41da94d70c263b3c157803b012a55f441187ed2af555f679b93270b420c5c7cc557b9e6e00ec05980ed084e3e2aab0d56f0165535e7be82b307620ebc67594852ac10bce79b8e8f006a3df473883b103fa0e940f583b3076a0ebc13f823d103e20fc76780f701d22ba45948b1b16160bcc1ab8653068e0d245628b410dca51cc3d694d6aaef3e5c7be87930f160ebcabb8f98a90b0ec41da9484aaf311dc07e55778ee61d3465055758b220902ab9c099016d55c61d883b50bfe181415780ab1f0d55be3f5881eaadb0124a41530582624c14121556b8b72014c1f7556982624c1496155678b724eb29dfc4c5277d5596357810d0915558e99386d111d22082ab0c3551eed557e0248836aabb16bc1f0555b8d521b42455c8ab098555662d483e0aaaf0ecc1da955580c2099aa9fc46d2a7d4e3e238938eaa53139ca94555387521cb4466555183d207c40e9554f90962182aa6c8690f01552eaa5954d1bfe11645a5554d88b611545a2554b969a380422b8e20aa9308e411b82ce8d7f125426c46bb8d7e1aeaaa3c72d0ea9530e01693f92985551601f823caa874ba4169829d04be1632aa0c22908f254fe3e386a0aa7b07bc293553b8f0a1e5434c54e5842a030ca728552aa734d0496154db8f52536aa9bc0cb019a00b2a9ac08300fe00b2a99c1a10e5a0d6aa98c6f9065954be1cb83beaa5b1ba40a98324aa570dec6795529829e1b8c2605527909a215aa92c85511a5548e4128816aa430bd4362831aaa3f43b413f91e68bfb06841bd85fca8af0deca2b45fd8bfa52223bec8c3118a240c476870b0efa1a1a428c55328e62144465551d86020dba701ce231c06389a9b1d3630a9d1f161a087c4aa2f11ac1fc5473829a1b9419247c58f8a506ca3987cb077a545c688551b979254669d18e12aa07540c5e65517884e0aea3e2d41b26a251cc1a187c4aa235444653550b82ca13623e2c7c500de114c1de832f084e542aa3cc21128f1545639593ccaa2708440bb550b8576542aa88c4e309ca2f32a87c6e30e0d54360a6814f19c1542e68a8b9319b604760a695048233047408c8200aa1313ac706550389d22f0aa39c227019e4d44a8183bf07020e441a1832f28e60b4c03093c70af20ab400a808ea8e7033c16394732a0f005400e808eaa0b1ebc10884ef28f136f6396872b1b79540e97482cd0cda0d0419793c6aa030e549c454ff851617e2a7ec1ad0716074aa7dc3b1035a0802a7cc1ad06e153de3e492f6a9eb1e0c39c873d259e1632701c4551c0553ce33780db089d533e0a994cea9e3215443154cb8c260aaa405c2ab014603f228bc72f0a2d17f6a6581c88bf717ec2b785fc84c3035c13082d2838706841d482071016070c07180e902e320143ff81709017202c40387ff0fb603940b854d18cde5342a77c2cd03ee0cb2a76c61b055953ae0bb94e99002213aa73d4cb038d539621c888d911a2312a6ec21129b9538e0b284d6a9c3056c26b54df85ce31f2a6ec4eb29b7153c9e48752a9b30c8ca6bc8510f014f363d493cca9ab4fe416954d38c9e076aa68c0db05a5533e3748322a99b11349d8941ea997203442c545783421cb4a2b81c8a9931ffc40254c78b2a0f62a62d4550ea5530e14d92e890731fdc41c54c18ba201b41fd548d87065232a0fc0db283d52fe05994bd8fde21daa51c7d310dd49561d894a2a2ab49548aa84b5247152ee9e4854ea97307c407f54b78c82) (q (ReplayFast.packedGroup 6 0x3ee474e88dd1f493a5607080c507620ecc1da85790b0209bc00f8061060e3a52769c8d71d12165c11f8b53903a1f4c1d248dd855e01840128f98915b235c7448597018a3df46b388dd2ae22d4c7698607115a3e92769ce890cf6235c2cb8ed296a7359c46e95711f4e181c5a948dd91ae3a242cb80c51efa2374809900d0cf61814769c23f1bb74cdc31348dd91ae3a242cb8ddb115b22b446e8e93904a08fa6edd0310c0a2d4e74488d70b2e4c5411f40e19eae235c7448597018a3df40708d6725862d4c40f931f2aea181c3028fa52ae240326b3ce890502235a5a9ce890b7203847ab88d70b2e4b0c40e87d3263522b62dc810b8cf6178a070c10b018a3df481180e11eae235c744859705024b0c40e87d3074a108c83043a58b723eb2085c0e11d1256a40628f7d0f3a07f43c581eb076a0ebc212841f089e03f434f810b1dc23bac7738f7f0d0a10bc6ed82dd1acd042e062957d0f3a56a43c580e1084a1a7c0fe81eb01fa107c7ab88d71d12165c0628f7d07620ed45a9828301d24b0c41187ed2af602cc08580952b31042e7ab88d71d12165c0628f7d1da63e947498fa700a60a0c075934481c33d5c46b8e890b2e08bc0628f7d074a410403782832586206c411881d0fa21f9443a87d31eda39cc7ef8edb1d420f142dc807d2b420fbc03d85e5041a053c3e780e10216043440888ad2a5141067ab901d91ae3a242cb93271eae235c7448597104621d41ec80c52afa3a5a7d6c6850bc53d5e46b803500763d5c0624ef991ae00ec0218edb018a3a2446b80352ae600ec0008f7d084a107c7708eeb1df23b9a73fc8d7006a00ec73f4f57aafa39fa77cc42f07d93a26062957d1d113ace01a8f569d1356a47598ef91d1242347d6856320393eb6ad48ef91d12423446b8eb3006a4b742ff905b1f5a182c820841f1ff64c9ca358f6ca0b7235c01a83b1076a0abc04a827f01d25584961501dab5203147be901d00a61584aca8425083e416c820842f013656cc1f652ddab523a248468ef911ae3acc01a93272b5203147be901d1036208c43c88751eda3fec212841f20b64104217809b080d3db646b803507b13a26ad48ef911ae3acc01a859d1d12410404d8f6d10461fb443a88e320b6108c1ec8ffa9edb506446b4e89ab52235c77c859d1d6600d4ab88fad1d123d5e13f92c29d13026441187ed01d202ca46bc0c51d120ecc1da806104de235c764803d1e8a15bc1f04e8991ae3a240188ec89ea310bc44f92e325b93d2e0628f7d1d3a3e9407495710166026c8064f3b8b72178a46bcf572b521e743c583b5075e3d9c7648f6d0b22235c79d8607056e1a6433e8cd11a06189c16e959f11c9235ead48f670cfa235c13895a91ece03147be8f4b2ae23d4430285910b72178ca3b8626ab571fa443c8406ab3f1fb4abd4ea19d2e014c7ef4b5383fa1e742278e9d1d4e3a8434280ed085e2d4a7abd5ab2b5203147be879d03fa1e2c0f58f671e963d147648425083e113c7ab8f51085e4eae34f80fd0d0a03b45a948d7ab5656a40628f7d07620ecc1da826704d2013400e8579055e3d9c7a58f3b1e8a3b2404c93ab084a107c7ab8f51085e182c46b53ab818a56a4aab8e891ece1e740fe878b03d6567c07b86992755235e46b95b3a5c6101a9d5c3b5075e0a149d555ab818a55f4ad555b185c20ba46a655af85c20ba45d055ad99320b7464255ab87a656a40628f7d2b2a3d9c7a58e8900a60a1448288770fce567c03d55a9818a0ecc1da828b2765569e0848130ab4b0ec41da959aab471c5c2f955a18132026c7d095711fc9567e0748ec8ab3b00dc1ed936900f5566e15d82b32b33184c157437f86fe4b0a767c0532b050a9e1d883b3076a0aa476782a6ab2f1f9403e5595ab2a165c2ca8f44ab2b3fec2d18f66ab2731ac16e8c70ab230ec41d98113060d563e022818d011556360a7950f2b174be40b9558985d20b846a755878b561db436f5585896a482aab3c0432ace4b0a03ec05300f9560e074807aab0308fca4d85e0aacf20743e99566aafb0a24aab557b813202caabbc7d30bc555ce7be83b3076a16cc2dc826f00c23a72ab8c3b1076a52be30e80ab055d527601a8242a92b526c2f153058c16101a427d495109d3e66137857b060d3e5e2778e569f0f164c7c34f958b2e52741214f918a7e03240f14f8b820e4c127c3c6a902553dfe3ce878b08a61a7c0fe844f1df23b84773842f0d0a2d4a7bec3b3076a3cde2e8806d04dd3b3e2bc801d04dd189607680b2818b03147c58f371efa3dfc214841d1f2e3e1c767859d0c4a00eca0c809b1f1b206c411881f10f21fb498f8407016611643134f7d9e6e3de62d1804310b903160628f370846109c20c8f7f1f2e3b3c7c385a300861894a0c809b1046207c3f6931f01660ba431346cf81361b3a7bbd4af264d3c2e2dc83e89d1f19ec3134e71898a360e03183fa91eb026c05b40c78aaa140a062c0c511ea031a062cf9711ea03147bf412b8e0612cc36840c58c4a3cdc0628f950b2e04ac01f9327103e4c7c21186270cf63e2a47acf37018a3e542cb812b007e2176993837f90460bce43a83d882573cdc0628f950b2e3c2c189831706163df47cc8f79025609c41a3823f10422174179870306fe0d5447a8f7686ff0ec41d983af1afa2ebc1bf9473029a0814524c84f100205ca47acf0b062e) (ReplayFast.packedGroup 6 0x39ee24d93c51c9b005c2b988368fc31f84726907f1cb31c6c9f34e4d8b5e0154acc81fb03da136c25d902117e2557c0cc4bf18a8a151c9ca4ba588aa3932096cefd21222e940964bdbaabe3caa5d2ce59174a3cac3b680390a82150c29a959f037a2f6c09a4ba58eda2fc402a412da1224254096950b20e61a9c02a85410a8610a47ff803d0b3e12a41ed887311d21b4c3a195a8825b42547958039174a41cc096930310e639ea096c1091d7200e42a08543025a41040de8fdd0ee214d25d2ceb90a8a150c24d810308522e9275cc4b51cb139ee9898e5988523ffa5ebc5450a862f5c83985471cb21054012849a9cb32f5c839858127892f5e77e8be91f5e01545eb8f2b084242443038f6b0b3a00ec5f88743083a4c947ff4bf18a82150cad44be98a86151c30ec0ab0c3a10525ebcbd7084242425edd30310e60f5a5ebcbd717b610747ff4bdb807204241e484ab2b6e4e6a5ebc5410a8606f40e08fdd17ae42545ecc76f0a692f5e01c8109095a10745d2cba51ffd2f460208ba59eda4c4a02ac05520fe12f62a085450a0501565eb87e100aa56645ec872b17ae1b142a085430e8614d473d879b03fe15140f681f50a6e151c25d84bd20420ff423f8bdb17a21ea45f481d306ea1d4c48788cd0cba0b4c5d24be9862e2f5a5ecc5410a862fa426e8bd897af136c3c4879728fa1c947958bd717ab542c8394b7790ee209475c8f6a80ab0154848879b0f12151c5bb84530d2e2fc43408bd497e315045e4845517952dde5bb8f2b00aa424482f84190846411477e8fff0072166cacf83db10e24c7c9774beb88463ffa5f0c9030e152dde02a95990a86542c8398b7717d611fc5f04b77aa1641cc5eb86d916ed2f5eacc85410a8a150c282907f1cb22fc25bbc7910f120c4c3b9405596ee10a45eb8fff1dfa1db401e950b212a41cc2cf86a7095201525bbcb771e5551f684a95990f1215043cb907f0e4a12cc5f8cbdf09c62f6a5bbc4291ffe3bf45eb85330ee2567c7ee81c116ed2f5e213905f03fe15040f6854717ae2fc422b80fd15a51d46a3e8750ab7715142a194a29edb3db443b55a9827e14d2accd5990f361e24ad495b9884e1a62adbd393025922be457886eab5356a4acc55b588ee1a7aad4c79b0f121a7aacfc4b5095642543f0d57320e501e603c80b10fd61f82accd5990a8a38541a1959ea97b0f74a5e8fc8ab3f15141a3959f05ca329aacfc5451b994276028909cab3315145e255958c861a62a8cc6fd0a8215142779518ab2301840475583894655f6778950b8a8a150ca8555738d6a4f12a85c115093553667788ed729470f449b65477863a0be2a00cee507fa3b429cac06307ed1d5e3d48756a6f71cfc0dc8370915b18142cd88ac8d5b1ab439682faa64314e4366891f27c21c1a98dc38d27794c5608386a902624dec17d5307a946178a971c285263504ae2c9812aa5bb016c12b52db8bee17e43319376a5ab171c7bf465784ae096432b86e529b14236a0c8f8d813618147c65061904a506282dc48b001a0fba820c1c1261d40c60e09307264d408e155857904d54076a4d92c287430e8415d5013857a403615b82bb07120aba7e4c09b01653f062858fb90f821e827dec1af0a4d3ee628586f10a053e9e2dd805104ad3e6604d8f989f4b16e402983ec9f33181420342978c0e0a5a7bfc32704d93df639a87729eef16e42f24ee79dce4b0a7b6c7f902613d5e9ca94189e971b743b94f2d815202ac1b84ef98df6542a775c09b0c0a4b6c2034565821a0bec2b293269dcf4b5440e4ee18a324f3a76ac37b0da53b4e2d086a92586237617c85658202206a12ac8dd10364b0c2b2856105f220a412a48dd904e040446e4d679ace3e82764c7db10c13b0e2d18eb980864c9a753c5a300863dda750cf9111a13a767648f791db521762d1885c9d2b0d1c2854e938b46010c1ec4e898c0e18aa73fc8691211205e17d8849102d359e15f80c4813b0df467b4055a8021b4a008c231013a01540084b538b021b7a46ec2550ad20be246bc82704ad22b61ed93210c4d200e13992c281c3200c0bb40c591ae3a242cb8d6701c200d445680c50486208c43a8f6d1db5031645688d701c200d40378d671d12165c0628f7d0486208c3f288751eda3a84ac148ad9ace108c45640e1818a0ecc1da80e111ba2d4cac8857b04de018473f4b5391ae00ec01f8ec291bb359c4568423203903866b380e111ae3a242cb88dd16a60dfc7da4b5391ba03846b388ad11ae3a242cb8425082e4b0c7e48fbd103e19f430287d491bb038446b803b1da922b645688d71d12165c46e9061047e206c41187d110ea3be421483d91fd5237646e88ad11ae3a242cb8e9516a600d4961881b104620743e887e50fa63a725a9c8ad11ae3a242cb8b53007e3a9c77c8e9311013a9e07080c507660ed47e48eb91e5a0184ac8857b04dd2d4e74488ad11ba3a5446b859716a64b0a74ac8d71d12165c0628f7d204608fc40d8823103a1f443f687d31df23a54ab98fac9d2b03147be8ee101d655ea46ec8d71d12165c0628f7d11ba01bc01a92c31036208c40e87d10fca1fb43e98e951d3a3d2c7704e9d8b72014c2f1807b08b20fb274ac8d7006a03147be901300a601ec0748eea91bb038406283b107660ed474a8e9d1da63f0475388dd1f4d3a7674a80e1018a3df41d883b3076a)))) (q (q (ReplayFast.packedGroup 6 0x129471a90050846394c34290649c6b1c0c2c9940291c702c4214865711c63d22698c10d05f5238e02a85932a163d7c7aa84a90136109c1ed88e31eb534b62178ba495171e243cd84270d3d195e4708f7100aa2a645458657209d2a2e5458a9988523d22545c09b00aa165432b842720d60f64471c0ed297d195e2ca8e150cad238605880550f361e2430f869911c6542c7aa8a8b0cfa2382545c6050b2215042a3824111ca1fb47e480df01da11ec82848e18c3e15142a18f7511c20aec6928d2d08fe34c2471c0b11eaa01542c8950b1c6a2a2c30f950b0846238a545c60501360f1c3cd87890c3e1a6402a85910a8a0f647fa8fdd0d4e19f412088df10f220642048a8b08fe2a6271ac605013615042a1887710e21fbc71a4beb97d621ba78dc59120d63cac5ebd32b085e237c43c8f9891c701542c8879b0f123d6c34b932b11c62f5c46f88791f3210bc5f88f4e9cd715042a18823103e1fb471ad31f016e18ac700c1bd0e8614d2085c0552a1640e4411887502163a940228e0129063fa2700c3c92736128c71a903e821720743e9882310ea41142c88283021640d421189051fd12f662dd805104fa095a5afcb5b16c211fc5af48e38136164499594a711c52f5e2c885410a8a3a947578eab0136181433d932b11be239443c87ed1f3210247e484571c9e11fc72d48e183a215042a18bd8902b184c15646578a82150c3b68535037a02dc04d8f548c4716ec2dc80f99e720ff47a740b19e3e02c407c8f21085e3c8402a879b03fe1e240f68547275503e607c8f17007a01542ca83d910e24c7c2138f310c0a0902243c5410a8a0fbe0cb850881f3108c07c415191be23843e887d307de138c2ef40f980aa1e6c3c485471e4210bc2148f310d2e19ec70040b19e3e015478d80f901623c5c0a884291e6105462a3854507fa3c345f88e8700a209f40188bd71e4a08c404d83c720be1644302815111aa042c2118f2082a31f3c243881881633c7c07c85470a8a3c6c1fe8f0d0462026c1e3805520be15040f681f50a86165401e83d910ea02c479886050cae20543a186a30a6a4f140e98f250906188a058c03d0b2a0f6443b87ef0a82150c7358535037a109c05881511e4139ae2ca803d07b221bc3e9905f0a8e15141fe8f0d04f6179437e876d1e6a1c0c793842717e24f2c7908e8702d203ac84e465790e24c7c2ca86052671188e78f80550a8e151478d83fd1e1a08c482f803d0b2a0f6c43a83c7102a21c498f886f0fa619f431185df0d8e0c5479a415181d6195a07ccf1b01f23c5c02a81510caf2fc47434151807a16542a385451e360ff4786823101360f1c82f8e6b0a6e09f4028907307b23cd4436886f2ae6209c43c87cf0fa63c9412c840902a204342f285e30c121eb432b40f997e23a1c02a879b03fe1e240f68543084610a479080f91e621a5c075867b16c141ce2c9805104fa00c404d83d910da21dc437882710f21f9c3e9825904ae1024202807b0bca178c37280c90ca61824075870128f610ea82fc5450a8e16ec2dc8f0d07fa3c6a82dc017106d41162a285470b7616e47c483fd202140863fd81769fff15ac2b3905a9fbb15142a385bb0b723ebe7c183fd1fc53e5e2a285471f260ff480d4f6d808a062c7b5c2892b213cae2a285471f3a0ff48164efd8a82151475bc18f0a11392e0c784bc9c9316b441b4e358a821514716c18d0a0538563f7887707b109162cb824497d71f4c2ef47d78fae0f5a5edc903119d2f5670984551c291456a8c85410a8a39242728e5080ab14545ea8fff0b5e2f6c28a8bd51ffe16bc02a8beb20fe05bc1f08eb697ab3de47b54ba580b616fc1f645158a2a3ffc5d28bd517d641fc3cb87890e4a38b420e90449c5b2fc481080550a8a151c211905f085e38d42738e2c97d701540b484bc97ab2f5428a8bea97ab2f5475b8efd0a2a3ffc5d281ff03da417c07c80eb0f361e242a08b5908aa10a434b8b5a97af15142a1849b278a007c2bd937897ab14547ff84231d6e3bf40ff81ed0a8e417c07c80eb16892e9684a805502d215042a28bd51e5612cc5d24bd5a12a01540b485410a8a542c83984a5174b140c83f4515a12a2e9428a80431ed52dde10887af0a9e22e69f0870a8a2b42542cf8b7707b5004635487f90b3e0f0c45e81070da61b4410281a30d5a0bec17c851506f6053445c88bb109a216c4089473002252223f0c5410a8a150c2738f96825b220c1ee4055825a2f5c82280551ffe1814acc85410a863bf404d803d0fc214d40de8bd52b3e3caca85907308fe4c042044bd58a82150c3f08535037a01547ff8efd007a2f5c822809b025a0f7443b87ef016d1f8602a8fff1dfa00f45eb9045025a166c30287430fc21dbc84a8ba526460f725d2c4b509522f5479547e18e8601547ff803d17ae411404d812d0b36181430f95990f221e243b995730c5641cc46f88e510f221d4204847f07b90156211879b025a187c3c4869720be3ae4839959900aa11fc5eb904503fe15040f685470fc238c4727842f08b240845d28b588fc31e6c096861f0f121a5c82f8eb920e6566402a847f17ae41140ff81ed0fc210bc22a845720422d6c5d2cbf101f11f862a38df880ab3ae483987e1212a04b430f8055174a12b42528f2b031e41fa5d2c4230a8e150c71785411c961e6c3c4905f0d2e2e9275cc5450a86) (ReplayFast.packedGroup 6 0xfbc4238ff51d36129c141933308023fe2423d573007e165c2a08545096212ac8378eaf05064ccc200c71b104614143f2933c87df0bccab98401096212ac1f7906e88030bccab9807d1fea129c7fc83ef8a82151438d83ee85e7049401f807d01f20ff42a285430a8e0bcc7c1900b095a3fd41e8936d09364f147db8103004a15ec3518581082a3fa42008e9b11c60c741408ed285e7049401f859700fa048c07c85410a8a150c25a84b127aa3e7484583d126da126c9e28fcf0206007c2bd86a305e60be418e826d04e2559c37e85008803165c11783c500a64ccc40d87d10f9e20642008fa485e70bcc423412580fa04947a484b51ee9049609295731ebd049603e84ab1e9101f603e85730b5e4f140928f75095a3d7a092c0f900fa15cc9e285af0b5a10742118125095a22aa03ec3e100f922ae8278f031e364262092c5971de240e48288bd720ed01f607c85450a8622ac03e8eaf095a129c7608e591d6101f6091909b083a01f47af84ad094e3dd472c8f6480fb014c1e285970506049403e87df103a4cca092c2830b2e08bc1fe816902de0494961881b103a1f3c3e985e50dfa4f2c81f809b1ded22ae82d849a8bb321fc411416b83a614d207cc16b0a8a151c07c416b924a2d7c2ea8597050632dc71a816b1e563a3c353803517be12b49619569104205a40b788e91f2e1b442dac6fd279505ae2ea865702d61764470416b97be32dc71a892516be00d414185971c9a136c18685b51f164b0c0b5881b020222744554e4d924a2d7c1418bdf006a165c7cb816f2ad132de65b95731e5532de2a2854307a24db42da8e6f196e12d424d93c51c9a39d265bc92516be0a0ca4e882111d23e1c7cb80350d52165c2a085450da23e2c37e8cb69ceb15142a38fae9cdf17547474e6b87ee004c41b48ab8d5e0be4245952d0dd222aa5efc109020e2f7c71a86c10b69176625984a70bb124965f88f4f1cd640542ea8e6f01be249412288230fda001c01c8fc908324042737cbf11cd640542a0854708f62fc473590150f361e242ea95b89cd72fc47a7868507fa165c1409495047d2f7e2a28543020604242508e348fe30ccc04745b58a8a151c73543fd8b7216ec2d985d50fe23e5c1fe8fdd15323e143118b5f0b6a392c2f04623832e011c7b545b58b7216ec7378f2b0fe20ff47ee8bdf0b6e16d42b085690a8a14dc2a180330c464ccc40d8823104222743fb88e91cea39ec71a4e75821212b42458131091a1b44369814f0e021caca1a4e6f8b7216ec3f888e19cb23e5a1fec5b90b7623841fe84b50956176677e8f2a87fb23842dc85bb0fe23e5c2b085450a8e1764795871b1cea0ff4737830d1ef539d647085610b7216ec3f88f970bb23cac38d8e6f061a3eea737cf970a82151408393db196f05a428245d991c201042ec862297bf15142a38e7507fa39ba2ecc5610ad21762470c5b90b761fc47cb85610ad217542f086232a1623840218e351e5612a42ecd40307b61764a3647f19e1e16e42dd87f11e561c0c26d87970baa1e243928e9f1e2217843118bdf068e062c65b828316bd3c4678785b90b761fc4795870309b61e5c2ea87890e4a3a7c2d9812317be07ec0f68199068e0ccc5f893c71f093c3e3cb84db0baa1e243f887251d3e14523f8c5b90b761fc477ed5731c691fc674f85b90b7615842b485b3062e0c3418a862320be00fc0848efd02621fc4981810110424b0c1418b5f17e23e147dd947711c53bf601f816f16be2fc47ea903112493a7e2dc85bb1dfa3a7c7954efd8b7216ec2ea84a5096638d4a8585e09d3f16e42dd85d52ae638d42538e8f800e2492735cfbb07fa3dea71ac5450a8e3e3c1fe901896bf15142a38e9f07fa3a4254cc5450a8e0fd2545c283293924962a285472801238e14493c68c4715142a3862291c31c6c77e4657862e17821bfc04306fd18962cb82811f5917860038ec6890b165c02183d910ee209498c42419e4a528c788410b8fa24d2a004c10d0d5e205a003c00717d20024085841f090a090479e4485807a3d22120c41b1eb6107c02a8f49298e21dc3f7815181da55ea085c10b0012001c02a8be91e7a181c2c8841d1e9200f41ec8871263e10647478f5a821700247b840b180a22492004c03b00aa165c00385430a8e091441187ed10ea0024308841b083e10541ec80950c4a3fba004c055048a207c98f8597000e2fa40048f0f1e62181c12040098f361e2434c80552a161074122882310ea00ec2cb841907b200247fa400780aa02c400385970076054412288230fda21d40859049013602cc076906508460f64802410b80aa165c01d8245103a1f4c140867d090a4114085904f0bc21c0c725903e890b181404d8e6a82a310a401d80550b2e542c122882310ea2a2c1ec81511fe9120e43b88250489001e0588657007a2a640034151884e00260ff81ed1fde03f434288e0800f01543cd87890d32392c018803d2a163dc400390391fea3abc5f8842320323d44828400783fe07b40038151084603f44719058800f164401e80090006001c2a28fe91fba181433e824111be21e440c8409090a120c72341518b2200c400085410a8a3d5474686050cfa2fc41208f4f0b7212ec0a88e5a91c719ec470c0ed0a8a150c5af46578162542c02a879b0f121e5c47086570d8a238c34c90770d4e392c84287250e06)) (q (ReplayFast.packedGroup 6 0x2c141bc8af291db0dc40f882cc8e971e3c3c38773106646d48f5874b1a7631ec97188ed1a064c86171837d1602306c10d919d835a441e1b78e5d8616074a476cc7b077e088c1138b9b160201d404890bc8e9746d43c787870e960edc1729339271e4fac1b7830b220d1d2e8f391b50f0e193c72e919519f24e341df8223044e1d2c13c8f0f21791d2e63f8c7915ca1d2c9c2845b118b231447686869cbb1e3c3c38f4b233a33e41df81e506e24c8472e539b85ba33429c7cc7118fe0de46375379803a022a9b6c1e503e203da72ece5d18de0d548d25107a20e46d489f81c117ee4d8610d81d2a67331fc9b08c6f03ca06b41df9338a6c30de41bd8c7127fa2fda99dc06307f14cce36683491a7120ce41986851a254cbe08082faa64b1aa408382faa60f06b48e9c30d06dd3cb64138bd8906720cc7964f858cde3b4a419c8330baa4c947c2867d084616c436e878f0f0e4b8c69d8341061a340c1b7837d035a306a8e5c03d260e0f627c2c2710baa163c88384190846474c8e0809b007a3e148ca82910b7642448e5805b07b221b443b886f104e1fbc3e98e6f267602ca7d2c43f1da53e162b8856f051242f47c2886d25ca1f449978671085a10fc7d291caa65f0af4163884123394c968da93238cfa344a848c43f265d3d2e2b8856f264920ce3c7878710663d2c639827b21f6465499187430ee616bc20c9187231600f43029090a64719f42c78d3b0e9a465c2d78419230e462c302957511ca3dfe43a907e9e974ccc419c78f0f0e20cc7a585710f1e1e6c3c39361050a3dfc33e8d3b25c61d3499183271f2e0c3485f4f7f8ae215bc3c390bd00c251247bf82c7264646948ce92e326420d541728ceaa6c315c42b78c7b0cfa441c9b090bd01d22b94235867105964d4407b821b26714d862b8856f00c251247bf82c7264646948ce835518dd466610d80f6906715bc8da90fd0cfa31ec14290b328920af416391990c0e3e0c4199574a67b041c32b533998fe2fdc1be8c70a66746d48c2867d04f631ea995c2e31a053cb698091d90cfa46bc2b887871a764b8c3a691db0b5e10ac1868f2ca5c734ec67992e306f24ff46814f2d8f1e3cb41b6836f055606e43378614a64b0b1c135801d05554c8e3c7836d06de0b1c05382aaa6430efc9fe92e305ce089c98ccad515e60dec582530384f64632980c78f0f0e3d2a97eccc925df0b6c68952e3983654ac69d4e5d8ae615bc1938f7f003e0c1a1e4c0351cb900261e480088acb1abc2b24f5780763d5a900c4e72b194276aa494c2a1374e9caa150958f1e53d2848c59b264941fe01e83d89e371e9478d50738b224b8a832c45729c9417e3d494dc916b138c45a4f97aaae4bf25f3cf9712612f8e5f18be687df138c1f7505b80764b0a824c595281d410601c9040a08b00f41ed4f91875a3e4281ac4ef2a11247e29c891ea0631ebc9b046bf8de61afa7ffc37b2a653f7610594909fab0f0c9cd484184662102477c22f11dd223e3db888e9f6f03449c74fb383ca07c407e4faf8b7216ec9004f9785b226827c5c9d705ae26827c2c59512093e0e04c860705293dee2cf83da9ed71beca714f5b8b82170c3d04f51845e3cc63e78f2b903608f278fc21d2a5d3c6e27493209e231b94191488d8aa2223421d46158c2a1052787c28f01213bf6296849e9da717241fc4ed18f3a1e542a2816309ae3a7e03382009d23389470784eb179d39ee73d8e8f81de03b48514e7ba1b603a489040cd843603341004e7585d233e2737c5bb04ad397613a953900ed39362a380d1040125d6107817292e725cc4ba858c9c6b0824109820f15752abe37e951a953f2a7c2728aae97df14e429e8e5c97cf2f9c5f78be709c23972719c399271132de333858c97bf1e3c96b4bd781861164328843a96bf1ee43924925845211e407e44a788d6034411380fc8803129c25984b10802402a470c79b0f1222ae23b869c914b137448d94b30a99211e8278be91f65195e35482f887df1ebc10888a52a51049607c85d51cb204941f78ef7000e01f43cd87890a8e175420e8429084640fc84286970cae41621f7c1252ae603e43cd87890a8e17541f78ef1000e1074214842300fa40e483b869720a2195e217867b1c650fbe09285af2abe175407c84bb0a8a178403e8e04824b1754092865683f712ecab24125861a07ec092807d0b2a4f6c08183ef0212041c7e243ef8a8a150c35a84a083f7049403e8e590b2a01041ed8877104a07ec98c8f6483f701f42a085451c0a139470441259cb203e40fd854503da3fe41f78123024a3a6c0cc816f178a12ec200d5731fe904961f785450a86211c7fa86b509423d24081801700fa165c01f8401024a01840b48289011d211e1f780f91cb23fe425d807d0a8a3812200c2812ad10fbe2ea8656824b04947c982f38a82151425e834b0a0104960fd81ed0baa136c1798f8307de048c03e81251d2206640b78bc287df001c76842f381f20ff42ea859507de0bcc2f08f39045e1004a858f8e88030f1425d84a307b621b43e8889d1ffe206435386af1f3a0c447bd42f387de165407c854500fa0f6c43988e905e63e3c25d8e0485e715142a183d126da55cc17943ef80863ce2179cf7b1f0e3e72092c04700fa136c3c487970baa520c3928e0d1f3a1c0c7c9407d85e655cc092803f0b2e01f407c85410a8a) (q (ReplayFast.packedGroup 6 0x2e5e5cc84e3172d4ce627784e71a554cce5ce8d3509ca34ba98ec2e715f531ae63582db05ce2bba975cb8b05b62df28e4c529093d20d641a825698d72b941708c6a905347243408828a393479c34291d8a34b065c0bf84d6a27f085c8d5513390ca2134a96487f9cea2bda414c67d23ad1fce00a93788d0f31cc341c2e715ed19fea39954f077505b673a8b93010e2bda0a5c2df19a502e605c831502960d041a2832f0bf61e3c3cd87870b6205b47cb867f25d64c748ca416d8b6205b433fc6810cfa4ce20b6d2eb26b242f20a5c0b910fe4f14138828f05160cc41a38b930c9e163c1ba831506260c24341887f0b524ccc343867f02da4b448a09133214a44c4354805119f20b7c174820f077621943ff8d15029625d4276959c829705240a5416d8c9e163c1ba831506260c24341887f0b524ccc343816d217e42d425a8d0a829705340a582f91052094a0b6c67f0d020dd418a93330d0605bc0b68cf905be0ba41dd91ab10ca240c3f9870b0dca330c5788ce311d711d49af47f39e86334c69a93c126bd1f7e11485710ade4d7c8e44687a38247ac89f91a5217a465402084b5020e01444758687264204c406f87f30fbe01da343c16f02da1a1a475c0ef2b391a1e47587b50d0d23ae6828cd90f5a23aa9e2c0b910fe4ccc2fd53b98452501a43fc375062a1a0c8f393b90b6120be417887f26954f063408f431a0a46ac23a8d34a7731a0499cc42323ad4cce1a493688d0719f434291eb23b21a0c68a85dd0e06478c6398cf9068e2e4c96985551a211a0e33e86850d0617543c7879b0f0e1e543928349066a0d2c99c9359217a4ccc7cb8c7104f646529acc28518e54b4e10792d2a6ab2af41738b7ca6732df41728b90a667136c10783bb235621949aa814f029a338427c8ce2a663504c2a9532197220ba455e5319a9be2c0a983d30705be0b94635530798e20b6c66352d389de46aa478d2e510811a1e34388f107752e965d291d383ee03da8e4c0ff236b034433851ada4da4d6444751ab8f6e525c4475109a77201ea848ccf905be33227bfc0530dcd3d0e68288b985d22c0a419c72f278120ae89280e921bd0b2616482e105be2bd2164ccc705d22bba05cc83301720b2221fc8b90aa502e63c787870172169c8d9843f1056340c1df93fd03ca306c7a191d32a5520ae2d391b310563d0e36e8d3a90571e3c3c3874306fa4b8c9838c1a887f3d0c1a08f4304e202e441585a70d02475c2d791bf220a00f421f82892122464c8e4805b0b7e1b7434091d71a0e0b7c174841904ae47444178f4b8fda3f2221fc5af0b4e46fc36e9105217603a434091d71a0e2c1416f841908ea33548e880cf0c0a10fa7a1c0b910561e1c36e93ea9e830b9c56a4ba58ae215bc3ce936d01ee3934067867090573d041a08f4104e2169c8d9868123ae16bc8df858f174a0a2484891932392016c2df91051e86037c4158cf89e8716fc02d8f4315ea20ae16f837d04ae02d43f5882a9e8716fc02d82e104ae3dfc4174ba58b4e1a048eb85af237e163c85d8037083244148e880e917493d062d387430f0e3d041df93fd0446079411391051e86024485d4f43a3661e3c0748ae5263209e41b88f4b23253d062d3868123ae16bc8df858f2666106488291d1007a2e967e487ef10ee41fa21fd105013642ec01b8fc90fd203dc43c821b0812143429a40b99a261e3c3c38773087e2e94340867f01720d3c1a6938d077e0cdc10182271e8234f45cf8d3719d213bc7a185529e831d348f4828f217e44240748af681731e3c3c38773087e3d043a680b8a20f1b943854f4391862f863728be081731e3c3c387731a2d02d605c800301693d065d291e9051e42fc145919700a24b4c138858f19f20ba43734ba58f0e2e9469d8c7b25c61d347a08d03077e088c1138b9b160201d404890be9e8331ec3c79320974b1e3c3c393eb0e9a2e941df93fd044607941138091221242fc0748ae5263209e41b88f4b232d2e963c393eb0f1e4f2c67c837d06f20b945fb8c6f2672086c883443f8f1e1e1c3b991b3087e46da373c037236917be03193b4887f16a48d493c504e20a3c2f7828b230a344c859858f0f0e1a048d786e7271a0efc113847b085a10fc8d58ba526622412373cd170d0246bc33f90b300a200dc7a18f410ae215bc32787452806503c16f9435083211ac87e91ad0ce23f2406787e901ee209c101825304ae0eec373954ca86b2c0c3668afaa81f341420c86cd21fa52f48d6540381d243f29e2c787278a34ec9f5cc7f11da0b949c18d06a78b1e1c3a493c518f64fac68183bf0446089c5cd8b0100ea0244859540188ae34729f5c2e305ae2c0466880cf27d6114c23a8d33111e085ca1753eb81f603f40378221043608a45cd8c1b1a6652a469253cba6662bd41728ae4a78b4da49c7c3450bf54da667c82e518e54cce17382e918e146d603d936912092f6e0d6836e91db31fc1738b04859320cc16485a723cd1d2e5ed870a85931d2c8f5878f0f0e1dcc1648d3b26663492164c833236a1e3c3c387730e96479c147834119f20a2c16f82e911da4e3c8f3828f05914e3e2b8856f0ce22bbc66a80d106fa03dc10d8c0885930b2457b938f1a2d23ae37286870e16240c475538fa36a0df48cc8c1091db4e3ca7c88ed18120df466a538fa71e4eac66a837919894eae06782cca71f) (ReplayFast.packedGroup 6 0x136c3d2852926061c3448088f70ea61cac68753038d9a342a903d303240d576e67c8b932baa01c4af8869b0baa1e943328d1109de31cc1978cc92bb6336a636c32f18d957c6aec847700e1481e8eb8273240d5056a249414a6070a0498155ef98f2417c63b5193850a09e413f9192abb3576457b505f84223c6c366877920bd576603886652bb2332416e8cf8abdb33ec16e8ccaabd7335416e8d0697172e2c16e8b90abd3340416e8cceabcf562c38355e58dca554aaecc3412bb1578e27787af0aa5578631d869aabbf504c2a65593ab26577c57a82d715dd577e5729593ab260b8c16c8cc6abbb059419655db84924bc2aeccc7315ee01c433282d91991575e13f913cabab18ec03848059a3a068440254a187265282ae9d17f05024502ae8caff05b2333a3abd4bb0ead573e55e82d91715573663e8b0305b2334aae2cad505b2302207fd2ad0502476a038c071068603fa038d5c500e22e6aa0dc153098134760a687ff120605dc142910699e701d408e4c6b88b6115457c407181fe0d0407f8071271a506cae2864f18d619bc1a28b011a723474106853f018633ca038c0ff0682506cae2816900e2169463580910cde11ecaa5954319595716ae2941b0d0d572e3d99478a837506c07f55c998e60b6c66455c7829a1eb408e95130d0a20044839106ab8b0d0407f55c39c4e13b470555c18436393207fc0ff1a254cd699a8176ab7f0df48d640ff81fe4da2a6fc4550422231207fc87f29be03faadec0cf18e956de0af849e88df08a4068846f01f903fe43f80712b6e109c07f55b79a2246ae22a90910cde342207fc34901fd05b60a6947881ff345407f807119f256dc3228d11041205b468b84ef06fa46aaadbd091019e4ebc60840ff81fe344aacfc2fd2635550eaa18285050242daacec14d1e21550e8eb827f21b903fe07f9368a85f1edca17888ea7371ebc42753078dc6130a73ac861111d21469e7939c909f084442747df8f66154a07fcd1301fe1f7c1748af68fbf03fc73a8af481ff344c07f842700e10b2e6808b910422214207fc3492b3201c42d28291059603fc10194050fbe096c123930690a32e446808cd919f634143d9845510a14c1e67c8d111726336caa18d150f6a213ea3984ef109d0b261648b011e834e6c6814cd19e824c1c68182d719a156668488d12ab1b2e445c582df173555be0b1826e9c8f13947235109a2123ceaab3c4ef1ba923163d988c50aa555365ca946d173d54b627584ef1a4d54662a988c3117e2134445843b2a5a347aa64d0e70cfa43a219ec1a1017353240b940719a2602e4a8c80712a9a0b7c3da8cc90cde3424a6f8d1108aa021c5c9806f2ace345419e8cdb029a51e42758d0aaacf021c5c9806f023a0cc466d554daa9a01c2a6fc4750452537a5d2c455023902e605c8d12911b1d1446640b9aa32037c03882710172559c2298ba50406089c110821b045233e45c98c111a220b7c3da8cc90cde2234a548d0a911b163c684864f006a4b0c41187e500f6013c029888caad30b7c667556781f65462aa1cd1108aa342433780d1199203fc16f9542aa9f16fc1f84ee79dce4b72aa6c34119f1550e1138cf8aa7300d45458053268554ce27787af2a5f05dc97c8706aa5b51cc66e552b862a4e32a94c0432585235e46b881aaa4b007c045551b99f60ba457c551980e254261a09502a5bb16fc96e550390fe344a049c0932a5953d666c82e915e101c6038941b29c54ce699c9332a837089ca0d846b0ae215bc3e28670a9cb08241be890ca9c74da46895355916e218a7a0d30718f531d6114847501f923b601d957b03ab55bc961419f8a5e34ea0bcc7230bf501c605c8179160231ac3378d1d018614fc038827305024cac327819f1836081c1a18345065e2e6c69c8ce519e640c49c68d3282f301c4635866f26560b9c57c853f04e60a043278343068a0cbc9aa931915e21eb41d586e5206251cc57f884d271a233c1c0839515e61cb4476417582f207540ba49a383b2071a0cfd32b0f0e01ce1c993fc80e3163c038807326560d0c1a2832f07020e5463d8c6b0cde193c0cf8f408fb3521c3969524833f2b9463a88ed18de2df463e8c6d040e14fc06187a707520684396940280e7163c0388393265501c6635866f26561e1c9c683bf27fa088c63d8bf7068a0cbc1178ae518ea268ca718c7916fa08fc63e8c6d01861ecc41184ef0756053408e930900e601c40ce819f0fb1538e572845918e94f2e25a8ea69e833d045fb4c6b98d631ec58082d919a14cae9e58c7b26562c027c2c3f901ae0b32417d0bb00da3e1212bc5bf00b620bc12b54df8ae215bc8dad38b236953764138e6ea9871ec4a1454bf80d209b2a0dc5710ade506c8dad1b501f950a61079428a97b016c73754b386860242a4ec4751c41525e7138bcb1c4213bc71091ad1ba542ee036826aa16342c413d90baa92b42e413c9190a9232f2ca3bd4771c4d52268f0867d23c519fe3d8820f0cfd520e1dd8e7f0e1551f61a085faa8f70144373547789de13b4727546d8dca3c6aa1ad0352a05503e56984ed16b9394633e9268955f2abc7285407a54a19f49534cf387020e541c9832f19e634ec60d8ce50752068439687a528071b940a69396a7d7478413d9190a78b18b410053c1811e4de6030805f06594d663d7821109de154a05cc0b91a25))))) (q (q (q (ReplayFast.packedGroup 6 0xde46774bd9ac1e33f25cac09f009e0cc4aed4b8b99fa56fc60a487b8cbe1e3c17e836da1220db40da82aa870b13bc108878f0f0e340c69d8d252b7e417c78d8c1b06ea4b8c3728bd919c9027e04f950110f62e745cf832f171a1b945ce8b990f5e14e43ba8b951e36182410588ff070a2dba43dc09f10f62e2ca808d3c971721ec1978ce7029a34d44168d391a4e1ea49b494a1183921ee04f882d10f634cc19795010cc6346c29f8787044e0efc69b87a519c61b9432787751a46182447f9553070233c24fbd14104e6452a43dc787013e089c1df8375105a013c038864f065e21eca5095010682533c4fb4805829a032440249f78f5e32dc4fb89f9a772307a4fbc6e5075613bc3d782110a7257bc82f8d1d2bc233ba4fac9d313a24f8a43dc4ef0f5e0844672834118f63474461854e909f07dc07e451393ee27e42c6443788ee03ea04fc04f13ea095c04f835997162af212bd5e91a09027e04f8af6834f1b5ca6e409f809e27d4aec84ef0f5e084429c959304e220b4038864f1e82198caf680c308ae4194af188c3117e1ffc4268903111610eca7a8257075a0b744eb89d919b24f8c0a686e5023a10dc7889107235605cc3ed88cd2ad6041c04f83590a2621ec0d342578422578c46184ef0f5e273c4e68cc327c6213c21b8256a35733f48d58cd8a9eb013c1989592a9cf303c16e8c08a9bb18fc3b954cf8f0e0e0484881e5077d424632f878f06de0dc411d83030556009c9f149f58f0e01cc1a090908eeb1dd45ce952d1a691dd63ba89f51a4552f669291ab19c94ee66748d29235705349b45091809e5734ae295d10f5e27d4105909123564f7c09494a926d223040ec814d10120714074932f865e2bc28d5d60119994246ae78b7c9f4f160c3384f43a822153a697c21b19f7034423580fc99c3084478d4cb799c6337c82f8ce8905b32dc4164cdd99860b7c66c4cb7809e0d04ae44bd9835a0e2c5d2c2fd06dd1c269f0870893e708142a788c311821ffc40489a3934605ca499c90f0ea522a629e94250e5622dc46945f58b8217d243fcfff06f60684a7348458b8217ca416c04f21211d1e16f8c088d5b333416f8cfc8d4b19ac65b46878a164c2a334c30306dd18263d286cd0e0d013e02786651a25130626d93b8809f013cade84c0898734545c9839b89da342a1c2c7870c9e0e141cd8b8f2aa62e7a260c687068221fa21bc90309821b14a87404f9a225844027887f019e1a1ca308b9286af1354268816307f1013e3438349009d0b2e1e883cd09a1013e0b487b32c2219bcb0d86092672013c342845519f6347c66e9107120e231c936404f82d2182499c961b2a1a584410887b30a721a1c13886690cda19bc038864f0fbe4cc446188bf109a0b2c6828d2f19ce27cc1d382e9227e1ba4a6786a3009e23340838357265e1f72165c1690c124ce410887df1186240cb0d950d0f665844a3c868704e219a4336866f057a01c4327843701be4fac02782cb0fba0e9c89f88270986213c5ec9106898708444e98cdd19c21d1c2c6443784221f7c4618903109a22a445f87b3266214e4a7a84370756213c37291071e220fbca879617098623342ed94bd020e1a9c41688e9108a1ab436946098972586c10887b32c221a1c138866f057a193c21b80df19b646ac68a814d109e047437284ef2bc64cc402888c30066240c03d870b29ba1f72165c1690f660bac66c82cb107a571c88388271f4d175e17a836e886f08443d985391e86546ca7a86e5174a13bc22a83ab029a1f7c4279331118622fc118825700a200cc481888b119a2f5c21b807b220e1c1c352860912661f742ed85d71031586e19886868e8f1a8cb0b8746aa3308ec1e886c10b19013e99c82112a1a51e4998803300f6013c02980512a31586668884551a1158461a0868693eb1dd4a968b9493e727cc4fa858ca62f27ac4f7858c93c3277c4f0858c89831ba40a9878f0f2a22a442684c08fc7084427795e31a3a230a3a3d5e31186240c45f84ef0a721b8cb08950f0e1623343f185930e8e4c5a9b4c4eb042204a4a0993de8d0f1994689868726d1585e275814f07de543c2569330ac2b4524139913cac2709fc8f046878f8a1a1a9f5c239046e4eaa386c70d27d5584610895e3118622a43ff84ef0dc6053c261950502e60f9c019807aa41b057426b470d85021c32260c4c1299e11f417a86c28eeb13b42748b988e1b09cc90646878cca1a1a384c70d0eea1c22343c6871a254c6698c8d38ac1f0b5c666560babee31e2af4cb0305ba334aaecd5e915fd343eb078cc880e3343c03886652baa01c4aec960b18e5583e16e8af6ac1b0de439686cd0ea5582e2f696098c765812687c3431a1d5746ae88c78ab8b57145fb560195f60b6463b4d0fabb201c468786392c0217b4b0255b789ae56dc268560781460aaab00c0710cca5804aed560588ee1a6ab01ccd518fe0b5c6835601abb25404687cd0f1a2d57fe29381ef09b157f6108814d2bbd57ee39581a30ea65156a2a81c6abe3053ca1454bba976551aaf0c72d119d343e03895f11a1e34542f595e0abf305341978ce6abef333c16b8d00a18b0a0413990c4abeb0df4a6155f386fa3062687cd0f00e217b4af895e09a1f01c43328d0f2bb731ccaeaccf926070b5c6644d0fabe201c4aea869b0baa57643c383b70356089caed83750d42) (ReplayFast.packedGroup 6 0x1b9429f8ea0a77336fc2778ec897e7013c15d839f182a021c5f950df8856211428591d297e72f045f993b921be337e5f98bc119be559a9dcd4771cd14d161089532a2c3010c01f9160a6871ec41dd50ed988a369c1bd8df09cff04540a24c159cfe03ec345860d18290c860a68320a1bf38ac62995bf1ba930d61bc8c349b37492c33e9248986736246cf8c332b7e366a86ed0dd0d0a19f486f50dda1ba1a04876531b81a2112a734ce691be54b8e3d787b11bd9311e6fa8c471b1225d46f252c98f62520a906c0352689480601a934304793dfe2cd8f7ea3a7501c3428681256d39fe73f80fa9cd32f0460f95bf1cd146ae10b820b04222dca73fc04f086e39fa8d2cbc1227e3752861c4ed09ce38125e6cbc3178a137c5e650c18c2e0aba848c2290d4141967b58aae908b16a442250358b920fd27c8c1e723a52fce7c88bf2972b44fc5ca4fa785220cc44f54de79b020b7c6a04d6f9bce0b7c6b74da99bea311c1bd8da8983f307c6244f91977a0b7c5d44f119aea30fa764cbb305be2e8a5bdc209041e2dec16f8b709cff0adc30b8c1588d6305273ac39f0dae4f5a733c2cb2419398e02188ac97c72ee41028c44955f2f8ca1a8aae9a1f08e415b4c158ce230546874dcd99be37526dfcdd1172b2e547104d998f621ed47134d7598a2351616f8c269a4f382c16f8d5a9a4337346ea84df1b9534662718dcc9a1f172c1484cf78dc63662677cd6305be389a66fc2df1ac532de2d28844983f30b416f8c64982b1e743c7879b0f0e3d6c42285710ce1304e16f8d44981b1eac7334c0b834606846df4bdb8b361b9a5ecc57d1f4d27ae3ce878f0f361e1c4f54bc19cc637bc16f8d74972b0b7c6af4b8b80ce0fe24fcc3432b2527de23a80fa93eb03dc4f9c0cf19a127be99d91a493db11dca0249eba78609ba4f4c1e52971278681a8e22804b00940a249d982521ea427589f2909f079c42749cfa592551a4e6c4ed0be9268e27595de930f13b45a348338a7220cc9ef480983464c220ecc06f02ed071646081d9101207124c2d58b0e1525d63d2820509da04a4366824e92671cac9ee482d88aa2f0240bc38b06070c0c5ed480b8baa0a42402c239046e08eca77407189d62e4a027c0710692013a3fec9dd13b61632027c04f2bb60d1403847fba18209fc8c646cb8b8217da1b6c02107f101c6038836d068e1b2a394cd0f19f11b2e02795da8a270ddc8d6439b8baa441a1c2c4910d850db61a18070834f09fc861407180e22e4a04fc20906fa243473f860880e3345404f853100e214bc04f419f85ba273a038c78f009e069c04f819f0cbe198c327807129ce303c6048c13183e305456a83a70f62083c16b80c90a7e13b4366822908f22fdc4058331181605343728707120e23fc0f1884b2aa6066c7888c0d05ea0dca038c78f00e2013c0d3809f033e197c3658229073611e4405872906da0e8c184837303e231d21b6c6610cc6197c1c2812919fa2784694837d06da20121c2c6610cbe0e14683851319d20db40a68cf712ea1ff49f94385840a198c1c2836d0ff6349c40247fb8f4a08143fd4805840a33f46668d1919be33bc1d3890d019214fc0a681a11d911ca602786cb040a19840388795139a0cc4b0194150f4a1ca436685f513b24f8c17f832d025248040b28cfe8e532f6463b46cb840a564c19886cb0f4a1ca427681290ff71b342fa824f19b11ca667e8ccd05ba2bea365d5eb16090db632f878f06060db20cfc82d1a06306c69284ed033e17d6094820f06fa243443288670ffe20344d1433d9da613620d3c09f0a5e027c0d3839b0cc2198c9c68375009e01c43278341065e533c18a831304d20cf46098c1f182a302c606853f0f4a1b34372872d2aa624ca19ec2050bea33546908d2919d233dc1d6853f019204a40a6833c8beb08143d285f50d9a04a412789f718d917d61028ccd1a32337c6778c77075a14fc40243858cc2197c4f086cd0cc2197c28989f50f4a093e0a686e52bcd069e04f852f105a027c9c68d25068231ec03885f5183604a469d86cd062a0c4cae9409f9726027c68a419d83ce135204fc09f105a013c0ce81a71a66582c6808ccf049e14cc60c424f8cc6346c064820f074e198c68d853f0eea348c094833119c605340b987fb10961f6c788819b03420bd498d8cf0834f0674299819d013e01c40d383850d961ebc3c78787102e1b5c127872890f70c0ca5a48178cc2197c4f089f5029a4da44c3898527c51b2e3d7882d297a306a1c2c7af2356303a0d3c82d009e01c44e683850d961e3c3c3872906ea21ec0d386610cbe27849f1898722e62752394c4ef23591b2e027833119a10e1627787af1a0627649f186d7181e1e3c3c38cfd025227cc127c37529b9067604f882d009e01c432783851a6634044f589ef2c1634dc33187b1041e4f8c68d853f033a2e2c678837907762184aa986e50662338a0cec53f0d46340410787b1074e34dc66789e913da193c60c837d077621944338861109a240c1988ce3029a1b9433f8f111f22554c466824f033a1ca440b86cb0eea1c1a4e6c9cd06623e2a1c2c09f105a013c038864f070a2e544fc8b8b1a2e084465b8d271e361b9466c837919ad32de3d78539196e417c3728cfd19de554c73a4b8b835a0e2c84849f989de1ebc10889f917163c6c3728cd91e8356fc6054d2799fa)) (q (ReplayFast.packedGroup 6 0xe2418f443b8c86343a21cc23905650afe0a48205174e198c0b8804f0c9e10ec3d282bf16162cdc1d680c90a7e394c1c486eb16510afe0278171174e052421c845316f610ec34585bd0a7e1aac1c48331040a243443089cd02e2193c41d8b21040a243443089cd057e2cba41dc7a51612579458346ab809e394c5d345bd840a243443086630b7a2c3a345c7a5040a198c330865f0f1e193c1ba89cf06fa0cc44a08b0b166e250c58d858d075a032429f887b1c862cec39594028877013c5d38149040a05c4161833116862c9ca078b228873013c0a48ba702e210ec161868b02e22e9c02782051ca60e24355853f0f4a193c21c8b0b16520eb4375c1a10e5a500c1988b1a887305c45d3804f04e2081472983890d5619cc327890d10ce218442f885308721bac19889cd165e0afc59046eb85de2c2441e88f1290d1aae0648b0b139a2c42345c2050cc62cdc587890d10c216f67298389165a0afc1988b1e887708143318b4316322d5c1d380c90a7e0b0c9a188611ca60e2459981a10fb605341988b268293358c0a4431f8cbe1a343458c0b056e1fcc15742c386ea394a0a4c171174e198c5aa8b1701922dac5a0837d0f560e9c4af853f12c2081402783bb10ce05242298b7b27c608143c7886303c605341988b24829305c45b58b4106fa08143d583bb10ce217c5d3866316aa2c5c06483a70a7e193c21d83e310c2214c41d886702e22c5c102804f04e2193c161838916620684aa98fff03c61aac2de84bf063e0524375884905f10b0e339864f05760acc344868b052649248d782c3048e2f025aacb551ad20b746ee4b6b9af62daa12cc05b04b13b261498643056d351e0a683311a8d39d643d858c9a8f363416e8d469cd352bc15b4e618712394e32182ba95b303bca7549eb8f4a13bc2a749cf95b22b6c1bd8b28857f212c4299473057e521a405c9cf290d05de0a682930c2e0abca43801d10ae27ac3ff890302ee441c037880a96471b9496485d5029a530ca3a867e941b28345914bab97560b745df482d8f6220b2721cb3b03462b6a56cc37906fa2b62400c14d25e2441c123890710020a426f9d2bb0aaa4aba6a1d5891a8637926f3c20f040a2b6a6bccdc305ba35e26a1c2dd1ad92d6e59c8b5b05be2c4260fcc1f168534fe47b874e941b34fc1748d4292c328344b041c5842215340e295de985b312416e8c2c9af735ec16e8df69aff1e3c73a86411afe4f8a21fc7af0dc6138c21f4dcd823e127a69fcd3f1b11362e2768dca977b0b745de8d8b1745370e6fa82e11aad367616e8ba29b2f1b949644d8b89da356a400c80103b1218e0d181a110c535fe1cf93009aef168c1bf4d3180b6553a591cb1b1a622c8a69fc2e11a7d29463728b1c941b294416e8a0c9adf280416e8a469a870b746a14d3185be2c1a5d3c341174d32de3c7878726ad307e58c82df16d12eee10f86a096c70b745d948639662218c5b14ba7983e05c45dd4b658d1232da589cb131a620ba45d34b1396262d926b1cdd5177b0b746b14ba9977a0b745d44d559776307ead88c1e9a6337b416e8d7297772d3459a82df16192d9e5b38bbb1be60b746bb4bbb9cc235525b3cd3116cd2b3e56795af158a0b7c55f4ba785c23542567cbbb159e0b745d34b1396260b7c59e4d319cc22d024f0c169286a27842768e0898cb4ee46e64c479abe0b745a54c338d0a40c2605cc0b0575307e6b082dd1ba530563548d3098170e247d382b7003a43025f9c39d0276074a5ecc78f0f2a57fa5e0cfaf0b2e56025bdc5ed0c7a1a6a431c38910f505c60b8804f0c8630540b8828f2c0920b63d28df08ce311dc215417182e230540438bcb182a021c0b883411d9113064168bc882e32f0429883311782013c60a8bf308de13040b895c3010e0d04037867106ea0e7c1c48c4716f61ec4a619343029a218c6bf8d9f1b2e23dcb06417197b201bc3c78c651aee36747218205075a053429f80c9181605c40948e529817066c0d08dc307120dbca02837089832f040278c1517e61e1c60584c1068201bc3388375073e307c7888dd71bce25d46e54c1fa98605346f346718c1a11bc3388bd9045230cc7344c0b8f0e0d045e08c1f09822fcc3068bc1009e30541a0846f0ce22f64114806f1816362c7344c0b840a0dd41c48d6f0a5204a4605942a9cd30214040878f0566437c9a4940506dd362e5e08c3383ee31d25e0c04f17820e74159821b17e61e3c8ce90df1827109c4274bc18682304c60a8bc128ee2fcc037804f0662192c9718c33029a362c6f68c612bea39926c5c14d0422337e7a1951298270d045e0947717e6013c3258e689783013c609839d0566086c1a08c15010e01bc3c7919d21be051c4278453178254146df4bc19782337cae54c13982a021c1a08c13277201bc1988d8b1b7d501611d829f06024b1a6c5d5c71bcd304e1a08c15010e01bc5e08cdf23561ecc198854f11861ffca89814d1826362a5f9c341009e2fcc9f7c39d0575437e3ce879b2182437c9f74bf397e6013c15b82bb071243040658c74a7bb1ed41dd50df814e43025f9cbf3009e0aec1ba8c15010e525a5f9cc15010e2fcc9dc804f056e0aec1c490c1014e032ca57839f06ea437c60a808727721eb4037879d0f36193c22980f508d608040a383311d925414a618c451aa237c46d38d871bb208141d681a10e5a) (q (ReplayFast.packedGroup 6 0x1f242aa869d0ee215041d7834107024bfc2948c82a60b083403a8922a6034f1497952ffa71a19941978d8b07024b8c15682cf25d2035c13652e3803a034c13692f2a5b71af435c87a0a56b1bcc3d086bd09b147ce06982aca3bf3a4c8b6845ca377065c78751aba76a17145c5806d25e5464e2e3826ca2db2254438513988e61a7a88cc6b30d621e82884c19705120242876c28b27c9437e395874ea18b04ec0a193f8a1871f0499f50c19cbe0de46dd50bb8dde1bb42c650b186960d1c2fd503583ee113a7d7cfc925fe3e627d3c46d0cc6350e3e3869e993f053c273930699131ecc10a845b0aa52bb637884d695d32ba46448aed05ba327a5adcd4316b53d0e2e687a09e3f1f2c78f4c83a7223d6a574cae905d20b7c5734ae999060b845744f31a9820b4c33790349e23552401693f900c20b4a16ac23705a93b4600c802101192d4e2d58b530c993b262bd85f29ceb2bec67e82e91a492f365e6927a86db15fc1b649db93b627740164e618af62e2a723cb471c160ba46e54e438ade15e43264df5811a0174031844e80cf0fec03392d69bcf018c0464ddf83d207c49b08bf3028654da6eec78f0f061a626e6c78f0f061a726e3c5eb0bce1cc25abc5e90bda1cc2092c12500a913fe11284ff026b1f0c350407781d22d5c03b412f826a00140974dc38b8a17da6e0c22f04ea01447984dad851605e26d1c27f1a953676029867d0b220a148844c058c0a55d25fccbf9180a0b7c5fe4bfb86f22fea6c5c3912719351e1e68d469af7324c5ff8377193135e605594af2a3a00b2620cc411b460dec6ef4d7397fa32841bd8c909adb0de4633468b8d1643b26b5c2c7166127f63d987a91be926ce4fe89b2966f168c59b4abf8c3e2afa416c7af105935a61068de69ac71eb497143038e720c0a6a5c59d20b5205e39c88169a93174485d46bf82be1afa643c54725b52c5e6438b171c46137470b482f808222b22e5c5cb105d293e3448a4e972f4ccc99c8b969a8f17242c64d198f5e153a54fc017003e023a4bfcd19153e25fa68ccd1912f2139c54a4d1989de138c4b94b17990e13a458b4cbd8b8216a42fb4c879c1238342718e0498d320c44324c63953a2a9c23f8a8e86cb029c1b2811b037530f600c8021011d30e691c8be51aee46c2616c0631da5308665f8cbb09ce2e1a605c92122be12c4251917697572eac7274be5a4a247cc13b91b0961f2c3c5f28d6105ae374a5f2c2db05ca35325f1c5c908824cea598c0611661042e085886c97bb12b488c4bcda56a12ac8bf4b29979a2ca48a04bcd895212d489c4bc185ae0b946b64bbd872a06aa5dac0cf01ed2ebe2e5826897572eac5ee84dd17c92eae2758e4693fb27f416b82e51ae526ce4d98c9c9753138465d4ba7a3f2483a5bdd6191a25268e1058129134521264248d0096f3085c1058bfc898313045e54b7381424c125b8d46b1d852dae8c990c521612d5e9a0823c96ab167c8f44b41821212ac9ed4b3b864e0c6a59bc59b0b2a479a599c5970b3a168c93c4b318b9609aa597c2771f292cb601b9386965312ac8ef4b258d4e1b4a590d1bb226a12b48e14b1f88fe04a48b64b199a323752527c5c10b4a17da4fecded05b635424d9ccbd05be321a4d3c9a71366293c16d89fc93670b9416b8a0a934f271c4d382df13652c5e26f8e12879301441e44b0f990a326416f8cac9617142c280815b09b12c1e70984e117912b8e3c787870ee64c0436b93e295b732bc65584e3194d2b5e1a883092bb92b466578cab09de2e02565ccaf194a13a465549cf87ea3b4c4e78acb0a3a3b424b0c96102e2013a565ced3139e007c24f4ac9808212d49c34ac386923a52560c6c11b992afe2cd937295772afc67c46ab8d562aea55fcc1106ee33b255dd1ab17c527865e690c31c1a138470b49cf8f2a17241ab9034930f083c1048b7491e337444788dd292c3192c027495fa86a27845e4494389ae2aba495c113028923c622a8dc890f713bc6e840ad83de02b2424c8491831218e205844a90930ddc678483b9cfe1b0a3eccc4f09de2dd2375cd1109de2e4a355d1ab041e08245bc468b8d160de41be8c388d1737041bb8c628cc31cb40d094550ea9197e183831a8c7b0a641c482b48b7b3f749ad9486863f0c7c1bc837d18790c7e63483771b8d0b0e6bc82e91b8505261a38148857f1b3427494da8293013c5d38643009e4fbc5d3804f029205de3208171873e0aea0a4c17102920d040bb8b7305ba2dc20bbc04f174e0524730817106822ea4198864317561e94331864f056e0a4c6ce8bb517422eb45d7853f075a1b943ec4171868205c40a48abb15a62b141be8e35066205c45628ba70cc62b2429f8ad10f4a2afc1d6892b125a013c3278ac10dca4d0c43088cd2aa61cac5618acb0cc2197c3c7831f071239d20a4c341174e013c3218149187e013c15d833106ea05240bb8c2d041a0b745de8b23184105de0278ba70292190c027817115c6379c56d82bb130e0dd41988b2315ad05260278ba702920afc16185bd1ca62e9c02786430662013c1c482b71b161e941028da102ee36022dec20505ba27341be890d10c2214c72983891a923b24a4342c38586394c1ba83891b5a351c3318ddf0a7e070c0948de88587081433183a705ba35ac29f80c305864d0c4338e530712352c0d08d4703c50c7e31e8b7b0576) (ReplayFast.packedGroup 6 0x1c743618f5b0b19119600c80290289009600a80248823170c379858c830b10440c2445f8f761a720c2c4f70a7e14ec29c840d1c7213e42978e2f02f738ec3668e3c8007061427b800302f6117c76e44638cf6226a22fc18509ee000c0bd88971e8d0616001800107c210740c2867b1136225c7a941859d021194765417b8b2622540c2889111261f444378df526260f549c08905095200f40bd400389ee164c22f8003200606148418463096a12a47979075091213148128df50fa221b41ec803d1dfd122608a853d0a72126c2948e1288c7164c8018185210614f429c83d510da1f4444e8df50912409483a84c5014a14a4722400388be108474584f70006118c27b4e8b9dba3f9c01b8889104a09147a34e85997a40f2201c4031edd117e000853f0a7210a420e8eff208e00dc442889308be03ac1f08eba8007164c29f8539297a14fc29d853900061014a3b8884997b00f401b888307b1118e2c98ee9007a118c8b683d882f73bbc0bd8ee31d0215ec65e44638a7e14e43428462997b39c477a44658cf6119244dc53f0a721f9c22e8893110900060008cbd113539f6378872488cb14fc29c80ef08ca2a2a65ec5ad0b52114c34d86850a7614e471085291c352dc600f8144912f14fc29c867b112e117244dc0010b523da42d6858f113522be29d85390a5a14c470c489b9df600ec847841d211a410a000c001113622bc2108fe6915f3d1c2d284031ff9226e00090031dba3d1c076853f0a72117c44bd0611135100e29f853b0a721a1422e8891113221e446d84030ace189244ac53f0a7251d2052c53b0a7a3842000c00109ee15cc2c780a5112a00f40c288a107b221b43e888791bea00dc7ae8f4d1ea63d8c28c84c5093122560528eca830b14f429c84af0e060f5445784f0814b000434291de806f14fc29d9496800313dc2b98001006e1694052886d10ee21e441281851d763a2c3f3804307ba3a8c7568519279e23bc742418590de224c29f853908be03ac5b88eca82f73bbc7628ee3277e3bd2054c8251d8502962c789051d763a2c0219380806f3ad42c78037114241c42b980a5279e3ca425a8088814b14fc29d8519208624144368879080a026c77d4001800213da044c53b1c0d000604485730b1e14fc29e8001009a018c05483d510da1f4443c889d07d61f9c2449017201e3b8405240a98002018c02680890a7e14f425480a910da1f441f58f4d197a405a054ce93270200f47654001811200042c780a910da3a4c9c083d5262600bc2578f07011606347b140a9913a02a425484888153022443c87e7000215cc2c780a5008a022c0b4818d01520f540bd8872815312bc054417b916214f429c84f3015341b4770903c814b022429f8539014a3c1c989886f11262252052c0890d02477a044c0010b1e225c02188a11d2621b443b8879104a1f4475f85a520ea3c2c04488ef1e5d022673e85770aea14fc29d8537008a04540168095080a411c05480ab014a3bfc7d8817b030a09c40444f0b8a7e14f4026806307d6409275fc8971d2621b43e88877104a14fc29e88ef1e523afc026806307d6407a75fc58f008622848388e9310da21e42bb85750ae614fc29d8045022a4f3c0168519012a101482148a18952228244bcf0b1ed1000606f85730a7e14f429c8ebf095e12d42548897286a117c44888930fa221bc9c0800107d63d347838f5d277e3d8a44bc0df0b1e14fc29c8897285e0f6275fc0df0b1e3afa450c3db1142122629d853d0d4e122244bc043112e3c2e2d28f6e9d7f14fc29c845f22da0f5244bc03d1df50f7629d853d09521a9c44b83dc997b010c2b9858f1dc63b0c7538f8d096a403c7708f18912f228424448958d02117227bd42b201214fc29d84f7112221e4780841d292e41323f3c53f0a76181420144f789ee520c84944f7a8aa3ccc65e8ebf006614fc29c84f704e20a2c7cd80ef00a2117c03d87e7113513de65e8ebf0a7e14e427b887d112a03bc22f44f7a85640242d48cbd1d7e5154799853f0a7a14e4785867308ba225c45884f721da17e47cd85c5269640aa27bc53d0a721bf4391908902de13da785d4b50bee17148154cbda856402465e9559212532f665e889b104a52e47b94df58a7e14f47854dc3808e0a3c0464cbda8564024023853f0a7a14e4229845d08be19cc06f9483212616a48dd828f1e1e17dc2fd8cbd1b8605fc27f93391bea38daa5ec3d910de51de4499476a973091478054b58a7e14f41f483eb269616cc0298f9b0bee0a3475f549781361012a2ad42b201251543c99092a8eb19ec22e5455a8aa4134a3a8891290714fc29c94778d0a1172a3ac53f0a7621e4202809b1e0151ae29c853f1bfd5156a2a90970a7e14e4780946b0d02118e0768462a8d7226c41294191ee5519602983eaa8ab50ac20f9008a86b14fc29c8e93285f45b422f542b9ee6168c29f85391d26477c437889308be0b9c1bf446588ca225440f51df8a7e14e48ef540f8d5e0be2a03c6050811200e2d18802a80b00c403d53c5842e50ba9dcc24705a518ce3199464a6b711c406792f3268301b49a053578bd6179c2c652c1a58209ba3b8c7c90cca1dc489c53418ba20fe299cc6f709ad4cce1b194eca3e7199497991f3059d4c1e2bc85710bf11dc63b892ff88e6157a641c5a12ac51dc633287c90aaa1a74318938d0cca)))) (q (q (ReplayFast.packedGroup 6 0x44c0f481dd02f6224435084f91c3905ee0ee853b0a72386408981e908a61a8426d84fb0dfa05ec0eec11303fa14dc00081e1223207dc20585290a5607740fc84fd0de2087c3d041f98002114c36f85ab0b4e1a5c00085a70b5616bc29c8e231c4207e4801908f1ede17746bb41f98002169c2d7867b08063ff20eec1e10816044c295852903fa14dc000911903ba257c36f850b0b5e16ac2d38ff70806420a0eec1e108a6102c22481130a5607f429b800122321dec0ee81d70eee14e437893530f421cec0fc421f8a3613520fcc3f3079a14a4362852d082607e20f0c11303ee000429c87950cd6199c22384d709b20f4435a81e109f2297c0fc41e18f2a044c0fb844709b2000435a8453088a561c29586df0b5e10aa089c1e108a6087c08984430882198c285866f0a720d0c1a389b2888307843c781130886118c26284411ce63ef4295848888272acc4bc8999082628d2244c5390eee075c0ee877b00021b1427e8e251792313c2098db088c7114c43144438a520782209c37b298a50e20f0c113112213e427d84db02f714ec5e3853b1c3a0004362877f03ae07843bb817a83f31b6c2c6417babce04a42988c4c826b14ec29e8fe71fe63b74086848f108600da089c0010a7614e42298113026a1e540bd86b509aa079c3508e1882f71e541658667000256dc220817b0b5e20dc00c8d4682f7198c000853b09121a942d585a70826100c0bd8e1a826b044c000853b0a6e14e422992d7089e07e41f984630886187c24484910b4e1a5c70c8bbb0d42089429784530abe14ec5e38dcf189a386c70f81290cf627347948e1d279e04d2248c3cf1c25122629d8a5a88c70f3c2d788370032384a221c4210827400c84184b109463cbc9e790748227114c089821e83f3446435a86b103f21352089c113081606ca0bdc67b1ff9044e000845302f61ad43ca82cb0cce19ac089858c836700042d785a70366100c7f384631ff9100e20187e720863d4c33d91de880721e44368885112622547498f68836700042d385ab208e100c847417b8f2a05ec26a84410885044e29c852914bd00060898529000106160d9802c800314fc29c80011bfd000e24886f306ad00060898185000213dc29b853908a6000c1e88e810922297c70486a50912133c1f987370b1a104c22692d71abe07f406887a1169612641708e20893314dc29c87330f8238943668e2289131a94224844f082607dc99c858c881b1f042f887a11da21cda001c113081614f429c840d0226000c00084f708a621fc244852703e24b5c3318e450d9a225c5f783490d95122622981130a7a14e42068a95152e000c00084f70f1e1cdc22485c5112e3912221c1ef03ee2f7c293440d82260614229817b081a1e543c784412a7a1352206c453022610340fb821e881b114c0c2817b022613543c6819d043f102c96b419d83e2110c293417b89a613440fb8795089d044e448853d0a7638442978499030a000c00084f708a6122445083cd026a05ec1f98e3f112e17cca9f866303ce089410f92d709aa1034207841d0f1a10444828019022504d609a86f103391226543848898af51fc1dd4489830a114c24c84d503ce04d42444a8788a6061429f853b0f0a1e5435081e9150e4b5c7174a87830a126422987850d42079c26983cd0dee1bc4379852f00022a1c27b4bd3a9620eea543c53b1c622a1c70948a18a7e14ec74581e703d2089410f84d715da1e542278e2f1c762f4c62b812909da2282745c1350d421e143c387bd09ae40d47184e778cc6371c3d044999d1622440c284531cee38fc00086a103d6079c29f853b0a6e14f47088dfd0de22bb424c872507e61e3c1a48c869d172244244c52f09ee14ec244449987a24b6c22792d70932127c1f9840d0052163273bc8910a5e13dc29d87c3091138fe0c284f70a76114c0f481350d421ef42444e318a7e14ec0bd8e2e9c2710342c641859c6214ec29c81851c3124164828ff3096a3c8a482c4a91209225e83884a9095a225a4c2c44908961e540fb84d8830b38c40c285390a563892482c4ad1e2921fe29e85390a56397a0c2ce310a7a14e470981851d16114c0008e311cee14e448283cd10fe297c4c2487f88a6061473b8e8b120a132c1e68e7309ee38fc3668e310002075c29c878f1f7a297c7118c4f1b621a9427e86c317920bd4094887e9d17114c00081851c6239dc29c83d11d021314248844914be1a92740c53d0a72384a73bc53f0a7238c46ff4e73837251a271fce311c7b14e47044e318a52029427b84f90a5e14ec294848882f714fc29d817a930b112496b84c507e607c439b8526920b2f6422447378e6e1cec2c648a18efe075c0f087771309226e068844e912f3ff4aaf8f28830b14ec29e81851c2214fc29e85390a52102c71b449b8b3e22820c2c18509ee14ec24d8185112314ec29c8e18893713e429784899c0e387c3668e1c861f13342218200830b0614001800109ee0c3c244411388ca10440ae814509b2044c2e2849a8e3b03449d7430f8a3e14641e7853f0a6e14e421085290a56102c53d8e311c8212d425486cd20e241d473b8f231c7e10443a6871d1fb63d6c187849b8d861632244c51f0a3206141e78003000213dc29f85370a72107421085290a56102c7fe8e731fe6400c53d8e311c8212b43a684110d9a3c547e98e3f061e) (ReplayFast.packedGroup 6 0x1a148f04b5589ce053c99a8c9e968b033c1694b1b81a2198c23892d689fb056c37884fd09a92c263dc8e7695cf1eeca04415982b252fa097d40b025d2ace37d95dc952b080407a8191012111160188444950f0af47c14a5f8bd642ea52dc57b0ae617ca51ac26d276601949744999ab2e208a4bcc519093d242612d82d2920b06841bd81c892030054a2848f5850654e246bc8d700ee3bcc7b08429083a108c840903b0b5e415246bcf791ec122ae2558ea684a3040411886a9020e20643e782510cad229e2a294a4914317e4a0448978af615cc2fc48958732527a448c64327dd2216067821b2af121fe2de845301f9218e35d830690871f1c32184730d3921060678924906b0e2415947f787560534408470b8dea0bfc196435b8ef20d6a13ec27d0e151ef622b8fdc8cd31ce4334477fa6823daa3bdc75f0f411dde5d793b30d3d1d5e1c881aa8b5f16742d7473f821a503a39dc5f10d351b6e3c6836e8d2f15fc2bb85f28ccf166c2ca859f257919862ca8b548bb700f470a80b48b5f00ec84644138826496a2b0c5790ae217ca16ac23905a90c3e1da87c70cca1e82057d4ad03a501de0578f451db60c3c0748e970b5e15841da83b1295e3f9403b90010c0a03146a584f7103619f441388791ff64b747cc8fdf085a17ba187c30f0b5f03141398f448ac301dc062879d0f160ecc1d7856105b20b5c16d82491b1222ac58d4561876a0ec4a578fe500ee400476d8605061e0b8427b8f448a6f00e40e080b689ef16746ed8d4a861f3b6c1da83b1295e3f9403b90011e8a09566a5803b049b3d2c41140af80ee3e846b390011e8a4dfc74e4077876207ac0f983b5075e0c3c1ba8077290a3e846b38cc7198a0d541bb8fb51cba302203bc30f07620ed412a8d670c260abc76d8f4500760314139823d1036208c3fb87ed09ee3ed4057824d037a00940b4818b1d2e014403b424d9e8a00ec1da83b11ace52bc47a8fe4815f0ed41d88d67295e3f9404d83c706ea031411881eb07660ebc78993d90382041c05787cf05ba093461844f787620ecca6b830d06163fc480390411e2509567a2830f07620ed427b8fa1295e184c7f282af1db60f1c04d8255007603141398375076207ac1da83af1e264f640e0823d184a308c1bc8561185e0ba43208c2a84ab3b6c01d80c504e60c2c7da8537047a095440d800d104e094a29bcedb00760314139823d1036209c08085af0a6e0c5c35490068b5f0314139803b047a0bdc6e08e970316158406f87f28ac3207c41f88230fda0bac1bb80ae8a6f3b6c06283b103fa07ac1da8c8105f600347378ffb051e3a5c07b80e9161113de1ba83f385260aca187c0c5061e3a5c13c80511fa213dc6b38fa11e8a00d41f98e9c861f3f4429b84f71ace3e840628edb1e8a0c3c01d82731fca21049728f2a8a6f3f447fd8edb09ee359c7d08f45048a206c97288411fca14dc1da8b0d01da106c7f5453783fa07ac20d80fc89ef0ac4a42430faae23d1401d95a1018a07f40f583b51ace09cc187805b1fbe17bc21e8feb01fa0a3c0768ae6861f3e840628d6704e60c3a267c717285912661078213159912460ff854103da151c07e954a891303f4244448d81da2d12244c69d2a95118e11980990f9d11160748d9c888715142a3808888831ea43ab4413a51a12a4942440b8d4e1232201c40322a212a48a74403896a12ac91743f381320c3e18785630ac220d414a430fa586087c40d856725ca0a52181c59705062a2ca4d8f76843f235c96141f98f921a620f0cd4901b64d020eec20b29b5075e45b88a683670ed433687a0833b4f8c34f41859bbe4eba044c5c507e90006000853f0a7637f42948088822714ac71c40a5836e0612044d46b0003029420581b30226022400087650e2a1b7a0bdc7c10f761b7a052c53b0a72386408987c70a76386c08987bd014a1bf404480010dbe16ac2d386810d0a423a052c89102261f0c29d8e1c8113044c29d817b033a1f0c70e8113033a1ef400080a502f61f2c26d80890f8e14ec6e7853b1c3e1dfc3bb86c50e0e242443481d726860dd429d809f06f20774181939918be305c14c82df1851077629d8dae814b05ec0528113033a1ef43e387c302f6000435a85730af61e149ce85f300021b143bf877b0a761ddc7038e1d1c36387c5e384ed0e0e41f4480867b1a7d0676448817b80021ad408987870f06114c2058449033a4b5a09ac30f0432142a089c135022638f209ac1130a7614a4703411382f6044c29e8539043e397c29d8e5703ba1bf400086c50efe1dec0eb877703f2187cac3874f0d461acc35a8915121e240c42981e118ba102c21485271ce607c46dd92cb06f6515c3308fff1cb604d425884ab0e0a40dc2ed8cbc83c314ec29c853d03c107e6089853d0a7214ec72b800108a607e42d7840b085507e60ee86fd0002087c089853d0a72397c29d8e570d8a1dec22986df0d661ad4205943b0a5a149c7398d7118ba07c46dd92cb06f6396c9cf891910d20b6c0fc8cbb068237aa10fc53b0a7214f4089852b1cad06e60dc873f06dd07e60eb8777077507862968e5683bb044c0bd8bef000214f429c8a95152e1b143bd81d70eee1b6c36c86d5068a397c3528deb03ba1d4c48c88691219077629e8539152a2a5c29d8e5706ea4304695937b054242ec9a9417b8a520294089c53b08a6)) (q (ReplayFast.packedGroup 6 0x2cce2358b1188424b5a584c6b50b5637924fcc46b2681240619a92cc8927124c5a682e31ba5235e1da82210106080408c80a71e211dee1f1875786664b321f1c077076a2fc403194d1272a0fe4769857b0b9a0b4c0f881e9019e509c0488017032e0f8c9ce44fda36609ec8c243e3a9a20f8c8e4847a89270b941738b3487c7481c8e4954a80ef0f8c048849300ee13f2308c2db161913f61a1891080ef0f8c04883431a920f8c031808d092601dcac98e530ce613f43218047162a327c59982b7120252bc2ff85791852189c99d809b1c8a237a27ec3e30712564a206c5ef0b8a38fc768809117e20f349f686910b4a1a3c7288b092622103471c90950c2101de2e28d830bde38fc03b83e31da202445f883cd0eae4fb434885a50d1e394427e8b0926ee42542068e3925b61d023abc3e30bde01dc031808d0eae53dcac947578b8a17bc00a82bb056e393c64385711ca901de249806307c602340238045075e031403b827b04e63d9c78291bb11ae12c45884611a7221d046c186bd09f9124e1f18091092627e2265d2db093d124e1f184930c22132c4e2461187c6124c031808d15d2011c26582b7120252bc2bc842b08d24cea265c64315d1129e34e869f0b8a4fb2249d4b307c71dec25384cb0ef638cc1f1854900c6124c0478047005e541c6b6861101be352403783f90af21d5c73b8e3b162a30bc68e9207083630a404d80b30fde21dc1eb850b18bd347668e82db08aa356268ec5491c061ebca488bcb1c5208444f588c3065e34746c94e3b9c763a2c1c8959a9d17089c1c183bf0f460cbc2a48ad1191a3a060b68b809cef0aec1c189008ef71dec2658643161d33eeadf8bfe997f0bf4196477b89260f8c30884cb1ada1dec5878cbb88e21a6a3bdc063011e0adca8382bb1c9e15245f883f91da615e42e6890107620e3c3d096050f99132e639804f1ada3524265877b03f24bf23bdd6051c3d132e6a48d6d0926184402783e30a92132caea46fb8b9a1bec6c144cb875e1dec2e68d8309961dd4386477b844e2fc465f877b0ade32ea65fc2270af232ee67d933a8ef71dec5aa864c8ef71efc3bd938887c7018c2498c3d1ada0f341f18cbf1cee0fe42b7857b1a2232ec97e4e7781a211bc23580fd044e57da65fc3e318e52d5623b948087c7124ca8386111a9201bc1f18e8b1d022d5473b9394997711e43e3819c96ab11bc65f8c9d170e083c5aa8e7719753a2e6c58cab1b163a2c16d87571c413a2e7458d8b1abd3a2e6428e818926541c6b686111a9239dc9ca846f0a122abc3864e7786a21bec5598ad705fa566a737c1970e1938ee656845519452fce93292a9096a45ba249c49306862c3a249c4771c7e35b4a40869b0926326432195d4892735b42498bf31c7e350e23c8d4297e70edc5874493876e124c5878d6d1c7e56d2249c3b7092618443e68d491c3e1e2c041822117e603cc2358063272a0fe496f864b26920e7c15c4bf3876e124c30887cd1a92387c110806301fa034406583f90ade15e41f0864b085614ac20a44938442124c1b6869381a211c407e44939ada58143dd8785010608841e6869301fa0344a9b939517e638ec249853497e7088434980fd079a020ca9b8fb317e60edcaed4d6d8c22018c2fd85c50bde4c1c9f68e3f0bf211c496787c70f761f246b64e3b832e4e726b6c0d101fa086c110808f1c7657546b64e5f8dd656fa308c3450c21397610593cc8c2318445874e5587122402728c5cd0de2360a727c61b06c60aba722c879085a101a308c4770c212c567228273162939168858e3d850243ea308c6111c7a1f0471f87230d3d18463088e3d868a2c3a308c3cd0f8238fc34f869d0b8a17bc6c180d11636184471e822101f938fe3318c2c9c7b1f0461e884f01fa4d5c64081eb0d7a229a71dc901138b0e2415d49a5938a269416f89ae9c73183430787a09c3f387c6684e3189de0534a894e2f98560efa711c1e703ee52641df4e1fa65638760278b449c2b192431b858c906b0a6441a4de5a74e163430992e898b331646f28e4f2b7e3952709c3130565384628c85349b53183430994329adb2df463c8c7117ee31f463f84ef2b7d30ee6d48d6d18760df46e24d6d86ee35b2703cb01280234ca6e0d333077a1e826ddc39d063536be4148f791b352eee3e18bba9af346f48ee84ab2275057e0af8c80966f52bc1c48d7896672ccc59b91c10b2246fa6cec81d0ace55da6cdcd9b0d0a39426cdd2670d0249e26c4c22901f922e668288b91a7135c68aa8d7122a612bc8ab4d71896212cc91e4d67a4ae366a610d5111841354e0af84d49a9f1efc7be4d479a8e45ec25791809a8f12c425a92ba9a571894a4d8244998f0e649fd4c9f993e09ec1409194993f479c139921099031bc426a4c5f8e1a30bc25884af18be32041409131062e465a640cc5f22920c5c9094c5f84f609cc89e831723d131768b184b324f52f065e08d4f05b63792588cb1105b20b5c59c4b119a9e0b8c5884151807a05425f7c61317dd30be617918704f646fa617c28104e647f2614cc29050209cc9014c29a3a209ec8c54b1584f64412488c91118522c52615c1e905a530a616c82d7167d2c5658a82e31aa5308e11286a08db719940a44319a3ca46c418c913a8223044436d4c178f0a1e5434f4bef902a0aa405182d297bf158c1ec4bc7a3aa) (q (ReplayFast.packedGroup 6 0x66ea46832f1421038e3d989dd291a251c103840d004615f41e783d1063a0eac0a683911b161efc0718a2b146e14fc06184571fba22fc3ed819b034628cc29387830f1e0d041df826d1855038e0a683ab040e10340d0837b07e629f43d488a12612038c9b148a189d629c21f9c1a1029a0eac103853f0186078c42c83f3290d1efe1038a83147e2ad429f80c30342115c3fb88cb26b20d1455c47b3928e10343d980c30f7b0d0c4b747b393ba251c3d98343065e25a23d9c40d09f652343d981a1068625aa27dc3cd07a214e429e853f14fa25bc53a84fb0df51ece20687b311960d0c4b789811b161ef44bd47b387560c74a4682070b0e008c2ba85830afa0f341e8885b1022051c0a9834104da1ecc1a1896b12e6521c26c82930f2a0b3a3d9c3431301162e1e683d109f6134a2a6c02b0046009c00d89da873325dc739896a86770f3c1e88a271ce62972143c381271905d6523817506821efc011857d072a0cbc1df826d03d2013c1694175948e1efc1cc83bf03d205d432092f328120a2c2c5833b114105d652387bf07320efc0f38cc7291a14bc4a38207081a0f2c1e683cf07a214ac325842b08a6286429f80c302ea28dc4bd8a890752068409482870172136c27084d3152d0a1e1e683d1029a053c0e2ca1f1df22a5a0bac1c512d605d451741c581860ea40d081c5151e2f0c17887b3050e4c220e2c3a90a7e081c2c385750b0615f41e683d102ea25dc4be88a50e5e1ecc328938512e622fc26c86e1119905d6103812909d615340e288c30ffe03a40ba4a19879a0f445158a7d14f225bc53888a5025213ac53a95fd1df2285a4e1c399271924ee49d8ef912a526b64d68ab10f662ada4d6c7ad0f5e2ab249ac9c315622ab44bd8a970bba4c12450c5750afa1f2432188a091af115c22d8a809063196c7ee477b85320ae237dc15b09a50b2e37882ca8d7b0decaa3440d8cde0f341e780db08a10f8e3318448833f067c49a430f842e0de4a8a428789de13941438a910de22a12178c3cd07a205340a781f8850f136c27282cb1509080e06d92e683f3286477c8a8483c31b34276824e826b4b34a68407780ee04d4639407780ee321c20681f907c638fc9a08203076a2fc496686fb026a1af43d087c1061e1f2414393e50b1e07843dd89ad1062018c1e688d70ef6023c0178693043619cc15e9327103e20fc1788d151a22345c72f8c1090630ccc0484287935a32ec57b420387c638fc0fc81e126822c2403b83b517e24b3437d81350d7a1e843e085d50f921eec3d1830f190e235c123806f079a2c6c3bd86930436080c14346ebaace2eca143c6eb1832340469b94e518d20a1a375cd150dd6153c4618831050d2c6e048833915291af671f88d70c361af2584c3e303f24d042068c9083f3103409a807707c638fca6893f50bde07e454acaf7135b0b8c67c46bd9c7e235c6439549076a2fc41e686bc91af4d9c0f092e88d7b07842e892cd02ca1af4156909506d22a52206c13500ee321c25c83e31c7e552403183cd081a15bc2bc857b0b8a17342e8930d23e61d9c9fa81e903ee0244046818b02d2065c7378017005e011c26a8b15185e317c77e88d704f60a042ca913107b621cc45884f50e06465c186920b2305235e753913d11ae527c8d981c1181e0b8c56a48d786a60d7c8d18315262a47a2206c3e317e238fc03b933b29a24b3409a941f0c26321c06d86bd055a05941da840d06c22a54588440d826a01dc99d941f0c26534496686fb190e036c1f18e3f2a921af41568165079a3db420684d516122cea206d33b29a24d9471f9549079a44249ad8fb3212a0dba09ac07707c626b471f9341166604d423484a6826b01dc1f189ad03c2508496686fb190e38fca2d8b33076a2fc4031840d0122023c72981e126822c6c9668165056232ec44b8134881b018c1e68bf100ee0f8c71f89ad03c2321c96686fb28421dec046816528b64d0459983b51a3a103444b869505764b5c09ac0170f761f1c965849f0a6a235c09a84d49a5f0de415f4d1d80ee0f8c4d681e12842394c9a082b1192311a434d49ad80ee0f8c643806329a21d9c9fa83f903ee02442e689ad032e13524d6c3e300ee53449fa85ef00c60fe49b382991a3a1eec3e487c70f46023400b857b052619cc321869b0576114c1ba8efd135a32449e28c95987e375c2de8da099232d2c5bcc2e31ba126b61ba89ad192a32746608c03290e26c6a7894e4935b2de42a893c5136226b46488ca10cb62ff268ec6432811321ea6094d127292cce599834b01212cce9ad864321851d5e19a941c8d7b2fc41e680152a0e1dec6f343e380ee0f8c2f794d10d0f507419a85fa87c701dc1da8bf100c60f341f18091011e30f406787c5008a011c7988767268217442e592cd283e11bc37d83350eae0a7459982bb02e20c543e685b10f42163435e868696670ac459d8b090d0d1d5e031807707c602440678767259a4d04237846b1a5e3ecca1d94cd2b3e14d21f1c07707c61d5ca6843e380ee0f8c03193410ece033c1a189f9995a32641748aea91af005c00a81cd03751dee0b288d7032e4c2a3b3d4d11da60b4a1f1c77b0ece0f8c4fc81711a2527e603b809105ca1f140b88cf887c70f8c9a0877b012211bc03b81e113f203f410d943b0a691d9e1f193410ef602442e581e116651d763b3875d0f41) (ReplayFast.packedGroup 6 0xea40a983cd07a2030440481470f7a24ec32e88330dc213641a185048f7b054c50488cb04161ebc0d2853b07521b943fb88330cba1ef246bc94b126e077c1a180c90cba500c496465394d2194c4f388a58c9605c2329c65314c119de23f941a8ca726b45358153114a251c15c88d70ca2194c5388a03116a038c49d926d118619dc5f048d791ae295a0fcc6e30dca07e246bc9ad114a251c46b84550e5e14ec1d48a6b02a60f341e888b50a9622fc46686e514263be452c48d785720ea4535815314e222d449d86e5106614cc4c848a5834a1cbc29d83a914d6054c10a845b191222fc49386e3114a235a493c92714d5235e46686510ca6235c53849278a76249c0a98c89119622fc10a83cd07a229d454288cd0dc213640a388110182030c5404a858ca2194c540c93b081a267253ac153191222fc37288cd0ca6280417480e292cf0d0c4b34a0b8ca219745054977879a0f4437186e512ed28be2178a2e94bb1b845854a33a2e212a48ae4a2f87960f348b484a922b1287e1f781449433084499842238446225250bc6db0d3128263d793de940f504468c49ed81160d324edc21b1769137e1e783d1119a554c39584de92e7161c2ba85830afa0f341e886e30dca25cc77c89689213033c48449c9819e27b24e3c6e5143507161e683d10dc61b940e249bf8a7a14ec54942b9879a0f3c15c49bd85d2251a1ccc3cf07a20e624ddc7c708f21a724d4c37b27e124ee1e683d1142e3be453a41df879a0f4449d41d9928e077c05d81d9269d222e1e683d1029e0534445499d879a0f444fd8ef9140d25f632e8ea092f7054c11a497795263be450e49639a7e2302165c15303ba536c108896282a70b2c52c815309ba295a0a9c15314c125b61d383ad01c6282245dc3cd079e114c22a845b12ed137e5518e73146d054e4bd896d0a7a14bc298852914da295c4c78a5d284a137c0d188bb14d60cfc27f8a1308ea119c1d58153128e295410380c3102125b64b684e114ad25ee52c82cb8596295a3f4c0c3129d0b2e26d82cb0fd213b453547e989b61fa44b6492785d20b84493495d8686291a493c0e3140d238e1a28a4691af103450248c5953a06ac4a9489f8a62258a3f8c65315011fa61e683d10df51f3e0fa87a08d5f0d24047454d8b4654a218cc42f20fe220c7cc422f845e16743029523264d0c463d48808846b1fa488187e907a247741e791cf0fe20d3401183cb003600f404d8235227635e408483d710ee1fe43f78131016605a4996423594ae048c1e787e9239e026c3f8803d079a471c1e891dd0a9a0f0425491e506320c448d082350d5e043444f83d910da21dc08087cf0fde0bec39f805b016e0c748c8837701c64b1244fc59b084e478a3f4cf790fe115363f88f79079a471c1e791cf23aa10bc3f8854d01be440c01e809b01661fa43f7887910ee2f7c203454d879a471c1e791cf23aa10bc3f8854d118a252c46b86730c86478c2cd86050c4e237c472887910ea227c1ec48d7879a471c1e791cf23aa10bc54088d714fa157c1748a46918b0f341e7840d07e61124225878703d225741c883be8fe30f2c8de88c507960d34011857d003626e413991fb0fe2238a462c3cb237a0f3492d834d04e20a24147834123f649cc52385bf0b2e08fc40d881d104e1f4c96e82df0bc5120601a859d1bb64b0a1a6c575118a15f41a685f30baa12045358927068e0d041988a6d12da291c509820f1b2e0df44ee8891131d0d361e5834d21aa0f3492d9273237a446c07488f4924f12041a3896d0662284c0a688c514d60d0452387b10a6614bc52b898f26d22982462c34909030f2c1a690d5137209fc8de434d8056008c013801b13b60d345238391069a038c5008a470902251c0d58a6905b62312240c34d148e0f9c1a089b8869b12041388d7721720d340749102869b0f3424082711aee0d348e348c59aee0f3485c91c72206014c0748bdb12f6478a240c3cb079e26e40d382e305ca4fdc4a38a6913ba50c406794232332289c4c7837709020ac43384481a36209fc86843e785c60b640718a00869b0f341e889471f22134c52c80fb124e0f041e7846b14aa0f9c1a690e32146120404d90d8890300f405987e90fde1f3c43b848107ad0d364a380fb08ee29a42358a550ca211d4530845304e22f6c3738595118a537c10b896d069a291a4bdc3cd238e0f3c8e7842723aa440c21780eb12ef295498d8946834f525413981a684b316fc12c4965a2fa12ac95949358f1a1dca450c5d50d31067e0cf88a1291e29b2450c3b71add067e0cf8a6d0f7618fc99f488b944a3be455047bf87560eb44fd47b389b6302a2c5c46907e70f341e783e287df056c2c542b988d64c6a0cdc96128b9038e07187c5148d038e52380e303360ae4a50898e8573251c15c83ef133a0d04173898287df251c1c98345029a08340b483ab063a1034011857d079a0f3c1e8938d27fa26b41a087850f061e1c1368fbd1c460b4c26c80bb126a14e446b8551117e222c3ed83ef138e33cc55b43ef85ce26ec4de89bf1392510c28883ee8573251c1a1897d06820b9c4b2419b81c6291c4a3832f131608741c9834113520b9ca4f8a2282eb0cac13640e3948e251c0ba89dd01c6066c1978a24833710340cd832f142d066e0cd8d8b07220ae41978a1e85730dec39684571cba16f430f82930571)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf4493592a3095628cc298814480f3295c22985870aea1b7c0138a6b052a100c03c83c103be08d415c842f09f50ae625580270056006c1e6835522d108d603c8027046a14d20efc3c100f20a5422985870aea1b7c01383cd079e0f44943842f03be14d47398a3714560fcc98d856c83bf29ac53687a5079a0f042c385750dbe0f449438295085e41e403c8453004e0f3c219833b14aa263c52c84490dc6193c45440798806009c535853100f21b3425a8a3f156a06b41c581df1302086409f81d283bf054c108888b2826247a03cc53108060a5422985870aea1b7c5358153079a0f3c1e881df25664a1c21782b900f2141425c898512762a0c53e840d12dd01e602083d102a64acc0de816900f2065c8724079879a0f4494380532252026c07580788573100c1e685870aea1b7c1e881df250e41e40a992b3037a14b4298829508a60f2c1e79177225210ac04d803d0c3e0e640b4818d21ca03ac029807883bf14b42988403052a161c2ba86df14d612ac0ef865308fe0ae20efc53108a60f2c1e683cf085e40a48b481d10856187c0ef8aa308aa2a9c32189e683bf10c4287847f14da00040a983cd07a21e9486f8917121e231c46686e5038a115c22a926d03be291c0d588c51df2288a201c4030a5a29ac1c685870aea1b7c1e583d124e2100c1e78453079a4974329847f0a620ae615c858b14a90ae652a8453079a0f3c1e882b9130a254c2a58a968ca7114c1e683cf07a229e429882b90b16261455189570a97116c63144038b0e15d436f8a6b07960f44201838d24e1100e22985870aea1b7c01383cb079a0f3c1e8840324ba152c29a8e73145628dc15c858b0adb24fc22d8a3a8a970f2c2c385750dbe100c1e78453079a49740138a6b09f70b2c219c3cd079e0f4425c898507de24ec541899112ea25ba201c29508a6161c2ba86df004e29ac015801b079a0f3c1e886cd095a28fc7398aa90a6a11fc550898507de2a0c0a28a2e852b161c2ba86df14d60f2c1e78295071a498214ac2950a5a0a5429885870aea1b7c1e783c107a24a64255916b079a49fc8258153253e114c1e5842b0c3e063c1ccc00108a629ac1e683cf07a2141477c898508061e941cc81c5154610cc53e439994d61e941cc8969143a084486f93c9123d0e6653587a50002009c372840d12de0e64219c4331266437a206c6e519c1100e0a98ab5130228943d78211049d0f061c68a6a852b29ac14a838d8d9a29b214ac2950b0e15d436f80270056006c1e783d1253212ac8b5853506ab05141f782cb94b211fc19d4295804e08d6286833a83bb1ebc2a541d982a60f3c94b8555253d0696935855524ed067e39a838f27ad051e37287068263009c1c6839f13a904164b0869c804f009c2988105131d009e0a3810514d604c44cd899503f2038c01383530b060abc52386cd0b0e15d40cf86df00560f2c00d83d1034a487490c84ab229a0d0c0a241a5820a29ac098899b132a07e452386cd0e5a161c2ba819f0dbe0d4c0a9802b0796006c1e683d1046a0d0c0a2850505963be41aa83070806488a0a3ca570a5a076c0ee8a6b02621e941d48153079a0f44530853903f2038c52382950dc21b944bb84d913f606940a3815b12e608442a788c3117e1ffc3ed80c103b10a561e085390f4a1cb41d48153052a233a1e0c1f901c61e940a983cd079e0f441e0840d130a114c2a582951185103650587f114050f060fc8a47043a1cb41e08375293d0f0636687a502a60bc63a98915052b240c30441f98e5a085c69741d78cee075c48d41dd879a0f4477c81db82a6072628082348263067c5364105833e29b40ee82f112e20414104895c820b0bc420684fb03ba29c40fc837b14d61e9439681a10752194c50280e30e5e193c32886550cb204c442d810503b62042098c1dd12520dec53587a50e5a0f0448c8753269a1af436387d50ad904161bd81a1101e216c0e489a9290e026401c8105052a20e4098472f8f4a1cb41d4878110d25392329c72d0752054c1e583cf0cba234446988c711ee153c35e82351512187c2aa842a881b077420682b90b1628144a782e1151d0bc60ee81f906f629ac3d2872d03420ea410282f10ca628143978a710f7a0ae4060894e8f7b054c1e683cf07a24c2454484670a52261422489bf0c9e4e5a397c53f12f9194e178820502a610340718a71235a539429f8a8910ce078cade87e883bb0dec53587a50e5a06f42c38575033e1b7c1a981530056160c1e5801b07a21b343a981dd122a246448188690f7a05149ea924f0e5e0e8c1d786530a521f2c3a087070dc2013c3d0472f87221cba3deca6b0f4a0dec39686cd0ea6246443483430e5f539452346538b0e15d42c1857d262d067e295819e8a27119c52a419f8a5e067a0fcca6b079a0f440fc419f94d6054c32987bb0a262a8c3d7823513ce19043978957042a067c22985531186240c3de419f8e5e19043a183cd07a2067c5238895044623f40f385050f2a13620cfc19f12ad1cbe320872e8f7b29ac55187af02a60f341e88b0b0a021e5477c869907362872397c3cb079e19c2289c65314c2295c299898f02a61cbc28980e28e5f054c53588b50b1625ec3978513148d1cbe1058a6b0f5e0694397853b07521ef45de88d68f7b054c5358a091196082c0d2853b0f7a280c4ce80c30fee259a3deca6b0f5e) (ReplayFast.packedGroup 6 0x467219ec20513d50cee296841481a3034496b432389de4d640ee88c285e30d044eb4029887200a216ac2d514860b5c01042d580420af44d242cb9f16008215ccbe700410a560a787a919bd00864ff823704724eac01041d78b1208ec2bb8585046e15fc5598333066a25fa010c9ff03ae008414a82cb08f50a564ff82d505724fac14a82f108ae0b2c4ad42b985aa0ae44ff832327d624bc1a0893112824f141ba843886470c8c15c89ff046e08e4aa482cd0f0e07a419d89af077e0e444d0433b86460d04521432393fe0ba41658a6485e3075c11b823926ce29fa16ac02113fe0ae44e082cb15564fac4ac82e906822932165c23704724d9a15cc9ff046e08e49b389ff03ae4fac15c82cb052a256c22b8a7e859715dc2bf8271046e17dc90342b993fe4fac0108aab05ce256214ac02113fe075c15c829512b10ae601089ff03ae116c22c8a7a852b11544a441d781b619bc16a40218a620082014c5890aee16142bf87fc804327fc9f59549046e534411c9367059a02ec0f48795100a08ec0f8878f06e607dc3c3864f0b1200a4010829509b614bc294849f05720bc41658939127a25544a681d712a10bc650a8a6f14e628a40eb8a7685970b2c1788989131a265c0eb899285e30bc45188a0f145a28e451e83ab0dd21e9c45442f18aee1614178861f0c9a0c8c5108aa503ae2a32191c2e90646362c529432383420ea4103853f0e5a1e9c35e8917121e217c0f188cd097e2f5a178cd0f13ca27444ef81d78dd2075a165c2cb1a1e278a165ca9b0aee161432682e91b16292a15cc79506790a5635085890aee16142bf84271a1e1ff2137cb6b052226da127c73b0db508d6ace95271ffd088e1ad832283bf1ebc8834185801206120eec6e5029a1ffc426890302e6567438381232a41076e2e3828d278d07662dd859704ee17920e4c7950f0e1c920e2c6ef0ba5066e8af89210f6625920a9c047011904c600487390e7a4d5a015c91115d1008e65a8c01193656fc65c401b8a163daa004c01b00122984011802b05be56f4500401b8262008a004c9dd0012238c00d8131937a00aa00dc02b00360b94011c131148d006e00488e302a600ac2a481c9227e0edc339800903b2006c0cd8349134d006e0b480090046006c357419b819e054c2a481c9227e46640e289832b7e0ddc4e5819b1355076601582df1402033c0ec9461137107661ba82b305760a64325896b06f226020e4c02b11762982015c02b038b0d2400440e38f82502203cd45b03e22472015c02b00f226e45348947004615f413693f50262038c5234131868a0022071c2d7140101e619a800880570f9c4dc402785320aca004c0790012009c0718a690c7e00aa071c00913ba38cc0cd8a4705be2802015c02b079a0f4423b80e30f2a2c2c4bd40e388be002203cc02b02a607240718079128e29a417389b880f30d1c03c40e3879a0f4403c815b09b21e343ca87850dc2002431f869d001218fc03c845301c6257400481c502621dca0e2c6c5114229ac3d8802b02a6161c2ba85830afa1c1448388c703ba4c5a071c0790056002453581530446038c9eb86c5038a241c46381dd14c107165358a470f62054c450870481c704c40044027804e289a03cc02b02a6008c00d850b13d900ae297800994da0ae453582950a7e1e9439581530b0e15d436f807914ae1b34071824f0012437c487823503b210d446686e50dc637cc01583cb00360f44213853124d64a8c95484ab06aa45c450f8a1a81c7002452b8a6b0d9a1e940ed82950a7e01e42c385750dbe009c1e683cf07a228dc4b681c51ce62a8c86f833b121e137c21a9297084e4a82004c009059609bc0a985870aea1b7c03c8a5714d61b34071824f03b20a5411a84350f4a14fc1e683d10ea6243c46686e503be3be450941df82a6008c00d850703be0d3423a808a84df054c2c385750dbe01e452b8a6b0d9a038c12781d9052a08d421a87a50a7e0fbc15c872b0ea60ccc48788cd0dc6271a127d0870aaa419a11ac15307960f341e884130aaa4a0a071ca5714d61b343d281db004e054c1e783d1146e07147398aa30e560bc2004c1db14c2295c53586cd12f60d54011857d046a038c13785870aea1b7c03c81d90c0a295c01383cb079a0f442aa926b25064a8c9b79209095608c42df917106160024916423586aa0df411a83ef0aaa29ac52b86cd0f4a01e42c385750dbe054c1e583d124d64a8c44f84ab041e093c298898a86ab0f341e88ef906aa08d62aa823486ab0f341e88ef90a010cee9418427251d0b2e39582b9804e0cea0edc3cd07a20ae477c854903b50ae60a98a6b00f2295c53681dd1186240c01382cb05722842165c15314d601e452b8a6d03ba230c48182b907a20f3c739815314d601e453681dd118223dc16587af143a1cac86f87530c3e0dd41aa877b13a50d5653587af14da054c03c81dd0e5625ec4638549052a14fc1e683d10f7e27ec32e8a5d11a10b2e535838d14ad0a5614a8a6114da054c535807903ba230c481829512f6295c5358153079a0f4458586e10c110ae63728608852b144c52b8a6b046a14c4219423594ae01e42c385750dbe009c53583d114da0b2c36692a283bf295c03c802714d600ac00d83cf07a2077c3668a3f1542260473985311552051458f899e83bf295c03c85870aea1b7c01583cb0036)) (q (ReplayFast.packedGroup 6 0x4e1c37e84e30b5e0a3c0ed8d9115b63c3412482d31abd07d60b583d30a8215142008f250906129426e84e1162e07d45e444838a82151458b88b51c1110060b583d3080222ea222c7bd03da12ec82881ed02d655cca8595bb20d63f0c79086a91142139c56442f38f7a07b425d82f30bc2001cabe42f382d61ef40f684bb05e6222c02a904910e623a440484831eea1c0c222448382d6120c824488b80aa55cc09287d51ebd202677895732b763c0c7c38ed68fc72fc422147bd8f7a110c5f8805501f20bcc7a787d58fc605aa3dec16b0886151c2f790150faa3b9421390270f7a3f523eac16b07a6129425188088f7b110c2a385ef10ee2094a0c8f4e892301841469446891b110c3c48797048e076c092872485e705ac1e984a509461004ab987bc83db15144628e0482d707b421481ed08461e6c3c4869d03da05ac211849082d707b4179842320b205ac75c905082d707b4211844317e2405425d816b2ab201520b5c4db03da108c0b5906b0f1215143cb85d50e061c9470b41ed9e9207b476f816b201615042a385a1091a11ec20c84270ce63fa48029419266e4ca2246cedf007605ac80585a10faa037cab093268913558412241ed89123fa47f78edf08862fc47f1842f03fe07b42a380fd091912262108fef0f3607fc3c4854103da151c244480fa8321ede01d95608b5f15042a2833506662aba28ac5bf103105ae2d78edf0b5e110c2a085451cb23fe40b58f17000e1c640c58aae83eb15042a186d92b5105ae72c87b70e3216bc091854103da07d42a18515062a05ac80247b78b5e3fe42a08545162e16bc02a83fd024a1bf43db8f488a2b16bc72c8ff9080255cc7fa81090a2a3d5c7a447d58136026440745afaaba110a222c8051591110e2d784430faa3d2444a805511163d3c7668e8d085211147b847d58b5e3b3474684430faa1bf4391871b000e3dd440284b516591f569f3844282d71db40b545af888616bc3ea93e6901355cc80c47d5806a1bf439188a88b5f3a0c3ea8e9b083a3a942148ebd0b5e108c75547d590121f5475348099d06110c7438809000d1f5625a84ab1d8255cc757477b84fe4832221c8c90885178e40e87d31e75110e7588f650886108c4198ff888873d9475884431046178c7fc84291dee506484245e384fe1532221d0591eca3ac43f2827f0bc60154221901b00a600d403d80eb1ded178e2a0854707fa1dec1418a8b0b2e483440e80df0fa6178c33987d4848315142a18240919b3d7ca858f08894b1004252900b1e6a128ca85907a894b100425784a51e2e542c7fa48cb806a3e52464c8bb118b15042a28b1706962c1c26e84eb178922ee2a08545162e382470288b5869613945e148a980aa0ff41418f949143167cac2489fab763e7a44ac5410a8a1c8c280488b8a8a151c54c856f1cd521a6030885f85164b5242dd5bb1f9d1f8e2cb87e290733d7cad38f08890309fc240479fa94640623c8c5c70bed1bbe123879f0f221e2437781250b4e1c64a7f483384fe35da097c041025d1f5e02087d6904312ec9a5410b9e723dc47a78f491d9a3d7c7b28fd50976042a408c28f03160242407cfe917d23e8a404c5410a8a1c8c75b48058d4e1aa43f4c7e91ebd200e30286071eaa2fa479e47fd8a8a150c7df94a320711fde2a285431f96528c83b47f1847e208440f88e9263e1b4c2b592e08fd356ec79f47e384ee51ba3ead54b08f6416239dc73b18a91f3e8059099105e413a3dfcfbf1f8610bc7dd47bd800e3bc23dbc03f165d1e0638b93e68ef7014402980f88ea7083c591473d8f7652da39dcc35187d1cde1bc91ac8c7718c431d84fa8e6318d4322862e8b0f1eec2c34185873a06122c3c6410b0e1a72245cd491ed50bc608484ab09150ae6178802105b20bc413882b885e326dc010894505ba0bc4010894505ba00a41c88a4288ff139caf842b9925e008415c82d708fd093e2398643049e210a0aac15503311cbe0358e9e8e0b0e040d546ef848e4f0c2e3812481b3036401642bf842a0afa0d1c1a327d24d54a72424d81d200d41268da28dd311dc4f446e18cb20da40dd46c78b3e4daa357c4fb0e6617ca352c5c91e8500260048b368d4300246f2467780123852330c00929a919760048a5e8cb3002439b441180121042052c009014902be00480ae833b00240ce465580123c42329c0091bbd193e0048b568c6700246e3462f801242ea2f2c0092189163600493568b170024319458980122b8a2c3c0091afd06a600481a88b0b00243524583801254d22bfc009213915f600495368aef002484d457580124e9a2b6c0090c5d152e00493468a270024986450f80121cc20abc00902ad0556004815482bb00240ae450580124b1a016c009005913ee004858c84472194430884d10a6088a26fd08520b23fe481f86811cc512fe16382b7009d127e3548c828933041c35488dc88ff00a41c8894086770cec215445f8f1e1a7a21cc1f30f9d0d6e105835a886b1ebc3f143198b360c62001c57b000510ce0218802886300ec46444138b461982201c21709310fce3db89fc800300047f643ef80023aa21f3c00120b90f460008f58879f000477643cd8002418a1e5c00120650f060009068877f000482b439980120af401093f8802314ec008438d8756500a1c5c5c9139d0d6e3d494ba86ab13bcae3434d8716) (q (ReplayFast.packedGroup 6 0x3e0c15e8490802305ac02080550956002c1eb8877104a0ffc00883a51e0650647ba400b80aa05ac25580110a8e110c00685ef0206002c827902d085e37e2005c05902d601542558547088600342f7804107ae21b43e8889d001640fc808882103f63e244348fbe801705ac020805509560f5c43b88250a8e110c00685ef00fa002c7618f4e801705ac02a84ab00820f5c436889d10f21f4408184bb085e002c178407d82d60154255804107ae21b408087d100b200342d38547088617bc081845307a607fc80d8d2d1f2608dc0ed85c709220c7439f8fc70d6e1a8426f8f6480b31e0400640558a8e110c00685ef02d601040818055270221b43e8887900b201f4ab99019207210bc696800b1f1e03840ed83271f8901f602c816b008201549c0886d0022413c83d807d10b501660b58041020601549c088770fde00441ff8059108e0544781405997d205ac020810300aa4e0443b87ef2ae63ea40a88ef080ab004402c83a500aa55cc210907680b300440b5805920f656ec7e7807d10da3a4c7ba407d820e040c0088547088600342f7902d085e1f4408088791a5a002c7ce807d05f101662a38443001a17bc0819573203210bc07c886d0fa221e4005805901c23f12005c56b0ad2002a07cd57302d63a4c7af40e1820e151c221800d0bde406408187d1020234b417c8f8f00fb0c740ed4055874a55cc81c4011802205ac2cf8041096a07d41ed401180aa05ac2cf8041096a0f6c43b882510da01640088ec31e7d00460b5859f008212d41ed887311d221dc3fc886d020200342ea844300de15042a285430d5222840838657117a0bec56486d307563b5410287a50022248c3f0835b1cad016643c87d10a8e110c00685ef020615142a1823b05ea528c3fb9019084216943fe81091a5a01647c7861303b6171c17f84fa80ab15142a1805500fa0384119860701f25362084c10308a615142a187fd16e61efc217879e81f305ac2cf8041096a0f6c43988e910da040443b800d0baa07b41e186a91142041c32b8ac90da620641d587a5049600443f092f081c301540b5859f008212d41ed887311d221dc3fc886d0202038435488a1020e22f417d86d3040a17f2005c40700160fb2070c07d02d6167c02084b507b621dc412816b1d861fa203ec16b0b3e010425a83db10e623a443b87f910da227400685d5088601bc353930f164a2d041788ac9040a1d24491405582d6167c02084b507b621dc41288ef00aa187c081845302d60f4c79e8be90855016644f8fa880ab05ac2cf8041096a0f6c438931f10ee1fbc2a381030a8202643fa86730166037caa5400d83da05ac0208055298e21c498f800d17d2108402c827702d616540818f3d00fa3dc202cc00d08420ffc081816b00820154a638871263e165409280592132211c03ec67b0fe9016602a807d001a10845f4816b0082531c438931f0b2a07b402c82f301c2177438190850fea3eaa02cc4db0886016407081970b6903860068421020605ac0208055298e21bc3e9859507fa177c363867b0d521fda02cc00d07fe05ac0208055298e21cc47488770ff221b444e8595088601bc08486a7261e102c5928b4105e2081447d814f01c1003620083e500aa07b413d8e6d020605ac0208055298e21bc449887311d221b443c87d10b2a0ff40f680f9024a01f42178f7507da2014005800d00b2015c0958ac90da610143eb85dd06221172200cf5507cb0154081816b0082531c43787d307fa18921d2d0990842413a0f6c16b00820e940f694c700a907b61d281ed02d601041eb886b262612ac1f287811ee90f96845957320dd0e961d283e50dfa100443787d3020605ac02a83fd0b2a3eb21f2c86f0fa605ac1f2805507fa4eb21f2c3a507ca100643b87f910da1f440f6816b0082048c7ba95731ebe12ac41c816908021e047b244018a8e110c2f78f4f0a8215146108821051a3ce21f2c3a503da1c647ba43a5874a07b43f1840102d6167c43683c3088620142228f7110060f941468f39046214521f2c1ed100a05ac2cf886d078615142a38ca3194e26d41f28818888b07b43e881030886151c2108f55085e34b479c828d19450e9643787d30fc610040b5859f02060e9402a440183da3d3a179c16b0952165482481f590ee21cc3fc88e9080107b66bb816a820707b4081816b08864f9c0fa8f271eda3d947c9824184e635da0fac16b008207b4081844300de15042a184871cf20904179908b096a3dec436887710e604043fc88e9080241bcadd81f51f8e1aa4008933d1592047470c440182d612d402085410a864c3c7008b2485e705acab9906f11563d92120c16b0b463d920fac16b2ae656ec84588a11f8d07b61a581ed2ae6040c25e906f02d607d425586ef0e323e4c7b287d500a907d60f684bd02060c5c79341ed88861e243cb84bd0e4a0a3c3c487970e4a040c221905901221e6c0ff8345066a12341698b0f0d222382081c16b07a6110c2a285430a8e1ef40f684bb05e611140fa9573094a090408186fd051e1004a838a9f094215ec35185810ae617dc56484150ce61a443e7440185e61ef40f684bb088a07d4120834b020705ac1e99573094a110c2a085450a864e8c14785fb112e1a44250810327b6166c2cf9098848305ac1e981f52ae61294a8584430f3607fc2a085451d8e3cd4120803d0d52) (ReplayFast.packedGroup 6 0xdf45b7464583e610e40d686449193345c1be8c10918b42cc7bc90ca8127345467c8cc919b6024c68648bd89b655043ba4139828204e401648bb8eea541c9288be5222a46c412280610076208c81187ed2af6485245ac1b10b05122601d84889157011454f81448217031408548a999f244fc68848a19a2e2e4c67c8c110bea342a117c3c7045d227e69b8b991a6a348c4e68c188917122c55945239a0234145c88d0720be33f20dbc57b036e148c01681b1272106de0db81b50e8122565d68d8d186227646c348939aae30946a889d91741059e09281668f7f1efc1d1488b83fe1b7a43dc23b267213ea438c04121e1006e00d91c91df11bde37b85d290df1994598486b8c5e04c21b9c3a305fa0dca431c01b0a11055eac8815690bb15bc2bd86de8303029c0c0950690b71014a0a460ba322471c05091ce885f13bc5bb40a18c16028421795b31a59055ea83815706c1024e3d8809289bb329c65284dd19551dfe3bf8ab2908f2abc3b59341156520e687492b723c623d49454821814e0ab415581b10cca1952154d2e30551204e1b3824a820b1eec082480f977221ec6f7480b86ae07dc96b4809829a2924a394805966a2d3c33f8b1c834b0694a20915c8c5b07dc31682d2900701dc7b581da8ffb0ab48f985c725c51fe629494588fef10ac294861c8feb12d45e847e9814e0ab23f1d3e52a611f862cf85a3157e47aa3ebc309062604823eac5c526710efe317872480af0efc91592812242414c93292a900ae45ba3e7c3410591191618c87408c6b1eec34c440f8c8a18d437741fd881e4b5a0f5c1eb03fa03da22fc78308bd1efe29687408f7b01a41334761809e1f3403e409f8dca027a37cc7610df10a9e15381e92c0e15e40fd47a180ca09b22f0c01d0bc11e7e00383f686c30c2419641cd86c207341d1479b95b632646588cfb19551e5e64c913f19551e2615e8021076a01f416986ef0b9e09b23c0c4270abd1dae26d90648c1f183c39c84fa8bc3004c2f044e5914e1bdc27d401180222f0c6f084e51bc5138656f8b3916b256fc5ae4011802213ac2708dea8ed33ee4188819a857f085415f87791e351d7e5638b35169e1d4c58e475d84222b123aac7c722710e1632c83848e7f146430e4733895612d4894472fa1e643e425490f68df31dac03e46f59c2210aa1f2c3e507f11bbe37c86f509f51b9e27686088d8f351c93a46bb8f5a1ebc71046b797de0b3a357c12107311a9621380fa8d4330cc9cd468d8ebe1da403e40dd8e261c8403e40a3814603720bec17d0312016232bd36d26c1186601485e583e207a42f281d282eb173c0ba458980521eec2c486988c0f1b642fec7b90ee5178600f86548b6b053410a84ef15b251ca2d7c1ff02d60c6a2b4c0ef0dcd059e0b380588ac71134aa54547851251222a2c19102fe01620c9c595239506060c0819300b1150e32c84868a8307ac0fe80fc8a4b17a431d445788ae2bda28ac05f109e022a27cc7850f2a1a72278c8230479115e22b8d0889cf013c34e44e38af2403222bc4571a210ffe03085c7051a0ffa25ec4cb0ac612f226fc59d0b424602265c0ed03ab00ec0ea84ba897b03b404d95ab097700ec7e444a5916213c2251c6f106ad128630284f681271b94049448d961a2cd416b8aea890f186420a44838a4a10e2238d2f32b2504c61d8813100f9118e04d880e88bb0ebc3e481f4888b0c2415d44439a2a34342718d1087ff011c047834b07fd102e23892f4812709240494407827205041cc44058442033c02c4401a7a6184c21542a3854606d4a4592e887ff16a42fc43c584fe0a04877406980d2019402c40578b3e00f435483c5020e12d498988a107fe21b44398205270e06fc08088e9267a0bec369814d0e5a1e943aa880b11ee118c02b881287ff12d445e93931ef50ff62dd8d2a85e313b4a33423389de1ebc88392f91c6106ae33287c9075e089c06781ab046656d20d5d431035619943e483af06c2029c1788815055a5024388930687db1b7c1f686b10d661a3434a807c87db3b2436f43e98b3a08fa003c0070e5d0f9600386a4874b001c3574319800e38e2188c00709950bce003875c85e3001c6e0424b800e218a0d9c007036508ee00392b48467001c9804201800e4b6a0ffc007223107ee00392c0819b001c06641f5800e3d6a0f6c0071f8105ae00386ba82a3001ca7d4119800e0462095c00724a9049600393a8821f001c399410b800e4f0a084c0071f2d040e003937681f3001c98840e1800e043a03ec0070f410166003820080ab08241bb8bd327e500465dc84dd176d003e0078011196a1394659401189d62ea2007cb83170a13745c3400d800e1cbc1fc4005801e0014059400b8f8613e473e40078a8e110c0b583d30206002c006803d000e17bc02c80550c3e3c247a7950b1c960c6400893811eaa042c4368be909224b945438f3c80ab01647b880551c9601642a384430016003400385ef02d6040c01e842100223d3c7b288cd1eaa0f5c25d809b085e21b43e8887907d2159c203405580aa0166006816b007a2172006c00b02d6110c2a08545001a3b1cac18e2d1ded01560058f088023002c0b588cd09463d92006cecd1d4e05aa005c16b00aa12ac753801100b205ac02a84ab0082002c1eb886d25ca10845f4847d0a8e110c00685ef07a63cf40858f711d9a)))) (q (q (ReplayFast.packedGroup 6 0x211e00d91b48c73241c68240a1a42e497c8fd925b01424992305d19b0c164752246d1f923fd11e613991472796483a21bd1bd04e647ea200c5810801102e3e38c2284d7123416c82e31a99006e13584790036518c00d8643086e556413584790f8e102c4dd89250196185621585290c2909ae13583350c7111de6f88def0f4a11da410c27f21b51f8eb0990e68e0b46c488a92511a56491a23bc6ab177237ac6a88def1b4e37646228df10dc6053c1d688cc84d711dc00d946304d610da20ac7e30bf109ae23b87051262213c31c84f910420ecc19685c71f6609ac00d944928620a4c14d944d1246508caac886b0bde18e4498884f09f2208400d832d10de23f415d873d10c622844988639108e213c27c8821065a21bc47e8313062a0dd421584150a3246b40cd8dca90c7218c31c486b904221aa1afc2b706be0aea498c705088a006a410c01b0c862084b02492f84021352496d42929863032494c4db1285181e1cf86068237046c02c492799564f1464c46398c7210da491c01b053a50c231cc01b0c721c1415d49219f92529c9944671871239a231cc6392ab2006c38282b70c72076c9fa8670923f00a42be491d97fe32c41be8c989237032c1574919873a194c8cc491782b653843cc887a921f243c6b9837d06ee325a487cc0717f62ff21b5c30106d523ee10488e091c733045c38cb5193a17d460148e18f56315a46ec7b100a9233639688fa914338946278dd11362228245ed2512362434447a92409177222c18d47518f561d4448648a1989e521c6d84671871252bc338488586ce0c6a434cf37052105760ae84d490b74f1439d837d10830ddc6db4821851e10da385c0a7055d10ee21d801a8e0b190c00d463988ee18e2188c11906211ba65bf95bf16d91a4e3d489630aa118e6a31801a83bf4f840ef456d8c721eec2b6850f114d18cea3994e91c61148e07a80f300b1006e23b801a89cb139403e4443a73633a2082c8dd0cfd024e31981028037006c049828901f5006e082801b068e31ca082c477020a024c14780fa86e70dcc5cc435b9a7a0de467a429591c62e42082c477020906761bd835a820b03ec0828227045203d410d869b0c7e06741a488bd05290dce5c88b9f2b7e2dba0cec01b18fe31e46388bf700e256fa082c4770d3618fc08283350662006c63f801b18fa2df44d0960908be0cbc638837318f21f1c63a819d03ee1c2a1b9c01b09de56fc5fb834d18ee07e4637410588ee041216bccd91e8233a214acc111a2e3444adf8cf8820b013c34d93f50126041407e863f0196532c45e845f29022e4c68a8cdb19f222843a941599726336c0b68d10820b0d24049cc73003709c400d8093020a0a542e3815905ad09ae0ac822100d2101413542d788ee091c062822113d2216a14ad3f500360d0caea417b91c23402082c1050666006a082c01b012627240828271048e031400d822101261ba43de410596d6024e00d809302fe0ccc13895570036020c03f826d04ce15e4a1888210809024e00d8093032e5502049c01b0686006c082817b052a0b5c199809285af006c0cb827104421a4c0bf87d513de4fb423b84f8812717549fa8092852b0414487417b809e006c0cb8d43020a1c34221817b04e201dc37b417b8036088408281970e1a110c34989ef08ee305a082c34b003711dc082804f086e11dc0bd801b09222104a1882710e0a221414a88fd1b9a22f4a839307055a3ecc434836f06ea227a14ac17b0036171c138870527d906ae8d88ea72471006e23b8705003623f44dd84f904e222f403781ab109e3ecc1b0832d197e0c2c9b0807710c60a5200dc27102f61c140d5868f094e0cbc2d281ab04e230f438293070dde225c54f88bd00de213c7d98361065a32fc1859361052a006c28342958e0a4fd40d595411ed6227c5cb86ab052905ee23b817a85970a1414090b882f703ec23b827103561c146a1869b08be305ca40869f059623340bd950701be3ecc16b959104c60114a65936106e2142c1388abb11750b5e1388c17119a01dc2e9417b953e541c2bd856f06ea055c0238045109e3ecc1b082630ba2532c1b988bd1dfa218c0bd8523033646b469142958d160b5c5c88d07052a33fa44fc523235a227a466d48104e21a6c22f8d430356541c4668917289250c46d482ad1f662e9248bc705117a0b2c34d81ab0e1a142455982ff0c75233613895070e0a350ca40869f0f46305c22f869b00de06ac1d98375109e0d84a2494311b520ab41af81ed10d61dfc6868cf9172611fc68a486b80ee3eda3bbc8cd17210b2e13882ca8c8b06bc3224705866a06ae138877710d6245c0278897260e06ac4dd93ed0b8633e41d7845d05e614a438287408357245c138886b117a1ddc67c81ab2766246428581a6923321ac68889170baa01bc5c98d150466336a48bc777009e2d5467c486b8eee0d1467c47fdaa0e042439a8814820b18fc082477784e20edc3bb835085af0b5c1db82712c0656fc604477788ee09c43bb93f526051dde3e082370eee50c433290c31b52505c967886b0ff901c668580711a2124561bd8cea921f342c68884e91a29241e60e837d1a7902761bb809c85e3081417848fb834225f2471cb9f06f22e3a470d5f31a6d23761bc8cf091af04ec0a1802c91a31ec43d58d3c91430dd44508d1729f20de467648cd973e) (ReplayFast.packedGroup 6 0x56f445081d71b5e382a0b3c71b068a013c668932b076a50cc06780dd0302186c99988850559054603c8345066a003c0d787150e1e1b5418a830d0576013c18c804f119a4cac6689433076a01f430d80cf00ee054407a9507153e0ab49a983692b6e059a0d7c079068a003c46681af008a0c4c15d804f061d06be03c8345001e23340d79559008e0724a838a9f07c256443308571201a3342131c07d168a393a113d27322f212d495c41af84c6066c11381af00f20cd40ed8345001e233415d82b702e24fbc1c4829301222c3c06794d118ea0424194c1d7114106be131819b044e01e400781650c0e072403b8345066a233415d82b727de0e2414981af002e024458780cf168a31d49e388a10af64eec57681d7109d089e03c88cd044d06be0e49507153e06ba18cc8cd008e0c3e66885e1011d0bfe01e887085e700ec01f90f284c701e41a288cd04c3382c1308ca483af114c07a885b03ae375a130c2e51b95089e1a294e283af30fc43f8da0839b05b466c41c58992147429141b380c63e920b2c78d0f061c9203cc00f00f20aec0488079119a06cc0e2804702c907160278a9f2a0e233432a840e83674e340eb41658122233423f804f00ee541c04888cd00f200a4007835119a2387c1d98261286605d47b68329064e098c59d81510a4605940d987830a1e222a0d9c04f0ec21d9403e41658ae21b7415683690ec105460278cd1265653cc21581512865055e372814d268905469d881b90c3901e6466807902a20e445874151919a103c03cc309062a003c46685fb0122541c54f87c506a2055c00980470b6201dc03c8165073a0e7c15b829d036611d40a841b3812211d403b83511ed623342fd85b1153e541c048876b0f9a06cc25f870d0f3506ce0678863076a2d143c4832904c61b842914165876a387c0278175065250cc29186f9039901e62fd83150b621f141a880cf10c6213c6c494f300f20e7c15b829d0f9a1bbc1b084bf04c61e242a1842a82af2a7ca8388630caa1e540ab415190c61bbc9bc80cf076a14243e68ab302ca098c6b585230dc21e22084c73f085501e60678d89076a387c0278175286610ac9d8861d0df21f349a94057a8662c3a007c077187a089c02b88cd066a0d140a886c50e2a1c6c38787190b561b6436a8315061a0c5c33b800f038a15d4587400f85660a4c61e867700ee024430f88cd00de35acaaa810905e601e4ade8727001e114c35588a107e61a4c6ca8e9102da2f3a007c84f11362bb400741518852015c1a28a9f2a0e233417f804502a2169436581af8caa2c3a0a8c22705fe0c4c1598613008a023c02f95072b4a024461e8a9f0afa3db402b834501be187c0d988ab037a086c0c280cd02a2114c0d7870b2b7a0c646558c93195232c41878c98863330bc58a84130bb50bfe02b8335153e541c11388cd06320c24ad282b308aa089c18c85b300ad008e5fc89b300460fcc17f45b386120acc1a2833500ee2a7c04888cd161e0a6418394d70af61bb49e38b45039256f42818c1309b111562d2871f0d96204c081431980ae0d1419a8091044e233417e831a85e7086c0e981f305e619120d9c2b30c26569432387b912c20efc5a2831901b900461be8da0801f16cc159829903661c9c0078705121e30ec34582e5178e310414084552549003e3558011001e0b945d58c3b0ea237145fa8e6522e6319a2e9cded18c22fb42fa8e64891748e47bc91b080472f04011411f8472047ca6b829f00590d8e61b8c5b06f2310a113c057119a013c048834519a22d14a198335278e390c3dc87fc81fb232467c4057919a17ec02b832f00ee122c213805701221f14aaa839127061e143c385d30052089c7d980fd01960d8cacd448b919a015c048847f8f8a103e66492ef18e50d8e3348676865b49947bc91d486331cd4acd42fd85620bf20ebc9f318e9015e0488057119a075c28542fd85a24eac58742d1aaae0184aaa80cf05a1015e46685fb119a015c04881d798ea033c58740578632015c4af88cd06a200a417e82b30b56184c3778317061a192c3e6809103ae0d8c196870d03de4d843cd436386a20acc2d583b31ad6222a17ec057063218dc1a8864900ee0bf217fd4a90dd22e2217ec0290dde541c54f82fd008a0c2c9bc802c85fb00a43778b3b06360bf417f959b09f619b42e941d78b5655fc985405786320d4418a8309073a0c4c1cf81d70c6e192402b8047187a1bbc0ab4057919a0d44048837500de01dc7b58421084e4c6c30f842700ae130470188f10f3620b4172847f235a396a0ebc319155e0d440eb86490c6e1bbc18482b11ed62b5c245941f26810c661a883b3119a0c64014836316a6103c3b187590c9b013c03e436386320d44466890706a223341b1804506164f021b1cb3b1c3d0c661a888cd0122387c195831912c21a3218cc7cd07660c643268573009e1d84668943306c61efa346c3b30d1a241e1958e1e919b006c0484537813614da465c59517d60f6a2c5c58b2a7521be1c8835083cf079c0e941318f8204c2401c283119507863d281e0815f00a40574525851a200a153c2c5054d10ee21d8524828f1ec40a34661aa921982329c39d0ca515de43185768a27218c28942a384164df2069c0d3054510161da840490d711cc9ba463b8c7610ee21d82b890c74fac15c410b848e042a3bec7ad0ef9)) (q (ReplayFast.packedGroup 6 0x399c26b839901591afe4c388e10dc10f564028ac6826b38d41ea81350cff19fc6cf82e9164d113602b89f7089a11ea359c30b0371113622682908cd3261c4708dbd0e560b7c6ae43bf8f860efa226c05713ee355402b844d2b7a11ea309ce0d194a1774705444d80ae14c422644938d7e19da226c44d0c96015c1a482b30aaa4d7c26d825b05320044125c24b0ebd113632580570692097c12d82470ac6124c2d586df061a1acc489844d0a620042226c5ab0dbe1ac4abf848b084e10844f0844d06ad158e6e58e0b178638346c7867f0802276c36a44938a620acc14c80111ae2122c09186ef0dea37547158c530f56015223dc49313f10b1e3428b4c8407139428340578d4a015a0cac4010355015e6aa8057058e065419a808f0e2906560ca890104050b1e1a480578ac6015c0cad4d10e29015e32485630c961f3402b8299076a0ac411c82c7058a11ec0ca850a88f7184c10194f32a961cba101c47b0836080a309c3b51e62174436584708ac7192c3e68057076a184c11c829104be0b1c324867704021f345618669084e10842b1832c8e5f550c4fc4645868e257c196424b918a19140748f7921f90656199834b031e06543e6824b11751c9638286928d5f0c04acd44518d5e352202bc6a500ae2b0c228471ba83e4d042898e6105991abe1988f36889f096c148430f859a07c40fb86ae80af0acc1ce8056826b2b4c5df82e917e9015e15981350e360c541a481c900ae0b3c352802a80af07241878349066a015c227471b826a0acc18983150d4a1c6a38fd13f1b951c6e6aa941f0e36257c723954b17e51c6ea0f847a889f113c116871503e2507c3de44518e3600aa09ac3470566384ca25945f0c960e741998135089f1c6c9668baf0e2a114420d844e8e37507c38ac9f908f6552caa143c5878a42fc14291e884df08dc137413596d6036425f40118e7604d4008835306f61cea387cdd31c520df4628470da3663a9c91d4303a49243348d78303247d11466a48267175e019422840d995d632b422d8caa81ab035406c424b822e092a334cb170cd2257a385c66109a91c160e781cb00b11be62d08133264d1bd62768bb311ba2dd2377cdb509da2ec2376d23728e246ba375cbb3187e37544ba8d808dd3375c370cd6505be38a236cd1b71aee48f236ac2e9168d04d64208dd6818b091c96680c509ae1e1409a46cb840219da349c01316e11a366bb92228d170d2c007466b807a4402334d39d0cc31e343ca879909c91956199800e89532f3493791750952458a323c6050ba516ce397873317ba447200ec01d102912fe48e8926825704ac2d984be8c8b432c074910e8a1f143c3b94007800e016400680d50059188e07680ef213d185e64c8caf191a32c45ff809f194912fe09584be8a3f18a499b83e88a071814a1f43e58a060f9426c436786ce147a30acc1106f633b2305d0d501d2446a303ce7b15ed0c8e10883228beb006c57b45db840e2b322c2c30729ae354a135c26b0b0910463ea84fb082224ba2e9c59d1bb64c9a2e7c5a927c916ce15084fa8b0b56b4575431f8cca1982033c06701110c6618f83188a87013c3aa4069803e01a228fc61b0e8113f60ad8f6b267209b2151c65b054513ae0fa84fa897f524c27d44a58b8e28d20ddcb81195613ac6524069803a06ec034448790e61c0c252448380d2511a23fd2cd297e2bb2238d30b259a134426985cf297d1156067960688931bac40744138b0a1122207d0fb038244c218cc3191b560dec6fb43698856147c243436386d20d8c6f4837b1b4910066e58e0f06fa312a19dc33b0de90f56366875086d30d8c1be83771b710d865948b20865309dc11f40a181423de430541a395c22da45b081a3167d076647c88f310ea1f4c1ea91a9247607648f74319863e31220f7c0dd264d079e0f781e6814b0294293431180363874668430f8f321e2c39242f38042268416d89f082370104a064117822e046a16ac4712655098e33e92748493120c188415182a247520ebc109056d07160768b14835f07640c0c597203903469ca8d830cd603420b6c5a50f2105466bb9264826b50dc43d40dd80860bca066c4fd050209cc8fa408f826a53ca03cc5790ae21002011c3910575003e00788cd00de01e419a834500ee0b540a887130e42008c02386230122541c54f808f0afa017c21185411f66362406680dd009e258415b861709b6107415d900d04060dd41c4818111e205b20c0d1ad11c60b942e98c5881bb15045a28cd1056e098c15d402382a201e41a2800f119a008c18982bb009e33442f093b6804701e40a884db00ee0d1419a809101ba114c07a802312c211d4281818108ea1e7420c8535038a2f620c0c8cd00de53f40b6c16702da0b943da8c8d1d0232aa0b6cdd71ba236045d987a702d9059e6e98e291c421cdc6d9402381ba060400788cd00f205440b382b7068a0cd49f78171012211d4229950705261c8438984db119a01bc0d795551366008c15d837504c644fc06288950492224a0d7c09108ea517404880f306510376a838091119a003c03c815102ce1c4c1a282d500ee213c0c280dd12c206bc2378614835f140c37a84d881bb02442a0800f119a01e40a88167056e01dc44d80dd0856147c30e4181919a01e41a28151001e059c15b8293057605c49f78389119a02443918b0f019e) (q (ReplayFast.packedGroup 6 0x1084298844b2a9609ba0a4c057068e008418a83310496192c30f8d5505660a640088150814301140c5808a8043015c1258021029202841ce838905620dd41a383410662015c12582890c964eac30f8151832a391c3758e35121a238443287790e5a240c6da86ef0c110286010834700ae092c13880290142109c0c285310a16257c0a8823f2a9506565a88dd705d238a20aec0172a490286010860d0682015c125828901a2192c213864902ba052418d82b300521e54138866d0aea0a6414d95190d460c1428280a109b62c2c0d28e468143066c050415d868e092c0228149005205742ba40a180221b6461c870d0b261c0c0ec86d080430d0402b8289037200841ce9551059a109c9d78d5480430d1c1a0833100ae092c14480d10c96109c0ca837505620e2416780a10356213c2a0850b0a0e155c37b823b004219da0d5c64b00ae0a24125833106820d1c0ca82b100de0b3c0d940a18c3e108405083bf0a5213920cac1950372015c18d8029084e18dc324834706820cc4125828901a2192c15981ab010a2d14040884f06da047c28487cd0cc213620d5c057056606540dc831b068e0d04198824b0c961fccad28d5506c205ac2ab87cc832b109c0dc8057063600a41a383410662092c144864b056606ac0428b450102047c1b6819b12be06520d5c057056603440dc831b068e0d04198824b0512192c6aa82d3053207dca6b819b09a60d8c4f081aa86db362406586af0af90d862f082990116005c18341b9868e0d0402b824b051203440228313005206e41b08427030a141c0a286f709250d86022836c83730c4c014830b00ae0d1c144864b06c22d1421381b886db022c2f08d5486c3015c1a380450116178420341a586c20db46bb81a486db16cc1b0914507fa12a2166d55105a5092e1a4868a83672d9c567824b16b61b343d284ed07ed034602b80d1059a06cc2e48e710c96125c616871d17c6111c63a878f1f66149c29a42cd80ae03440cb800f05120b345a280850c96187c1a4833106820ef426284cd07f611d42378c751f660db4065857d0ca61f5cacd830106de1c9c22684010d7e372a226c6e90dd61afc1be8d450e1d0fee02b8197001e0d2428543bd8a1211bc9ca42cd80ae03440cb800f06920ef43628649084e015c03180d1032e022c02287f3001e0a2426d864b00de0cc41a083152b4a217444583f90f46534416683f796ce2b3c5068d690dca0534a9743bd81a2015c0cb80630116005c022800f0512136c325806f06620d04226850b16ce2d6c5678a0d04961b940a686cd0f4a14c46b4952e81a3125406885c900ae30b43378547001e0d241fb415d8f1e1e54185883a81a3015c24b80d1010e01da068c057092e109c00780850c96018c06885ab0a2a0d2436f885d2afe1ac426a83fa81a3015c0078289092e2d14042864b06920cc41a084270ac615047d985150c3e034411490910a6214a46c4846f077a1e14065836d02ba2b0418d83750712139637486690dd6372a068c5150f9a150431b864900420614068870b09ca146c29a40d1884203422b1c30b062600a40dcc1851f660094acd81b906de1e0c84885348a27009473f815c83fb00b406a81fc892f125c24ac49500ad125e02b800f0692015c007828900c6192c19883410116005c02284971aaa018c3b394d110ba2e2a24bcd55089b1d9ca688e61089912561a38076889b05b414c82b10cbd101e1a08d54847f19bc0a44133826608fa010c02114ca0b7c52143f780ee30b4a688148877f3194a4843bd9c9a1e7a19bc3bd0f990b0e145879084970b0c60f416da83e05b206dcf3101ae036c1fb416d8e364d042b78f8480af05b44fb816d0a62015c203872302da092c1588dad16ca0b3c6c58d548497015c203872302da4e341258dad077d092e0b6938d00ae101c39184db0c9617ec8588331066e092a203c16d0a6205b44fb816d00ae101c158878108f60d243c085a521da0efa203c16d271a11ec1a4816d271a355402b85a50be605b432585fb16ca43b49c682cf0c5a0a643ea8011068e278424543d581de03b485043bf96ca0b3c6aa416d82da015c1a2947c861f09e413990b682db015c187816c866f355414c8010861f1c8c56185fa82db015c187816d066e293c5a28b0e866f0c3c23d416d80ae0c3c0b6432d85a6101ca25430f8d4a192c19682b100ae0a2c2d2839d06260c246aa804b0a260c3c12d84970a690cb63528349068e015c01485a50842109c2f98b650af617142e184132a960cb419b862d12510cde1988b1316ce2b3c5068d63064509be1a4850b0c89015e02b8d8b00ae09bc213935c84df015c1a1826e859b5544588426f80ae0d1402b895f04de0d0406c82cd066e142c747426f92be0d04166861f06820efc285826e877f2d345638b4f15d617749ac84ef0ef90b361668b4a866f2d345638b4f0bba0cbc528842e859b32ac1738e2084df109c73d425b87320b3209ac33710d102b63d7870680af015c4fb847b068e02b418a844c815b015c4fb8d5508f602b4325826f089a0a4412f824704b60dd41a4839d07120c2433b86490c3e141c2b186f3070a0f541df86eb05d2389c6de8134877f375c5e7867f1c5502b6325826f089a0a4412f8677048e096c02b82b10c9218dc1ba83bf07aa0c4c02586490e36158c0cd86b9084e108473d89e1092a) (ReplayFast.packedGroup 6 0x117c60b87c70c9910061d78728802f005c00f808c87e70d0c1a080908707534439443678c8200821b0cd21066f0b8c5a3432b97462d8c563432387560e9c6c0430d98a22b741748c3e84d30cac134423f8f5e0c8a0fdcb3506fa2d420efc8a1227e32520a1c7d918a502c61a480fb084e050c00d8a5b08d611d4229828b01620164198831306160d0415d823f26da3e44065877505a2077c9de852b0d26142c9e7822103f64ed41b084d32a1908fe058814306260aec1458e1c83a32f546fd414381f6050c00d823f06cd050e07d8291048e050c23a8400828702c418982ba8277186c15540cb8276050c0e840b186921a9405880cb051603ec23a82bb00b2114c19883410636013c5a281df0a56108c28582211582066a0efc01b04c20fcc0ef41eb8986027a0efc01b04c20b4410881eb0aa2230c18684ef03bd0c360f581df03ba33720efc14b1a0902c61a0834901f611d405880590eea03ec23a80b103bd098668095691a65077e1ba81fa8163032c00d80fb047e0adc058834f269e4d441c18561123502c600d80fb047e0d241cf8059019627dc1ce83890662006c19b80fb08a63e441ba828b04e20adc14981df07f60c3406f826101610c3622493c51141098602c850a83bf006c2b0869708d6114c2ea80590b5221142f98b450b861714494850b0822469413086ab105a077c186847686c70d8c68a440380522d7c0b287310bf90f96389872107c9032e06580fa88030cc411443b98b5a0082058c3b91aee47ec05890d4877346f48c8947b217107ee68891ad19f1032e1a48331019607ea0cac7950329032e065801b047d029e95b80a722550e1e1b9832302f5032e1a080ca81a7034c0164367866207ee148824708ea08a20f5cce51a720c8c69940cb88ea032c14881eb04ba097ca8b81fa8453016400d8cdb1a2a34445c986a11a2507ee1a482bb00b21dd4138801b01be2b0c0fd8d1283d70164229829105760cc41a4877504e21144561801b01be22f416881fb1a06339469c8d3307720c8a065c291048e114c1ba83310692032c5da822906ce01643ba805903d6344489f8d0519b21a845c8436781960a4412f825d2a2e0d9a1b6c67d05dd0d9e0658bb504520d24561863d02e22ed4114805912be09c400d80df03f6059a065c47501950d8e66d875319f1032e065834906ea114c02c8775115107ee41c94c9291219f490080532511032e148833106ea4db49f7817106c608a407b81fb0196138a1b1c3490662114c02c801b06c611249e28dbe86c7114c02c801b172a1ba4375840286c30d844d1884886c31004607422180360882187c16b06ce01f2179c9151a0d0b4602c801b2b1908860278cfd1a4a2d1416f8ccc83d7016400d8b9b1a6634e49698d0283a3074448f8704836b1e1c3c7877283070c3c3fd40878196403202cc387010e088402c938b05a105fe2ce943d1a9501660bf808700b2006c1da83af161d05fe0f5805988460162053c40723c101661a38059014e05fc291834302fe0ccc00d82f30369029e1a1822100b20d1c1b14059803642c420280f302fe006c0108d0f044201640c58347030605a41a582b7014e160c08c82bb062a066c309836108ea0db458b440580361012203c463253510160108183044203dc15d83132895060e0c18407080a0d1c168440783e2065ca2f44038e3e3822200c74718350ff63568d24813f342c66d8cf91a2a304404f8d1687f71f849b943f785ca382a1f6c66707da49ec2cc927887db16442c9927c84c7098c93943bf8c2a345a168c34300362c3a0dac1b505a10ef601082b6870f088400d834706862ed4587436d80ee1bea165c2cb0fc50d8e00d89f486c34ac495c917912164782168c311010e55549e382d1080a15e43f441b5836a22d2194c67511190c366cb8cf725910b1620182c483bf10fc89f855303be361217ec40305fa083459e4305840a176a150c2a105690b365788b030dca0b3455e42fd88060b145dc42cd95fe10bc58142c5842a1d72159d4210f420b3a153c18b001d03260cb800e818303040648af8833b33546048cc5033a333a14fcafb15aa2bc45828b0312ea2af2137d31d1a49099e2d5888a84c314e429e853f1c6d08fe21280208477190c010421b8dca085c78d41d985020a1485240a3858a028a0c2c74d030906e62cb8328836f0e1c6a741b383e20a9a0d5c3310ca9069615c801b13e106563c28768801308e400441918b4e0fb20c2c5990fe105d67038c6b15fe116468d415395fe34cc1748d0082a31e1433040eba19e03ac88941498b2e132a08fc34908f503460308152815f491c92487032499020e214802080af015c01c803f2201015e89b803b21e9008602b802100ff0a3c858800e8043015c010800f0686015c010800f0322192c125833301a20c5401480af0c6e0acc03f8b0f0c6e2d143368427108d01fe007807f010605fc0ba8267278e35acade84050f9a06dc21c40d180ae00840078333015e0bf402b8021015e003c03f80830666065c0c5831b0566047c0cd8260815f11ec010c34100ae0344040808500420c5c18a8149043602ba0a4c021062a0c3418b80570496034432585ab05660a4c01480870d8a187c2138fb3109e0524065829b053e362400888a10d560efc22086e882931414abf812081a30524213834700420c5418b80d12aa2))))) (q (q (q (ReplayFast.packedGroup 6 0x1a3c10086f30ada111c2d281af0a62001e28585351616056c09b813d0312072c00342038626027a0d7c6f30709027e31f8643003a136c2f881af0a62027c344843b0d1e14c431f86310c8600742f885e90b4a006c15c85af06820e8c30783470405027e1d783b3013d06be00e85f11d2905ae0b5843a834f375c65882e316a106062dd88028217195c7c880ca81f3103c8c240b7807609dc0d740918f1a1e14085826880cf506441187ed103621e401d860501361024a1f80b70a1a380200ec64300ce007414785f10d22006c133860680cf007415886910d1e1a242d2801b057210ec318842104021bcc03384d0803b190c00e824b0d22006c00e8091002e0ac4318863f08521a3c34485a50572225c253888b122e4eec68588110335007600e863b0b8e006c15c86310b1a10a43488275056203e43c6868f0d1206049a981a72b6e099a0d3ce7b034d099e58b840b13c1060600d82b90c6216343c6863f05621a3c34487410a3613441338d0b03360c4c294852d162e0efc245401d856218c407c8689112e1ce40c0801d0d6d060644b801b030103e634785a500360ae407c81f50cba17e20d3c1a715d5007619a9193003a1292158c3b5075e006c14bc6430e51019e2e280671016104213ac2750b8a18ea13ac5c50b4a17e4344801b0c861a3c13a829708021604344801b05721c44348868f0b4a0804208835703ee2c4214bc6890b8a1a44210806684eb0ed422080db040211c20c0c3452b250586144800e826b014c3bd407b8b4e568a030d1a700c200ec886406180c247b403d92330b76469c13b8161245a0604312407b80c247b409a90c900a2469c13a8161245a01ec91185a30ad101ee3c9807a826b04d4aac922280f7454403d829721920e1caac9223096246ec918429780c247b48d382750d1a01848f691a704ea45440b08297245901ee03091ed234e09cc03d9471244501ee03d915105620e1c0318dc2856301848f691a704e6058491690c9052f03bc20e9229221a12ec3f688232a8901ee8d39151007e0584916806123da489402d827328e2488c158859d246a556486480ef00f61f743e88d2d052d0ac68d38161245a489403091ed04e651c4911805b0562556486442b181de48320b0c161084e48d2120c045031a39fa0b0c4190846488c0b09233234e01848f68433103e4c7c2d192292652208c3f6881b10f2209c139910d07fe09347cc82e1219210b496e85ef2449058603091ed234e09cc09a9223084a105c91a910d245219f4250413580c247b412091a680c3469c1b092330502018433e8685246a05849164061a34e0d8491982810b2e04d41589235084a0bac03042b185620dfc9148605234e0d84919828109ee44321bfc061082e0bae91680ed22190ac68d3836124660a042cb813586fe488a030d1a706c248cc1408597026a432415892350cfa0184911854d103a1f4c79d922505d601da030c13521920184023828901190bae09a828921910ac68d3836124660a042cb82b124461094916910d083e132c91442b186c248cc24291a6826b3f3403782b106c202c48d3923311ea4894545881d0fa6207c98f883f050204d491a90730ace55d209acaf705d60af409a86431aa90bae177867301050ac68d38361246623d49128a8b103e20fc03782811a92172c15e816d05d60db41db923515d6469c1b09233050231cc4ed945d056235ec90f4361a34e443401d8361219209fc278910d06c2432407491a704fe1f9423084a92449118644c87ed092a488c8868361219203a48d3827f268210b4249922d097a48a420f92350d021182249c495244644341b090c901d2469c20b8492892b0d8424a44a980a650121ffd10d0926469a1b0c36107fe12a49114361851a076c007833907fe488c3ab83871eda46ec8a892310a4a12c41b044a99aee469a24bc6730bf512568648833234d0cfe2fd833f01210a0e2cb82830bc62a2a249c4bb24510a5e20f9228825f12c40974161884a1a3204cc09902c21fac98f8297016e0dec744443980b210e223bc72d06f63972237c0291231117e0da863488b34d64277870888a31e1449a444d8eca1d6c0ff84ea8743192c1d0444b80761b3c82d44478eda099a220d4d1235507ae23692f483bf0a34a6841678f5e1ea469e40a78682029c298852f066201640f540a7866201bc02c801b1a2a344c5c98d1106aa336a043c01b01060d04215805907c215c4053850b1b1256f404340a785760e24452839d08560f842b882b705260dd41c3805901be077c0438d8912be029c00d816683bf0adc14980590036037cade895f014e059e0b3868503bd10fe00d8021057510e600780fa885f13bc1088a0702e510161a08c7287c7016400742ff81ba0bfa1c3c05907070a3c00741338b4204ca046c00f00b202321b9c28f054d0b5e366870926f9073638b819081fb03f46088d1711f633e2050c23b014207341a483470eea109c57b850b1cf5073611d85432a11056618986b2814308eca848405051208ec1a08383068e109c1988349068205640318e3f0d3e1e8c050863f051201bc22b87750e521adc97981e929fa0dcc16b8387227e07321c3cce31a02053449642d786ea18e41c382d702f50566037815908420f8a0acc63f08ae1dd468b8d110f5205621b1c36317251016202840784765422202c23b084e) (ReplayFast.packedGroup 6 0x4be13d828116d609c4153913100420334207800f1cde05a42148c2f0b2a04ba010c25b04f60a041388b6b054e44c401c8021062a465a010c28104f62dac13882a7226201dc8c485b9001e39bc02c84b30e060aac61788cb0ce60b9c0108af6855709c45b5800f1cde1c0c140827b054e44c4259859300ee46242dc8169084a463434285df11b6236445988e9274a13d47c3918f097212748c1425b84f60a041388b6b00ee003c64f8e6f23120a9c33e85910b7244c418a91970e06177c46c88e91f0e0c248c141d78cc61f1c97a8fa7052e4b3c0eb8421112e104a128c25d04b506fe11d82ba82370ed41d780ee820f0eac372874a812f12d402083c30d52041c1558fd50fea046c3a4874510da21cc10281bf020223a499e93252ab60534a4386e510ae216442a884d03c6234c19280970c020942162c2c52229087686890eb0e9a43a20e9c21d03a50b16897874d22590b0e6e5833719490ac66ab8ca105b22d0a157c34101dd0aae2cc86d327fe3f5201fc03f226e00cc85b419f8bda11340cf41f3952a31ca0f2c1f303c90a862cd932884d70c4416a412b876e04aa0f5c7c703d509a61e982fe836306c41b5426785fa1524162420b84160c12051c0650145093e1c391ba814f006c05342498ff20cea11bc4650a25031611b80c483cb079412441d7852e129a0cfc0290a1d03be077801b033e06bcacc419f81de006cacc839d01de04ac00d9599033e0e7c6eb419f81de006cacc812b1ba61e9c02c8bb3187e08141ba81d71baa067c6df8dcb0a521b3409495fb1b9d067e19e88bf11820e2442988f71b42521c0cf86bc84970e246d0412b81de006cacc821501de006c12586e900b204ac0eb8cef1aea2734693424b81de006c4529598835306a49b642158036020c9f741d781de006c1a48b0e82572e8c16f8bca81df09ac1a4826b066203bc0eb82dd1aaa04ac3dd8b5104ce311c10b93a1163a51b45a341d784d6075c1988d4083af03bc1338c471aaa04ac3dd8d65042e4e84a368d5a82571ca4077812b05ba092c0eb81711ac9075e1358d550db603bc09582dd03ae309c14b845304ce311c0bbc37d278904ae6aa826b0db60a5c229872902562cac0bb821507422d4210ac0ef04ce311c9d0826b06f24b4c155417782562cac6aa826b0db60a5c229872901de099c6238add02ee2d440fdc4770b7a067e30f944e8257355413586db052e114c39482b9071204ac56e81fb0c82067c2c441fb81de099c62381fb278904ae39483891aaa09ac36d82b9035a56542f685e90255067e2f6864107620e3c0cf82a1089903be59a8d5504d609a436d824f052e1f1c6e8824b0d36085407785d527420cc46c0823305570d1c195421584962cd46aa826b04d21b6c12782970f8e374410a93a10e521cf46eb87a5148a2904339855103ae30fc32d89c51b410a5e34f80070d39093e3948d55049e05dc6eb424f8e5209ac6aa824f03ae1ca461f8a451aaa19cc5208b3508a63f7432d8da10712230c10a854904d24e843d2826b068e0cc4195844903ba360213ad5b90d3d09a61a4826a849f093c6e842678e5209ac1278d5484970a5c6aa41d78e5222446aa40eb81d649120c4c0cf02a3058416940a782a2109c07d80a7087105461dc8021084a0f8407d414982a218bc28440a78496029a004c0090311021e06785768013092c02c800f0512075c042808108a6213c7d981490a160f84724856f056e4cec26b878d0f2a2d14004808683af0164007808108a6213c2a0814903ae080c11d82b7085602ac1b483e50a15080e26a84d30b9a0fe20ebc4530476075a0c4c01b16f505ae138800e8293016400d84c102d623c410781490ffe21945bd818903a30dd40d7c2bb085210fa0c4d3dd0311052602c816b00361304478820f03a201bc12581488313223c710416b80b20d040074149a746511201fc035007e42aa050cb4d1ac20b646564031a9a21744a794005806200148a04031a28209fc140816a800b080c21191410852137c01880a1215e45c42d480050586452c02880ef0ef500c687c8031215e4504023917f031201640a4827104ee56448a54149884645c40d7916b22fe05248a04189884645c40d7916b22fe45042cb8189099506be20f918122fe4504140917f084645c433d91410b2e352c6ce84f6831300c4857914122fe09c413b80d1229500c687c917f01d200c48c0842500de00148b880fb058d00c633e859101d200c40378005124245ac20b80fb169900160c490af21f203a401881af230219cc8a0827f09be368c40d8823103e04043f6883f05de0af424088ed000a02cc2b585ff229a025415782ab06a60d7c17d8060835f06bc87c42039aee459a0d7c643031242bc07485f4831306240d790f922ce108c050917f2282165c8b8869b0996107c8b541af831235dc8a041898142574a0b5d0af014245fa0add2ed09ed04f619c9554826f178404640a18142450207ec26b063e11ea050d5591ef2459a04fc7c7142d009600d8007084e02843c5879d0d3d001e00e84db0be2027c003818f0a160c4c1d883b3075e14c401295a515760d8a003c6890d1e05ac21d85f1003a027c003818f0a0d001e10186890d1e08042f8801d013e111c2f485a50c3e006c15c86f30ada229c0d78727000e4e3409b864301f904de00e801b057217a42f8809f0d12)) (q (ReplayFast.packedGroup 6 0x9e489840018002041a04bc001012d049600083288173000405c411580020e32089c0012aa5043e00081c281f3000446740d58002078a063c0010fb502a600088d2811b06d422880f908bd022e55e84ef0422022c4618d188117022c372814d0f5e13bc3ff884d1206544c192827d06822b92045caf5029a13bc8d6926d085e0dd44618123109a240c0874041a24619f489240378b4e07b427d4001800214a40008113006d000645780d50a72382401b8427083214fc29c8dff000211ac2348129169638845e482e906863742000c0a90002010478e8f2f0b3632f201bc0011ef20f42000c0010a7e14ec01b84670a5237f201bc8af0a72022c063808d1e2a010462781c11fa61dbc712853f1bfe000420c8fe7084e11a401b90031c4222243108f47104a07ba089c53f0a76119c6fe40c78846000602080c70001035629d8539189e14a462640c7883a10a41e5811307990236045808d2ada0002046c041011655b4063808d1e8d031e29f853b0a7237f42948dfe811b022c046956d087a3f9c06a842720050236045808d2ada3f82046c08d000204541f380c71be90456aac83ef05fe031e43e8887006e10741e5408d822a04940468881104a04b418f9002811b14fc29e80c705fe0fac7c08e99009a0a34022808c825b045409683731d3104b608a8da31e8d049608a8ffd1bea21f444380371fce0494096841b200504b67fe85911e8e00ec13b8f6d1f01049608a8ffd1bea21f444380371fce1f4446a85b91d32106c8399002822b55b4045404180823b14054c317011501061e7804108463b72020c0a9079e022c255804109623bbc77a86b50aaa045477d85a7039a1c5c3ad87650ede14040e28029098e07fa08ac3cf0b2a109c20c8eff05fa3ba2054c1151dba01041e784191dd2109c0548efe822b108c1e7408b822a108c04540a9825a1f9a045c11501160c4405484191dfe3b7477486050fce21e443688df26263b1404583111dfe02a497083131db104561e7808b81160c441e683d1022a3de40004115883a03541e541138a7e044c1e8408b811614fc29c8e0908ce37e206ac53f0225022e045830501520354211811508323f9a08ac53f1e8e044e7cc9061111103562cc84af08323a12045c0a9060a166421182a1011614fc20c8eeb1fcd022e15080a9060a166429f803d07ba12d406a841901160c3a06ac53f08323bac81b40c78a7e14f4698408b8542155408980d5018e13142648115048201140e781cb04f604940454115860a106405485990a7e3bac751900f03a63d4a06ac5550226016415c81150aaa14ec29c814101aa05f428e8e18822714fc29d853902263902150c0a9060a108c20c85550a7234442aa874d0b320a841c88fd3197a3f5a150c53f06560cec19b82a086773de47a94337807a14fc29c8faf05d23742195cfe700ce3d1a187ceeb1e390c1618883050846400a182c3110152167c01e832b210612bc1879047060a0cdc8124305862202a4182908f095e14f429c8f7b10da21cc3e888b105fe13cc75d816907050cde29f843d1bf10cae01e80a90b3e0c4429d8539197a126c82390750aaa146470c4305895e0c1218fc87d110e106c01b8fe6862310a418f80a906223b7401b8889104a10c47a3431f862202a42cf8cbd084e0f3a188c421084e0f2a182c53d0a720c12187c03711064112182c4871ef502a67b980a9212e0f04212900908363c0482685a319790a867cc92d9054102a60548f7285ff14fc29e946481533c041e0853f05fe402420c904d1f3202a444442ff88460f0213bc5b90a7e14f413b805b258617641f842fd87b2220c3f341d3808614fc29e827f00a64b0c2ec83ea81970e4c06581d285f70e7423741358b3a04d216fc7c70d310a5e36d8296842b175401041d183a20b7c00d83f683a3329468581d104290bce36e86d70aed085645282df1ab656f41a48215076e0164355801b05e61ed49ee8867118e257c2a78e0885e7524462c42eb80360e1c05885fa85bf372c3e28d5a85ab3044104820715e90b1e545803513310aae2f0808a8237046c2a2427b82365702085c11b021509ae08d844c8163046c05840cb8236032a0e6c11b0399096e08d830e8477046c39242018236120a034c11b00d1045e08d81168127046c0494195823606520bec11b02f9064608d8190801b046c00641ff82360e920fac11b040107b608d81fe838b046c0fa419f823607b208cc11b0231049608d812481c3046c070407d823601f20cbc2710191051e6648af705c2344a097c20f29550276608809d05e5040e08d8102821f5674a90814681fb05340d0853f0186078a07cc11b0bd2001c00d82b90f76043c0cf40cdabae42b2010c02101f230ba010c0cd04e22dac0078197054e00841e980fd044e001625784b1000903f61388b6b054e008407e9614814309c405040fd80820f5c43b87ef07a609c45b5800f00b22c5407e9207038a2bdc11d8c9f0d361a045a640fd8832109c6148c9f115a0b9c7e440cd96d609c4007834316d609c4007805901f20a9c0f9847b01de4d9c9798299019a0e74aa840cd862a033415d83670021028605082e70c2103e61388b6b001e0d0c5b5804704e2003c02c801701f9008613d8e3d004209ec140825b01f204ba12dc271054e2daa097c12f004209c45b5800f05763044aa8834304d5) (q (ReplayFast.packedGroup 6 0x5762097c20f009e14cc6738d35029a46b4936835b118606b43ff884d025e05cc03781230cae554412b88b905a6000c1238ddd0bae0c82094c10702430e440d74107868200c205bd1f1235e492405b911080130024aa5410389fe003a07fc0472ab239242118d670d360aec68940cd84e20a9caa1406d80da217a065c7230b9d03065a78e2705d2375205cc56b0df1025e2bc857100b5024e3db8d4a80fb2d445a58b352b7e2b7202dc5f9000617ca017c0ff224e00ec9568243103a1f4c957867d0b3a056a00ec72300d1005e332801d000601a415e800f031655642f08343012602e400b857f005e0adc44b829906120ccc1ce831502e2464c03e844107f60a4c02d80c10196478c881913b23ca025c8d040cb88f2185a060d25b237a47ec21b8ee680b70fec06080cb226a45648a1805b0b7e09cc10f40cb803619cc16187b3096625e48e1927d0c8e4982060c01b000a0b0a00bc0030036005a05cc093003a0aea049c003001e0d0c0c640918342035442c835c80fb0eac1d383a91af901a61a58345012217ac3e0866500360ae431681030bce000c19a82b30c3616340fa8711026201f4049865904b6007486193ef05760c4c05c826d00d2156c11640b9801e0b4c0f881210732108c02540918cca1f0413a407b9726000c34d84530cca1d549f78bc902ee2dd2039c59d089501960018030806f171403d8003099d00c60c6834518e600c43418059006e00c40c687c525d60194123807305b6333c66986a1038101ce0c687c500ca091c02c803125d600dc63e8c790d4231b2032cc73006219cc2fd8020806f0244032803118e60b9c0c6938d0ce600dc98c826f0d9a0e54582403782d200c463982db03a200dc039800f031a4e3418980cc80e7125c018406580ca00c463986730bf605a400783c480cb54ac0c64037831a1f2c0948073182100c663981a500ca344c0c68287031a0d0c5c9818d0f920d0c00d8345009e02e45818d3505b201d4197838119a6339c7178031029a09d42e384a5054a1dd49f6803728f206dc0b340b9831a0d0c00d80c1031a1f2402782d900ea02e4667832f198608cc2ea8274817306341a280b9006306343e4801b009e114c273869f00624fb205cc18d068a0634197804f0f920e04717824706860502032c18d00ca3044a50818d00ca304405c8b0101960d1469c8343065e01cc5cd8ce50f9601d4372814d268a34ca065c5331a760d1469c86cd1a4902e602c800f031a4db47c880ca812306341a18b9280cb06341a18b93034a06446898065012206340dc87c9037a02e416c846925ee533430f863f033902e60c68345068603045814091834a06446898065031a0d0c04880b901832bfc045932e8173019404882d9031a1f240278275065e06341a2804f08ae4c1c05c91f3199e10d466140b98b8e01f42524091831a0d0c10581b9068a2c0c67a8d1f00ea030c0d083a92bf20652032c18d06860d143b8809100ca573a048c46d03ad01960c687c9271a1dc411581b90686070c5778af30182068457783ad040a003c0278afb062604a405c80cd020e053ca238201276602446a48afd00ca079477c41c3840a06343b882d900ea332c66280c3075206840ca814d03830cbc66141b9831a136c97f818d06860d143ba4195818e40820c8c01b00b2003c0c889f71a65064600d8059173606341a2800f01f6114c1978c7b19ca10d469c418d83e6006ca71417d89d20b5a018c03108ad057641091d4820f041c8528273214d03360ec80cc826b18141e385930b7608c440c881b0371017e07483c880bb063402e805f04750236001829080fb0aa41564007955e1dacab78928800701f42f883470382000c0038313039901f603e817d000e000c1a385f100360a3c1898331062e04d40468d17043a0b1407481c2825b022c578407d800e0aec18980038be204d436d83470bda17a40be800700360ae413880030d2a0644327807d084606444af8673025a05748f1917b22c208f441187ed08321dbc94e912d0a6e494a0aec7430c52147c472913b0fda10643b791cf220614dc8d8412d88d2006c29581c5032a007c0ae83f90259064634a895f00360ae433981910396108c1fd819b03ea13ec2ff86c70c4e239c41281cf0a9a074e89d84b523c9073e88d8d4b2379072e21181c58ce610640e2911b24ea46f4033925e8007000c2f882970f920d1c09a895f02fa072c73d828d29a203ba0e5c5f1052e1f243dd8347026a257c003801b03962bec9f784e0839717c414b87c90f7604d41a3801b0baa257c1338b4b169e0b5c5a840038be204d400d8347052e1f2413387bb12be05f400181cb2ab239ec5a48b4716962d3c5a886e31e35072e2f4800307ea0d1c2f8813512be05f40038271025a0d1c1c140038be20a5c3e487bb000e0d1c09a85ed0bd205f413884f906ae257c2ea801b0396160400186c10efe073c12481090fe60adc73d82cc839f257c2ea801b2ab239ec16682bb073a14d20e5c01b057219cc27d85ff0396115c15b829d01dd073615d877483974a9c8ea84f722410716a3891cf23c620bc89d41c396062bc40458afe838317c409a41b5a49646bc8888067248505f62f881351d2905065c98d1519b64e6c68841358f8e11cc14b412d825a440c85c91bd23c6471c0748f7e825b35dc86a92750c1604d492d410784fe) (ReplayFast.packedGroup 6 0x51a038c387012e02c201ec03d004a49a201ec61f24ce1a6c9914039807a00940b3803d004a01c4222803880e300f40128071056d01fe00291350966470a038c7b308fa009426d811d000a00f415d802327de05c41c48071083252bc08485191c2203ec09c866f10861a041ea81a280e3009401e82bb06ea136c08e800500e212cc96890f3215209348ad4071a3864474930824d21ad00e601e831b07120dd401284db023a00143d983fb035601c401c80810832021c25991c3223a498430280670ba611cc33e807f24f5021e20c92d121e607bc40f931f22b6019c602847300fe458a040c02508560424a5794d10512023a038c03d004a0ada01ec03106920d1c261402d805a02741f1402d884600b4043838707c611d40538059003605f4689814904c603743ba402d87c600b4043817d022d00b6043801b1a26054401e838701ea03cc1f18085010205cc20c80a707da11d4138805901be0294038802d012a02cc3f688230a9a5222016c239005a038408c819a814b05f401e82390036037c1ed88770fde02cc05a8095037a00b409d8119014a14d4a8083fc82a3021c23a80a7070e016400d8071029244b4991912a8293021c0be83e3022f11d402c850b01bb0d3c077408787c60abc1f18173014e0e1c2d884750472020404280f301ea016415e829d0536021c01680e1022e04640a886c3029203720a8c0f300b21e3c0a84173862a056e0d7812c82732fcc0ad926b0966457204bc719062a00a42d3805b0b82025c09c885c82cf0c5415d4153804a0aea03cc079056d03760cd81d080f701ec1cf8152810744cca72402581ba020c214802482b700145f940dd814e10a4203808381ba020c01841599b160d420a7c14f006102b627786e52b3a02b417a86c51b75010686e80e90081017602e958e80cb019432182bb00c9054e0328641057500be01791da82972d1415541318922076c00b81308283429425a90be818b15cc2c0857b297e031207bc285050242f2046c13f0432079c0cc408ba55e4a5c8ed8073224d01ee032814b0e4617ec04b8453049e175404586c521620d040a0808d08b2540c22a807b0aba03da045c7230bf60bac3e785550115053e04587ce82971c8c6d685fb009e0b3c157414182820622009c01304a100e61348038825304a41f9414182fa0b42092c679024904e62d3826a82630e1c19f41078c8218d2071d38d072200c204ec28902524eac0774045a3ee096492c4015802a012418981be803300740714015820e013c00c8015002605ec09880450272235c13a87bb0f8e1dd444f809d02b214d2022c045006204c4148824702f604b408382c91cea22e42278141020e006400a8013024604e446b818905aa13b4404413182f604b408380310032005400985d5000639d445c817306260cc40988139028230440c4814d0dca13b497d82f0825b041c0be80ee823b1b1c6a39165096649f206ec6430061010e06e80430076445a06ec66b237100e606e90ff007244d2082c0170921023669c88b91a0a05f40a5407b803605f4130406f9a2a00c404580030ce605f415e804f06820cc413a82670f4601bc1ba8775011a01ec5cc913f17210236671913f19b101ee01882710ea6200468082ed02b64e6c796883c80df34440188331011601bc979824700f64e6c66d407b8062091c0458331029e2e32037c08b009e00c4001817d04ea1eec3c1834104ce0cc403d815300de04b203dc1f1048e06cc1b8807b173255345c6407b80f6023467181051a0102369cd8cd919ae0de4969407b888634da037c08b009e00c4001817d04ea1eec198808d00de054c03d8ce9023a2e7a03dc17d0116054c018808d00de07a4027800304ea1eec3c18341066201ec0b3811d19b20df41bc8c11069a335a0b3c7830eee0d3414a407b82fa022c0a98031011a01bc198834104e203fc15f815b172201ec21386ec82b704749698cd882a700c41988ce302ce2e62045c031068205f4018808b069222e2045c17302fa054c01883470662099c0c484ef0282022c0ad83750ea6340c22d87df0d420d54461824700de240c1cd829082b705f40ad823f048e53440ba414182822bc20c4d321173505f60bd8031009e2d141238909045223ac02c804f03110386070850501ed05ee1a4803082e71ec43d68d0282cf00c41a483470682013c014800304ea1f1c3dd95d925e61794680803102f61dd43a9414f86921b6c00182750f8e053c688415b8b6a08fa0a7c341068e0d2436d801b000609d43dd815b01161f1c133814f00de18ccaa6415b8006006c34d845327362e7c5c8807b06b1053e1a383490db6000c13a87c70eea1e0c213819f1cf5050666c82e919c904be15d8531028204bc73a4141857600a408581a926c23db409782208263013c147828b021604c4164409f8006027a098c61905a504be1988349068e14cc15d8775025e2e7c5c88b99173a086c5c6412f86620d2429982bb025e341c6808cd9081a3412097c2bb009e0cc41a483470a6600a4468820f025e04c46718ce924da07e40be86cd1e36230466b85d50ef223dc0d688170e9e19f4672801b1bba2bc41b8836f069a0b74185830103d2330c169825d054a097c0b0854b09f60f7c0254131841e013c299814d0dca0774461926d1a6e1b340f086e72a5e048c47f806f2aa2212c32b94732772)))) (q (q (ReplayFast.packedGroup 6 0xb40588315087d00ce00d949c805f00cc0168035062a00ba01ac02d021500ce01682fa805f02c4018402b979e2dd45d98177179100a607b951e801b107494a400b8626000402480072ada002c3c9955f1c9215bc2c78573005e00a420e80350e9a476c893929701160fa401d806708c606f41bd881b103e02642ac852901be21e490d93cf00ba3e64951842d0aca0184495836502d2003401540298002001c189800b009239243c98037006600040038313001655b4024802f1c9200dc20e80292abe163c3c984db02460fa40c2881b103e040444e931f0c5615ac30086050c0604cc81792930dfa1c0437f80f901520c2c0c788a3116e489c28384b7021a12e460a8517091d00de0248e49083a1e4c01ad12523b24aac94a809b0912037c02e882a8067475c34d82bb264500be0248e490f2646bc017924b1ace147a017d1af2ada012407f90cd0f264924545881f263e208c3f6881b10f200d4724924b249a3f64aaf85730b1e048c20e81b52222490c29480731f92026ca039329279e081c07585110d4e071c11788070b6e0492014d2af224e4a5c28191da801700ccab68793001603fc86691af015e00da005c00b069255b40058793009200a4012802f007a0d1c185895f13c2157c2988319028a044411b403d809220dc2b9956d007900beab6800b0f26012441b80290ae60094017803d88a214bc295895f10a22c5a017c025007a00bc15d8d0a805f0094366802e807b00f42768347179d00f601282bb1a5100a601292a923aa4a9c3a691d30a3d002e01280332ada002c0148caf0f262b2c05792052552475495292a7030a1b2409a841d252100a602493d1009220dc2b9856f0dfa00ccab6802901fe43348d78037a49206048f84029804a05942fe81c9005200f409f852d001e4f3c01b8c810946057c0b181fc807b00941a588ab028a39fc0af803680170094019956d00924f4401e86fd0206002c0b285fd006e02da01eccaf0abe55b405785310a5e2472019c0330692012441b856f006600f4a60956d0f26100c37e8f6d004a0c0c01bc6fd006e13745dd855f123900f619a847e806f4aa486d91d5254e448401a874d017205fa019c02500660aec0184033804a1e4c34d8f6d2ada02c40198331068e0d04012869b057604bc6898041053d00ce012852f0576053a015d0e12506476c16392ac803f16a48764007800e00043c980cc800f001c1388001003e550c0c185a90196171c01b401f84e20004007955900b20344010400784e200040188007003e003caac805928c6008409e8910803f09fc1389543030642ac04b93b321c20c7419388ef0932431a003c271226e001c8eb9559030642dc01f809701964ecc8ed815d063a0c9c0b792bf233d001e13880310baa0854a31954302c2555419c805912210006000801f00ee434c01982bd000e171401e816d01b60a6401580370b1e15cc2d3926b237200d413f8eb31036209c02185fb0dfa1bc4022934107f22e2c8fb804d00d60b4c129831d0b0a488424f81390716061c11d4045803e001c01980430bf60cd404740438002007c03b90d3000e1714019802b006e46e413f85a524ca46ac03481eb159500de2fb806900b500ae019800101b6007c0038037098a498c015808f29a20c748dc926b0002007c03b90d3000e00d413f85a12586206c080806d24d61a9c910810d05f100ae0008033003e001c8d58178803f00cc15e8001000e171401e8271000600ac8698025012e0a2c8dc926b26e247dca688eb300a2206c413889d04a60c7402184b907f205b45c5801f00d60a640228723098a296c931830724425594256915d031e08ea022c007051600cc00085c529a22e2c1fc806b23ee00ac8698025012e4dc48dc9265008a017c88b404582d205bc11d915c808700cc003828b00025344044402b83be17ba003c03d28c600ac0199267004a00040b680db000e09c488b82bd2372091440f883f05de03a48698063051253443b387f7021207dc56182028067009401e82bb004a00f4338842a805700946cd4001807a0204012800124ce518c6cd8007995a0a048dc4001809e010c0408001271e00aa000c04301de0004932802509f237340408043068611742af800f21a606ec13c8345000e47da000c09724d600949348081008600f4127872321a6000447e8343196e00cc43793b302b248dc8fb874d04f22e246478cc1047e32ba019c32f0003093c8698723004a025c9b8926b0102010c01e800106a246e418e827f1d66206c4138101008a511c038915d27de1a4a000c333049e434c0c7915d006605a492c80530e46136c012809726e249ac2ea92690102010c02782b9007a4ecc8fb858704f216fc8dc8caf043e0f2416082dd0562322c3a487450001020602182ae80e30c74193933d2441010e8dc94f3009e00f488b8043004a10ac15b861d0a420204138827f04e6434c8fb80a300e10206012926929e60af492c804f1a96206c41188270fca4b748fb80a301020a2c14492671b360a0c8694081a4b201c476790d280e3046c007404f81f6010c8dc843904e20e1c9338243103e20fc00d80df007a00941de9269085601e4055901306d900f601e8031051600c4138804f23ee00f48dc8071057a534416980d7004a025c147937121a6014401a821f0b7e4ed492c4071806200f403880310006) (q (ReplayFast.packedGroup 5 0x1d4a548e0a801b2d340058dd3068232b401283450bf6389c0068375271a38841a18129065e2f2c6c9802900ea1d340ab400d8016374c6898341195a0284a468db305260d147138a67169a298c0098859118e0034076801118a220c46c58e208027521ca298c510a5a386a006cb4d0016374c6898341195a0284a468db3068a389c463880d001a004462882071209004678f83431c424d645e5400d8016374c6898341195a0284a468db3169a03c44828c51072e0d0c007862280170edc008800d00160ba4009847b068e0cc41a480071b260304ae1875280270de41bb8e290a663142008c3b72a0604ac0088835165500460098b510e5a0edc013830d03420ddc0088007169a1ed400a847b02560e9c198834927ba2c74060886710c20534372885301aa534c0894013876e009c18681a106ee00440038015169a540c23d812b074e0e7c198834927ba2c740098867029a088c06a82f501760bcc18d4027876e540c01293ee802b085c1048b4b0a622b72009cd99076e030400a81232a0611ec09582b90026009c005821305d2364c0158055061900ae0918533027e38a400381e11c8d009e15c812b076e11eca8180150026030458e8b2b004e2b74299813f16a2001c723837909da1d4a013c2b902560edc23d9503002a004c5958d9902460152009c299071206c400980d280230edc1a3847a801b0edca818389076e04ac0139502801736841748db280070d04077866500060cc41918025068e0d2413a869b013e2b9c13387a308a601bc31e889108d200ac008800d187e37440058dd6801b0eec43393c5169637fc6c88db101fa313a005c1fb1b41001e5d98bcb05d22b1a002c00704e2065c005800d0502089c0028c5c801b00340028131174d00362468105001a1a1c8fc400d8d0e47fa003c2730016065c13c8006801701fc0e991bc800f050485a4001805a03ec0128387005a00bc000800701be002c89291d92556165c0ea800c80170e1c016802f0002001c06f841d0016448c8eb82552525002e016802f000210740058057070e037c2c88033220247344148920806700b40178001083a002c02b80070486207c98f8033180a447a019c02d005e001c00580570486207c98f883f01be024c04a836d2aea0af42ff900c805f00bc02c816b005e00b402c800f010a0e1c1e9801b0066009414483bd085601e40558be302964032019c02d1aee44048eb91c50b72064c0538828805f03ec016c02d006222940ad8035025a0e446eb8037005e04b41c8803308a607ec61f4037825a0e44125403586ea00cc22993c4806704b409084751ba200b423a8cab05ca00ca016c12d0846) (ReplayFast.packedGroup 4 0xe40094005804a001c0778665000600c406482a7001e01dc09b8017008e0aec034946305be54ec1ba845329c200a418a8005058500a656d8796804f001c0018b4b16f232aa010c007000603bc4358030802b001c00181a68027001c0018011193232bc6588cab03f2324a008c0070ce601f41718a41148a374461f8da10546375a006c007000600340088b5115ba020c5a4401185c6084c657891d194e44cc9a1400ba59a002a006c007000632341718b1c801713f406294e104ca162a003c00b0022540c012800727de30fa003c00b0022004c6c0847b068e001c01280ef2a0618f46d0801501820c8c59a800d004205c46eb4021829a08341388a4501de0dec11a810f05ee049c01080e501ce02f406180bf06aa37247a88dd129a2119c14490b680430dec39681a1029a1eb4048811505261944a0f8dc8802b004408f401380220cc423d4011865e0d141a1800d0682004465787ad191a00c457582e1190a523464983a91702038c106814d15a232ac06c9505143232240728123118622fc4268903018e02b40d08bfe80230d04018800d068a0b9c2fd8b4f00421774123832f163a0d0c563886f20624e345a5400d8016344c6e9800d0722009415a400d8016374c6898341195a0d147138b4d001a38a429989c3198e314435d8e211796))) (q (ReplayFast.packedGroup 3 0x94003800300620aec0038003006203bc0028011073a0032008c6650062523c03d8106801b001426d800b000e03bc00e8025000600c431e886b09b6001c00180130585002e012800701de1994001803128c60b7c22984bf0c7a0042002c00701de19940018031002e0194083800701de19940028069002e000c018808d065a091c199802505720b7c0058027001a00ac3cd4017800e000c018839d06ea03bc0038069000a0094332800300620ae4199839f065a0c4c1238017003e518c16f800b08a6009c014800d00572c64165401781de001c0018031000a512ca10829b004a18f403482b900960554112800f8586) (q (ReplayFast.packedGroup 2 0x1600181210809000e0128007000600c40118007000600c407780110cca001441a835100420034005862d00ca0e7c1898309082a16a4007400b801a00840138005000e000c01880ef002219940839463002a002c229844902ee050a006c007000600c41ce800c8023009400c400d800e000c0a98030800b) (ReplayFast.packedGroup 1 0x600b4000827108710006001802d00b20014077817d0002058407d4001819e00b4a688d89000200b400d800901f5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34490 : (runProg 6 (evenMask 217) (s34490,get4 s34490 0) p34490).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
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
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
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
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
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
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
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
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 39] [30] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h36 h70 h82 h88 h90 h92 h100 h102 h106 h110
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34490 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3437,Z6562,(R u1 Z3 1)⟩,⟨(R u79 Z757 79),(R (R Z4332 u36 36) u100 100),Z7363,(R u79 Z757 79)⟩,⟨Z1887,(R Z5066 u106 106),Z1887,Z1887⟩,⟨(R u49 Z2701 49),(R (R Z5765 u36 36) u100 100),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z173,Z3651,Z6682,Z173⟩,⟨(R u24 Z983 24),Z4640,Z7777,(R u24 Z983 24)⟩,⟨Z2087,Z5210,Z2087,Z2087⟩,⟨(R u24 Z2875 24),(R Z5955 u70 70),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z3859,(R (R Z6910 u70 70) u82 82),(R (R Z405 u70 70) u88 88)⟩,⟨(R u90 Z1267 90),(R Z4796 u22 22),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R (R Z2289 u100 100) u106 106),(R Z5369 u22 22),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3082,(R Z6099 u70 70),Z3082,Z3082⟩⟩,⟨⟨Z600,Z4120,Z7172,Z600⟩,⟨(R u90 Z1527 90),(R (R Z4927 u36 36) u100 100),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2534 113),(R (R Z5598 u36 36) u100 100),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3247 63),Z6255,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3493,Z6592,(R u65 Z26 65)⟩,⟨(R u79 Z789 79),Z4458,Z7590,(R u79 Z789 79)⟩,⟨(R u110 (R u102 Z1958 102) 110),Z5089,(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,⟨Z2764,(R (R Z5783 u36 36) u100 100),Z2764,Z2764⟩⟩,⟨⟨(R u1 Z213 1),Z3703,(R Z6721 u70 70),(R u1 Z213 1)⟩,⟨Z1058,Z4692,Z7817,Z1058⟩,⟨Z2135,Z5267,Z2135,Z2135⟩,⟨(R Z2911 u88 88),Z5998,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z455,Z3883,(R Z7017 u70 70),Z455⟩,⟨(R Z1362 u28 28),(R Z4831 u106 106),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u110 Z2330 110),(R Z5396 u22 22),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u92 Z3116 92),Z6144,(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4190 u22 22),(R Z7222 u82 82),(R u15 Z621 15)⟩,⟨Z1546,Z4955,Z1546,Z1546⟩,⟨(R u49 Z2550 49),(R (R Z5653 u36 36) u100 100),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3263 127),Z6310,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3553,Z6618,(R u1 Z44 1)⟩,⟨(R Z887 u22 22),(R (R Z4513 u36 36) u100 100),Z7700,(R Z887 u22 22)⟩,⟨Z2015,Z5140,Z2015,Z2015⟩,⟨Z2794,Z5834,Z2794,Z2794⟩⟩,⟨⟨(R u15 Z308 15),Z3759,Z6772,(R u15 Z308 15)⟩,⟨(R u24 Z1136 24),Z4738,(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2212,Z5309,Z2212,Z2212⟩,⟨(R u113 Z2958 113),Z6028,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u90 Z499 90),Z4006,(R Z7052 u82 82),(R u90 Z499 90)⟩,⟨(R u92 (R u90 Z1431 90) 92),Z4857,(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5433 u36 36) u100 100),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3175,(R Z6189 u82 82),Z3175,Z3175⟩⟩,⟨⟨Z688,Z4238,(R Z7255 u82 82),Z688⟩,⟨Z1659,(R (R Z5013 u36 36) u100 100),Z1659,Z1659⟩,⟨(R u113 Z2621 113),Z5704,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3295 127),Z6422,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3614,Z6646,(R u65 Z117 65)⟩,⟨Z960,(R (R Z4576 u36 36) u100 100),Z7747,Z960⟩,⟨(R (R Z2053 u36 36) u38 38),Z5187,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z2837 127),Z5864,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z354,Z3811,Z6868,Z354⟩,⟨(R u24 Z1192 24),Z4765,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2246,(R Z5346 u22 22),Z2246,Z2246⟩,⟨Z3018,(R Z6066 u70 70),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z555 79),Z4044,Z7132,(R u79 Z555 79)⟩,⟨Z1481,Z4895,Z1481,Z1481⟩,⟨(R u49 Z2509 49),(R (R Z5470 u36 36) u100 100),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u110 Z3213 110),(R Z6214 u82 82),(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4288 u22 22) u106 106),(R Z7284 u82 82),(R u15 Z737 15)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5041 u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2669,(R Z5732 u106 106),Z2669,Z2669⟩,⟨Z3353,Z6535,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3452,Z6567,(R u1 Z7 1)⟩,⟨(R u15 Z761 15),Z4356,Z7382,(R u15 Z761 15)⟩,⟨(R Z1896 u38 38),(R Z5073 u22 22),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2717 49),(R (R (R Z5770 u36 36) u100 100) u106 106),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z188,Z3670,Z6687,Z188⟩,⟨(R u92 Z1004 92),(R Z4660 u106 106),Z7788,(R u92 Z1004 92)⟩,⟨Z2104,Z5219,Z2104,Z2104⟩,⟨Z2886,(R Z5962 u82 82),Z2886,Z2886⟩⟩,⟨⟨(R u1 Z415 1),Z3864,(R (R Z6916 u70 70) u82 82),(R u1 Z415 1)⟩,⟨(R u92 (R u90 Z1315 90) 92),Z4801,(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨(R Z2293 u100 100),(R (R (R Z5374 u22 22) u36 36) u100 100),(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨(R Z3095 u28 28),(R Z6104 u82 82),(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨Z604,Z4138,(R Z7179 u82 82),Z604⟩,⟨(R u90 Z1531 90),Z4936,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u113 Z2538 113),Z5605,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3251 127),Z6264,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3500,Z6597,(R u65 Z31 65)⟩,⟨(R u79 Z793 79),Z4482,Z7611,(R u79 Z793 79)⟩,⟨(R u110 (R u102 Z1967 102) 110),Z5097,(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z5787 u36 36) u100 100),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z238 65),Z3719,Z6738,(R u65 Z238 65)⟩,⟨Z1071,Z4708,Z7826,Z1071⟩,⟨Z2144,(R (R Z5272 u36 36) u100 100),Z2144,Z2144⟩,⟨(R u49 Z2921 49),Z6003,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z472,(R Z3946 u106 106),(R Z7026 u70 70),Z472⟩,⟨(R u92 Z1375 92),Z4838,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u110 (R u102 Z2376 102) 110),(R (R Z5402 u22 22) u106 106),(R u110 (R u102 Z2376 102) 110),(R u110 (R u102 Z2376 102) 110)⟩,⟨(R u63 Z3126 63),Z6159,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4204,(R Z7238 u82 82),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z4964,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2570 113),Z5660,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3267 63),Z6328,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3561,Z6624,(R u65 Z70 65)⟩,⟨Z922,(R Z4527 u106 106),Z7715,Z922⟩,⟨Z2024,Z5146,Z2024,Z2024⟩,⟨(R u102 Z2798 102),(R Z5841 u106 106),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u15 Z320 15),Z3763,Z6817,(R u15 Z320 15)⟩,⟨Z1171,Z4743,Z1171,Z1171⟩,⟨Z2219,(R (R (R Z5317 u22 22) u36 36) u100 100),Z2219,Z2219⟩,⟨Z2968,(R (R Z6034 u70 70) u82 82),Z2968,Z2968⟩⟩,⟨⟨(R u15 Z513 15),Z4018,Z7065,(R u15 Z513 15)⟩,⟨(R u92 (R u90 Z1435 90) 92),(R (R Z4862 u36 36) u100 100),(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨Z2454,(R Z5447 u106 106),Z2454,Z2454⟩,⟨Z3188,(R Z6196 u82 82),Z3188,Z3188⟩⟩,⟨⟨(R Z695 u46 46),Z4248,(R Z7262 u82 82),(R Z695 u46 46)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5017 u36 36) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2632 113),(R (R Z5709 u36 36) u100 100),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3299 127),Z6442,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3619,Z6651,(R u65 Z128 65)⟩,⟨Z965,(R (R Z4580 u36 36) u100 100),Z7752,Z965⟩,⟨(R u102 Z2059 102),Z5192,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u127 Z2847 127),Z5872,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u24 Z365 24),Z3823,Z6876,(R u24 Z365 24)⟩,⟨(R u24 Z1202 24),Z4773,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2254,(R Z5351 u22 22),Z2254,Z2254⟩,⟨(R u63 Z3037 63),(R Z6071 u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z565,Z4072,Z7144,Z565⟩,⟨Z1493,Z4902,Z1493,Z1493⟩,⟨(R u49 Z2515 49),Z5486,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3218,(R Z6223 u82 82),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z744 79),(R Z4297 u22 22),(R Z7291 u82 82),(R u79 Z744 79)⟩,⟨(R Z1786 u36 36),Z5047,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2680,(R Z5737 u106 106),Z2680,Z2680⟩,⟨Z3372,Z6540,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3460,Z6572,(R u1 Z18 1)⟩,⟨(R u15 Z765 15),Z4424,Z7395,(R u15 Z765 15)⟩,⟨(R u102 Z1905 102),(R (R (R Z5078 u22 22) u36 36) u100 100),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2732 113),(R (R Z5774 u36 36) u100 100),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z192 u100 100),Z3689,Z6704,(R Z192 u100 100)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4668 u106 106),Z7798,(R (R Z1019 u82 82) u88 88)⟩,⟨Z2121,Z5247,Z2121,Z2121⟩,⟨Z2897,Z5968,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z437 65),Z3874,(R Z6985 u70 70),(R u65 Z437 65)⟩,⟨(R u90 Z1324 90),(R Z4806 u106 106),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2313,(R (R (R Z5378 u22 22) u36 36) u100 100),Z2313,Z2313⟩,⟨(R u92 Z3106 92),Z6120,(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R u92 Z608 92),Z4160,(R Z7183 u82 82),(R u92 Z608 92)⟩,⟨(R u90 Z1537 90),(R Z4941 u22 22),(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u49 Z2542 49),(R (R Z5613 u36 36) u100 100),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3255 127),Z6274,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3510,Z6602,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4494,Z7626,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1980,Z5116,Z1980,Z1980⟩,⟨(R u102 Z2782 102),(R Z5819 u106 106),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R Z269 u38 38),Z3729,(R Z6748 u82 82),(R Z269 u38 38)⟩,⟨Z1111,Z4716,Z7834,Z1111⟩,⟨Z2151,(R (R Z5276 u36 36) u100 100),Z2151,Z2151⟩,⟨(R u113 Z2940 113),Z6012,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z483 u26 26),(R Z3986 u22 22),(R Z7037 u82 82),(R Z483 u26 26)⟩,⟨(R u92 (R u90 Z1422 90) 92),Z4847,(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨(R u110 (R u102 Z2389 102) 110),(R Z5409 u22 22),(R u110 (R u102 Z2389 102) 110),(R u110 (R u102 Z2389 102) 110)⟩,⟨(R u127 Z3151 127),Z6164,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4211,(R Z7243 u82 82),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z4992 u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2593 u82 82),(R (R Z5668 u36 36) u100 100),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u63 Z3271 63),Z6343,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3579,Z6632,(R u1 Z91 1)⟩,⟨Z937,Z4548,Z7724,Z937⟩,⟨Z2029,(R (R Z5154 u36 36) u100 100),Z2029,Z2029⟩,⟨(R u63 Z2814 63),(R Z5848 u106 106),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3773,Z6834,(R u79 Z335 79)⟩,⟨(R Z1179 u88 88),Z4749,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2236,(R Z5324 u22 22),Z2236,Z2236⟩,⟨(R Z2989 u26 26),(R Z6040 u70 70),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z524 15),Z4026,Z7106,(R u15 Z524 15)⟩,⟨(R u92 Z1445 92),(R (R Z4867 u36 36) u100 100),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R Z2478 u46 46),Z5460,(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨Z3199,(R Z6202 u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u110 Z716 110),(R Z4262 u22 22),(R Z7269 u82 82),(R u110 Z716 110)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5029 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2636 113),(R (R Z5713 u36 36) u100 100),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3318,Z6494,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z146,Z3635,Z6663,Z146⟩,⟨Z970,(R Z4624 u106 106),Z7758,Z970⟩,⟨Z2066,(R Z5197 u22 22),Z2066,Z2066⟩,⟨Z2855,Z5891,Z2855,Z2855⟩⟩,⟨⟨(R u24 Z373 24),Z3832,(R (R Z6884 u70 70) u82 82),(R u24 Z373 24)⟩,⟨(R u24 (R Z1206 u22 22) 24),(R Z4786 u22 22),(R u24 (R Z1206 u22 22) 24),(R u24 (R Z1206 u22 22) 24)⟩,⟨(R Z2263 u36 36),(R Z5359 u22 22),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u127 Z3050 127),(R Z6080 u70 70),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z586 u28 28),(R Z4096 u106 106),Z7157,(R Z586 u28 28)⟩,⟨Z1497,Z4906,Z1497,Z1497⟩,⟨(R u113 Z2526 113),Z5495,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u110 Z3223 110),(R Z6228 u82 82),(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4302 u22 22),Z7346,(R u79 Z748 79)⟩,⟨Z1791,Z5053,Z1791,Z1791⟩,⟨Z2691,Z5749,Z2691,Z2691⟩,⟨Z3412,Z6546,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3467,Z6580,(R u65 Z22 65)⟩,⟨(R u79 Z785 79),(R Z4444 u106 106),Z7452,(R u79 Z785 79)⟩,⟨(R u110 (R u102 Z1952 102) 110),(R Z5084 u22 22),(R u110 (R u102 Z1952 102) 110),(R u110 (R u102 Z1952 102) 110)⟩,⟨(R u113 Z2743 113),(R (R Z5779 u36 36) u100 100),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3694,Z6712,(R u1 Z200 1)⟩,⟨Z1051,Z4681,Z7807,Z1051⟩,⟨(R Z2130 u106 106),(R (R Z5258 u36 36) u100 100),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z2907 u88 88),Z5991,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u65 Z447 65),Z3879,(R Z6995 u70 70),(R u65 Z447 65)⟩,⟨(R u90 Z1333 90),Z4812,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u110 Z2326 110),(R (R Z5390 u22 22) u106 106),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u92 Z3112 92),Z6135,(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨Z613,Z4174,(R Z7191 u82 82),Z613⟩,⟨Z1541,(R Z4948 u22 22),Z1541,Z1541⟩,⟨(R u49 Z2546 49),Z5639,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3259 127),Z6290,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3524,Z6608,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4502,Z7692,(R u113 (R u65 Z856 65) 113)⟩,⟨Z2001,Z5134,Z2001,Z2001⟩,⟨Z2790,Z5828,Z2790,Z2790⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3737,(R Z6759 u82 82),(R (R Z273 u22 22) u38 38)⟩,⟨(R (R Z1126 u70 70) u88 88),Z4732,Z7847,(R (R Z1126 u70 70) u88 88)⟩,⟨Z2189,(R Z5297 u106 106),Z2189,Z2189⟩,⟨(R u113 Z2952 113),Z6022,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u90 Z488 90),Z3998,(R Z7047 u82 82),(R u90 Z488 90)⟩,⟨(R u92 Z1426 92),(R Z4852 u106 106),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5415 u22 22),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3163 127),(R Z6172 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4216 u36 36) u100 100),(R Z7250 u82 82),(R u79 Z660 79)⟩,⟨(R u24 Z1621 24),Z5008,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u49 Z2597 49),(R Z5692 u106 106),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3291 127),Z6414,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3595,Z6636,(R u1 Z103 1)⟩,⟨Z941,(R (R Z4568 u36 36) u100 100),Z7734,Z941⟩,⟨Z2040,(R Z5175 u106 106),Z2040,Z2040⟩,⟨(R u63 Z2823 63),Z5855,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3797,Z6858,(R u79 Z344 79)⟩,⟨(R u24 Z1188 24),Z4756,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2241,(R Z5341 u22 22),Z2241,Z2241⟩,⟨(R u90 Z3004 90),(R Z6059 u70 70),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z544 79),Z4034,Z7128,(R u79 Z544 79)⟩,⟨Z1466,(R Z4885 u106 106),Z1466,Z1466⟩,⟨(R u110 Z2493 110),(R (R Z5465 u36 36) u100 100),(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨Z3208,(R Z6207 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z731 15),(R Z4272 u22 22),(R Z7276 u82 82),(R u15 Z731 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5037 u106 106),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2656,Z5728,Z2656,Z2656⟩,⟨Z3325,Z6505,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3642,Z6669,(R Z163 u36 36)⟩,⟨(R u24 Z976 24),Z4632,Z7766,(R u24 Z976 24)⟩,⟨Z2076,(R Z5204 u22 22),Z2076,Z2076⟩,⟨Z2870,Z5934,Z2870,Z2870⟩⟩,⟨⟨(R Z401 u70 70),Z3848,(R Z6900 u70 70),(R Z401 u70 70)⟩,⟨(R Z1259 u26 26),(R Z4791 u22 22),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2274,(R (R (R Z5363 u22 22) u36 36) u100 100),Z2274,Z2274⟩,⟨(R u127 Z3062 127),(R Z6090 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z591 u28 28),Z4106,Z7164,(R Z591 u28 28)⟩,⟨Z1504,Z4917,Z1504,Z1504⟩,⟨(R u113 Z2530 113),Z5507,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3237 63),Z6242,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4312 u22 22),Z7356,(R u79 Z752 79)⟩,⟨(R Z1814 u100 100),Z5058,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2697 u100 100),(R (R (R Z5761 u36 36) u100 100) u106 106),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3420,Z6552,Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3439,Z6563,(R u1 Z4 1)⟩,⟨Z758,Z4340,Z7374,Z758⟩,⟨(R Z1892 u38 38),Z5069,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2705 49),(R (R Z5766 u36 36) u100 100),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z178,Z3661,Z6683,Z178⟩,⟨Z986,Z4648,Z7781,Z986⟩,⟨Z2089,Z5211,Z2089,Z2089⟩,⟨(R u24 Z2877 24),(R Z5956 u70 70),(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨Z406,Z3860,(R (R Z6912 u70 70) u82 82),Z406⟩,⟨(R u90 Z1268 90),(R Z4797 u22 22),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R (R Z2290 u100 100) u106 106),(R Z5370 u22 22),(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,⟨Z3085,(R Z6100 u70 70),Z3085,Z3085⟩⟩,⟨⟨(R u92 Z601 92),Z4124,(R Z7175 u82 82),(R u92 Z601 92)⟩,⟨Z1528,(R Z4930 u106 106),Z1528,Z1528⟩,⟨(R u113 Z2535 113),(R Z5601 u106 106),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3248 127),Z6256,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3495,Z6594,(R u65 Z27 65)⟩,⟨(R u79 Z790 79),Z4460,Z7596,(R u79 Z790 79)⟩,⟨(R u110 (R u102 Z1961 102) 110),Z5090,(R u110 (R u102 Z1961 102) 110),(R u110 (R u102 Z1961 102) 110)⟩,⟨(R Z2774 u38 38),(R (R Z5784 u36 36) u100 100),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z232 65),Z3710,(R Z6726 u70 70),(R u65 Z232 65)⟩,⟨Z1063,Z4696,Z7822,Z1063⟩,⟨Z2138,(R (R Z5269 u36 36) u100 100),Z2138,Z2138⟩,⟨Z2912,Z5999,Z2912,Z2912⟩⟩,⟨⟨Z459,Z3885,(R Z7019 u70 70),Z459⟩,⟨(R Z1364 u28 28),Z4835,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u110 Z2331 110),(R (R Z5399 u22 22) u106 106),(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨(R u92 Z3117 92),Z6147,(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4191 u22 22),(R Z7224 u82 82),(R u15 Z622 15)⟩,⟨Z1550,(R (R Z4956 u36 36) u100 100),Z1550,Z1550⟩,⟨(R u49 Z2551 49),Z5655,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3264,Z6312,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3555,Z6619,(R u1 Z45 1)⟩,⟨(R Z888 u26 26),(R (R Z4514 u36 36) u100 100),Z7705,(R Z888 u26 26)⟩,⟨Z2016,(R Z5141 u106 106),Z2016,Z2016⟩,⟨(R u102 Z2795 102),Z5835,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u15 Z309 15),Z3760,Z6774,(R u15 Z309 15)⟩,⟨Z1155,Z4739,Z1155,Z1155⟩,⟨Z2214,(R Z5314 u22 22),Z2214,Z2214⟩,⟨Z2961,(R Z6030 u70 70),Z2961,Z2961⟩⟩,⟨⟨(R u90 Z502 90),Z4008,Z7058,(R u90 Z502 90)⟩,⟨(R u92 (R u90 Z1432 90) 92),Z4858,(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5440,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3177,(R Z6191 u82 82),Z3177,Z3177⟩⟩,⟨⟨Z692,Z4240,(R Z7256 u82 82),Z692⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5014 u36 36) u100 100) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2622 113),Z5705,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3296 127),Z6424,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3615,Z6647,(R u65 Z118 65)⟩,⟨Z961,(R (R Z4577 u36 36) u100 100),Z7748,Z961⟩,⟨(R Z2054 u38 38),Z5189,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u127 Z2840 127),Z5869,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u24 Z356 24),Z3813,Z6869,(R u24 Z356 24)⟩,⟨(R u24 Z1199 24),Z4766,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2248,(R Z5348 u22 22),Z2248,Z2248⟩,⟨(R u63 Z3024 63),(R Z6067 u70 70),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4052,Z7134,(R u79 Z556 79)⟩,⟨Z1482,Z4896,Z1482,Z1482⟩,⟨(R u49 Z2510 49),(R (R Z5471 u36 36) u100 100),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3214,(R Z6215 u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z741 15),(R Z4290 u22 22),(R Z7285 u82 82),(R u15 Z741 15)⟩,⟨Z1765,Z5043,Z1765,Z1765⟩,⟨(R Z2670 u36 36),(R Z5734 u106 106),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3355,Z6536,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3454,Z6568,(R u1 Z8 1)⟩,⟨(R u15 Z762 15),Z4360,Z7387,(R u15 Z762 15)⟩,⟨(R u102 Z1899 102),(R Z5075 u22 22),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2719 49),(R (R (R Z5771 u36 36) u100 100) u106 106),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z189 u100 100),Z3680,Z6688,(R Z189 u100 100)⟩,⟨(R u92 Z1005 92),(R Z4661 u106 106),Z7789,(R u92 Z1005 92)⟩,⟨Z2107,Z5236,Z2107,Z2107⟩,⟨Z2888,(R Z5963 u82 82),Z2888,Z2888⟩⟩,⟨⟨(R u1 Z423 1),Z3866,(R Z6929 u70 70),(R u1 Z423 1)⟩,⟨(R u92 (R u90 Z1317 90) 92),Z4802,(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨(R (R Z2294 u100 100) u106 106),(R (R (R (R Z5375 u22 22) u36 36) u100 100) u106 106),(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,⟨(R Z3096 u28 28),Z6106,(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R u92 Z605 92),Z4140,(R Z7180 u82 82),(R u92 Z605 92)⟩,⟨(R u90 Z1532 90),(R Z4937 u22 22),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2539 113),Z5606,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3252 127),Z6266,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3501,Z6599,(R u65 Z32 65)⟩,⟨(R u79 Z794 79),Z4484,Z7613,(R u79 Z794 79)⟩,⟨(R u102 (R Z1973 u70 70) 102),Z5099,(R u102 (R Z1973 u70 70) 102),(R u102 (R Z1973 u70 70) 102)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z5788 u36 36) u100 100),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3722,Z6741,(R u65 Z239 65)⟩,⟨Z1072,Z4710,Z7830,Z1072⟩,⟨Z2145,(R (R Z5273 u36 36) u100 100),Z2145,Z2145⟩,⟨(R u49 Z2927 49),Z6004,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z480 u26 26),Z3974,(R Z7028 u70 70),(R Z480 u26 26)⟩,⟨(R u92 Z1376 92),(R (R Z4839 u36 36) u100 100),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u110 (R u102 Z2382 102) 110),(R Z5404 u22 22),(R u110 (R u102 Z2382 102) 110),(R u110 (R u102 Z2382 102) 110)⟩,⟨(R u63 Z3127 63),Z6160,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4208,(R Z7239 u82 82),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z4965,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2572 113),Z5661,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3268 63),Z6332,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3572,Z6625,(R (R Z87 u70 70) u82 82)⟩,⟨Z926,Z4530,Z7716,Z926⟩,⟨Z2025,(R (R (R Z5150 u36 36) u100 100) u106 106),Z2025,Z2025⟩,⟨(R u102 Z2799 102),(R Z5843 u106 106),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u79 Z328 79),Z3764,Z6829,(R u79 Z328 79)⟩,⟨Z1174,Z4746,Z1174,Z1174⟩,⟨Z2223,(R Z5319 u22 22),Z2223,Z2223⟩,⟨Z2976,(R (R Z6035 u70 70) u82 82),Z2976,Z2976⟩⟩,⟨⟨(R u15 Z517 15),Z4020,Z7067,(R u15 Z517 15)⟩,⟨(R u92 (R u90 Z1436 90) 92),(R (R Z4864 u36 36) u100 100),(R u92 (R u90 Z1436 90) 92),(R u92 (R u90 Z1436 90) 92)⟩,⟨(R Z2475 u46 46),Z5453,(R Z2475 u46 46),(R Z2475 u46 46)⟩,⟨Z3190,(R Z6198 u82 82),Z3190,Z3190⟩⟩,⟨⟨(R u110 Z704 110),Z4252,(R Z7263 u82 82),(R u110 Z704 110)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5018 u36 36) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2633 113),(R (R (R Z5710 u36 36) u100 100) u106 106),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3300 127),Z6444,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3620,Z6652,(R u65 Z129 65)⟩,⟨Z966,(R (R Z4584 u36 36) u100 100),Z7753,Z966⟩,⟨(R u102 Z2060 102),(R Z5193 u22 22),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u127 Z2849 127),Z5882,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z366,Z3828,Z6877,Z366⟩,⟨(R u24 (R Z1203 u22 22) 24),(R (R Z4774 u36 36) u100 100),(R u24 (R Z1203 u22 22) 24),(R u24 (R Z1203 u22 22) 24)⟩,⟨Z2255,(R Z5352 u22 22),Z2255,Z2255⟩,⟨Z3042,(R Z6074 u70 70),Z3042,Z3042⟩⟩,⟨⟨Z567,Z4076,Z7151,Z567⟩,⟨Z1494,Z4903,Z1494,Z1494⟩,⟨(R u49 Z2518 49),Z5487,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u110 Z3219 110),(R Z6224 u82 82),(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4298 u22 22),(R Z7292 u82 82),(R u79 Z745 79)⟩,⟨(R Z1787 u36 36),Z5050,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2684,Z5739,Z2684,Z2684⟩,⟨Z3375,Z6542,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3462,Z6574,(R u65 Z19 65)⟩,⟨(R u15 Z766 15),(R (R Z4432 u36 36) u100 100),Z7396,(R u15 Z766 15)⟩,⟨Z1911,(R Z5080 u22 22),Z1911,Z1911⟩,⟨(R u113 Z2733 113),(R (R Z5775 u36 36) u100 100),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z193 u100 100),Z3690,Z6707,(R Z193 u100 100)⟩,⟨Z1023,Z4676,Z7800,Z1023⟩,⟨Z2122,(R (R Z5248 u36 36) u100 100),Z2122,Z2122⟩,⟨Z2899,Z5970,Z2899,Z2899⟩⟩,⟨⟨(R u65 Z440 65),Z3875,(R Z6986 u70 70),(R u65 Z440 65)⟩,⟨(R u92 (R u90 Z1326 90) 92),Z4809,(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨Z2315,(R (R (R Z5379 u22 22) u36 36) u100 100),Z2315,Z2315⟩,⟨(R u92 Z3107 92),Z6130,(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨Z609,(R Z4162 u106 106),(R Z7185 u82 82),Z609⟩,⟨(R u90 Z1538 90),(R (R (R Z4942 u22 22) u36 36) u100 100),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2543 49),(R (R Z5614 u36 36) u100 100),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3256 127),Z6276,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3517,Z6603,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4496,Z7631,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1983,Z5124,Z1983,Z1983⟩,⟨Z2783,(R Z5820 u106 106),Z2783,Z2783⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3730,(R Z6753 u82 82),(R (R Z270 u22 22) u38 38)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),Z4718,Z7836,(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨Z2152,(R Z5292 u106 106),Z2152,Z2152⟩,⟨(R u113 Z2943 113),Z6018,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z484 u26 26),(R Z3987 u22 22),(R Z7040 u82 82),(R Z484 u26 26)⟩,⟨(R u92 (R u90 Z1423 90) 92),Z4848,(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,⟨(R u110 (R u102 Z2394 102) 110),(R Z5412 u22 22),(R u110 (R u102 Z2394 102) 110),(R u110 (R u102 Z2394 102) 110)⟩,⟨(R u127 Z3152 127),Z6167,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4212,(R Z7245 u82 82),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5002 u36 36) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2594,(R (R Z5669 u36 36) u100 100),Z2594,Z2594⟩,⟨(R u63 Z3272 63),Z6348,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3589,Z6633,(R u1 Z92 1)⟩,⟨Z938,Z4550,Z7725,Z938⟩,⟨Z2030,(R (R Z5155 u36 36) u100 100),Z2030,Z2030⟩,⟨(R u63 Z2815 63),(R Z5850 u106 106),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3774,Z6841,(R u79 Z340 79)⟩,⟨(R Z1180 u88 88),Z4750,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2237,(R Z5325 u22 22),Z2237,Z2237⟩,⟨(R Z2990 u26 26),(R Z6042 u70 70),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z531 15),Z4028,Z7118,(R u15 Z531 15)⟩,⟨Z1447,Z4880,Z1447,Z1447⟩,⟨Z2479,Z5461,Z2479,Z2479⟩,⟨(R Z3200 u46 46),(R Z6203 u82 82),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R Z718 u70 70),(R Z4264 u22 22),(R Z7270 u82 82),(R Z718 u70 70)⟩,⟨Z1712,Z5031,Z1712,Z1712⟩,⟨Z2645,(R (R Z5714 u36 36) u100 100),Z2645,Z2645⟩,⟨Z3320,Z6495,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z152,Z3637,Z6664,Z152⟩,⟨(R u24 Z971 24),Z4626,Z7760,(R u24 Z971 24)⟩,⟨(R u102 Z2070 102),(R (R (R Z5198 u22 22) u36 36) u100 100),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2859,Z5915,Z2859,Z2859⟩⟩,⟨⟨Z386,Z3843,(R Z6891 u70 70),Z386⟩,⟨(R u24 (R Z1208 u22 22) 24),(R Z4787 u22 22),(R u24 (R Z1208 u22 22) 24),(R u24 (R Z1208 u22 22) 24)⟩,⟨(R Z2264 u36 36),(R Z5360 u22 22),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u127 Z3056 127),(R Z6082 u70 70),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z588 u28 28),Z4098,Z7158,(R Z588 u28 28)⟩,⟨Z1499,Z4910,Z1499,Z1499⟩,⟨(R u113 Z2527 113),Z5503,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3225,(R Z6231 u82 82),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z749 79),(R Z4306 u22 22),Z7348,(R u79 Z749 79)⟩,⟨Z1808,Z5054,Z1808,Z1808⟩,⟨(R Z2694 u100 100),Z5750,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3413,Z6547,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3488,Z6584,(R u65 Z23 65)⟩,⟨(R u79 Z786 79),Z4448,Z7473,(R u79 Z786 79)⟩,⟨(R u102 Z1953 102),(R Z5085 u22 22),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u113 Z2744 113),(R (R Z5780 u36 36) u100 100),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3696,(R Z6713 u70 70),(R u1 Z201 1)⟩,⟨Z1052,Z4682,Z7809,Z1052⟩,⟨(R Z2131 u106 106),(R Z5261 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2908 u88 88),Z5992,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u65 Z449 65),Z3880,(R Z6996 u70 70),(R u65 Z449 65)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z4827,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u110 Z2327 110),(R Z5393 u22 22),(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u92 Z3113 92),Z6136,(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨Z618,Z4176,(R Z7197 u82 82),Z618⟩,⟨Z1542,(R Z4949 u22 22),Z1542,Z1542⟩,⟨(R u49 Z2547 49),Z5647,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3260 127),Z6291,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3536,Z6610,(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4504,Z7694,(R u113 (R u65 Z857 65) 113)⟩,⟨Z2002,Z5135,Z2002,Z2002⟩,⟨(R u102 Z2791 102),Z5830,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z300,Z3741,(R Z6761 u82 82),Z300⟩,⟨(R (R (R Z1128 u70 70) u82 82) u88 88),Z4733,Z7848,(R (R (R Z1128 u70 70) u82 82) u88 88)⟩,⟨Z2191,Z5299,Z2191,Z2191⟩,⟨(R u113 Z2953 113),Z6023,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u90 Z491 90),Z4000,(R Z7048 u82 82),(R u90 Z491 90)⟩,⟨(R u92 Z1427 92),Z4854,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5416 u22 22),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3164 127),(R Z6174 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z669,Z4224,(R Z7251 u82 82),Z669⟩,⟨(R Z1629 u28 28),Z5009,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u49 Z2598 49),Z5694,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3292 127),Z6416,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3596,Z6642,(R u1 Z104 1)⟩,⟨Z948,(R (R Z4570 u36 36) u100 100),Z7736,Z948⟩,⟨Z2050,(R Z5177 u106 106),Z2050,Z2050⟩,⟨(R u63 Z2824 63),Z5857,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3799,Z6864,(R u79 Z346 79)⟩,⟨(R u24 Z1189 24),Z4757,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2242,(R (R (R Z5342 u22 22) u36 36) u100 100),Z2242,Z2242⟩,⟨(R u90 Z3006 90),(R Z6062 u70 70),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u79 Z545 79),Z4038,Z7129,(R u79 Z545 79)⟩,⟨Z1470,(R Z4886 u106 106),Z1470,Z1470⟩,⟨(R u110 Z2495 110),(R (R (R Z5466 u36 36) u100 100) u106 106),(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨(R u110 Z3209 110),(R Z6208 u82 82),(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z4274 u22 22) u36 36) u100 100),(R Z7277 u82 82),(R u15 Z732 15)⟩,⟨(R Z1736 u36 36),(R Z5038 u106 106),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2658,Z5729,Z2658,Z2658⟩,⟨Z3327,Z6511,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3644,Z6672,(R Z164 u36 36)⟩,⟨(R u24 Z977 24),Z4634,Z7767,(R u24 Z977 24)⟩,⟨(R Z2081 u100 100),(R Z5205 u22 22),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2871,Z5942,Z2871,Z2871⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z3854,(R (R Z6901 u70 70) u82 82),(R (R Z402 u70 70) u88 88)⟩,⟨(R Z1260 u26 26),(R (R Z4792 u22 22) u106 106),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2275,(R Z5365 u22 22),Z2275,Z2275⟩,⟨(R u127 Z3063 127),(R Z6091 u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z593,Z4108,Z7165,Z593⟩,⟨Z1510,Z4918,Z1510,Z1510⟩,⟨(R u113 Z2531 113),Z5508,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3239 63),Z6244,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4320,Z7357,(R u79 Z753 79)⟩,⟨(R Z1815 u100 100),Z5061,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2698 u100 100),(R (R Z5762 u36 36) u100 100),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3432,Z6558,Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3443,Z6564,(R u1 Z5 1)⟩,⟨(R u15 Z759 15),(R Z4344 u106 106),Z7378,(R u15 Z759 15)⟩,⟨(R Z1893 u38 38),Z5070,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2706 49),(R (R (R Z5768 u36 36) u100 100) u106 106),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z179,Z3663,Z6684,Z179⟩,⟨(R u24 Z989 24),(R Z4652 u106 106),Z7782,(R u24 Z989 24)⟩,⟨Z2095,(R (R Z5212 u36 36) u100 100),Z2095,Z2095⟩,⟨(R u24 Z2878 24),Z5959,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u1 Z408 1),Z3861,(R (R Z6914 u70 70) u82 82),(R u1 Z408 1)⟩,⟨(R u90 Z1271 90),(R Z4798 u22 22),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R Z2291 u106 106),(R Z5371 u22 22),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3092,(R Z6102 u82 82),Z3092,Z3092⟩⟩,⟨⟨Z602,(R Z4126 u22 22),(R Z7177 u82 82),Z602⟩,⟨Z1529,Z4931,Z1529,Z1529⟩,⟨(R u113 Z2536 113),Z5602,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3249 127),Z6260,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3496,Z6595,(R u65 Z28 65)⟩,⟨(R u79 Z791 79),Z4468,Z7604,(R u79 Z791 79)⟩,⟨(R u102 Z1962 102),Z5091,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R Z2775 u22 22),(R (R Z5785 u36 36) u100 100),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u65 Z233 65),Z3716,(R Z6731 u82 82),(R u65 Z233 65)⟩,⟨Z1064,Z4698,Z7824,Z1064⟩,⟨Z2139,(R (R (R Z5270 u36 36) u100 100) u106 106),Z2139,Z2139⟩,⟨(R u49 Z2917 49),Z6000,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z463,Z3886,(R Z7020 u70 70),Z463⟩,⟨(R Z1366 u28 28),Z4836,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2340,(R (R Z5400 u22 22) u106 106),Z2340,Z2340⟩,⟨Z3118,Z6148,Z3118,Z3118⟩⟩,⟨⟨(R u15 Z634 15),Z4194,(R Z7225 u82 82),(R u15 Z634 15)⟩,⟨Z1553,(R Z4959 u106 106),Z1553,Z1553⟩,⟨(R u113 Z2568 113),(R Z5656 u106 106),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3265 63),Z6314,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3559,Z6620,(R u65 Z63 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z4515 u36 36) u100 100),Z7712,(R (R Z889 u22 22) u26 26)⟩,⟨Z2019,Z5144,Z2019,Z2019⟩,⟨(R u102 Z2796 102),(R Z5839 u106 106),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u15 Z314 15),Z3761,Z6776,(R u15 Z314 15)⟩,⟨Z1167,Z4740,Z1167,Z1167⟩,⟨Z2217,(R Z5315 u22 22),Z2217,Z2217⟩,⟨Z2965,(R Z6031 u70 70),Z2965,Z2965⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z4010 u36 36) u100 100),Z7062,(R Z507 u106 106)⟩,⟨(R u92 (R u90 Z1433 90) 92),(R (R Z4860 u36 36) u100 100),(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5441,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3182,(R Z6194 u82 82),Z3182,Z3182⟩⟩,⟨⟨(R Z693 u46 46),Z4242,(R Z7258 u82 82),(R Z693 u46 46)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5015 u36 36) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2623 113),Z5706,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3297 127),Z6428,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3616,Z6648,(R u65 Z126 65)⟩,⟨Z962,(R (R Z4578 u36 36) u100 100),Z7749,Z962⟩,⟨(R Z2055 u36 36),Z5190,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u127 Z2841 127),Z5870,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u24 Z359 24),Z3816,Z6873,(R u24 Z359 24)⟩,⟨(R u24 Z1200 24),(R Z4768 u22 22),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2249,(R Z5349 u22 22),Z2249,Z2249⟩,⟨(R u63 Z3025 63),(R Z6068 u70 70),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4056,Z7135,(R u79 Z557 79)⟩,⟨Z1490,Z4898,Z1490,Z1490⟩,⟨(R u49 Z2511 49),(R (R Z5472 u36 36) u100 100),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u110 Z3215 110),(R Z6216 u82 82),(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4294 u22 22),(R Z7286 u82 82),(R u79 Z742 79)⟩,⟨Z1782,Z5044,Z1782,Z1782⟩,⟨(R Z2671 u36 36),(R Z5735 u106 106),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3357,Z6538,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3456,Z6570,(R u1 Z9 1)⟩,⟨(R u15 Z763 15),Z4364,Z7389,(R u15 Z763 15)⟩,⟨(R u102 Z1900 102),(R Z5076 u22 22),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2727 113),(R (R (R Z5772 u36 36) u100 100) u106 106),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3684,Z6702,(R Z190 u100 100)⟩,⟨Z1006,(R Z4662 u106 106),Z7790,Z1006⟩,⟨Z2108,(R (R Z5237 u36 36) u100 100),Z2108,Z2108⟩,⟨Z2891,(R Z5964 u82 82),Z2891,Z2891⟩⟩,⟨⟨(R u1 Z426 1),Z3868,(R Z6970 u70 70),(R u1 Z426 1)⟩,⟨(R u92 (R u90 Z1318 90) 92),(R (R Z4803 u36 36) u100 100),(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨Z2295,(R (R (R Z5376 u22 22) u36 36) u100 100),Z2295,Z2295⟩,⟨(R Z3097 u28 28),Z6108,(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨Z606,Z4142,(R Z7181 u82 82),Z606⟩,⟨(R u90 Z1533 90),(R Z4939 u22 22),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2540 113),Z5607,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3253 127),Z6270,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3503,Z6600,(R u65 Z34 65)⟩,⟨Z810,(R Z4486 u106 106),Z7617,Z810⟩,⟨Z1977,Z5100,Z1977,Z1977⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z5817 u106 106),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R Z244 u70 70),Z3724,Z6745,(R Z244 u70 70)⟩,⟨Z1074,Z4712,Z7831,Z1074⟩,⟨Z2146,(R (R Z5274 u36 36) u100 100),Z2146,Z2146⟩,⟨(R u49 Z2930 49),Z6007,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z481,Z3976,(R Z7029 u70 70),Z481⟩,⟨Z1393,Z4841,Z1393,Z1393⟩,⟨(R u110 (R u102 Z2383 102) 110),(R Z5405 u22 22),(R u110 (R u102 Z2383 102) 110),(R u110 (R u102 Z2383 102) 110)⟩,⟨(R u63 Z3128 63),Z6162,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4209,(R Z7240 u82 82),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z4980,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2573 113),Z5662,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3269 63),Z6338,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z88,Z3575,Z6627,Z88⟩,⟨Z934,Z4538,Z7717,Z934⟩,⟨Z2027,(R (R Z5152 u36 36) u100 100),Z2027,Z2027⟩,⟨Z2801,(R Z5844 u106 106),Z2801,Z2801⟩⟩,⟨⟨(R u79 Z331 79),Z3765,Z6832,(R u79 Z331 79)⟩,⟨(R Z1176 u88 88),Z4747,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2224,(R (R Z5320 u22 22) u106 106),Z2224,Z2224⟩,⟨Z2977,(R (R Z6036 u70 70) u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z518 15),(R Z4022 u106 106),Z7081,(R u15 Z518 15)⟩,⟨(R u92 Z1437 92),(R (R Z4865 u36 36) u100 100),(R u92 Z1437 92),(R u92 Z1437 92)⟩,⟨(R Z2476 u46 46),(R (R Z5454 u36 36) u100 100),(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨Z3195,(R Z6199 u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u110 Z707 110),(R Z4254 u22 22),(R Z7265 u82 82),(R u110 Z707 110)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5019 u36 36) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2634 113),(R (R Z5711 u36 36) u100 100),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3316,Z6446,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3632,Z6655,(R u65 Z130 65)⟩,⟨Z967,(R (R Z4588 u36 36) u100 100),Z7754,Z967⟩,⟨Z2064,(R Z5195 u22 22),Z2064,Z2064⟩,⟨(R u127 Z2850 127),(R Z5886 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u24 Z369 24),Z3829,Z6881,(R u24 Z369 24)⟩,⟨(R u24 (R Z1204 u22 22) 24),Z4781,(R u24 (R Z1204 u22 22) 24),(R u24 (R Z1204 u22 22) 24)⟩,⟨Z2258,(R (R (R Z5353 u22 22) u36 36) u100 100),Z2258,Z2258⟩,⟨(R u127 Z3045 127),(R Z6075 u70 70),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z576,(R (R Z4084 u36 36) u100 100),Z7152,Z576⟩,⟨Z1495,Z4904,Z1495,Z1495⟩,⟨(R u49 Z2524 49),(R Z5491 u106 106),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u110 Z3220 110),(R Z6226 u82 82),(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4299 u22 22),Z7331,(R u79 Z746 79)⟩,⟨(R Z1788 u36 36),Z5051,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2686,Z5747,Z2686,Z2686⟩,⟨Z3378,Z6543,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3463,Z6576,(R u65 Z20 65)⟩,⟨(R u15 Z767 15),Z4438,Z7439,(R u15 Z767 15)⟩,⟨Z1923,(R (R Z5081 u22 22) u106 106),Z1923,Z1923⟩,⟨(R u113 Z2738 113),(R (R Z5776 u36 36) u100 100),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z194,Z3691,Z6708,Z194⟩,⟨(R Z1046 u22 22),Z4678,Z7801,(R Z1046 u22 22)⟩,⟨Z2125,Z5254,Z2125,Z2125⟩,⟨Z2902,Z5978,Z2902,Z2902⟩⟩,⟨⟨(R u65 Z441 65),Z3876,(R Z6987 u70 70),(R u65 Z441 65)⟩,⟨(R u92 (R u90 Z1327 90) 92),Z4810,(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨(R Z2318 u46 46),(R (R (R Z5380 u22 22) u36 36) u100 100),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u92 Z3110 92),Z6131,(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R u92 Z610 92),(R Z4164 u106 106),(R Z7186 u82 82),(R u92 Z610 92)⟩,⟨(R u90 Z1539 90),(R (R Z4945 u22 22) u106 106),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2544 49),(R (R Z5616 u36 36) u100 100),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3257 127),Z6282,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3519,Z6604,(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4498,Z7632,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1989,(R (R Z5128 u36 36) u100 100),Z1989,Z1989⟩,⟨(R u102 Z2787 102),(R Z5821 u106 106),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3733,(R Z6754 u82 82),(R (R Z271 u22 22) u38 38)⟩,⟨(R (R Z1124 u82 82) u88 88),Z4720,Z7841,(R (R Z1124 u82 82) u88 88)⟩,⟨Z2156,(R Z5294 u106 106),Z2156,Z2156⟩,⟨(R u113 Z2946 113),Z6019,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z485 u26 26),(R Z3988 u22 22),(R Z7043 u82 82),(R Z485 u26 26)⟩,⟨(R u92 (R u90 Z1424 90) 92),(R (R Z4849 u36 36) u100 100),(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R u110 (R Z2397 u106 106) 110),(R Z5413 u22 22),(R u110 (R Z2397 u106 106) 110),(R u110 (R Z2397 u106 106) 110)⟩,⟨(R u127 Z3154 127),Z6168,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4213 u36 36) u100 100),(R Z7246 u82 82),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5004,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2595 49),(R (R Z5670 u36 36) u100 100),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 Z3273 63),Z6410,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3591,Z6634,(R u1 Z100 1)⟩,⟨Z939,(R (R Z4560 u36 36) u100 100),Z7726,Z939⟩,⟨Z2038,(R (R Z5156 u36 36) u100 100),Z2038,Z2038⟩,⟨(R u63 Z2820 63),(R Z5851 u106 106),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3793,Z6843,(R u79 Z341 79)⟩,⟨Z1181,(R Z4752 u22 22),Z1181,Z1181⟩,⟨Z2238,(R Z5326 u22 22),Z2238,Z2238⟩,⟨(R u90 Z2995 90),(R Z6050 u70 70),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z539 79),Z4030,Z7123,(R u79 Z539 79)⟩,⟨Z1452,Z4881,Z1452,Z1452⟩,⟨(R u110 Z2491 110),Z5462,(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨(R Z3201 u46 46),(R Z6204 u82 82),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4268 u22 22),(R Z7273 u82 82),(R u15 Z727 15)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5033,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2647,(R (R Z5715 u36 36) u100 100),Z2647,Z2647⟩,⟨Z3322,Z6500,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z158,Z3639,Z6667,Z158⟩,⟨Z973,Z4628,Z7761,Z973⟩,⟨(R u102 Z2071 102),(R Z5200 u22 22),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2860,Z5918,Z2860,Z2860⟩⟩,⟨⟨Z397,Z3845,(R Z6894 u70 70),Z397⟩,⟨Z1235,(R Z4788 u22 22),Z1235,Z1235⟩,⟨(R Z2266 u36 36),(R Z5361 u22 22),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨(R u127 Z3057 127),(R Z6083 u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z589 u28 28),Z4100,Z7160,(R Z589 u28 28)⟩,⟨Z1500,(R (R Z4911 u36 36) u100 100),Z1500,Z1500⟩,⟨(R u113 Z2528 113),Z5504,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3233 63),(R Z6232 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4308 u22 22),Z7350,(R u79 Z750 79)⟩,⟨(R Z1812 u100 100),Z5055,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2695,Z5751,Z2695,Z2695⟩,⟨Z3417,Z6548,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3489,Z6590,(R u65 Z24 65)⟩,⟨(R u79 Z787 79),Z4452,Z7478,(R u79 Z787 79)⟩,⟨(R u110 (R u102 Z1955 102) 110),(R Z5086 u22 22),(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨(R u113 Z2745 113),(R (R Z5781 u36 36) u100 100),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3697,(R (R Z6714 u70 70) u82 82),(R u1 Z206 1)⟩,⟨Z1053,Z4684,Z7810,Z1053⟩,⟨(R Z2133 u106 106),Z5264,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2909 u88 88),Z5994,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u65 Z450 65),Z3881,(R Z7000 u70 70),(R u65 Z450 65)⟩,⟨Z1341,(R (R Z4828 u36 36) u100 100),Z1341,Z1341⟩,⟨(R u110 Z2328 110),(R Z5394 u22 22),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3114,Z6139,Z3114,Z3114⟩⟩,⟨⟨(R u15 Z619 15),Z4180,(R Z7200 u82 82),(R u15 Z619 15)⟩,⟨(R u90 Z1543 90),(R Z4950 u22 22),(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u49 Z2548 49),Z5650,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3261 127),Z6292,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3545,Z6611,(R u1 Z42 1)⟩,⟨(R (R Z885 u22 22) u26 26),Z4510,Z7696,(R (R Z885 u22 22) u26 26)⟩,⟨Z2004,Z5136,Z2004,Z2004⟩,⟨Z2792,Z5831,Z2792,Z2792⟩⟩,⟨⟨(R u15 Z302 15),Z3756,(R Z6762 u82 82),(R u15 Z302 15)⟩,⟨Z1129,(R Z4735 u22 22),Z7852,Z1129⟩,⟨Z2192,Z5307,Z2192,Z2192⟩,⟨(R u113 Z2955 113),Z6024,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z496,Z4002,(R Z7050 u82 82),Z496⟩,⟨(R u92 Z1429 92),Z4855,(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5417 u22 22),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3165 127),(R Z6176 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z671,Z4232,(R Z7252 u82 82),Z671⟩,⟨(R u92 Z1645 92),Z5010,(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u49 Z2608 49),Z5699,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u127 Z3293 127),Z6418,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3602,Z6643,(R u65 Z115 65)⟩,⟨Z949,(R (R Z4572 u36 36) u100 100),Z7740,Z949⟩,⟨(R (R Z2051 u36 36) u38 38),Z5179,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u63 Z2826 63),Z5858,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z349,Z3800,Z6866,Z349⟩,⟨(R u24 Z1190 24),(R (R Z4758 u36 36) u100 100),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2243,(R Z5344 u22 22),Z2243,Z2243⟩,⟨(R u90 Z3009 90),(R Z6063 u70 70),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 Z550 79),Z4040,Z7130,(R u79 Z550 79)⟩,⟨Z1471,(R Z4888 u106 106),Z1471,Z1471⟩,⟨Z2498,(R (R Z5468 u36 36) u100 100),Z2498,Z2498⟩,⟨(R u110 Z3211 110),(R Z6211 u82 82),(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z4276 u22 22) u36 36) u100 100),(R Z7278 u82 82),(R u15 Z734 15)⟩,⟨(R Z1737 u38 38),(R Z5039 u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2665,Z5730,Z2665,Z2665⟩,⟨Z3351,Z6524,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3645,Z6679,(R Z165 u36 36)⟩,⟨Z980,Z4636,Z7768,Z980⟩,⟨Z2083,(R Z5206 u22 22),Z2083,Z2083⟩,⟨(R u24 Z2872 24),Z5947,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z3857,(R (R Z6906 u70 70) u82 82),(R (R Z403 u70 70) u88 88)⟩,⟨(R u90 Z1262 90),(R Z4793 u22 22),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2278,(R (R Z5366 u22 22) u106 106),Z2278,Z2278⟩,⟨Z3071,(R Z6092 u70 70),Z3071,Z3071⟩⟩,⟨⟨Z595,Z4112,Z7166,Z595⟩,⟨Z1516,(R Z4921 u22 22),Z1516,Z1516⟩,⟨(R u113 Z2532 113),Z5587,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3241 63),Z6250,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4328,Z7359,(R u79 Z754 79)⟩,⟨Z1817,Z5062,Z1817,Z1817⟩,⟨(R Z2699 u100 100),(R (R Z5763 u36 36) u100 100),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3433,Z6559,Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3451,Z6566,(R u1 Z6 1)⟩,⟨(R u15 Z760 15),Z4348,Z7380,(R u15 Z760 15)⟩,⟨(R Z1894 u38 38),Z5072,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2707 49),(R (R (R Z5769 u36 36) u100 100) u106 106),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z184,Z3665,Z6685,Z184⟩,⟨(R Z994 u28 28),(R Z4654 u106 106),Z7786,(R Z994 u28 28)⟩,⟨Z2102,Z5218,Z2102,Z2102⟩,⟨Z2880,Z5960,Z2880,Z2880⟩⟩,⟨⟨(R u1 Z414 1),Z3863,(R (R Z6915 u70 70) u82 82),(R u1 Z414 1)⟩,⟨Z1287,Z4800,Z1287,Z1287⟩,⟨(R (R Z2292 u100 100) u106 106),(R Z5372 u22 22),(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,⟨(R Z3094 u28 28),(R Z6103 u82 82),(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R u92 Z603 92),(R Z4128 u22 22),(R Z7178 u82 82),(R u92 Z603 92)⟩,⟨Z1530,Z4933,Z1530,Z1530⟩,⟨(R u113 Z2537 113),Z5604,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3250 127),Z6262,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3498,Z6596,(R u65 Z30 65)⟩,⟨(R u79 Z792 79),(R (R Z4476 u36 36) u100 100),Z7605,(R u79 Z792 79)⟩,⟨(R u110 (R u102 Z1964 102) 110),(R (R Z5092 u36 36) u100 100),(R u110 (R u102 Z1964 102) 110),(R u110 (R u102 Z1964 102) 110)⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z5786 u36 36) u100 100),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z237 65),Z3718,Z6732,(R u65 Z237 65)⟩,⟨Z1070,Z4700,Z7825,Z1070⟩,⟨Z2140,(R (R Z5271 u36 36) u100 100),Z2140,Z2140⟩,⟨(R u49 Z2920 49),Z6002,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z470,(R (R Z3934 u36 36) u100 100),(R Z7021 u70 70),Z470⟩,⟨(R u92 Z1369 92),Z4837,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2347,(R (R Z5401 u22 22) u106 106),Z2347,Z2347⟩,⟨Z3124,Z6152,Z3124,Z3124⟩⟩,⟨⟨Z643,Z4196,(R Z7226 u82 82),Z643⟩,⟨(R u63 (R u15 Z1563 15) 63),Z4963,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2569 113),Z5659,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3266 63),Z6322,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3560,Z6623,(R u65 Z65 65)⟩,⟨Z917,(R (R Z4516 u36 36) u100 100),Z7713,Z917⟩,⟨Z2022,Z5145,Z2022,Z2022⟩,⟨Z2797,(R Z5840 u106 106),Z2797,Z2797⟩⟩,⟨⟨(R u15 Z317 15),Z3762,Z6811,(R u15 Z317 15)⟩,⟨Z1168,(R (R Z4741 u36 36) u100 100),Z1168,Z1168⟩,⟨Z2218,(R Z5316 u22 22),Z2218,Z2218⟩,⟨Z2966,(R Z6032 u70 70),Z2966,Z2966⟩⟩,⟨⟨Z512,(R (R Z4012 u36 36) u100 100),Z7063,Z512⟩,⟨(R u92 (R u90 Z1434 90) 92),(R (R (R Z4861 u36 36) u100 100) u106 106),(R u92 (R u90 Z1434 90) 92),(R u92 (R u90 Z1434 90) 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5442,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3184,(R Z6195 u82 82),Z3184,Z3184⟩⟩,⟨⟨(R Z694 u46 46),Z4244,(R Z7260 u82 82),(R Z694 u46 46)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5016 u36 36) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2624 113),Z5707,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3298 127),Z6432,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3618,Z6649,(R u65 Z127 65)⟩,⟨Z964,(R (R Z4579 u36 36) u100 100),Z7751,Z964⟩,⟨(R u102 Z2058 102),Z5191,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u127 Z2846 127),Z5871,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u24 Z363 24),Z3817,Z6875,(R u24 Z363 24)⟩,⟨(R u24 Z1201 24),Z4769,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2252,(R Z5350 u22 22),Z2252,Z2252⟩,⟨(R u63 Z3036 63),(R Z6070 u70 70),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z562,Z4064,Z7136,Z562⟩,⟨Z1491,Z4901,Z1491,Z1491⟩,⟨(R u49 Z2514 49),Z5485,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u110 Z3217 110),(R Z6222 u82 82),(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4296 u22 22),(R Z7290 u82 82),(R u79 Z743 79)⟩,⟨Z1783,Z5045,Z1783,Z1783⟩,⟨Z2678,(R Z5736 u106 106),Z2678,Z2678⟩,⟨Z3359,Z6539,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3458,Z6571,(R u1 Z12 1)⟩,⟨(R u15 Z764 15),Z4422,Z7391,(R u15 Z764 15)⟩,⟨(R u102 Z1901 102),(R Z5077 u22 22),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2731 113),(R (R (R Z5773 u36 36) u100 100) u106 106),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z191 u100 100),Z3686,Z6703,(R Z191 u100 100)⟩,⟨(R u92 Z1016 92),(R Z4664 u106 106),Z7796,(R u92 Z1016 92)⟩,⟨Z2109,Z5246,Z2109,Z2109⟩,⟨Z2896,Z5966,Z2896,Z2896⟩⟩,⟨⟨(R u65 Z434 65),Z3873,(R Z6982 u70 70),(R u65 Z434 65)⟩,⟨(R u90 Z1320 90),Z4805,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2312,(R (R (R Z5377 u22 22) u36 36) u100 100),Z2312,Z2312⟩,⟨(R u92 Z3101 92),Z6112,(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨(R u92 Z607 92),(R (R Z4152 u36 36) u100 100),(R Z7182 u82 82),(R u92 Z607 92)⟩,⟨Z1535,(R Z4940 u22 22),Z1535,Z1535⟩,⟨Z2541,(R (R (R Z5610 u36 36) u100 100) u106 106),Z2541,Z2541⟩,⟨(R u127 Z3254 127),Z6272,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z35,Z3505,Z6601,Z35⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4488 u106 106),Z7622,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1978,Z5101,Z1978,Z1978⟩,⟨Z2781,(R Z5818 u106 106),Z2781,Z2781⟩⟩,⟨⟨(R Z268 u22 22),Z3726,Z6747,(R Z268 u22 22)⟩,⟨Z1075,Z4714,Z7832,Z1075⟩,⟨Z2150,(R (R Z5275 u36 36) u100 100),Z2150,Z2150⟩,⟨(R u49 Z2932 49),Z6008,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z482 u26 26),Z3982,(R Z7030 u70 70),(R Z482 u26 26)⟩,⟨(R u92 (R u90 Z1421 90) 92),(R Z4842 u106 106),(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R u110 (R u102 Z2388 102) 110),(R Z5406 u22 22),(R u110 (R u102 Z2388 102) 110),(R u110 (R u102 Z2388 102) 110)⟩,⟨(R u63 Z3140 63),Z6163,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4210,(R Z7241 u82 82),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z4991,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2575 113),(R (R Z5667 u36 36) u100 100),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3270 63),Z6340,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3578,Z6628,(R u1 Z89 1)⟩,⟨Z935,Z4544,Z7722,Z935⟩,⟨Z2028,(R (R Z5153 u36 36) u100 100),Z2028,Z2028⟩,⟨Z2806,(R Z5847 u106 106),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z334 79),Z3769,Z6833,(R u79 Z334 79)⟩,⟨(R Z1177 u88 88),Z4748,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2229,(R Z5323 u22 22),Z2229,Z2229⟩,⟨(R Z2987 u26 26),(R Z6038 u70 70),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4024 u106 106),Z7101,(R u15 Z519 15)⟩,⟨(R u92 Z1438 92),(R (R Z4866 u36 36) u100 100),(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨(R Z2477 u46 46),(R Z5457 u106 106),(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨(R Z3198 u46 46),(R Z6200 u82 82),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u110 Z710 110),(R Z4256 u22 22),(R Z7267 u82 82),(R u110 Z710 110)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5020 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2635 113),(R (R Z5712 u36 36) u100 100),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3317,Z6448,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z141,Z3633,Z6656,Z141⟩,⟨Z969,(R Z4622 u106 106),Z7756,Z969⟩,⟨Z2065,(R Z5196 u22 22),Z2065,Z2065⟩,⟨(R u127 Z2852 127),Z5890,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u24 Z372 24),Z3830,Z6882,(R u24 Z372 24)⟩,⟨(R u24 (R Z1205 u22 22) 24),(R Z4784 u22 22),(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨Z2261,(R (R Z5356 u22 22) u106 106),Z2261,Z2261⟩,⟨(R u127 Z3049 127),(R Z6079 u70 70),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z580,Z4092,Z7153,Z580⟩,⟨Z1496,(R Z4905 u22 22),Z1496,Z1496⟩,⟨(R u113 Z2525 113),(R Z5492 u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u110 Z3222 110),(R Z6227 u82 82),(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4300 u22 22),Z7343,(R u79 Z747 79)⟩,⟨(R Z1789 u36 36),Z5052,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2688,Z5748,Z2688,Z2688⟩,⟨Z3380,Z6544,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3465,Z6579,(R u65 Z21 65)⟩,⟨(R u15 Z768 15),Z4440,Z7448,(R u15 Z768 15)⟩,⟨(R u102 Z1951 102),(R Z5083 u22 22),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u113 Z2739 113),(R (R Z5777 u36 36) u100 100),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3692,Z6711,(R u1 Z195 1)⟩,⟨(R Z1048 u22 22),Z4680,Z7802,(R Z1048 u22 22)⟩,⟨Z2128,Z5257,Z2128,Z2128⟩,⟨Z2906,Z5990,Z2906,Z2906⟩⟩,⟨⟨(R u65 Z446 65),Z3878,(R Z6994 u70 70),(R u65 Z446 65)⟩,⟨(R u92 (R u90 Z1330 90) 92),Z4811,(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨(R Z2319 u46 46),(R (R (R Z5381 u22 22) u36 36) u100 100),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3111,Z6132,Z3111,Z3111⟩⟩,⟨⟨(R u92 Z611 92),Z4170,(R Z7187 u82 82),(R u92 Z611 92)⟩,⟨Z1540,(R Z4946 u22 22),Z1540,Z1540⟩,⟨(R u49 Z2545 49),(R Z5635 u106 106),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3258 127),Z6286,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3521,Z6607,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4500,Z7690,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1998,(R Z5131 u106 106),Z1998,Z1998⟩,⟨(R u102 Z2789 102),Z5824,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3735,(R Z6757 u82 82),(R (R Z272 u22 22) u38 38)⟩,⟨(R (R (R Z1125 u70 70) u82 82) u88 88),Z4724,Z7846,(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,⟨(R Z2158 u46 46),(R Z5296 u106 106),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u113 Z2947 113),Z6020,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z486,Z3992,(R Z7046 u82 82),Z486⟩,⟨(R u92 Z1425 92),Z4851,(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨Z2401,(R Z5414 u22 22),Z2401,Z2401⟩,⟨(R u127 Z3162 127),(R Z6170 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4214 u36 36) u100 100),(R Z7247 u82 82),(R u79 Z659 79)⟩,⟨Z1606,Z5006,Z1606,Z1606⟩,⟨(R u49 Z2596 49),(R (R Z5671 u36 36) u100 100),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3274 63),Z6412,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3593,Z6635,(R u1 Z101 1)⟩,⟨Z940,(R (R (R Z4564 u36 36) u100 100) u106 106),Z7730,Z940⟩,⟨Z2039,Z5167,Z2039,Z2039⟩,⟨(R u63 Z2821 63),Z5853,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3794,Z6847,(R u79 Z343 79)⟩,⟨(R u24 Z1187 24),Z4755,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2240,(R Z5340 u22 22),Z2240,Z2240⟩,⟨(R u90 Z2998 90),(R Z6052 u70 70),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z543 79),Z4032,Z7127,(R u79 Z543 79)⟩,⟨Z1454,Z4882,Z1454,Z1454⟩,⟨(R u110 Z2492 110),Z5463,(R u110 Z2492 110),(R u110 Z2492 110)⟩,⟨(R Z3203 u46 46),(R Z6206 u82 82),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4270 u22 22),(R Z7275 u82 82),(R u15 Z730 15)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5035,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2652,(R (R Z5716 u36 36) u100 100),Z2652,Z2652⟩,⟨Z3324,Z6503,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z162,Z3641,Z6668,Z162⟩,⟨Z974,Z4630,Z7762,Z974⟩,⟨(R u102 Z2072 102),(R (R Z5201 u22 22) u106 106),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u24 Z2866 24),Z5931,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z3847,(R Z6895 u70 70),(R (R Z400 u70 70) u88 88)⟩,⟨Z1247,(R (R (R Z4789 u22 22) u36 36) u100 100),Z1247,Z1247⟩,⟨(R Z2267 u36 36),(R Z5362 u22 22),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u127 Z3061 127),(R Z6084 u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z590 u28 28),Z4104,Z7162,(R Z590 u28 28)⟩,⟨Z1503,(R Z4914 u106 106),Z1503,Z1503⟩,⟨(R u113 Z2529 113),Z5506,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3235 63),Z6234,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4310 u22 22),Z7355,(R u79 Z751 79)⟩,⟨(R Z1813 u100 100),(R Z5057 u22 22),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2696 u100 100),Z5752,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3418,Z6551,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3491,Z6591,(R u65 Z25 65)⟩,⟨(R u79 Z788 79),Z4456,Z7587,(R u79 Z788 79)⟩,⟨(R u102 Z1956 102),(R Z5087 u22 22),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2753,(R (R Z5782 u36 36) u100 100),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z212 1),Z3701,(R Z6720 u70 70),(R u1 Z212 1)⟩,⟨Z1057,Z4686,Z7811,Z1057⟩,⟨(R Z2134 u106 106),Z5265,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z2910 u88 88),Z5996,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u65 Z452 65),Z3882,(R Z7009 u70 70),(R u65 Z452 65)⟩,⟨Z1357,Z4830,Z1357,Z1357⟩,⟨(R u110 Z2329 110),(R Z5395 u22 22),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u92 Z3115 92),Z6140,(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R u15 Z620 15),Z4188,(R Z7220 u82 82),(R u15 Z620 15)⟩,⟨(R u90 Z1544 90),(R Z4951 u22 22),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u49 Z2549 49),Z5651,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3262 127),Z6300,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3547,Z6612,(R u1 Z43 1)⟩,⟨(R (R Z886 u22 22) u26 26),Z4512,Z7698,(R (R Z886 u22 22) u26 26)⟩,⟨Z2009,(R (R Z5138 u36 36) u100 100),Z2009,Z2009⟩,⟨(R u102 Z2793 102),Z5833,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u15 Z305 15),Z3758,(R Z6763 u82 82),(R u15 Z305 15)⟩,⟨(R u24 Z1130 24),Z4736,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2209,Z5308,Z2209,Z2209⟩,⟨(R u113 Z2956 113),Z6027,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u90 Z497 90),Z4004,(R Z7051 u82 82),(R u90 Z497 90)⟩,⟨(R u92 Z1430 92),Z4856,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5432,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3166 127),(R Z6184 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z676,Z4236,(R Z7254 u82 82),Z676⟩,⟨(R Z1656 u88 88),Z5011,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2610 49),Z5700,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3294 127),Z6420,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3613,Z6644,(R u65 Z116 65)⟩,⟨Z950,(R (R Z4574 u36 36) u100 100),Z7743,Z950⟩,⟨(R (R Z2052 u36 36) u38 38),Z5184,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u127 Z2834 127),Z5859,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z353,Z3810,Z6867,Z353⟩,⟨(R u24 Z1191 24),(R Z4761 u106 106),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2245,(R (R Z5345 u22 22) u106 106),Z2245,Z2245⟩,⟨(R Z3012 u106 106),(R Z6064 u70 70),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z551 79),Z4042,Z7131,(R u79 Z551 79)⟩,⟨Z1478,Z4891,Z1478,Z1478⟩,⟨Z2505,(R (R Z5469 u36 36) u100 100),Z2505,Z2505⟩,⟨Z3212,(R Z6212 u82 82),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4286 u22 22) u106 106),(R Z7282 u82 82),(R u15 Z735 15)⟩,⟨(R u102 Z1757 102),(R Z5040 u106 106),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2668 u36 36),Z5731,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3352,Z6534,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z172,Z3649,Z6680,Z172⟩,⟨(R u24 Z982 24),Z4638,Z7775,(R u24 Z982 24)⟩,⟨Z2084,(R Z5207 u22 22),Z2084,Z2084⟩,⟨(R u24 Z2874 24),(R Z5954 u70 70),(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R Z404 u88 88),Z3858,(R (R Z6907 u70 70) u82 82),(R Z404 u88 88)⟩,⟨(R u90 Z1265 90),(R Z4795 u22 22),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2287,(R Z5367 u22 22),Z2287,Z2287⟩,⟨Z3073,(R Z6095 u70 70),Z3073,Z3073⟩⟩,⟨⟨(R u92 Z599 92),Z4114,Z7171,(R u92 Z599 92)⟩,⟨(R (R Z1521 u22 22) u26 26),Z4926,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u113 Z2533 113),Z5595,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3242 63),Z6254,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4330 u36 36) u100 100),Z7361,(R u79 Z755 79)⟩,⟨Z1871,(R (R Z5063 u36 36) u100 100),Z1871,Z1871⟩,⟨Z2700,(R (R Z5764 u36 36) u100 100),Z2700,Z2700⟩,⟨Z3434,Z6560,Z3434,Z3434⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34490 ok34490)
